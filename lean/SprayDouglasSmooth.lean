import SprayProjectiveReparametrization

/-! The smooth Douglas reduction on a coordinate domain of dimension at least
three. The plane test uses forms intrinsic to each plane. We use the convention
x'' = -2 G(x,x'), so the affine symbols are twice the symmetric part of Q. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff

namespace KKM.SprayDouglasSmooth

open SprayDouglasReduction ShortGeodesicChart AffineHullTrapping
open SprayProjectiveReparametrization CoupledQuarticSpray HullInterpolation

noncomputable section

section PlaneTest

variable {ι : Type*}

/-- The scalar quadratic form is needed only on each two-dimensional
subspace of the covector kernel, with no ambient extension or regularity
of the choice of forms. -/
def QuadraticOnTwoPlanes (G : Vec ι → Vec ι) : Prop :=
  ∀ (ν : Vec ι →ₗ[ℝ] ℝ) (L : Submodule ℝ (Vec ι)), Module.finrank ℝ L = 2 →
    L ≤ LinearMap.ker ν → ∃ B : LinearMap.BilinForm ℝ L, ∀ w : L, ν (G w) = B w w

/-- For collinear inputs the line test follows from homogeneity alone. -/
theorem line_test_of_two_planes {G : Vec ι → Vec ι}
    (hh : ∀ (r : ℝ) v, G (r • v) = r^2 • G v) (hQ : QuadraticOnTwoPlanes G) :
    TransverseLineTest G := by
  intro ν z v hz hnz hnv
  by_cases h : ∃ a : ℝ, a • z = v
  · obtain ⟨a,rfl⟩ := h
    refine ⟨2*a*ν (G z),fun t => ?_⟩
    rw [smul_smul, show z + (t*a) • z = (1+t*a) • z by rw [add_smul, one_smul],
      hh, hh a, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  have hi : LinearIndependent ℝ ![z,v] :=
    (LinearIndependent.pair_iff' hz).mpr (not_exists.mp h)
  let L := Submodule.span ℝ (range ![z,v])
  have hdim : Module.finrank ℝ L = 2 := by simpa using finrank_span_eq_card hi
  have hker : L ≤ LinearMap.ker ν := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (by fin_cases i; exact hnz; exact hnv)
  let Z : L := ⟨z,Submodule.subset_span ⟨0,rfl⟩⟩
  let V : L := ⟨v,Submodule.subset_span ⟨1,rfl⟩⟩
  obtain ⟨B,hB⟩ := hQ ν L hdim hker
  refine ⟨B Z V+B V Z,fun t => ?_⟩
  change ν (G ((Z + t • V : L) : Vec ι)) = ν (G Z) + t*_ + t^2*ν (G V)
  rw [hB, hB, hB]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The converse does not require any smoothness or homogeneity. -/
theorem two_planes_of_decomposition {G : Vec ι → Vec ι} {Q : Bilin ι} {f : Vec ι → ℝ}
    (he : ∀ v, G v = Q v v + f v • v) : QuadraticOnTwoPlanes G := by
  intro ν L _ hker
  refine ⟨LinearMap.BilinForm.restrict (Q.compr₂ ν) L, fun w => ?_⟩
  have hw : ν w = 0 := hker w.property
  change ν (G w) = ν (Q w w)
  rw [he, map_add, map_smul, hw, smul_zero, add_zero]

end PlaneTest

section Coefficients

variable {ι : Type*} [Fintype ι]

local notation "V" => Vec ι
local notation "Form" => Bilin ι

private theorem fderiv_velocity {A : V × V → V} {x z : V}
    (h : DifferentiableAt ℝ A (x,z)) :
    fderiv ℝ (fun w => A (x,w)) z =
      (fderiv ℝ A (x,z)).comp (inr ℝ V V) := by
  have H : HasFDerivAt (fun w : V => (x,w)) (inr ℝ V V) z := by
    convert (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z) using 1
  exact (h.hasFDerivAt.comp z H).fderiv

private theorem halfHessian_velocity {A : V × V → V} {x z : V}
    (h : ContDiffAt ℝ 2 A (x,z)) (u v : V) :
    halfHessian (fun w => A (x,w)) z u v =
      (1/2 : ℝ) • fderiv ℝ (fderiv ℝ A) (x,z) (0,u) (0,v) := by
  let I := inr ℝ V V
  let C := ((compL ℝ V (V × V) V).flip I)
  have hD : HasFDerivAt (fderiv ℝ A) (fderiv ℝ (fderiv ℝ A) (x,z)) (x,z) :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hI : HasFDerivAt (fun w : V => (x,w)) I z := by
    convert (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z) using 1
  have hC := C.hasFDerivAt.comp z (hD.comp z hI)
  have he : (fun w : V => fderiv ℝ (fun a => A (x,a)) w) =ᶠ[𝓝 z]
      fun w => C (fderiv ℝ A (x,w)) := by
    filter_upwards [hI.continuousAt.tendsto.eventually
      (h.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with w hw
    exact fderiv_velocity (hw.differentiableAt (by norm_num))
  rw [halfHessian_apply,(hC.congr_of_eventuallyEq he).fderiv]
  rfl

private theorem halfHessian_fixed_smooth {A : V × V → V} {x z : V}
    (h : ContDiffAt ℝ ∞ A (x,z)) (u v : V) :
    ContDiffAt ℝ ∞ (fun y => halfHessian (fun w => A (y,w)) z u v) x := by
  have hH : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ A)) (x,z) :=
    (h.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hX : ContDiffAt ℝ ∞ (fun y : V => (y,z)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have H := (((hH.comp x hX).clm_apply (g := fun _ => ((0 : V),u)) contDiffAt_const).clm_apply
    (g := fun _ => ((0 : V),v)) contDiffAt_const).const_smul (1/2 : ℝ)
  apply H.congr_of_eventuallyEq
  have h₂ : ContDiffAt ℝ 2 A (x,z) := h.of_le (WithTop.coe_le_coe.mpr le_top)
  filter_upwards [hX.continuousAt.tendsto.eventually
    (h₂.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with y hy
  exact halfHessian_velocity hy u v

private theorem smooth_radial_quotient {D : V × V → V} {x v : V}
    (h : ContDiffAt ℝ ∞ D (x,v)) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : V × V => radialScalar (fun w => D (z.1,w)) z.2) (x,v) := by
  have hn : ContDiffAt ℝ ∞
      (fun z : V × V => ∑ i : ι, z.2 i * D z i) (x,v) := by
    apply ContDiffAt.sum
    intro i _
    have he : ContDiffAt ℝ ∞ (fun z : V × V => z.2 i) (x,v) :=
      (proj i : V →L[ℝ] ℝ).contDiff.contDiffAt.comp (x,v) contDiffAt_snd
    exact he.mul ((proj i : V →L[ℝ] ℝ).contDiff.contDiffAt.comp (x,v) h)
  have hd : ContDiffAt ℝ ∞ (fun z : V × V => ∑ i : ι, (z.2 i)^2) (x,v) := by
    apply ContDiffAt.sum
    intro i _
    exact ((proj i : V →L[ℝ] ℝ).contDiff.contDiffAt.comp (x,v) contDiffAt_snd).pow 2
  obtain ⟨i,hi⟩ : ∃ i : ι, v i ≠ 0 := by
    by_contra H
    push_neg at H
    exact hv (funext H)
  have hp : 0 < ∑ j : ι, (v j)^2 := (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
  exact hn.div hd hp.ne'

variable [DecidableEq ι]

private theorem axis_sum (v : V) :
    (∑ i : ι, v i • axis i) = v := by
  simp_rw [axis, ← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]

private def symmetricPart (Q : Form) : V →L[ℝ] V →L[ℝ] V :=
  ∑ i : ι, ∑ j : ι, (proj i).smulRight ((proj j).smulRight
    ((1/2 : ℝ) • (Q (axis i) (axis j) + Q (axis j) (axis i))))

private theorem symmetricPart_apply (Q : Form) (u v : V) :
    symmetricPart Q u v = (1/2 : ℝ) • (Q u v + Q v u) := by
  have h_expand (a b : V) :
      Q a b = ∑ i : ι, ∑ j : ι, (a i*b j) • Q (axis i) (axis j) := by
    calc
      Q a b = ∑ i : ι, a i • Q (axis i) b := by
        nth_rw 1 [← axis_sum a]
        simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => rw [← axis_sum b]
        simp only [map_sum,map_smul,Finset.smul_sum,smul_smul]
  have h_flip :
      Q v u = ∑ i : ι, ∑ j : ι, (u i*v j) • Q (axis j) (axis i) := by
    rw [h_expand v u,Finset.sum_comm]
    simp_rw [mul_comm]
  rw [h_expand u v,h_flip,← Finset.sum_add_distrib,Finset.smul_sum]
  simp only [symmetricPart,sum_apply,smulRight_apply,smul_apply,proj_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_add,smul_smul]
  rw [show u i * (v j * (1 / 2)) = 1 / 2 * (u i*v j) by ring]

private theorem symmetricPart_smooth {Q : V → Form} {x : V}
    (hQ : ∀ i j : ι, ContDiffAt ℝ ∞ (fun y => Q y (axis i) (axis j)) x) :
    ContDiffAt ℝ ∞ (fun y => symmetricPart (Q y)) x := by
  unfold symmetricPart
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  let L₁ : V →L[ℝ] (V →L[ℝ] V) := smulRightL ℝ V V (proj j)
  let L₂ : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V →L[ℝ] V) := smulRightL ℝ V _ (proj i)
  have h₁ : ContDiff ℝ ∞ L₁ := L₁.contDiff
  have h₂ : ContDiff ℝ ∞ (fun w : V →L[ℝ] V => L₂ w) :=
    @ContinuousLinearMap.contDiff ℝ _ (V →L[ℝ] V) _ _ (V →L[ℝ] V →L[ℝ] V) _ _ ∞ L₂
  exact h₂.contDiffAt.comp x (h₁.contDiffAt.comp x
    (((hQ i j).add (hQ j i)).const_smul (1/2 : ℝ)))

private theorem quadRepresentative_smooth {A : V × V → V} {x : V}
    (hs : ∀ z ≠ 0, ContDiffAt ℝ ∞ A (x,z)) (j : ι) (k : ι → ι → ι) (u v : V) :
    ContDiffAt ℝ ∞ (fun y =>
      quadraticRepresentative j k (halfHessian (fun w => A (y,w))) u v) x := by
  apply contDiffAt_pi.mpr
  intro i
  let B (y z : V) := halfHessian (fun w => A (y,w)) z
  have hB (a i : ι) (u v : V) : ContDiffAt ℝ ∞ (fun y => B y (axis a) u v i) x :=
    (proj i : V →L[ℝ] ℝ).contDiff.contDiffAt.comp x
      (halfHessian_fixed_smooth (hs _ (axis_ne_zero a)) u v)
  let B₀ (y : V) := fromComponents (fun a =>
    (component (B y (axis (k a a))) a).compl₁₂ (drop a) (drop a))
  have hB₀ (a : ι) (u v : V) : ContDiffAt ℝ ∞ (fun y => B₀ y u v a) x :=
    hB (k a a) a (drop a u) (drop a v)
  have hDiff (a : ι) (u v : V) : ContDiffAt ℝ ∞
      (fun y => (B y (axis (k i j)) - B₀ y) u v a) x :=
    (hB (k i j) a u v).sub (hB₀ a u v)
  have hL (a : ι) : ContDiffAt ℝ ∞
      (fun y => coordinateFactor (component (B y (axis (k i j)) - B₀ y) a) a v) x := by
    simp only [coordinateFactor,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.flip_apply,
      LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
    change ContDiffAt ℝ ∞ (fun y =>
      (B y (axis (k i j)) - B₀ y) (axis a) v a +
      (B y (axis (k i j)) - B₀ y) v (axis a) a -
      (B y (axis (k i j)) - B₀ y) (axis a) (axis a) a * v a) x
    exact ((hDiff a (axis a) v).add (hDiff a v (axis a))).sub
      ((hDiff a (axis a) (axis a)).mul contDiffAt_const)
  change ContDiffAt ℝ ∞ (fun y => B₀ y u v i + u i *
    (coordinateFactor (component (B y (axis (k i j)) - B₀ y) i) i v -
     coordinateFactor (component (B y (axis (k i j)) - B₀ y) j) j v)) x
  exact (hB₀ i u v).add (contDiffAt_const.mul ((hL i).sub (hL j)))

end Coefficients

/-- A local homogeneous equation admits an endpoint inverse without any
assumption on the values assigned outside the open coordinate domain. -/
theorem exists_local_short_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {A : E × E → E} {W : Set E} (hW : IsOpen W)
    (hh : ∀ x ∈ W, ∀ (r : ℝ) v, A (x,r • v) = r^2 • A (x,v))
    {p : E} (hp : p ∈ W) (hsm : ∀ v ≠ 0, ContDiffAt ℝ 2 A (p,v)) :
    Nonempty (ShortExponential A p) := by
  classical
  let A₀ (z : E × E) := if z.1 ∈ W then A z else 0
  have heq (z : E × E) (hz : z.1 ∈ W) : A₀ z = A z := if_pos hz
  have hh₀ (x v : E) (r : ℝ) : A₀ (x,r • v) = r^2 • A₀ (x,v) := by
    by_cases h : x ∈ W
    · simp only [A₀,if_pos h,hh x h r v]
    · simp [A₀,h]
  have hs₀ (v : E) (hv : v ≠ 0) : ContDiffAt ℝ 2 A₀ (p,v) := by
    apply (hsm v hv).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hW.mem_nhds hp)] with z hz
    exact heq z hz
  let T (z : E × E) := (p+z.1,z.2)
  let T' (z : E × E) := (z.1-p,z.2)
  let B := A₀ ∘ T
  have hquad (x v : E) (s : ℝ) : B (x,s • v) = s^2 • B (x,v) := hh₀ _ _ _
  have hs (v : E) (hv : v ≠ 0) : ContDiffAt ℝ 2 B (0,v) := by
    have h : ContDiffAt ℝ 2 A₀ (T (0,v)) := by simpa [T] using hs₀ v hv
    exact h.comp (0,v) ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd)
  obtain ⟨r,hr,k,hdf,_,hrest,hLipD,_⟩ := homogeneous_c11 hquad hs
  let S := ball ((0 : E),(0 : E)) r
  have hS : S ∈ 𝓝 ((0 : E),(0 : E)) := ball_mem_nhds _ hr
  have hAt : HasStrictFDerivAt B (0 : (E × E) →L[ℝ] E) (0,0) := by
    rw [← (hrest 0 (mem_of_mem_nhds hS)).fderiv]
    apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      ((show ∀ᶠ z in 𝓝 ((0 : E),(0 : E)), z ∈ S from hS).mono
        (fun z hz => (hdf z hz).hasFDerivAt))
    exact (hLipD.continuousOn _ (mem_of_mem_nhds hS)).continuousAt hS
  have hT' : HasStrictFDerivAt T' (ContinuousLinearMap.id ℝ (E × E)) (p,0) := by
    have H := (ContinuousLinearMap.id ℝ (E × E)).hasStrictFDerivAt (x := (p,0))
    simpa [T',Prod.sub_def] using H.sub_const (p,(0 : E))
  have ht : T' (p,0) = (0,0) := by simp [T']
  have he : B ∘ T' = A₀ := funext fun z => by change A₀ (p+(z.1-p),z.2) = A₀ z; simp [Prod.eta]
  have hA : HasStrictFDerivAt A₀ (0 : (E × E) →L[ℝ] E) (p,0) := by
    have H : HasStrictFDerivAt B (0 : (E × E) →L[ℝ] E) (T' (p,0)) := ht ▸ hAt
    have HH : HasStrictFDerivAt (B ∘ T') _ (p,0) := H.comp (p,0) hT'
    simpa only [he,zero_comp] using HH
  obtain ⟨g⟩ := exists_shortExponential p hA hh₀
  obtain ⟨N,hN,hNo,hpN⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (g.source_open.mem_nhds g.rest_mem) (g.stays_near W (hW.mem_nhds hp)))
  have hsub : N ⊆ g.source := fun _ hz => (hN hz).1
  refine ⟨⟨N,hNo,hpN,g.path,fun z hz => g.initial z (hsub hz),?_,
    g.continuous_path.mono (Set.prod_mono hsub Subset.rfl),g.stays_near,
    fun x hx => g.stationary x (hsub hx),g.endpoint_strict⟩⟩
  intro z hz t ht
  have he' := heq (g.path z t) ((hN hz).2 t ht)
  simpa only [spray,he'] using g.follows z (hsub hz) t ht

section SmoothReduction

open CovariantJacobi
open private exists_third_index from SprayDouglasReduction

variable {n : ℕ}

abbrev Space (n : ℕ) := Vec (Fin (n+3))

/-- A single choice of smooth quadratic coefficients and a degree-one
radial term on the whole position domain. The velocity may be zero. -/
structure Representative (G : Space n × Space n → Space n) (U : Set (Space n)) where
  quadratic : Symbols (Space n)
  radial : Space n × Space n → ℝ
  smooth_quadratic : ∀ x ∈ U, ContDiffAt ℝ ∞ quadratic x
  symmetric : ∀ x ∈ U, ∀ u v, quadratic x u v = quadratic x v u
  smooth_radial : ∀ x ∈ U, ∀ v ≠ 0, ContDiffAt ℝ ∞ radial (x,v)
  radial_homogeneous : ∀ x ∈ U, ∀ r v, radial (x,r • v) = r * radial (x,v)
  decomposition : ∀ x ∈ U, ∀ v, G (x,v) = quadratic x v v + radial (x,v) • v

variable {G : Space n × Space n → Space n} {U : Set (Space n)}

set_option maxHeartbeats 600000 in
/-- The fixed auxiliary velocities never vanish. In particular no derivative
of the spray at rest is needed to recover the smooth coefficients. -/
theorem smooth_douglas_reduction
    (hh : ∀ x ∈ U, ∀ (r : ℝ) v, G (x,r • v) = r^2 • G (x,v))
    (hs : ∀ x ∈ U, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v))
    (hQ : ∀ x ∈ U, QuadraticOnTwoPlanes (fun v => G (x,v))) :
    Nonempty (Representative G U) := by
  classical
  have hthird : ∀ i j : Fin (n+3), ∃ k, k ≠ i ∧ k ≠ j := exists_third_index n
  choose k hki hkj using hthird
  let Q (x : Space n) : Bilin (Fin (n+3)) := quadraticRepresentative 0 k (halfHessian (fun v => G (x,v)))
  let Γ : Symbols (Space n) := fun x => symmetricPart (Q x)
  have hΓ (x : Space n) (hx : x ∈ U) : ContDiffAt ℝ ∞ Γ x :=
    symmetricPart_smooth (fun i j => quadRepresentative_smooth (hs x hx) 0 k _ _)
  have hSym (x : Space n) (u v : Space n) : Γ x u v = Γ x v u := by
    dsimp only [Γ]
    simp only [symmetricPart_apply,add_comm]
  have hΓQ (x v : Space n) : Γ x v v = Q x v v := by
    dsimp only [Γ]
    rw [symmetricPart_apply,← two_smul ℝ,smul_smul]
    norm_num
  let f (z : Space n × Space n) :=
    radialScalar (fun w => G (z.1,w) - Γ z.1 w w) z.2
  have hfx (x v : Space n) :
      f (x,v) = radialScalar (fun w => G (x,w) - Q x w w) v := by
    simp only [f,hΓQ]
  have hEq (x : Space n) (hx : x ∈ U) (v : Space n) :
      G (x,v) = Q x v v + f (x,v) • v := by
    have hC (z : Space n) (hz : z ≠ 0) : ContDiffAt ℝ 2 (fun v => G (x,v)) z :=
      ((hs x hx z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hc := continuous_of_degree_two (fun z hz => (hC z hz).continuousAt) (hh x hx)
    have h0 : G (x,(0 : Space n)) = 0 := by simpa using hh x hx 0 0
    have hB := hasHyperplaneForms_of_line_test hC (line_test_of_two_planes (hh x hx) (hQ x hx))
    rw [hfx]
    exact quadraticRepresentative_decomposition 0 k hki hkj hc h0 hB v
  have hfs (x : Space n) (hx : x ∈ U) (v : Space n) (hv : v ≠ 0) :
      ContDiffAt ℝ ∞ f (x,v) := by
    have ha := hs x hx v hv
    have hD : ContDiffAt ℝ ∞ (fun z : Space n × Space n => Γ z.1 z.2 z.2) (x,v) :=
      (((hΓ x hx).comp (x,v) contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
    exact smooth_radial_quotient (D := fun z => G z - Γ z.1 z.2 z.2) (ha.sub hD) hv
  refine ⟨⟨Γ,f,hΓ,fun x _ => hSym x,hfs,?_,?_⟩⟩
  · intro x hx r v
    have hf0 : f (x,0) = 0 := by simp [f,radialScalar]
    exact radial_degree_one_of_decomposition (G := fun v => G (x,v)) (Q := Q x)
      hf0 (hh x hx) (hEq x hx) r v
  · intro x hx v
    simpa only [hΓQ] using hEq x hx v

/-- The converse restricts an existing decomposition to an intrinsic
bilinear form on each transverse plane. -/
theorem smooth_douglas_iff
    (hh : ∀ x ∈ U, ∀ (r : ℝ) v, G (x,r • v) = r^2 • G (x,v))
    (hs : ∀ x ∈ U, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v)) :
    (∀ x ∈ U, QuadraticOnTwoPlanes (fun v => G (x,v))) ↔
      Nonempty (Representative G U) := by
  refine ⟨smooth_douglas_reduction hh hs, ?_⟩
  rintro ⟨R⟩ x hx
  exact two_planes_of_decomposition (Q := (R.quadratic x).toLinearMap₂)
    (f := fun v => R.radial (x,v)) (R.decomposition x hx)

/-- The sign convention of the spray equation in the paper. -/
def acceleration (G : Space n × Space n → Space n) (z : Space n × Space n) : Space n := (-2 : ℝ) • G z

/-- The affine geodesic equation has acceleration -Γ(v,v). -/
def Representative.symbols (R : Representative G U) : Symbols (Space n) :=
  fun x => (2 : ℝ) • R.quadratic x

theorem Representative.smooth_symbols (R : Representative G U) {x : Space n} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ R.symbols x := (R.smooth_quadratic x hx).const_smul (2 : ℝ)

theorem Representative.torsion_free (R : Representative G U) {x : Space n} (hx : x ∈ U) (u v : Space n) :
    R.symbols x u v = R.symbols x v u := by
  simp only [symbols,smul_apply,R.symmetric x hx u v]

theorem Representative.acceleration_eq (R : Representative G U) {x : Space n} (hx : x ∈ U) (v : Space n) :
    acceleration G (x,v) = christoffelAcceleration R.symbols (x,v) +
      (-2 * R.radial (x,v)) • v := by
  rw [acceleration, R.decomposition x hx v]
  simp only [christoffelAcceleration,symbols,smul_apply,smul_add,smul_smul,neg_smul]

/-- Every choice of local endpoint inverses gives the same unparametrized
traces, including at coincident endpoints. -/
theorem Representative.segment_images (R : Representative G U) (hU : IsOpen U)
    {p : Space n} (hp : p ∈ U) (g : ShortExponential (acceleration G) p)
    (g' : ShortExponential (christoffelAcceleration R.symbols) p) :
    ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧ ab ∈ g'.segmentDomain ∧
      g.segment ab '' Icc (0 : ℝ) 1 = g'.segment ab '' Icc (0 : ℝ) 1 := by
  let q := fun z => -2 * R.radial z
  have hr (x : Space n) (hx : x ∈ U) (v : Space n) : ContinuousAt q (x,v) :=
    continuousAt_const.mul (continuousAt_radial hU
      (fun y hy w hw => (R.smooth_radial y hy w hw).continuousAt)
      R.radial_homogeneous hx v)
  have hQ0 : q (p,0) = 0 := by
    have h0 : R.radial (p,0) = 0 := by simpa using R.radial_homogeneous p hp 0 0
    simp [q,h0]
  let N := {z : Space n × Space n | z.1 ∈ U ∧ |q z| ≤ 1}
  have hAbs : ∀ᶠ z in 𝓝 (p,(0 : Space n)), |q z| < 1 :=
    (hr p hp 0).abs.tendsto.eventually_lt_const (by rw [hQ0,abs_zero]; norm_num)
  have hN : N ∈ 𝓝 (p,0) := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hU.mem_nhds hp),hAbs] with z hz hq
    exact ⟨hz,hq.le⟩
  exact eventually_segment_image_eq g g' ((R.smooth_symbols hp).of_le (by simp)) hN
    (fun z hz => (hr z.1 hz.1 z.2).continuousWithinAt) (fun z hz => hz.2)
    (fun z hz => R.acceleration_eq hz.1 z.2)

/-- The common compact trap can be chosen inside the given open chart. -/
theorem Representative.common_trap (R : Representative G U) (hU : IsOpen U)
    {p : Space n} (hp : p ∈ U) (g : ShortExponential (acceleration G) p)
    (g' : ShortExponential (christoffelAcceleration R.symbols) p) :
    ∃ N ∈ 𝓝 p, N ⊆ U ∧ IsCompact N ∧ ImageTrap g g' N := by
  let e : Space n ≃L[ℝ] EuclideanSpace ℝ (Fin (n+3)) := (EuclideanSpace.equiv (Fin (n+3)) ℝ).symm
  have h := R.segment_images hU hp g g'
  obtain ⟨P,hP,W,hW,hPW⟩ := mem_nhds_prod_iff.mp h
  have hΓ : ContDiffAt ℝ 1 R.symbols p := (R.smooth_symbols hp).of_le (by simp)
  obtain ⟨r,hr,hTrap⟩ := exists_common_trapping_balls e g' g' hΓ
    (inter_mem (hU.mem_nhds hp) (inter_mem hP hW))
  obtain ⟨hN,hsub,hK,hstay,_⟩ := hTrap r hr le_rfl
  refine ⟨_,hN,fun _ hx => (hsub hx).1,hK,⟨?_,?_,?_⟩⟩
  · intro x hx y hy
    have H := hPW (show (x,y) ∈ P ×ˢ W from ⟨(hsub hx).2.1,(hsub hy).2.2⟩)
    exact ⟨H.1,H.2.1⟩
  · intro x hx y hy
    exact (hPW (show (x,y) ∈ P ×ˢ W from ⟨(hsub hx).2.1,(hsub hy).2.2⟩)).2.2
  · rintro x hx y hy _ ⟨t,ht,rfl⟩
    exact (hstay (x,y) hx hy).2.2 t ht |>.1

/-- Smooth Douglas reduction, with actual short endpoint charts for both
equations and equality of every finite stage on one common compact trap.
The representative is chosen once, before the base point. -/
theorem smooth_douglas_with_traces (hU : IsOpen U)
    (hh : ∀ x ∈ U, ∀ (r : ℝ) v, G (x,r • v) = r^2 • G (x,v))
    (hs : ∀ x ∈ U, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v))
    (hQ : ∀ x ∈ U, QuadraticOnTwoPlanes (fun v => G (x,v))) :
    ∃ R : Representative G U, ∀ p ∈ U,
      ∃ (g : ShortExponential (acceleration G) p)
        (g' : ShortExponential (christoffelAcceleration R.symbols) p),
      ∃ N ∈ 𝓝 p, N ⊆ U ∧ IsCompact N ∧ ImageTrap g g' N ∧
        ∀ S ⊆ N, (∀ k, shortStage g S k = shortStage g' S k ∧ shortStage g S k ⊆ N) ∧
          shortHull g S = shortHull g' S := by
  obtain ⟨R⟩ := smooth_douglas_reduction hh hs hQ
  refine ⟨R,fun p hp => ?_⟩
  have hA (x : Space n) (hx : x ∈ U) (r : ℝ) (v : Space n) :
      acceleration G (x,r • v) = r^2 • acceleration G (x,v) := by
    simp only [acceleration,hh x hx,smul_smul,mul_comm (-2 : ℝ)]
  have hsm (v : Space n) (hv : v ≠ 0) :
      ContDiffAt ℝ 2 (acceleration G) (p,v) :=
    ((hs p hp v hv).const_smul (-2 : ℝ)).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨g⟩ := exists_local_short_chart hU hA hp hsm
  obtain ⟨g'⟩ := exists_christoffel_shortExponential
    (show ContDiffAt ℝ 1 R.symbols p from (R.smooth_symbols hp).of_le (by simp))
  obtain ⟨N,hN,hsub,hK,hTrap⟩ := R.common_trap hU hp g g'
  exact ⟨g,g',N,hN,hsub,hK,hTrap,fun _ hS =>
    ⟨shortStage_eq_of_imageTrap hTrap hS,shortHull_eq_of_imageTrap hTrap hS⟩⟩

#print axioms smooth_douglas_iff
#print axioms Representative.segment_images
#print axioms smooth_douglas_with_traces

end SmoothReduction

end
end KKM.SprayDouglasSmooth
