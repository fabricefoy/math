import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! The Douglas reduction by extracting quadratic restrictions from second derivatives
at fixed nonzero coordinate vectors. -/
namespace KKM.SprayDouglasReduction

open Set Filter
open scoped Topology
noncomputable section

abbrev Vec (ι : Type*) := ι → ℝ
abbrev Bilin (ι : Type*) := LinearMap.BilinMap ℝ (Vec ι) (Vec ι)
abbrev ScalarBilin (ι : Type*) := LinearMap.BilinForm ℝ (Vec ι)

section Coordinates

variable {ι : Type*} [DecidableEq ι]

def axis (i : ι) : Vec ι := Pi.single i 1

theorem axis_ne_zero (i : ι) : axis i ≠ 0 := by
  intro he
  have hh := congrFun he i
  simp [axis] at hh

def drop (i : ι) : Vec ι →ₗ[ℝ] Vec ι :=
  LinearMap.id - (LinearMap.proj i).smulRight (axis i)

@[simp] theorem drop_apply (i : ι) (v : Vec ι) :
    drop i v = v - v i • axis i := rfl

@[simp] theorem drop_coord (i : ι) (v : Vec ι) : drop i v i = 0 := by
  simp [axis]

theorem drop_of_zero {i : ι} {v : Vec ι} (h : v i = 0) : drop i v = v := by
  simp [h]

def fromComponents (B : ι → ScalarBilin ι) : Bilin ι :=
  LinearMap.mk₂ ℝ (fun u v i => B i u v)
    (by intros; ext i; simp) (by intros; ext i; simp)
    (by intros; ext i; simp) (by intros; ext i; simp)

omit [DecidableEq ι] in
@[simp] theorem fromComponents_apply (B : ι → ScalarBilin ι) (u v : Vec ι) (i : ι) :
    fromComponents B u v i = B i u v := rfl

def component (B : Bilin ι) (i : ι) : ScalarBilin ι := B.compr₂ (LinearMap.proj i)

omit [DecidableEq ι] in
@[simp] theorem component_apply (B : Bilin ι) (i : ι) (u v : Vec ι) :
    component B i u v = B u v i := rfl

def coordinateFactor (B : ScalarBilin ι) (i : ι) : Vec ι →ₗ[ℝ] ℝ :=
  B (axis i) + B.flip (axis i) - (B (axis i) (axis i)) • LinearMap.proj i

theorem factor_diagonal {B : ScalarBilin ι} {i : ι} {v : Vec ι}
    (h : B (drop i v) (drop i v) = 0) :
    B v v = v i * coordinateFactor B i v := by
  have hh : drop i v + v i • axis i = v := by simp
  have h' := congrArg (fun w => B w w) hh
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h] at h'
  unfold coordinateFactor
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, LinearMap.proj_apply, smul_eq_mul]
  simp only [drop_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul] at h'
  change B v v = v i * (B (axis i) v + B v (axis i) - B (axis i) (axis i) * v i)
  linarith

def coordinateProduct (i : ι) (L : Vec ι →ₗ[ℝ] ℝ) : ScalarBilin ι :=
  LinearMap.mk₂ ℝ (fun u v => u i * L v)
    (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp; ring)

omit [DecidableEq ι] in
@[simp] theorem coordinateProduct_apply (i : ι) (L : Vec ι →ₗ[ℝ] ℝ) (u v : Vec ι) :
    coordinateProduct i L u v = u i * L v := rfl

end Coordinates

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mixed covector at slope c. -/
def mixed (i j : ι) (c : ℝ) : Vec ι →ₗ[ℝ] ℝ :=
  LinearMap.proj i - c • LinearMap.proj j

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem mixed_apply (i j : ι) (c : ℝ) (v : Vec ι) :
    mixed i j c v = v i - c * v j := rfl

/-- The quadratic value measured on a hyperplane equals a fixed second-order
form based at any nonzero point of that hyperplane. -/
def HasHyperplaneForms (G : Vec ι → Vec ι) (B : Vec ι → Bilin ι) : Prop :=
  ∀ (ν : Vec ι →ₗ[ℝ] ℝ) (z v : Vec ι), z ≠ 0 → ν z = 0 → ν v = 0 →
    ν (G v) = ν (B z v v)

def radialScalar (R : Vec ι → Vec ι) (v : Vec ι) : ℝ :=
  (∑ i, v i * R v i)/(∑ i, (v i)^2)

omit [DecidableEq ι] in
private theorem radial_from_cross {R : Vec ι → Vec ι} {v : Vec ι} (hv : v ≠ 0)
    (h : ∀ i j, v j * R v i = v i * R v j) :
    R v = radialScalar R v • v := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  have hd : 0 < ∑ j, (v j)^2 := (sq_pos_of_ne_zero hj).trans_le
    (Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  funext i
  simp only [radialScalar, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hd.ne']
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  calc
    R v i * (v k)^2 = (v k * R v i) * v k := by ring
    _ = (v i * R v k) * v k := by rw [h i k]
    _ = (v k * R v k) * v i := by ring

omit [DecidableEq ι] [Fintype ι] in
private theorem dense_coordinates (j : ι) : Dense {v : Vec ι | v j ≠ 0} := by
  have hd : Dense (Set.pi ({j} : Set ι) (fun _ => ({0} : Set ℝ)ᶜ)) :=
    dense_pi _ (fun _ _ => dense_compl_singleton (0 : ℝ))
  refine hd.mono (fun v hv hn => ?_)
  exact (mem_pi.mp hv) j rfl hn

/-- The quadratic representative obtained by evaluating the supplied forms
at fixed coordinate vectors. The choice of the indices is independent of position. -/
def quadraticRepresentative (j : ι) (k : ι → ι → ι) (B : Vec ι → Bilin ι) : Bilin ι :=
  let B₀ := fromComponents (fun i =>
    (component (B (axis (k i i))) i).compl₁₂ (drop i) (drop i))
  let B' (v : Vec ι) := B v - B₀
  let L (i : ι) :=
    coordinateFactor (component (B' (axis (k i j))) i) i -
    coordinateFactor (component (B' (axis (k i j))) j) j
  B₀ + fromComponents (fun i => coordinateProduct i (L i))

set_option maxHeartbeats 800000 in
/-- Pointwise Douglas reduction. The third index supplies a nonzero center shared
by the two coordinate hyperplanes for any pair of coordinate components. -/
theorem quadraticRepresentative_decomposition
    (j : ι) (k : ι → ι → ι) (hki : ∀ i j, k i j ≠ i) (hkj : ∀ i j, k i j ≠ j)
    {G : Vec ι → Vec ι} {B : Vec ι → Bilin ι}
    (hG : Continuous G) (h0 : G 0 = 0) (hB : HasHyperplaneForms G B) :
    let Q := quadraticRepresentative j k B
    ∀ v, G v = Q v v + radialScalar (fun w => G w - Q w w) v • v := by
  classical
  dsimp only [quadraticRepresentative]
  let B₀ : Bilin ι := fromComponents (fun i =>
    (component (B (axis (k i i))) i).compl₁₂ (drop i) (drop i))
  have hB₀ {i : ι} {v : Vec ι} (hv : v i = 0) : G v i = B₀ v v i := by
    have hz : axis (k i i) i = 0 := by simp [axis, ne_comm, hki]
    have h := hB (LinearMap.proj i) (axis (k i i)) v (axis_ne_zero _) hz hv
    simpa [B₀, LinearMap.compl₁₂_apply, drop_of_zero hv] using h
  let H (v : Vec ι) := G v - B₀ v v
  let B' (v : Vec ι) := B v - B₀
  have hH (i : ι) (v : Vec ι) (hv : v i = 0) : H v i = 0 := by
    simp [H,hB₀ hv]
  have hB' : HasHyperplaneForms H B' := by
    intro ν z v hz hzn hvn
    simp [H, B', hB ν z v hz hzn hvn]
  let L (i : ι) : Vec ι →ₗ[ℝ] ℝ :=
    coordinateFactor (component (B' (axis (k i j))) i) i -
    coordinateFactor (component (B' (axis (k i j))) j) j
  have hfactor (a : ι) {z v : Vec ι} (hz : z ≠ 0) (hza : z a = 0) :
      B' z v v a = v a * coordinateFactor (component (B' z) a) a v := by
    have hb := hB' (LinearMap.proj a) z (drop a v) hz hza (drop_coord a v)
    have hBz : component (B' z) a (drop a v) (drop a v) = 0 := by
      change B' z (drop a v) (drop a v) a = 0
      change H (drop a v) a = B' z (drop a v) (drop a v) a at hb
      rw [← hb, hH a (drop a v) (drop_coord a v)]
    exact factor_diagonal hBz
  let Q : Bilin ι := B₀ + fromComponents (fun i => coordinateProduct i (L i))
  let R (v : Vec ι) := G v - Q v v
  have hR (v : Vec ι) (i : ι) : R v i = H v i - v i * L i v := by
    simp [R,H,Q]
    ring
  have hrel (v : Vec ι) (hv : v j ≠ 0) (i : ι) : R v i = (H v j / v j) * v i := by
    let z := axis (k i j)
    let c := v i / v j
    have hzi : z i = 0 := by simp [z, axis, ne_comm, hki]
    have hzj : z j = 0 := by simp [z, axis, ne_comm, hkj]
    have hzn : z ≠ 0 := axis_ne_zero _
    have hz : mixed i j c z = 0 := by simp [hzi,hzj]
    have hcv : c * v j = v i := div_mul_cancel₀ _ hv
    have hh := hB' (mixed i j c) z v hzn hz (by simp [hcv])
    rw [mixed_apply, mixed_apply, hfactor i hzn hzi, hfactor j hzn hzj] at hh
    have hq : H v i - c * H v j = v i * L i v := by
      have he (m : ℝ) : c * (v j * m) = v i*m := by rw [← mul_assoc,hcv]
      rw [he] at hh
      simpa [L,z,mul_sub] using hh
    rw [hR]
    unfold c at hq
    linarith only [hq,
      show (v i / v j) * H v j = (H v j / v j) * v i by ring]
  have hcont : Continuous R := by
    unfold R
    apply hG.sub
    have he : (fun v : Vec ι => Q v v) = fun v => ∑ i, v i • Q (axis i) v := by
      funext v
      have hv : (∑ i, v i • axis i) = v := by
        simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
      nth_rw 1 [← hv]
      simp [map_sum]
    rw [he]
    exact continuous_finset_sum _ (fun i _ =>
      (continuous_apply i).smul (LinearMap.continuous_of_finiteDimensional (Q (axis i))))
  have hcross (v : Vec ι) (i k : ι) : v k * R v i = v i * R v k := by
    have hc (a b : ι) : Continuous (fun w : Vec ι => w a * R w b) :=
      (continuous_apply a).mul ((continuous_apply b).comp hcont)
    have he : Set.EqOn (fun w => w k * R w i) (fun w => w i * R w k) {w | w j ≠ 0} := by
      intro w hw
      change w j ≠ 0 at hw
      change w k * R w i = w i * R w k
      rw [hrel w hw i, hrel w hw k]
      ring
    exact congrFun (Continuous.ext_on (dense_coordinates j) (hc k i) (hc i k) he) v
  change ∀ v, G v = Q v v + radialScalar R v • v
  intro v
  by_cases hv : v = 0
  · subst v
    simp [h0]
  have hr := radial_from_cross hv (hcross v)
  exact sub_eq_iff_eq_add'.mp hr

/-- The fixed-coordinate representative gives the pointwise existence statement. -/
theorem exists_quadratic_and_radial_of_hyperplane_forms
    (j : ι) (hthird : ∀ i k : ι, ∃ a, a ≠ i ∧ a ≠ k)
    {G : Vec ι → Vec ι} {B : Vec ι → Bilin ι}
    (hG : Continuous G) (h0 : G 0 = 0) (hB : HasHyperplaneForms G B) :
    ∃ Q : Bilin ι, ∀ v,
      G v = Q v v + radialScalar (fun w => G w - Q w w) v • v := by
  classical
  choose k hki hkj using hthird
  exact ⟨quadraticRepresentative j k B, quadraticRepresentative_decomposition j k hki hkj hG h0 hB⟩

end Algebra

section Derivatives

variable {ι : Type*} [Fintype ι]

/-- Half of the second derivative, without a symmetry requirement on the bilinear map. -/
def halfHessian (G : Vec ι → Vec ι) (z : Vec ι) : Bilin ι :=
  LinearMap.mk₂ ℝ (fun u v => (1/2 : ℝ) • fderiv ℝ (fderiv ℝ G) z u v)
    (by intros; simp [smul_add]) (by intros; simp [smul_smul, mul_comm])
    (by intros; simp [smul_add]) (by intros; simp [smul_smul, mul_comm])

omit [Fintype ι] in
@[simp] theorem halfHessian_apply (G : Vec ι → Vec ι) (z u v : Vec ι) :
    halfHessian G z u v = (1/2 : ℝ) • fderiv ℝ (fderiv ℝ G) z u v := rfl

/-- A quadratic restriction on the span of z and v gives this identity by
restricting the form to the affine line z + t v. -/
def TransverseLineTest (G : Vec ι → Vec ι) : Prop :=
  ∀ (ν : Vec ι →ₗ[ℝ] ℝ) (z v : Vec ι), z ≠ 0 → ν z = 0 → ν v = 0 →
    ∃ c : ℝ, ∀ t : ℝ, ν (G (z+t • v)) = ν (G z) + t*c + t^2*ν (G v)

theorem hasHyperplaneForms_of_line_test {G : Vec ι → Vec ι}
    (hG : ∀ z ≠ 0, ContDiffAt ℝ 2 G z) (htest : TransverseLineTest G) :
    HasHyperplaneForms G (halfHessian G) := by
  intro ν z v hz hνz hνv
  obtain ⟨c,hc⟩ := htest ν z v hz hνz hνv
  let N := ν.toContinuousLinearMap
  let line (t : ℝ) := z+t • v
  have hline (t : ℝ) : HasDerivAt line v t := by
    simpa [line] using (hasDerivAt_id t).smul_const v |>.const_add z
  have hl₀ : line 0 = z := by simp [line]
  have hnear : ∀ᶠ t in nhds (0 : ℝ), line t ≠ 0 := by
    have hn : ContinuousAt line 0 := (hline 0).continuousAt
    apply hn.eventually_ne
    simpa [hl₀] using hz
  have hpoly (t : ℝ) :
      HasDerivAt (fun t => N (G (line t))) (c + 2*t*N (G v)) t := by
    have hh := (((hasDerivAt_id t).mul_const c).const_add (ν (G z))).add
      (((hasDerivAt_id t).pow 2).mul_const (ν (G v)))
    convert hh using 1
    · funext s
      exact hc s
    · simp [N, id]
  have hfirst : (fun t => N (fderiv ℝ G (line t) v)) =ᶠ[nhds (0 : ℝ)]
      (fun t => c + 2*t*N (G v)) := by
    filter_upwards [hnear] with t ht
    have hg := ((hG (line t) ht).differentiableAt (by norm_num)).hasFDerivAt
    have hd := N.hasFDerivAt.comp_hasDerivAt t (hg.comp_hasDerivAt t (hline t))
    exact hd.unique (hpoly t)
  have hDG : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) (line 0) := by
    rw [hl₀]
    exact ((hG z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hdline := hDG.comp_hasDerivAt 0 (hline 0)
  have hdapply := hdline.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hd₂ : HasDerivAt (fun t => N (fderiv ℝ G (line t) v))
      (N (fderiv ℝ (fderiv ℝ G) z v v)) 0 := by
    have hd := N.hasFDerivAt.comp_hasDerivAt 0 hdapply
    simpa [Function.comp_def] using hd
  have href : HasDerivAt (fun t => c+2*t*N (G v)) (2*N (G v)) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (N (G v))).const_add c using 1
    simp
  have hEq := hd₂.unique (href.congr_of_eventuallyEq hfirst)
  rw [halfHessian_apply,map_smul,smul_eq_mul]
  change ν (G v) = (1/2 : ℝ) * ν ((fderiv ℝ (fderiv ℝ G) z v) v)
  change ν ((fderiv ℝ (fderiv ℝ G) z v) v) = 2*ν (G v) at hEq
  linarith

omit [Fintype ι] in
theorem line_test_of_quadratic_radial {G : Vec ι → Vec ι} {Q : Bilin ι} {f : Vec ι → ℝ}
    (h : ∀ v, G v = Q v v + f v • v) :
    TransverseLineTest G := by
  intro ν z v hz hνz hνv
  refine ⟨ν (Q z v + Q v z), fun t => ?_⟩
  have hline : ν (z+t • v) = 0 := by simp [hνz,hνv]
  rw [h (z+t • v), h z, h v]
  simp only [map_add, map_smul, hνz, hνv, hline, smul_zero, add_zero, smul_eq_mul,
    LinearMap.add_apply, LinearMap.smul_apply]
  ring

private theorem exists_third_index (n : ℕ) (i j : Fin (n+3)) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  classical
  by_contra! h
  have hsub : (Finset.univ : Finset (Fin (n+3))) ⊆ {i,j} := by
    intro k _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hk : k = i
    · exact Or.inl hk
    · exact Or.inr (h k hk)
  have hcard := Finset.card_le_card hsub
  have hp : ({i,j} : Finset (Fin (n+3))).card ≤ 2 := by
    simpa using Finset.card_insert_le i ({j} : Finset (Fin (n+3)))
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Homogeneity and continuity away from zero give continuity at zero as well. -/
theorem continuous_of_degree_two {G : Vec ι → Vec ι}
    (hG : ∀ z ≠ 0, ContinuousAt G z)
    (hhom : ∀ (a : ℝ) v, G (a • v) = a^2 • G v) : Continuous G := by
  have hzero : G 0 = 0 := by simpa using hhom 0 0
  have hc : ContinuousOn G (Metric.sphere (0 : Vec ι) 1) := by
    intro w hw
    have hw₁ : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    exact (hG w (by intro he; simp [he] at hw₁)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Vec ι) 1).exists_bound_of_continuousOn hc
  have hbound (v : Vec ι) : ‖G v‖ ≤ ‖v‖^2 * C := by
    by_cases hv : v = 0
    · simp [hv,hzero]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let w := ‖v‖⁻¹ • v
    have hw : w ∈ Metric.sphere (0 : Vec ι) 1 := by
      simp [w,Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hn]
    have he : ‖v‖ • w = v := by simp [w,smul_smul,hn]
    rw [← he, hhom, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [he] using mul_le_mul_of_nonneg_left (hC w hw) (sq_nonneg ‖v‖)
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    change Tendsto G (nhds 0) (nhds (G 0))
    rw [hzero]
    have hh : Continuous (fun v : Vec ι => ‖v‖^2 * C) := by fun_prop
    have hlim := hh.continuousAt (x := (0 : Vec ι))
    change Tendsto (fun w : Vec ι => ‖w‖^2 * C) (nhds 0) (nhds (‖(0 : Vec ι)‖^2 * C)) at hlim
    exact squeeze_zero_norm hbound (by simpa using hlim)
  · exact hG v hv

/-- All dimensions at least three. The transverse condition is stated on
affine lines in the kernel of each covector, the direct restriction of a quadratic form. -/
theorem douglas_reduction (n : ℕ) {G : Vec (Fin (n+3)) → Vec (Fin (n+3))}
    (hG : ∀ z ≠ 0, ContDiffAt ℝ 2 G z)
    (hhom : ∀ (a : ℝ) v, G (a • v) = a^2 • G v)
    (hplane : TransverseLineTest G) :
    ∃ Q : Bilin (Fin (n+3)), ∀ v,
      G v = Q v v + radialScalar (fun w => G w - Q w w) v • v := by
  have hzero : G 0 = 0 := by
    simpa using hhom 0 0
  have hcont : Continuous G := continuous_of_degree_two
    (fun z hz => (hG z hz).continuousAt) hhom
  exact exists_quadratic_and_radial_of_hyperplane_forms 0 (exists_third_index n)
    hcont hzero (hasHyperplaneForms_of_line_test hG hplane)

theorem radial_degree_one_of_decomposition {G : Vec ι → Vec ι} {Q : Bilin ι}
    {f : Vec ι → ℝ} (h0 : f 0 = 0)
    (hhom : ∀ (a : ℝ) v, G (a • v) = a^2 • G v)
    (heq : ∀ v, G v = Q v v+f v • v) (a : ℝ) (v : Vec ι) :
    f (a • v) = a*f v := by
  by_cases ha : a = 0
  · simp [ha,h0]
  by_cases hv : v = 0
  · simp [hv,h0]
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have h := hhom a v
  rw [heq (a • v), heq v] at h
  have hh := congrFun h i
  simp only [map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
  have hz : (f (a • v) - a*f v)*(a*v i) = 0 := by nlinarith only [hh]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (mul_ne_zero ha hi))

theorem radialScalar_zero (R : Vec ι → Vec ι) : radialScalar R 0 = 0 := by
  simp [radialScalar]

/-- Quadratic profiles on spans in a covector kernel. The scalar form is extended
from the span to the ambient velocity space. This also covers dependent pairs. -/
def QuadraticOnTransverseSpans (G : Vec ι → Vec ι) : Prop :=
  ∀ (ν : Vec ι →ₗ[ℝ] ℝ) (z v : Vec ι), z ≠ 0 → ν z = 0 → ν v = 0 →
    ∃ Q : ScalarBilin ι, ∀ w ∈ Submodule.span ℝ ({z,v} : Set (Vec ι)),
      ν (G w) = Q w w

omit [Fintype ι] in
theorem line_test_of_quadratic_profiles {G : Vec ι → Vec ι}
    (h : QuadraticOnTransverseSpans G) : TransverseLineTest G := by
  intro ν z v hz hnz hnv
  obtain ⟨Q,hQ⟩ := h ν z v hz hnz hnv
  have hzm : z ∈ Submodule.span ℝ ({z,v} : Set (Vec ι)) :=
    Submodule.subset_span (mem_insert z {v})
  have hvm : v ∈ Submodule.span ℝ ({z,v} : Set (Vec ι)) :=
    Submodule.subset_span (mem_insert_of_mem z (mem_singleton v))
  refine ⟨Q z v + Q v z, fun t => ?_⟩
  rw [hQ _ (Submodule.add_mem _ hzm (Submodule.smul_mem _ t hvm)), hQ _ hzm, hQ _ hvm]
  simp
  ring

omit [Fintype ι] in
theorem quadratic_profiles_of_decomposition {G : Vec ι → Vec ι}
    {Q : Bilin ι} {f : Vec ι → ℝ} (h : ∀ v, G v = Q v v + f v • v) :
    QuadraticOnTransverseSpans G := by
  intro ν z v _ hnz hnv
  refine ⟨Q.compr₂ ν, fun w hw => ?_⟩
  have hsub : ({z,v} : Set (Vec ι)) ⊆ (LinearMap.ker ν : Set (Vec ι)) := by
    intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    apply LinearMap.mem_ker.mpr
    rcases hu with rfl | rfl <;> assumption
  have hnw : ν w = 0 := LinearMap.mem_ker.mp ((Submodule.span_le.mpr hsub) hw)
  rw [h w]
  simp [hnw]

/-- The pointwise Douglas equivalence, including homogeneity of the radial coefficient. -/
theorem douglas_reduction_iff (n : ℕ) {G : Vec (Fin (n+3)) → Vec (Fin (n+3))}
    (hG : ∀ z ≠ 0, ContDiffAt ℝ 2 G z)
    (hhom : ∀ (a : ℝ) v, G (a • v) = a^2 • G v) :
    QuadraticOnTransverseSpans G ↔
      ∃ (Q : Bilin (Fin (n+3))) (f : Vec (Fin (n+3)) → ℝ),
        (∀ v, G v = Q v v + f v • v) ∧ (∀ a v, f (a • v) = a*f v) := by
  constructor
  · intro h
    obtain ⟨Q,hQ⟩ := douglas_reduction n hG hhom (line_test_of_quadratic_profiles h)
    let f := radialScalar (fun w => G w - Q w w)
    exact ⟨Q,f,hQ,fun a v => radial_degree_one_of_decomposition (radialScalar_zero _) hhom hQ a v⟩
  · rintro ⟨Q,f,hQ,_⟩
    exact quadratic_profiles_of_decomposition hQ

end Derivatives


end
end KKM.SprayDouglasReduction
