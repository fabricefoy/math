import SprayFiveArcTriangle
import AffineHullTrapping
import ShortGeodesicCenter
import SprayDouglasReduction
import CovariantJacobi
import GibbonsHawkingNonclosed

/-! Transfer of the five-arc theorem and the smooth local Douglas reduction. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff NNReal

namespace KKM.SprayAffineReduction

open ShortGeodesicChart GaussLemma SprayScaledEndpoints SprayMovingPlanes SprayFiveArcJoins
open SprayFiveArcCompletion SprayFiveArcTriangle SprayFlatContactSelection SpraySignedPartners
open HullInterpolation HullStageDescent CoupledQuarticSpray AffineHullTrapping CovariantJacobi TangentChord

noncomputable section

private abbrev Time := Icc (0 : ℝ) 1

abbrev EvenHomogeneous (A : Coord3 × Coord3 → Coord3) : Prop :=
  ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v)

/-- Smoothness at the nonzero velocities based at a marked point. -/
abbrev SmoothOver (A : Coord3 × Coord3 → Coord3) (p : Coord3) : Prop :=
  ∀ v ≠ 0, ContDiffAt ℝ ∞ A (p,v)

private def positionMap (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3) (x : Coord3) :=
  p+F x

private def phaseMap (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3) (z : Coord3 × Coord3) :=
  (positionMap p F z.1,F z.2)

private def endpointMap (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3) (z : Coord3 × Coord3) :=
  (positionMap p F z.1,positionMap p F z.2)

private def pullback (A : Coord3 × Coord3 → Coord3) (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3)
    (z : Coord3 × Coord3) : Coord3 :=
  F.symm (A (phaseMap p F z))

private theorem phaseMap_contDiff (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3) :
    ContDiff ℝ ∞ (phaseMap p F) :=
  (contDiff_const.add (F.contDiff.comp contDiff_fst)).prodMk
    (F.contDiff.comp contDiff_snd)

private theorem pullback_hom {A : Coord3 × Coord3 → Coord3} (h : EvenHomogeneous A)
    (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3) : EvenHomogeneous (pullback A p F) := by
  intro x v r
  simp [pullback,phaseMap,h]

private theorem pullback_smooth {A : Coord3 × Coord3 → Coord3} {p : Coord3}
    (h : ∀ᶠ x in 𝓝 p, SmoothOver A x) (F : Coord3 ≃L[ℝ] Coord3) :
    SmoothOffRest (pullback A p F) := by
  have ht : Tendsto (positionMap p F) (𝓝 0) (𝓝 p) := by
    simpa [positionMap] using
      ((continuous_const.add F.continuous).continuousAt (x := (0 : Coord3))).tendsto
  obtain ⟨R,hR,hh⟩ := Metric.mem_nhds_iff.mp (ht.eventually h)
  refine ⟨R,hR,fun x v hx hv => ?_⟩
  have hA : ContDiffAt ℝ ∞ A (phaseMap p F (x,v)) :=
    hh (mem_ball_zero_iff.mpr hx) (F v) (fun hv' => hv (F.injective (by simpa using hv')))
  exact F.symm.contDiff.contDiffAt.comp (x,v)
    (hA.comp (x,v) (phaseMap_contDiff p F).contDiffAt)

private theorem centered_spray_lipschitz {A : Coord3 × Coord3 → Coord3} {p : Coord3}
    (hh : EvenHomogeneous A) (hs : SmoothOver A p) :
    ∃ L : ℝ≥0, ∃ S ∈ 𝓝 ((0 : Coord3),(0 : Coord3)),
      LipschitzOnWith L (spray (fun z : Coord3 × Coord3 => A (z.1+p,z.2))) S := by
  let B (z : Coord3 × Coord3) := A (z.1+p,z.2)
  have hB : ∀ v ≠ 0, ContDiffAt ℝ 2 B (0,v) := by
    intro v hv
    have h : ContDiffAt ℝ 2 A (p,v) := (hs v hv).of_le (WithTop.coe_le_coe.mpr le_top)
    have h' : ContDiffAt ℝ 2 A ((fun z : Coord3 × Coord3 => (z.1+p,z.2)) (0,v)) := by
      simpa using h
    exact h'.comp (0,v) ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
  have hhB : EvenHomogeneous B := fun x v r => hh (x+p) v r
  obtain ⟨R,hR,L,_,_,_,_,hLip⟩ := homogeneous_c11 hhB hB
  exact ⟨max 1 L,ball (0,0) R,ball_mem_nhds _ hR,LipschitzWith.prod_snd.lipschitzOnWith.prodMk hLip⟩

/-- A translated linear chart preserves the actual affine parameter of the
selected short spray segments near the marked point. -/
private theorem eventually_affine_segments {A : Coord3 × Coord3 → Coord3}
    (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3)
    (g₀ : ShortExponential (pullback A p F) 0) (g : ShortExponential A p)
    (hh : EvenHomogeneous A) (hs : SmoothOver A p) :
    ∀ᶠ ab in 𝓝 ((0 : Coord3), (0 : Coord3)),
      ab ∈ g₀.segmentDomain ∧ endpointMap p F ab ∈ g.segmentDomain ∧
      EqOn (fun t => positionMap p F (g₀.segment ab t)) (g.segment (endpointMap p F ab)) Time := by
  obtain ⟨g₁,hpath⟩ := g₀.exists_linear_change
    (A' := fun z => A (z.1+p,z.2)) F (Eventually.of_forall fun x v => by
      simp [pullback,phaseMap,positionMap,add_comm])
  have hLin := g₀.eventually_segment_linear_change F g₁ hpath
  have hAgree := eventually_segment_agreement g₁ g.center (centered_spray_lipschitz hh hs)
  have ht : Tendsto (F.prod F) (𝓝 ((0 : Coord3), (0 : Coord3))) (𝓝 (0,0)) := by
    have h := ((F.prod F).continuous.continuousAt (x := ((0 : Coord3), (0 : Coord3)))).tendsto
    simpa only [ContinuousLinearEquiv.prod_apply,map_zero] using h
  filter_upwards [hLin,ht.eventually hAgree,ht.eventually g.eventually_center_segments] with ab hl ha hc
  have hab : endpointMap p F ab = F.prod F ab + (p,p) := by
    simp [endpointMap,positionMap,add_comm]
  refine ⟨hl.1,by rw [hab]; exact hc.2.1,fun t ht => ?_⟩
  rw [hab,hc.2.2.2 t,← ha.2.2 ht,hl.2.2 t]
  exact add_comm _ _

private theorem finrank_coord (n : ℕ) : Module.finrank ℝ (Fin n → ℝ) = n := by
  simp [Module.finrank_pi_fintype,Module.finrank_self]

/-- A basis of the kernel and a vector of covector value one give a linear
chart in which the prescribed covector is evaluation at coordinate two. -/
theorem exists_transverse_frame (ν : Coord3 →ₗ[ℝ] ℝ) (hν : ν ≠ 0) :
    ∃ F : Coord3 ≃L[ℝ] Coord3, ∀ w, ν (F w) = w 2 := by
  classical
  obtain ⟨w,hw⟩ : ∃ w, ν w ≠ 0 := by
    by_contra! h
    exact hν (LinearMap.ext fun w => h w)
  let n := (ν w)⁻¹ • w
  have hn : ν n = 1 := by simp [n,hw]
  have hsurj : Function.Surjective ν := fun r => ⟨r • n,by simp [hn]⟩
  have hr := ν.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self,finrank_coord 3] at hr
  let b : (Fin 2 → ℝ) ≃ₗ[ℝ] ↥(LinearMap.ker ν) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord]; omega)
  let xy : Coord3 →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi (fun i => LinearMap.proj (Fin.castSucc i))
  let L : Coord3 →ₗ[ℝ] Coord3 :=
    (LinearMap.ker ν).subtype.comp (b.toLinearMap.comp xy) + (LinearMap.proj 2).smulRight n
  have hL (v : Coord3) : L v = (↑(b (xy v)) : Coord3)+v 2 • n := rfl
  have ht (v : Coord3) : ν (L v) = v 2 := by
    rw [hL,map_add,map_smul,hn,smul_eq_mul,mul_one]
    have h := (b (xy v)).property
    change ν (↑(b (xy v)) : Coord3) = 0 at h
    rw [h,zero_add]
  have hInj : Function.Injective L := by
    intro x y h
    have h2 : x 2 = y 2 := by
      simpa only [ht] using congrArg ν h
    have hxy : xy x = xy y := by
      rw [hL,hL,h2] at h
      exact b.injective (Subtype.ext (add_right_cancel h))
    funext i
    fin_cases i
    · exact congrFun hxy 0
    · exact congrFun hxy 1
    · exact h2
  let e := LinearEquiv.ofBijective L
    ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hInj⟩
  exact ⟨e.toContinuousLinearEquiv,ht⟩

/-- Quadraticity of the covector-valued profile on the chosen kernel. -/
def QuadraticOnPlane (A : Coord3 × Coord3 → Coord3) (p : Coord3) (ν : Coord3 →ₗ[ℝ] ℝ) : Prop :=
  ∃ Q : SprayDouglasReduction.ScalarBilin (Fin 3), ∀ v, ν v = 0 → ν (A (p,v)) = Q v v

private theorem horizontal_profile_eq (A : Coord3 × Coord3 → Coord3)
    (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3) (ν : Coord3 →ₗ[ℝ] ℝ)
    (hF : ∀ w, ν (F w) = w 2) (w : ℝ × ℝ) :
    horizontalSprayProfile (pullback A p F) w = (-1/2 : ℝ) * ν (A (p,F ![w.1,w.2,0])) := by
  have h (v : Coord3) : (F.symm v) 2 = ν v := by
    simpa using (hF (F.symm v)).symm
  simp [horizontalSprayProfile,signedProfile,vertical,proj_apply,phaseMap,pullback,positionMap,h]

private theorem horizontal_quadratic_of_test {A : Coord3 × Coord3 → Coord3}
    {p : Coord3} {ν : Coord3 →ₗ[ℝ] ℝ} (F : Coord3 ≃L[ℝ] Coord3) (hF : ∀ w, ν (F w) = w 2)
    {a b c : ℝ} (h : ∀ w : ℝ × ℝ,
      horizontalSprayProfile (pullback A p F) w = a*w.1^2+b*w.1*w.2+c*w.2^2) :
    QuadraticOnPlane A p ν := by
  let l₀ : Coord3 →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp F.symm.toLinearEquiv.toLinearMap
  let l₁ : Coord3 →ₗ[ℝ] ℝ := (LinearMap.proj 1).comp F.symm.toLinearEquiv.toLinearMap
  let Q := (-2*a) • l₀.smulRight l₀ + (-2*b) • l₀.smulRight l₁ + (-2*c) • l₁.smulRight l₁
  refine ⟨Q,fun v hv => ?_⟩
  let x := F.symm v
  have hx : x 2 = 0 := by simpa [x,hv] using (hF x).symm
  have he : (![x 0,x 1,0] : Coord3) = x := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact hx.symm
  have H := h (x 0,x 1)
  rw [horizontal_profile_eq A p F ν hF,he] at H
  have hFx : F x = v := F.apply_symm_apply v
  simp only [Q,l₀,l₁,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul]
  change ν (A (p,v)) = -2*a*(x 0*x 0)+(-2*b)*(x 0*x 1)+(-2*c)*(x 1*x 1)
  rw [hFx] at H
  linear_combination -2*H

open scoped unitInterval in
private theorem hull_eq_shortHull_of_closed {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0) (G : Set Coord3)
    (h : ChordClosed g (closure (hull (interpolation g) G))) :
    hull (interpolation g) G = shortHull g G := by
  classical
  let I₀ (x y : Coord3) (t : unitInterval) :=
    if (x,y) ∈ g.segmentDomain then g.segment (x,y) t else x
  let H := hull (interpolation g) G
  have hdom {a b : Coord3} (ha : a ∈ H) (hb : b ∈ H) : (a,b) ∈ g.segmentDomain :=
    (h (a,b) (subset_closure ha) (subset_closure hb)).1
  have hEq (k : ℕ) : stage (interpolation g) G k = stage I₀ G k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (stage (interpolation g) G k ∪ _) = (stage I₀ G k ∪ _)
      rw [← ih]
      congr 1
      ext p
      constructor <;> rintro ⟨x,hx,y,hy,t,hp⟩ <;> refine ⟨x,hx,y,hy,t,?_⟩
      · simpa [I₀,hdom (mem_iUnion.mpr ⟨k,hx⟩) (mem_iUnion.mpr ⟨k,hy⟩),interpolation] using hp
      · simpa [I₀,hdom (mem_iUnion.mpr ⟨k,hx⟩) (mem_iUnion.mpr ⟨k,hy⟩),interpolation] using hp
  exact iUnion_congr hEq

private theorem support_under_affine_map (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3)
    (Q : Set Coord3) (z : Coord3) (h : HasSupport Q z) :
    HasSupport (positionMap p F '' Q) (positionMap p F z) := by
  obtain ⟨ν,hν,hS⟩ := h
  let μ := ν.comp (F.symm : Coord3 →L[ℝ] Coord3)
  have hμ : μ ≠ 0 := by
    intro he
    apply hν
    ext v
    have h0 := congrArg (fun L : Coord3 →L[ℝ] ℝ => L (F v)) he
    simpa [μ] using h0
  have hPos : positionMap p F = (fun x => x+p) ∘ F := by
    funext x
    exact add_comm _ _
  refine ⟨μ,hμ,fun w hw => ?_⟩
  have hImg : positionMap p F '' Q = (fun x : Coord3 => x+p) '' (F '' Q) := by
    simp only [hPos,image_image,Function.comp_def]
  rw [hImg,hPos,Function.comp_apply,tangentCone_translate,
    GibbonsHawkingFamily.tangentCone_image] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  simpa [μ] using hS v hv

private theorem support_under_affine_map_iff (p : Coord3) (F : Coord3 ≃L[ℝ] Coord3)
    (Q : Set Coord3) (z : Coord3) :
    HasSupport (positionMap p F '' Q) (positionMap p F z) ↔ HasSupport Q z := by
  refine ⟨fun h => ?_,support_under_affine_map p F Q z⟩
  have hinv (x : Coord3) : positionMap (-F.symm p) F.symm (positionMap p F x) = x := by
    simp [positionMap]
  have hh := support_under_affine_map (-F.symm p) F.symm _ _ h
  rw [hinv,image_image] at hh
  simpa only [hinv,image_id'] using hh

/-- An affine change of coordinates transports all five arcs, with the
same two base parameters, using chord agreement only on the closure. -/
private theorem physicalFiveArcs_map {A B : Coord3 × Coord3 → Coord3} {p : Coord3}
    (g₀ : ShortExponential B 0) (g : ShortExponential A p) (T : Coord3 → Coord3)
    {Q : Set Coord3} (hQ : ChordClosed g₀ Q)
    (hseg : ∀ x ∈ Q, ∀ y ∈ Q, ∀ u ∈ Time, T (g₀.segment (x,y) u) = g.segment (T x,T y) u)
    {a b c : Coord3} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    physicalFiveArcs g₀ a b c s t ⊆ Q ∧
      T '' physicalFiveArcs g₀ a b c s t = physicalFiveArcs g (T a) (T b) (T c) s t := by
  have hsub {x y : Coord3} (hx : x ∈ Q) (hy : y ∈ Q) :
      g₀.segment (x,y) '' Time ⊆ Q :=
    image_subset_iff.mpr fun _ hu => (hQ (x,y) hx hy).2 _ hu
  have hm {x y : Coord3} (hx : x ∈ Q) (hy : y ∈ Q) :
      T '' (g₀.segment (x,y) '' Time) = g.segment (T x,T y) '' Time :=
    (image_image T (g₀.segment (x,y)) Time).trans (image_congr (fun _ hu => hseg x hx y hy _ hu))
  have hs' : s ∈ Time := Ioo_subset_Icc_self hs
  have ht' : t ∈ Time := Ioo_subset_Icc_self ht
  have h₁ := (hQ (a,b) ha hb).2 s hs'
  have h₂ := (hQ (a,b) ha hb).2 t ht'
  constructor
  · exact union_subset (union_subset (union_subset (union_subset (hsub ha hb)
      (hsub ha hc)) (hsub hb hc)) (hsub h₁ hc)) (hsub h₂ hc)
  · unfold physicalFiveArcs
    rw [image_union,image_union,image_union,image_union,hm ha hb,hm ha hc,hm hb hc,
      hm h₁ hc,hm h₂ hc,hseg a ha b hb s hs',hseg a ha b hb t ht']

private theorem map_supported_hull {A B : Coord3 × Coord3 → Coord3} {p : Coord3}
    {g₀ : ShortExponential B 0} (g : ShortExponential A p) (T : Coord3 ≃ₜ Coord3)
    {H K : Set Coord3} (h : SupportedFiveArcHull g₀ H K) (hK : K ⊆ closure H)
    (hs : ∀ z, HasSupport (T '' closure H) (T z) ↔ HasSupport (closure H) z)
    (hseg : ∀ x ∈ closure H, ∀ y ∈ closure H, (T x,T y) ∈ g.segmentDomain ∧
      ∀ u ∈ Time, T (g₀.segment (x,y) u) = g.segment (T x,T y) u) :
    SupportedFiveArcHull g (T '' H) (T '' K) := by
  constructor
  · rw [← T.image_closure]
    exact h.compact.image T.continuous
  · rw [← T.image_closure]
    rintro ⟨_,_⟩ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨(hseg x hx y hy).1, fun t ht => ?_⟩
    exact ⟨_, (h.chordClosed (x,y) hx hy).2 t ht, (hseg x hx y hy).2 t ht⟩
  · exact fun hc => h.nonclosed (T.isClosed_image.mp hc)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t ht hS
    have he := (hseg x (hK hx) y (hK hy)).2 t (Ioo_subset_Icc_self ht)
    rw [← T.image_closure, ← he] at hS
    exact ⟨_, h.join x hx y hy t ht ((hs _).mp hS), he⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hS⟩
    change HasSupport (closure (T '' H)) (T x) at hS
    rw [← T.image_closure] at hS
    exact mem_image_of_mem T (h.supported ⟨hx,(hs x).mp hS⟩)
  · obtain ⟨z,hz,hS,hzK,hzH⟩ := h.omitted
    rw [← T.image_closure]
    exact ⟨T z,mem_image_of_mem T hz,(hs z).mpr hS,
      fun ⟨w,hw,he⟩ => hzK (T.injective he ▸ hw),
      fun ⟨w,hw,he⟩ => hzH (T.injective he ▸ hw)⟩

/-- A nonquadratic profile in any transverse plane gives a five-arc bound for the
ordinary short-segment hull for the selected chart at the marked point. -/
theorem supported_five_arc_hull_in_transverse_plane {A : Coord3 × Coord3 → Coord3} {p : Coord3}
    (g : ShortExponential A p) (hh : EvenHomogeneous A)
    (hs : ∀ᶠ x in 𝓝 p, SmoothOver A x)
    (ν : Coord3 →ₗ[ℝ] ℝ) (hν : ν ≠ 0) (h : ¬ QuadraticOnPlane A p ν) :
    ∃ b c : Coord3, ν b = 0 ∧ ν c = 0 ∧
      b ≠ 0 ∧ (∀ k : ℝ, c ≠ k • b) ∧
      ∃ s t : ℝ, s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 ∧ s ≠ t ∧
      ∃ f₁ f₂ : ℝ → ℝ, Tendsto f₁ (𝓝[>] 0) (𝓝 s) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 t) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 ∧ f₁ r ≠ f₂ r ∧
        SupportedFiveArcHull g (shortHull g ({p,p+r • b,p+r • c} : Set Coord3))
          (physicalFiveArcs g p (p+r • b) (p+r • c) (f₁ r) (f₂ r)) := by
  obtain ⟨F,hF⟩ := exists_transverse_frame ν hν
  let B := pullback A p F
  have hBh := pullback_hom hh p F
  have hBs := pullback_smooth hs F
  have hn : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ,
      horizontalSprayProfile B w = a*w.1^2+b*w.1*w.2+c*w.2^2 := by
    rintro ⟨a,b,c,H⟩
    exact h (horizontal_quadratic_of_test F hF H)
  obtain ⟨b,c,hb,hc,hd,s,t,hs₀,ht₀,hst,g₀,f₁,f₂,hf₁,hf₂,r₀,hr₀,hullProof⟩ :=
    nonquadratic_profile_supported_five_arc_hull hBh hBs hn
  obtain ⟨R,hR,hBg⟩ := hBs
  have hC : ∀ v ≠ 0, ContDiffAt ℝ 2 B (0,v) :=
    fun v hv => (hBg 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hA := eventually_affine_segments p F g₀ g hh hs.self_of_nhds
  obtain ⟨N₁,hN₁,N₂,hN₂,hN⟩ := mem_nhds_prod_iff.mp hA
  obtain ⟨ρ,hρ,hρN⟩ := Metric.mem_nhds_iff.mp (inter_mem hN₁ hN₂)
  obtain ⟨hsmall,hTrap⟩ := actual_triangle_traps g₀ hBh hC 0 b c
  let T := F.toHomeomorph.trans (Homeomorph.addLeft p)
  have hTf (w : Coord3) : T w = positionMap p F w := rfl
  have hb₀ : F b ≠ 0 := by
    intro he
    have hbe := F.injective (he.trans (map_zero F).symm)
    exact hd (by simp [hbe,minor])
  have hind (k : ℝ) : F c ≠ k • F b := by
    intro he
    have hce := F.injective (he.trans (map_smul F k b).symm)
    apply hd
    rw [hce]
    simp only [minor, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨F b,F c,by rw [hF,hb],by rw [hF,hc],hb₀,hind,s,t,hs₀,ht₀,hst,
    f₁,f₂,hf₁,hf₂,?_⟩
  have hrI : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) r₀ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r₀,hr₀,Subset.rfl⟩
  filter_upwards [hrI,hsmall ρ hρ,hTrap,eventually_physicalFiveArcs g₀ 0 b c f₁ f₂]
    with r hr hball htrap hphysical
  let G := fiveVertices 0 b c r
  let H := hull (interpolation g₀) G
  have he : H = shortHull g₀ G := hull_eq_shortHull_of_closed g₀ G htrap.2.1
  have hseg (x : Coord3) (hx : x ∈ closure H) (y : Coord3) (hy : y ∈ closure H) :=
    hN (show (x,y) ∈ N₁ ×ˢ N₂ from ⟨(hρN (hball hx)).1,(hρN (hball hy)).2⟩)
  have hm : T '' H = shortHull g (T '' G) := by
    rw [he]
    apply shortHull_image_of_segment_map T g₀ g G
    intro x hx y hy
    rw [← he] at hx hy
    have hT := hseg x (subset_closure hx) y (subset_closure hy)
    exact ⟨hT.1,hT.2.1,fun t ht => (hT.2.2 ht).symm⟩
  have hG : T '' G = ({p,p+r • F b,p+r • F c} : Set Coord3) := by
    simp only [G,fiveVertices,image_insert_eq,image_singleton,hTf,positionMap,map_smul,smul_zero,map_zero,add_zero]
  rw [hG] at hm
  obtain ⟨hi,hj,hij,hH⟩ := hullProof r hr
  rw [hphysical] at hH
  obtain ⟨hsub,hmap⟩ := physicalFiveArcs_map g₀ g T (Q := closure H) htrap.2.1
    (fun x hx y hy u hu => (hseg x hx y hy).2.2 hu)
    (a := r • (0 : Coord3)) (b := r • b) (c := r • c)
    (htrap.2.2 (by simp [fiveVertices])) (htrap.2.2 (by simp [fiveVertices]))
    (htrap.2.2 (by simp [fiveVertices])) hi hj
  have htrans := map_supported_hull g T hH hsub (support_under_affine_map_iff p F (closure H))
    (fun x hx y hy => ⟨(hseg x hx y hy).2.1,fun u hu => (hseg x hx y hy).2.2 hu⟩)
  refine ⟨hi,hj,hij,?_⟩
  rw [← hm]
  rw [hmap] at htrans
  simpa only [hTf,positionMap,smul_zero,map_smul,map_zero,add_zero] using htrans

/-- A nonquadratic profile in any transverse plane produces a nonclosed
ordinary short-segment hull for the selected chart at the marked point. -/
theorem nonclosed_hull_in_transverse_plane {A : Coord3 × Coord3 → Coord3} {p : Coord3}
    (g : ShortExponential A p) (hh : EvenHomogeneous A)
    (hs : ∀ᶠ x in 𝓝 p, SmoothOver A x)
    (ν : Coord3 →ₗ[ℝ] ℝ) (hν : ν ≠ 0) (h : ¬ QuadraticOnPlane A p ν) :
    ∃ b c : Coord3, ν b = 0 ∧ ν c = 0 ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        let H := shortHull g ({p,p+r • b,p+r • c} : Set Coord3)
        IsCompact (closure H) ∧ ¬ IsClosed H ∧ ∃ z ∈ closure H, HasSupport (closure H) z ∧ z ∉ H := by
  obtain ⟨b,c,hb,hc,_,_,_,_,_,_,_,_,_,_,_,hullProof⟩ :=
    supported_five_arc_hull_in_transverse_plane g hh hs ν hν h
  refine ⟨b,c,hb,hc,?_⟩
  filter_upwards [hullProof] with r hr
  have hH := hr.2.2.2
  obtain ⟨z,hz,hS,_,hn⟩ := hH.omitted
  exact ⟨hH.compact,hH.nonclosed,z,hz,hS,hn⟩

/-- Local compactness of all anchored ordinary short-segment hulls forces
the transverse profile in every kernel to be quadratic. -/
theorem quadraticOnPlane_of_compact_hulls {A : Coord3 × Coord3 → Coord3} {p : Coord3}
    (g : ShortExponential A p) (hh : EvenHomogeneous A)
    (hs : ∀ᶠ x in 𝓝 p, SmoothOver A x)
    (hc : ∀ᶠ ab : Coord3 × Coord3 in 𝓝 (p,p),
      IsCompact (shortHull g ({p,ab.1,ab.2} : Set Coord3))) (ν : Coord3 →ₗ[ℝ] ℝ) :
    QuadraticOnPlane A p ν := by
  classical
  by_cases hν : ν = 0
  · subst ν
    exact ⟨0,by simp⟩
  by_contra H
  obtain ⟨b,c,_,_,hbad⟩ := nonclosed_hull_in_transverse_plane g hh hs ν hν H
  have ht : Tendsto (fun r : ℝ => (p+r • b,p+r • c)) (𝓝[>] 0) (𝓝 (p,p)) := by
    have hd : Continuous (fun r : ℝ => (p+r • b,p+r • c)) := by fun_prop
    have he : Tendsto (fun r : ℝ => (p+r • b,p+r • c)) (𝓝[>] 0) (𝓝 (p+(0 : ℝ) • b,p+(0 : ℝ) • c)) :=
      (hd.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using he
  have hbad' : ∀ᶠ r in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hbad,ht.eventually hc] with r h₁ h₂
    exact h₁.2.1 h₂.isClosed
  obtain ⟨_,hf⟩ := hbad'.exists
  exact hf

section SmoothSymbols

open SprayDouglasReduction

private abbrev V := Coord3
private abbrev Form := Bilin (Fin 3)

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

private theorem axis_sum (v : V) :
    (∑ i : Fin 3, v i • axis i) = v := by
  simp_rw [axis, ← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]

private def symbolsOf (Q : Form) : V →L[ℝ] V →L[ℝ] V :=
  ∑ i : Fin 3, ∑ j : Fin 3, (proj i).smulRight ((proj j).smulRight
    ((-1/2 : ℝ) • (Q (axis i) (axis j) + Q (axis j) (axis i))))

private theorem symbolsOf_apply (Q : Form) (u v : V) :
    symbolsOf Q u v = (-1/2 : ℝ) • (Q u v + Q v u) := by
  have h_expand (a b : V) :
      Q a b = ∑ i : Fin 3, ∑ j : Fin 3, (a i*b j) • Q (axis i) (axis j) := by
    calc
      Q a b = ∑ i : Fin 3, a i • Q (axis i) b := by
        nth_rw 1 [← axis_sum a]
        simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => rw [← axis_sum b]
        simp only [map_sum,map_smul,Finset.smul_sum,smul_smul]
  have h_flip :
      Q v u = ∑ i : Fin 3, ∑ j : Fin 3, (u i*v j) • Q (axis j) (axis i) := by
    rw [h_expand v u,Finset.sum_comm]
    simp_rw [mul_comm]
  rw [h_expand u v,h_flip,← Finset.sum_add_distrib,Finset.smul_sum]
  simp only [symbolsOf,sum_apply,smulRight_apply,smul_apply,proj_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_add,smul_smul]
  rw [show u i * (v j * (-1 / 2)) = -1 / 2 * (u i*v j) by ring]

private theorem symbolsOf_smooth {Q : V → Form} {x : V}
    (hQ : ∀ i j : Fin 3, ContDiffAt ℝ ∞ (fun y => Q y (axis i) (axis j)) x) :
    ContDiffAt ℝ ∞ (fun y => symbolsOf (Q y)) x := by
  unfold symbolsOf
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
    (((hQ i j).add (hQ j i)).const_smul (-1/2 : ℝ)))

private theorem quadRepresentative_smooth {A : V × V → V} {x : V}
    (hs : SmoothOver A x) (j : Fin 3) (k : Fin 3 → Fin 3 → Fin 3) (u v : V) :
    ContDiffAt ℝ ∞ (fun y =>
      quadraticRepresentative j k (halfHessian (fun w => A (y,w))) u v) x := by
  apply contDiffAt_pi.mpr
  intro i
  let B (y z : V) := halfHessian (fun w => A (y,w)) z
  have hB (a i : Fin 3) (u v : V) : ContDiffAt ℝ ∞ (fun y => B y (axis a) u v i) x :=
    (proj i : V →L[ℝ] ℝ).contDiff.contDiffAt.comp x
      (halfHessian_fixed_smooth (hs _ (axis_ne_zero a)) u v)
  let B₀ (y : V) := fromComponents (fun a =>
    (component (B y (axis (k a a))) a).compl₁₂ (drop a) (drop a))
  have hB₀ (a : Fin 3) (u v : V) : ContDiffAt ℝ ∞ (fun y => B₀ y u v a) x :=
    hB (k a a) a (drop a u) (drop a v)
  have hDiff (a : Fin 3) (u v : V) : ContDiffAt ℝ ∞
      (fun y => (B y (axis (k i j)) - B₀ y) u v a) x :=
    (hB (k i j) a u v).sub (hB₀ a u v)
  have hL (a : Fin 3) : ContDiffAt ℝ ∞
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


/-- Smooth symmetric Christoffel symbols and the homogeneous radial term
for the same spray acceleration on the indicated open chart. -/
structure AffineRepresentative (A : Coord3 × Coord3 → Coord3) (U : Set Coord3) where
  symbols : Symbols Coord3
  radial : Coord3 × Coord3 → ℝ
  smooth_symbols : ∀ x ∈ U, ContDiffAt ℝ ∞ symbols x
  symmetric : ∀ x ∈ U, ∀ u v, symbols x u v = symbols x v u
  smooth_radial : ∀ x ∈ U, ∀ v ≠ 0, ContDiffAt ℝ ∞ radial (x,v)
  radial_homogeneous : ∀ x ∈ U, ∀ r v, radial (x,r • v) = r * radial (x,v)
  acceleration : ∀ x ∈ U, ∀ v,
    A (x,v) = christoffelAcceleration symbols (x,v) + radial (x,v) • v

open private exists_third_index from SprayDouglasReduction

/-- The pointwise construction is smooth in position because every Hessian
in its coefficient formula is evaluated at a fixed nonzero velocity. -/
theorem smooth_affine_representative {A : Coord3 × Coord3 → Coord3} {U : Set Coord3}
    (hh : EvenHomogeneous A) (hs : ∀ x ∈ U, SmoothOver A x)
    (hQ : ∀ x ∈ U, QuadraticOnTransverseSpans (fun v => A (x,v))) :
    Nonempty (AffineRepresentative A U) := by
  classical
  have hthird : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := exists_third_index 0
  choose k hki hkj using hthird
  let Q (x : Coord3) : Form := quadraticRepresentative 0 k (halfHessian (fun v => A (x,v)))
  let Γ : Symbols Coord3 := fun x => symbolsOf (Q x)
  have hΓ (x : Coord3) (hx : x ∈ U) : ContDiffAt ℝ ∞ Γ x :=
    symbolsOf_smooth (fun i j => quadRepresentative_smooth (hs x hx) 0 k _ _)
  have hSym (x : Coord3) (u v : Coord3) : Γ x u v = Γ x v u := by
    dsimp only [Γ]
    simp only [symbolsOf_apply,add_comm]
  have hΓQ (x v : Coord3) : Γ x v v = -Q x v v := by
    dsimp only [Γ]
    rw [symbolsOf_apply,← two_smul ℝ,smul_smul]
    norm_num
  let f (z : Coord3 × Coord3) :=
    radialScalar (fun w => A (z.1,w) + Γ z.1 w w) z.2
  have hfx (x v : Coord3) :
      f (x,v) = radialScalar (fun w => A (x,w) - Q x w w) v := by
    simp only [f,hΓQ,sub_eq_add_neg]
  have hEq (x : Coord3) (hx : x ∈ U) (v : Coord3) :
      A (x,v) = Q x v v + f (x,v) • v := by
    have hC (z : Coord3) (hz : z ≠ 0) : ContDiffAt ℝ 2 (fun v => A (x,v)) z :=
      ((hs x hx z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hc := continuous_of_degree_two (fun z hz => (hC z hz).continuousAt) (fun r v => hh x v r)
    have h0 : A (x,(0 : Coord3)) = 0 := by simpa using hh x 0 0
    have hB := hasHyperplaneForms_of_line_test hC (line_test_of_quadratic_profiles (hQ x hx))
    rw [hfx]
    exact quadraticRepresentative_decomposition 0 k hki hkj hc h0 hB v
  have hfs (x : Coord3) (hx : x ∈ U) (v : Coord3) (hv : v ≠ 0) :
      ContDiffAt ℝ ∞ f (x,v) := by
    have ha := hs x hx v hv
    have hD : ContDiffAt ℝ ∞ (fun z : Coord3 × Coord3 => Γ z.1 z.2 z.2) (x,v) :=
      (((hΓ x hx).comp (x,v) contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
    have hn : ContDiffAt ℝ ∞
        (fun z : Coord3 × Coord3 => ∑ i : Fin 3, z.2 i * (A z + Γ z.1 z.2 z.2) i) (x,v) := by
      apply ContDiffAt.sum
      intro i _
      have he : ContDiffAt ℝ ∞ (fun z : Coord3 × Coord3 => z.2 i) (x,v) :=
        (proj i : Coord3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (x,v) contDiffAt_snd
      exact he.mul ((proj i : Coord3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (x,v) (ha.add hD))
    have hd : ContDiffAt ℝ ∞ (fun z : Coord3 × Coord3 => ∑ i : Fin 3, (z.2 i)^2) (x,v) := by
      apply ContDiffAt.sum
      intro i _
      exact ((proj i : Coord3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (x,v) contDiffAt_snd).pow 2
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, v i ≠ 0 := by
      by_contra H
      push_neg at H
      exact hv (funext H)
    have hp : 0 < ∑ j : Fin 3, (v j)^2 := (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
    exact hn.div hd hp.ne'
  refine ⟨⟨Γ,f,hΓ,fun x _ => hSym x,hfs,?_,?_⟩⟩
  · intro x hx r v
    have hf0 : f (x,0) = 0 := by simp [f,radialScalar]
    exact radial_degree_one_of_decomposition (G := fun v => A (x,v)) (Q := Q x)
      hf0 (fun r v => hh x v r) (hEq x hx) r v
  · intro x hx v
    simpa only [christoffelAcceleration,hΓQ,neg_neg] using hEq x hx v

/-- The affine representative for a reversible three-dimensional spray with
locally compact anchored hulls at every point of the open chart. -/
theorem smooth_affine_representative_of_compact_hulls
    {A : Coord3 × Coord3 → Coord3} {U : Set Coord3}
    (hU : IsOpen U) (hh : EvenHomogeneous A) (hs : ∀ x ∈ U, SmoothOver A x)
    (hc : ∀ x ∈ U, ∃ g : ShortExponential A x, ∀ᶠ ab : Coord3 × Coord3 in 𝓝 (x,x),
      IsCompact (shortHull g ({x,ab.1,ab.2} : Set Coord3))) :
    Nonempty (AffineRepresentative A U) := by
  apply smooth_affine_representative hh hs
  intro x hx ν z v hz hnz hnv
  obtain ⟨g,hg⟩ := hc x hx
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have h := quadraticOnPlane_of_compact_hulls g hh (hNear.mono hs) hg ν
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q,fun w hw => hQ w ?_⟩
  apply LinearMap.mem_ker.mp
  have hSub : Submodule.span ℝ ({z,v} : Set Coord3) ≤ LinearMap.ker ν := by
    apply Submodule.span_le.mpr
    intro u hu
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact LinearMap.mem_ker.mpr hnz
    · exact LinearMap.mem_ker.mpr hnv
  exact hSub hw

end SmoothSymbols

#print axioms supported_five_arc_hull_in_transverse_plane
#print axioms nonclosed_hull_in_transverse_plane
#print axioms smooth_affine_representative
#print axioms smooth_affine_representative_of_compact_hulls

end
end KKM.SprayAffineReduction

