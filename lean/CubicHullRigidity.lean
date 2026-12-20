import CubicHullTheorem

/-! The curvature consequence of compact small three-point hulls. -/

open Filter Set
open scoped Topology InnerProductSpace

namespace KKM.CubicHullRigidity

open CubicHullTheorem CoordinateCurvature ParallelJacobi GaussLemma
open ShortGeodesicChart ManifoldLength CubicHullHeightLimit

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem orthogonal_independent {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ⟪a,b⟫_ℝ = 0) (k : ℝ) : b ≠ k • a := by
  intro h
  have he := congrArg (fun z => ⟪a,z⟫_ℝ) h
  simp only [hab,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  rcases mul_eq_zero.mp he.symm with hk | hn
  · exact hb (by simpa [hk] using h)
  · exact (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) hn

theorem common_perpendicular [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E)
    (a b : E) : ∃ w : E, w ≠ 0 ∧ ⟪a,w⟫_ℝ = 0 ∧ ⟪b,w⟫_ℝ = 0 := by
  classical
  let P := Submodule.span ℝ ({a,b} : Set E)
  have hP : Module.finrank ℝ P ≤ 2 := by
    have h := finrank_span_le_card (R := ℝ) ({a,b} : Set E)
    have he : ({a,b} : Set E).toFinset = {a,b} := by ext x; simp
    rw [he] at h
    exact h.trans (Finset.card_insert_le _ _)
  have hperp : Pᗮ ≠ ⊥ := by
    intro h
    have he := P.finrank_add_finrank_orthogonal
    rw [h,finrank_bot,add_zero] at he
    omega
  obtain ⟨w,hw,hw₀⟩ := (Submodule.ne_bot_iff _).mp hperp
  exact ⟨w,hw₀,(P.mem_orthogonal w).mp hw a (Submodule.subset_span (by simp)),
    (P.mem_orthogonal w).mp hw b (Submodule.subset_span (by simp))⟩

private theorem scalar_on_perp (J : E →L[ℝ] E) (a : E)
    (hJ : ∀ b : E, ⟪a,b⟫_ℝ = 0 → ∃ k : ℝ, J b = k • b)
    {b : E} (hb : b ≠ 0) (hab : ⟪a,b⟫_ℝ = 0) :
    ∃ k : ℝ, ∀ c : E, ⟪a,c⟫_ℝ = 0 → J c = k • c := by
  obtain ⟨k,hk⟩ := hJ b hab
  refine ⟨k,fun c hac => ?_⟩
  by_cases hc : ∃ u : ℝ, c = u • b
  · obtain ⟨u,rfl⟩ := hc
    rw [map_smul,hk,smul_smul,smul_smul,mul_comm]
  have hbc (u : ℝ) : c ≠ u • b := fun he => hc ⟨u,he⟩
  obtain ⟨j,hj⟩ := hJ c hac
  obtain ⟨s,hs⟩ := hJ (b+c) (by rw [inner_add_right,hab,hac,add_zero])
  have he : k • b + j • c = s • b + s • c := by
    rw [← hk,← hj,← map_add,hs,smul_add]
  let d := generatorCoordinates b c (0 : E →L[ℝ] ℝ)
  obtain ⟨hx₀,hy₀,hx₁,hy₁,_,_,_⟩ := generatorCoordinates_spec b c 0 hb hbc
  change d.x b = 1 at hx₀
  change d.x c = 0 at hx₁
  change d.y b = 0 at hy₀
  change d.y c = 1 at hy₁
  have hx : k = s := by
    have hh := congrArg (fun X : E => d.x X) he
    simpa only [map_add,map_smul,smul_eq_mul,hx₀,hx₁,mul_one,mul_zero,add_zero] using hh
  have hy : j = s := by
    have hh := congrArg (fun X : E => d.y X) he
    simpa only [map_add,map_smul,smul_eq_mul,hy₀,hy₁,mul_one,mul_zero,zero_add] using hh
  rw [hj,hy,← hx]

private theorem riemann_add_first (Γ : CovariantJacobi.Symbols E) (p a b c d : E) :
    riemann Γ p (a+b) c d = riemann Γ p a c d + riemann Γ p b c d := by
  rw [riemann_swap Γ p (a+b) c d,riemann_add_middle,neg_add,
    riemann_swap Γ p c a d,riemann_swap Γ p c b d,neg_neg,neg_neg]

/-- Polarization of the Jacobi identity recovers the full space-form
tensor, using the alternating first slots and the first Bianchi identity. -/
private theorem space_form_of_jacobi (Γ : CovariantJacobi.Symbols E) (p : E)
    (g : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ a b, g a b = g b a)
    (hB : ∀ a b c, riemann Γ p a b c + riemann Γ p b c a + riemann Γ p c a b = 0)
    (k : ℝ) (hJ : ∀ a b, riemann Γ p a b b = k • (g b b • a - g a b • b)) :
    ∀ a b c, riemann Γ p a b c = k • (g b c • a - g a c • b) := by
  let T := fun a b c => riemann Γ p a b c - k • (g b c • a - g a c • b)
  have hdiag (a b : E) : T a b b = 0 := sub_eq_zero.mpr (hJ a b)
  have hadd (a b c : E) : T a (b+c) (b+c) =
      T a b b + T a b c + T a c b + T a c c := by
    simp only [T,riemann_add_middle,riemann_add_last,map_add,ContinuousLinearMap.add_apply,add_smul,
      smul_add,smul_sub]
    abel
  have hlast (a b c : E) : T a b c = -T a c b := by
    have h := hadd a b c
    rw [hdiag,hdiag,hdiag,zero_add,add_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hfirst (a b c : E) : T a b c = -T b a c := by
    simp only [T,riemann_swap Γ p a b c,smul_sub]
    abel
  have hcyc (a b c : E) : T a b c + T b c a + T c a b = 0 := by
    simp only [T,smul_sub,hsym c b,hsym c a,hsym b a]
    calc
      _ = riemann Γ p a b c + riemann Γ p b c a + riemann Γ p c a b := by abel
      _ = 0 := hB a b c
  intro a b c
  have h₁ : T b c a = T a b c := by rw [hlast b c a,hfirst b a c,neg_neg]
  have h₂ : T c a b = T a b c := by rw [hfirst c a b,hlast a c b,neg_neg]
  have h := hcyc a b c
  rw [h₁,h₂] at h
  have he : (3 : ℝ) • T a b c = 0 := by
    rw [show (3 : ℝ) = 1+1+1 by norm_num,add_smul,add_smul,one_smul]
    exact h
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))

/-- In dimension at least three, a scalar Jacobi map on each perpendicular
space gives one common curvature coefficient at the point. -/
theorem pointwise_space_form [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E)
    (Γ : CovariantJacobi.Symbols E) (p : E)
    (hskew : ∀ a b c d, ⟪riemann Γ p a b c,d⟫_ℝ + ⟪c,riemann Γ p a b d⟫_ℝ = 0)
    (hB : ∀ a b c, riemann Γ p a b c + riemann Γ p b c a + riemann Γ p c a b = 0)
    (hJ : ∀ a b : E, a ≠ 0 → ⟪a,b⟫_ℝ = 0 → ∃ k : ℝ, riemann Γ p b a a = k • b) :
    ∃ k : ℝ, ∀ a b c : E, riemann Γ p a b c = k • (⟪b,c⟫_ℝ • a - ⟪a,c⟫_ℝ • b) := by
  have hscalar (a : E) (ha : a ≠ 0) :
      ∃ k : ℝ, ∀ b : E, ⟪a,b⟫_ℝ = 0 → riemann Γ p b a a = k • b := by
    obtain ⟨w,hw,haw,_⟩ := common_perpendicular hdim a a
    exact scalar_on_perp (curvatureOperator Γ p a) a (fun b hb => hJ a b ha hb) hw haw
  obtain ⟨a₀,ha₀,_,_⟩ := common_perpendicular hdim (0 : E) 0
  obtain ⟨k₀,hk₀⟩ := hscalar a₀ ha₀
  let k := k₀ / ‖a₀‖^2
  have hk0 : k * ‖a₀‖^2 = k₀ := div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha₀))
  have hcompare (a b : E) (s t : ℝ) (h₁ : riemann Γ p b a a = s • b)
      (h₂ : riemann Γ p a b b = t • a) : s * ‖b‖^2 = t * ‖a‖^2 := by
    have hs := hskew b a a b
    rw [h₁,riemann_swap Γ p b a b,h₂] at hs
    simp only [real_inner_smul_left,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hs
    linarith
  refine ⟨k,space_form_of_jacobi Γ p (innerSL ℝ) (fun a b => real_inner_comm b a) hB k ?_⟩
  intro a b
  by_cases hb : b = 0
  · simp [hb,riemann]
  obtain ⟨s,hs⟩ := hscalar b hb
  obtain ⟨w,hw,hbw,ha₀w⟩ := common_perpendicular hdim b a₀
  obtain ⟨t,ht⟩ := hscalar w hw
  have hbw' : ⟪w,b⟫_ℝ = 0 := (real_inner_comm b w).trans hbw
  have ha₀w' : ⟪w,a₀⟫_ℝ = 0 := (real_inner_comm a₀ w).trans ha₀w
  have htw : t = k * ‖w‖^2 := by
    have he := hcompare a₀ w k₀ t (hk₀ w ha₀w) (ht a₀ ha₀w')
    rw [← hk0] at he
    apply mul_right_cancel₀ (show ‖a₀‖^2 ≠ 0 from pow_ne_zero _ (norm_ne_zero_iff.mpr ha₀))
    exact he.symm.trans (by ring)
  have hsb : s = k * ‖b‖^2 := by
    have he := hcompare b w s t (hs w hbw) (ht b hbw')
    rw [htw] at he
    apply mul_right_cancel₀ (show ‖w‖^2 ≠ 0 from pow_ne_zero _ (norm_ne_zero_iff.mpr hw))
    exact he.trans (by ring)
  let z := ⟪a,b⟫_ℝ / ‖b‖^2
  let a' := a - z • b
  have hz : z * ‖b‖^2 = ⟪a,b⟫_ℝ := div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hb))
  have ha' : ⟪b,a'⟫_ℝ = 0 := by
    simp only [a',inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hz]
    rw [real_inner_comm a b,sub_self]
  have he := hs a' ha'
  have hsame : riemann Γ p a' b b = riemann Γ p a b b := by
    have hadd := riemann_add_first Γ p a' (z • b) b b
    rw [sub_add_cancel,riemann_smul_first,riemann_same,smul_zero,add_zero] at hadd
    exact hadd.symm
  change riemann Γ p a b b = k • (⟪b,b⟫_ℝ • a - ⟪a,b⟫_ℝ • b)
  rw [← hsame,he,hsb]
  simp only [real_inner_self_eq_norm_sq,a',smul_sub,smul_smul]
  rw [← hz]
  rw [show k * ‖b‖^2 * z = k * (z * ‖b‖^2) by ring]

section FromHulls

variable [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E]
variable {M ι : Type*} [TopologicalSpace M] [T2Space M]

/-- The closedness hypothesis rules out a normal component of the
Jacobi operator at the center of a normal chart. -/
theorem space_form_at_center_of_closed_independent_hulls (A : MetricAtlas ι E M) (i : ι)
    (hdim : 2 < Module.finrank ℝ E)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0) (hzero : (A.metric i).Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), (A.metric i).Γ X X X = 0)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ)
    (hg : ContDiffAt ℝ 2 (A.metric i).g 0)
    (hclosed : ∀ a b : E, a ≠ 0 → (∀ k : ℝ, b ≠ k • a) → ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsClosed (EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' radialGenerators r a b))) :
    ∃ k : ℝ, ∀ a b c : E,
      riemann (A.metric i).Γ 0 a b c = k • (⟪b,c⟫_ℝ • a - ⟪a,c⟫_ℝ • b) := by
  classical
  let m := A.metric i
  change ∀ a b, m.g 0 a b = ⟪a,b⟫_ℝ at hmetric
  have hmOpen : IsOpen m.domain := A.domain i ▸ (A.chart i).open_target
  have hm0 : (0 : E) ∈ m.domain := A.domain i ▸ hcenter
  have hd := (hΓ.differentiableAt (by norm_num))
  have hskew (a b c d : E) :
      ⟪riemann m.Γ 0 a b c,d⟫_ℝ + ⟪c,riemann m.Γ 0 a b d⟫_ℝ = 0 := by
    simpa only [hmetric] using riemann_metric_skew m (hmOpen.mem_nhds hm0) hg hd a b c d
  have hB := riemann_bianchi hd
    (eventually_of_mem (hmOpen.mem_nhds hm0) fun _ hx => m.torsion_free _ hx)
  apply pointwise_space_form hdim m.Γ 0 hskew hB
  intro a b ha hab
  by_cases hb : b = 0
  · exact ⟨0,by simp [hb,riemann]⟩
  have hsep := orthogonal_independent ha hb hab
  let c := generatorCoordinates a b (0 : E →L[ℝ] ℝ)
  obtain ⟨_,_,_,_,hna,hnb,hplane⟩ := generatorCoordinates_spec a b 0 ha hsep
  change c.normal a = 0 at hna
  change c.normal b = 0 at hnb
  change ∀ X, X - c.normal X = c.x X • a + c.y X • b at hplane
  let B := riemann m.Γ 0 b a a
  let height := (innerSL ℝ (c.normal B)).comp c.normal
  have hna' : height a = 0 := by simp [height,hna]
  have hnb' : height b = 0 := by simp [height,hnb]
  have hN : c.normal B = 0 := by
    by_contra hn
    have hBheight : height B ≠ 0 := by
      simpa only [height,ContinuousLinearMap.comp_apply,innerSL_apply,real_inner_self_eq_norm_sq]
        using (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
    have htest : height (riemann m.Γ 0 a b a) ≠ 0 := by
      rw [riemann_swap m.Γ (0 : E) a b a,map_neg]
      exact neg_ne_zero.mpr hBheight
    have hfail := eventually_ambientHull_nonclosed_of_transverse A i g hΓ hzero hRad hcenter
      (fun X => (hmetric X X).trans (real_inner_self_eq_norm_sq X)) a b ha hsep
      ⟨height,hna',hnb',Or.inl htest⟩
    obtain ⟨r,hr,hc⟩ := (hfail.and (hclosed a b ha hsep)).exists
    exact hr.2.1 hc
  have hplanar : B = c.x B • a + c.y B • b := by simpa [hN] using hplane B
  have horth : ⟪B,a⟫_ℝ = 0 := by
    have h := hskew b a a a
    change ⟪B,a⟫_ℝ + ⟪a,B⟫_ℝ = 0 at h
    rw [real_inner_comm B a] at h
    linarith
  have hcoef : c.x B = 0 := by
    rw [hplanar,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm a b,hab,mul_zero,add_zero,real_inner_self_eq_norm_sq] at horth
    exact (mul_eq_zero.mp horth).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))
  exact ⟨c.y B,by simpa [hcoef] using hplanar⟩

/-- The normal-center criterion with closedness for all radial triples. -/
theorem space_form_at_center_of_closed_hulls (A : MetricAtlas ι E M) (i : ι)
    (hdim : 2 < Module.finrank ℝ E)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0) (hzero : (A.metric i).Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), (A.metric i).Γ X X X = 0)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ)
    (hg : ContDiffAt ℝ 2 (A.metric i).g 0)
    (hclosed : ∀ a b : E, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsClosed (EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' radialGenerators r a b))) :
    ∃ k : ℝ, ∀ a b c : E,
      riemann (A.metric i).Γ 0 a b c = k • (⟪b,c⟫_ℝ • a - ⟪a,c⟫_ℝ • b) :=
  space_form_at_center_of_closed_independent_hulls A i hdim g hΓ hzero hRad hcenter
    hmetric hg (fun a b _ _ => hclosed a b)

/-- Compactness implies the closedness used in the normal-center theorem. -/
theorem space_form_at_center_of_compact_hulls (A : MetricAtlas ι E M) (i : ι)
    (hdim : 2 < Module.finrank ℝ E)
    (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 (A.metric i).Γ 0) (hzero : (A.metric i).Γ 0 = 0)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), (A.metric i).Γ X X X = 0)
    (hcenter : (0 : E) ∈ (A.chart i).target)
    (hmetric : ∀ a b : E, (A.metric i).g 0 a b = ⟪a,b⟫_ℝ)
    (hg : ContDiffAt ℝ 2 (A.metric i).g 0)
    (hcompact : ∀ a b : E, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsCompact (EinsteinRepeatedAmbientHull.hull A ((A.chart i).symm '' radialGenerators r a b))) :
    ∃ k : ℝ, ∀ a b c : E,
      riemann (A.metric i).Γ 0 a b c = k • (⟪b,c⟫_ℝ • a - ⟪a,c⟫_ℝ • b) :=
  space_form_at_center_of_closed_hulls A i hdim g hΓ hzero hRad hcenter hmetric hg
    (fun a b => (hcompact a b).mono fun _ h => h.isClosed)

end FromHulls

#print axioms KKM.CubicHullRigidity.pointwise_space_form
#print axioms KKM.CubicHullRigidity.space_form_at_center_of_compact_hulls

end
end KKM.CubicHullRigidity
