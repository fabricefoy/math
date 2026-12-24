import KKMSubhullConvex
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Coordinates in an affine span and their Hahn–Banach extensions. -/

open Set
open scoped BigOperators Topology

namespace KKM.Subhull

noncomputable section

universe w

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [Fintype ι]

private def weightMap (v : ι → V) : (ι → ℝ) →ₗ[ℝ] V × ℝ :=
  ∑ i, (LinearMap.proj i).smulRight (v i,1)

private theorem weightMap_apply (v : ι → V) (w : ι → ℝ) :
    weightMap v w = (∑ i, w i • v i, ∑ i, w i) := by
  apply Prod.ext <;> simp [weightMap,LinearMap.sum_apply,Prod.fst_sum,Prod.snd_sum]

private theorem weightMap_injective (v : ι → V) (hv : AffineIndependent ℝ v) :
    Function.Injective (weightMap v) := by
  intro u w h
  rw [weightMap_apply,weightMap_apply] at h
  exact funext fun i => hv.eq_of_sum_eq_sum (congrArg Prod.snd h) (congrArg Prod.fst h) i
    (Finset.mem_univ _)

private abbrev WeightOne (ι : Type*) [Fintype ι] := {w : ι → ℝ // ∑ i, w i = 1}

private theorem weight_sum_mem_span (v : ι → V) (w : WeightOne ι) :
    (∑ i, w.1 i • v i) ∈ affineSpan ℝ (range v) := by
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ w.2]
  exact affineCombination_mem_affineSpan w.2 v

private theorem span_weight_surj (v : ι → V) (x : affineSpan ℝ (range v)) :
    ∃ w : WeightOne ι, ∑ i, w.1 i • v i = x.1 := by
  classical
  obtain ⟨s,w,hs,hx⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ V).mp x.2
  let w' (i : ι) := if i ∈ s then w i else 0
  have hm : (∑ i, w' i) = ∑ i ∈ s, w i := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [w',hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [w',hi]
  refine ⟨⟨w',hm.trans hs⟩,?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hx
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [w',hi])]
  calc
    _ = ∑ i ∈ s, w i • v i := Finset.sum_congr rfl fun i hi => by simp [w',hi]
    _ = _ := hx.symm

private def liftedSpan (v : ι → V) (x : affineSpan ℝ (range v)) : LinearMap.range (weightMap v) :=
  ⟨(x.1,1),by
    obtain ⟨w,hw⟩ := span_weight_surj v x
    exact ⟨w.1,by rw [weightMap_apply,hw,w.2]⟩⟩

/-- The affine span is homeomorphic to the hyperplane of weights of sum one. -/
private def weightsHomeomorph (v : ι → V) (hv : AffineIndependent ℝ v) :
    WeightOne ι ≃ₜ affineSpan ℝ (range v) := by
  let e := LinearEquiv.ofInjective (weightMap v) (weightMap_injective v hv)
  let forward (w : WeightOne ι) : affineSpan ℝ (range v) := ⟨_,weight_sum_mem_span v w⟩
  let inv (x : affineSpan ℝ (range v)) : WeightOne ι :=
    ⟨e.symm (liftedSpan v x),by
      have hh := congrArg (fun z : LinearMap.range (weightMap v) => z.1.2)
        (e.apply_symm_apply (liftedSpan v x))
      change (weightMap v (e.symm (liftedSpan v x))).2 = 1 at hh
      rwa [weightMap_apply] at hh⟩
  refine ⟨⟨forward,inv,?_,?_⟩,?_,?_⟩
  · intro w
    apply Subtype.ext
    change e.symm (liftedSpan v (forward w)) = w.1
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (by change (∑ i, w.1 i • v i,1) = weightMap v w.1; rw [weightMap_apply,w.2])
  · intro x
    apply Subtype.ext
    have hh := congrArg (fun z : LinearMap.range (weightMap v) => z.1.1)
      (e.apply_symm_apply (liftedSpan v x))
    change (weightMap v (e.symm (liftedSpan v x))).1 = x.1 at hh
    rw [weightMap_apply] at hh
    exact hh
  · exact (continuous_finset_sum _ fun i _ =>
      (((continuous_apply i).comp continuous_subtype_val).smul continuous_const)).subtype_mk _
  · haveI : FiniteDimensional ℝ (LinearMap.range (weightMap v)) :=
      FiniteDimensional.of_surjective e.toLinearMap e.surjective
    have hLift : Continuous (liftedSpan v) :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    exact (e.symm.toLinearMap.continuous_of_finiteDimensional.comp hLift).subtype_mk _

private theorem interior_nonneg_weights :
    interior {w : WeightOne ι | ∀ i, 0 ≤ w.1 i} = {w : WeightOne ι | ∀ i, 0 < w.1 i} := by
  classical
  refine Subset.antisymm ?_ (interior_maximal ?_ ?_)
  · intro w hw i
    have hx : 0 ≤ w.1 i := interior_subset hw i
    by_contra! h
    have hz := le_antisymm h hx
    let g (t : ℝ) : WeightOne ι := ⟨fun j => (1+t)*w.1 j - t*(if j=i then 1 else 0),by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,w.2]
      simp⟩
    have hg : Continuous g := by
      apply Continuous.subtype_mk
      exact continuous_pi fun j => ((continuous_const.add continuous_id).mul continuous_const).sub
        (continuous_id.mul continuous_const)
    have h0 : g 0 = w := by
      apply Subtype.ext
      funext j
      simp [g]
    have hN : g ⁻¹' {w : WeightOne ι | ∀ i, 0 ≤ w.1 i} ∈ 𝓝 (0:ℝ) := by
      apply hg.continuousAt
      rw [h0,← mem_interior_iff_mem_nhds]
      exact hw
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hN
    have he : (ε/2 : ℝ) ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      linarith
    have hh : 0 ≤ (g (ε/2)).1 i := hball he i
    change 0 ≤ (1+ε/2)*w.1 i - (ε/2)*(if i=i then 1 else 0) at hh
    simp [hz] at hh
    linarith
  · intro w hw
    exact fun i => (hw i).le
  · rw [show {w : WeightOne ι | ∀ i, 0 < w.1 i} =
      ⋂ i, {w : WeightOne ι | 0 < w.1 i} by ext w; simp]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

theorem barycentric_mem_intrinsicInterior_iff (v : ι → V) (hv : AffineIndependent ℝ v)
    (p : stdSimplex ℝ ι) :
    barycentric v p ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) ↔ ∀ i, 0 < p.1 i := by
  let e := weightsHomeomorph v hv
  let w : WeightOne ι := ⟨p.1,p.2.2⟩
  have he : (e w).1 = barycentric v p := rfl
  have hc : e ⁻¹' ((↑) ⁻¹' convexHull ℝ (range v) : Set (affineSpan ℝ (range v))) =
      {q : WeightOne ι | ∀ i, 0 ≤ q.1 i} := by
    ext q
    constructor
    · intro h
      have hh : (e q).1 ∈ barycentric v '' Face Finset.univ := by
        rw [barycentric_face]
        simpa only [Finset.coe_univ,image_univ] using h
      obtain ⟨r,_,hr⟩ := hh
      have heq : e ⟨r.1,r.2.2⟩ = e q := Subtype.ext hr
      have hw := congrArg Subtype.val (e.injective heq)
      change ∀ i, 0 ≤ q.1 i
      rw [← hw]
      exact r.2.1
    · intro h
      exact mem_convexHull_of_exists_fintype q.1 v h q.2 (mem_range_self) rfl
  unfold intrinsicInterior
  rw [affineSpan_convexHull,← he]
  change (∃ z ∈ interior (Subtype.val ⁻¹' convexHull ℝ (range v) :
      Set (affineSpan ℝ (range v))), z.1 = (e w).1) ↔ _
  have hh : (∃ z ∈ interior (Subtype.val ⁻¹' convexHull ℝ (range v) :
      Set (affineSpan ℝ (range v))), z.1 = (e w).1) ↔
      e w ∈ interior (Subtype.val ⁻¹' convexHull ℝ (range v)) := by
    constructor
    · rintro ⟨z,hz,heq⟩
      exact (Subtype.ext heq : z = e w) ▸ hz
    · exact fun h => ⟨e w,h,rfl⟩
  rw [hh,← Set.mem_preimage, e.preimage_interior, hc, interior_nonneg_weights]
  rfl

/-- In the ambient subtype, the open principle tests the relative interior of
each simplex on affinely independent labels. -/
theorem open_original_hulls_intrinsicInterior_iff {W D : Type w}
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W]
    (U : Set W) (v : D → W) (hU : convexHull ℝ (range v) ⊆ U)
    (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsOpen ↔
      ∀ {κ : Type w} [Fintype κ] [Nonempty κ] (j : κ ↪ D),
        AffineIndependent ℝ (v ∘ j) →
        (Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (range (v ∘ j))) : Set U) ⊆
          Γ (Finset.univ.map j) := by
  rw [open_original_hulls_iff U v hU hv Γ hΓ]
  constructor
  · intro h κ _ _ j ha x hx
    have hR : range (v ∘ j) = v '' (↑(Finset.univ.map j) : Set D) := by
      rw [Finset.coe_map,Finset.coe_univ,← image_univ, image_image]
      rfl
    have he : x ∈ baryMap U v hU j '' Face Finset.univ := by
      rw [baryMap_face]
      change x.1 ∈ convexHull ℝ _
      rw [← hR]
      exact intrinsicInterior_subset hx
    obtain ⟨p,_,rfl⟩ := he
    exact h j ha p ((barycentric_mem_intrinsicInterior_iff _ ha p).mp hx)
  · intro h κ _ _ j ha p hp
    exact h j ha ((barycentric_mem_intrinsicInterior_iff _ ha p).mpr hp)


section Normed
variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [Nonempty ι]

/-- Hahn–Banach extends the affine coordinates of an embedded simplex. -/
theorem exists_affine_coordinate_extension (v : ι → N) (hv : AffineIndependent ℝ v) :
    ∃ (L : ι → N →L[ℝ] ℝ) (c : ι → ℝ),
      (∀ x, ∑ i, (L i x + c i) = 1) ∧
      ∀ p : stdSimplex ℝ ι, ∀ i, L i (barycentric v p) + c i = p.1 i := by
  classical
  let e := LinearEquiv.ofInjective (weightMap v) (weightMap_injective v hv)
  haveI : FiniteDimensional ℝ (LinearMap.range (weightMap v)) :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let F (i : ι) : LinearMap.range (weightMap v) →L[ℝ] ℝ :=
    (LinearMap.proj i ∘ₗ e.symm.toLinearMap).toContinuousLinearMap
  choose G hG _ using fun i => Real.exists_extension_norm_eq _ (F i)
  let a : ι := Classical.choice inferInstance
  let l (i : ι) : N →L[ℝ] ℝ := (G i).comp (ContinuousLinearMap.inl ℝ N ℝ)
  let d (i : ι) : ℝ := G i (0,1)
  have he (p : stdSimplex ℝ ι) (i : ι) : l i (barycentric v p) + d i = p.1 i := by
    have h := hG i (e p.1)
    change G i (weightMap v p.1) = e.symm (e p.1) i at h
    rw [weightMap_apply,p.2.2,e.symm_apply_apply] at h
    change G i (barycentric v p,0) + G i (0,1) = _
    rw [← map_add]
    simpa using h
  let L (i : ι) := if i = a then -∑ j ∈ Finset.univ.erase a, l j else l i
  let c (i : ι) := if i = a then 1-∑ j ∈ Finset.univ.erase a, d j else d i
  have hLa (x : N) : ∑ i, (L i x+c i) = 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    have he' : ∑ j ∈ Finset.univ.erase a, (L j x+c j) =
        ∑ j ∈ Finset.univ.erase a, (l j x+d j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [L,c,(Finset.mem_erase.mp hj).1]
    rw [he',Finset.sum_add_distrib]
    simp [L,c,ContinuousLinearMap.sum_apply]
    ring
  refine ⟨L,c,hLa,fun p i => ?_⟩
  by_cases hi : i = a
  · subst i
    have hs := hLa (barycentric v p)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hs
    have hh : ∑ j ∈ Finset.univ.erase a, (L j (barycentric v p)+c j) =
        ∑ j ∈ Finset.univ.erase a, p.1 j := by
      apply Finset.sum_congr rfl
      intro j hj
      simpa [L,c,(Finset.mem_erase.mp hj).1] using he p j
    rw [hh] at hs
    have hp := Finset.sum_erase_add Finset.univ (fun j => p.1 j) (Finset.mem_univ a)
    rw [p.2.2] at hp
    linarith
  · simpa [L,c,hi] using he p i

end Normed
end
end KKM.Subhull
