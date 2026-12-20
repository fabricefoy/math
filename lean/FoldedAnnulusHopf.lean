import FoldedAnnulus
import RelativeCellularCohomology
import RelativeSingularCohomology

/-! # The singular obstruction for the folded-annulus product -/

open CategoryTheory KKM.RelativeSingular

namespace KKM.FoldedAnnulus

noncomputable section

variable {ι : Type} [Fintype ι]

abbrev ProductSpace (a b : ι → ℕ) := (i : ι) → Space (a i) (b i)

/-- The frontier as a subspace of the disk product. -/
def targetBoundary (ι : Type) [Fintype ι] : Set (productDisk ι) :=
  {z | (z : ComplexProduct ι) ∈ frontier (productDisk ι)}

/-- The frontier preimage in the actual folded-annulus product. -/
def sourceBoundary (a b : ι → ℕ) : Set (ProductSpace a b) :=
  toProductDisk a b ⁻¹' targetBoundary ι

theorem mem_sourceBoundary_iff (a b : ι → ℕ) (x : ProductSpace a b) :
    x ∈ sourceBoundary a b ↔ ∃ i, x i ∈ top (a i) (b i) :=
  toProductDisk_mem_frontier_iff a b x

/-- The actual product map of pairs inducing the relative singular pullback. -/
def productPairMap (a b : ι → ℕ) :
    PairMap (TopCat.of (ProductSpace a b)) (sourceBoundary a b)
      (TopCat.of (productDisk ι)) (targetBoundary ι) where
  ambient := TopCat.ofHom ⟨toProductDisk a b, continuous_toProductDisk a b⟩
  boundary := TopCat.ofHom ⟨fun x => ⟨toProductDisk a b x.1, x.2⟩,
    ((continuous_toProductDisk a b).comp continuous_subtype_val).subtype_mk _⟩
  square := rfl

set_option maxHeartbeats 1000000 in
/-- Pull back the connecting class of a cocycle on the target frontier. -/
def boundaryClassPullback (a b : ι → ℕ) (n : ℕ)
    (u : Cochains (TopCat.of (targetBoundary ι)) n)
    (hu : d (TopCat.of (targetBoundary ι)) n u = 0) :
    CohomologySucc (TopCat.of (ProductSpace a b)) (sourceBoundary a b) n := by
  let ω := connectingClass (X := TopCat.of (productDisk ι)) (targetBoundary ι) n u hu
  exact pullClass (X := TopCat.of (ProductSpace a b)) (A := sourceBoundary a b)
    (Y := TopCat.of (productDisk ι)) (B := targetBoundary ι) (productPairMap a b) n ω

set_option maxHeartbeats 1200000 in
/-- Vanishing is equivalent to extension of the pulled-back boundary cocycle
as a closed singular cochain on the source. -/
theorem boundaryClassPullback_eq_zero_iff (a b : ι → ℕ) (n : ℕ)
    (u : Cochains (TopCat.of (targetBoundary ι)) n)
    (hu : d (TopCat.of (targetBoundary ι)) n u = 0) :
    boundaryClassPullback a b n u hu = 0 ↔
      ∃ v : Cochains (TopCat.of (ProductSpace a b)) n,
        pull (inclusion (TopCat.of (ProductSpace a b)) (sourceBoundary a b)) n v =
          pull (productPairMap a b).boundary n u ∧ d (TopCat.of (ProductSpace a b)) n v = 0 := by
  unfold boundaryClassPullback
  rw [pull_connectingClass]
  exact connectingClass_eq_zero_iff (X := TopCat.of (ProductSpace a b))
    (sourceBoundary a b) n (pull (productPairMap a b).boundary n u)
    (by rw [d_pull, hu, map_zero])

set_option maxHeartbeats 1000000 in
/-- The Hopf obstruction vanishes whenever the boundary map extends. This proves
the necessary direction for the connecting class of any chosen frontier cocycle. -/
theorem boundaryClassPullback_eq_zero_of_extension (a b : ι → ℕ) (n : ℕ)
    (u : Cochains (TopCat.of (targetBoundary ι)) n)
    (hu : d (TopCat.of (targetBoundary ι)) n u = 0)
    (h : KKM.Ball.HasFrontierExtension (toProductDisk a b)) :
    boundaryClassPullback a b n u hu = 0 := by
  obtain ⟨r, hrCont, hr⟩ := h
  have hc : IsClosed (productDisk ι) := by
    unfold productDisk
    exact Metric.isClosed_closedBall.preimage (ContinuousLinearEquiv.continuous _)
  let rDisk (x : ProductSpace a b) : productDisk ι :=
    ⟨(r x : ComplexProduct ι), by
      have hx := frontier_subset_closure (r x).property
      rwa [hc.closure_eq] at hx⟩
  let extMap : TopCat.of (ProductSpace a b) ⟶ TopCat.of (targetBoundary ι) :=
    TopCat.ofHom ⟨fun x => ⟨rDisk x, (r x).property⟩,
      ((continuous_subtype_val.comp hrCont).subtype_mk _).subtype_mk _⟩
  refine pull_connectingClass_eq_zero_of_extension
    (X := TopCat.of (ProductSpace a b)) (A := sourceBoundary a b)
    (Y := TopCat.of (productDisk ι)) (B := targetBoundary ι) (productPairMap a b) n u hu extMap ?_
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (Subtype.ext (hr x.1 x.2))

set_option maxHeartbeats 1000000 in
/-- A nonzero relative connecting pullback certifies universality
of the geometric product map. -/
theorem universal_of_boundaryClassPullback_ne_zero (a b : ι → ℕ) (n : ℕ)
    (u : Cochains (TopCat.of (targetBoundary ι)) n)
    (hu : d (TopCat.of (targetBoundary ι)) n u = 0)
    (h : boundaryClassPullback a b n u hu ≠ 0) :
    KKM.Ball.IsUniversal (toProductDisk a b) :=
  (toProductDisk_universal_iff a b).2 fun he =>
    h (boundaryClassPullback_eq_zero_of_extension a b n u hu he)

/-- If the bottom degree divides the top degree, the angular map extends
over one folded annulus by keeping it constant in the radial direction. -/
theorem single_boundaryExtension_of_dvd (a b : ℕ) (hab : a ∣ b) :
    KKM.Ball.HasBoundaryExtension (@toDisk a b) := by
  let p := project a b
  let f (x : Annulus) : Circle := x.1 ^ b
  have hfiber {x y : Annulus} (h : p x = p y) : f x = f y := by
    have he := (project_eq_iff a b x y).mp h
    by_cases h0 : (x.2 : ℝ) = 0
    · have ha : x.1 ^ a = y.1 ^ a := by simpa [h0] using he.2
      obtain ⟨k, hk⟩ := hab
      change x.1 ^ b = y.1 ^ b
      rw [hk, pow_mul, pow_mul, ha]
    · by_cases h1 : (x.2 : ℝ) = 1
      · simpa [f, h0, h1] using he.2
      · have hz : x.1 = y.1 := by simpa [h0, h1] using he.2
        exact congrArg (· ^ b) hz
  let q (x : Space a b) := f ((project_surjective a b x).choose)
  have hq (x : Annulus) : q (p x) = f x :=
    hfiber (project_surjective a b (p x)).choose_spec
  have hcont : Continuous q := (isQuotientMap_project a b).continuous_iff.mpr (by
    change Continuous (q ∘ p)
    rw [show q ∘ p = f from funext hq]
    exact continuous_fst.pow b)
  let r (x : Space a b) : KKM.Ball.UnitSphere ℂ :=
    ⟨(q x : ℂ), Circle.norm_coe (q x)⟩
  refine ⟨r, (continuous_subtype_val.comp hcont).subtype_mk _, ?_⟩
  intro x hx
  rw [norm_toDisk] at hx
  obtain ⟨⟨z,t⟩, rfl⟩ := project_surjective a b x
  have ht : (t : ℝ) = 1 := hx
  change (q (p (z, t)) : ℂ) = (t : ℝ) • (z : ℂ) ^ b
  rw [hq, ht, one_smul]
  exact map_pow Circle.coeHom z b

/-- For one factor, cellular vanishing implies an actual boundary extension. -/
theorem single_boundaryExtension_of_cellular_zero (a b : ℕ)
    (h : RelativeCellular.productOrientationClass (ι := Fin 1) (fun _ => a) (fun _ => b) = 0) :
    KKM.Ball.HasBoundaryExtension (@toDisk a b) := by
  apply single_boundaryExtension_of_dvd a b
  have hd := (RelativeCellular.orientationClass_zero_iff (ι := Fin 1)
    (fun _ => a) (fun _ => b)).mp h
  simpa [RelativeCellular.foldingGcd, Finset.univ_unique] using hd

#print axioms mem_sourceBoundary_iff
#print axioms boundaryClassPullback_eq_zero_iff
#print axioms boundaryClassPullback_eq_zero_of_extension
#print axioms universal_of_boundaryClassPullback_ne_zero
#print axioms single_boundaryExtension_of_cellular_zero

end

end KKM.FoldedAnnulus
