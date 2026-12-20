import KKMUniversality
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.PiTensorProduct

/-! # Top relative cellular cochains for products of folded annuli

The cellular models here have the incidence data from Theorem 2.1 of the product paper.
The geometric comparison with the actual annulus quotients and the universality criterion
are inputs to the final KKM theorem.
-/

open scoped BigOperators TensorProduct

namespace KKM.RelativeCellular

noncomputable section

/-- The coefficients on the top circle, bottom circle and joining edge. -/
def annulusBoundary (a b : ℕ) (x : ℤ) : ℤ × ℤ × ℤ :=
  ((b : ℤ) * x, -(a : ℤ) * x, 0)

/-- The disk boundary has one circle term and zero joining-edge term. -/
def diskBoundary (x : ℤ) : ℤ × ℤ := (x, 0)

/-- The map preserves the top circle and joining edge and collapses the bottom circle. -/
def diskEdgeMap (x : ℤ × ℤ × ℤ) : ℤ × ℤ := (x.1, x.2.2)

/-- Commuting with boundaries determines the degree on the factor's top cell. -/
theorem factorMap_from_boundary (a b : ℕ) (topMap : ℤ →ₗ[ℤ] ℤ)
    (commutes : ∀ x, diskBoundary (topMap x) = diskEdgeMap (annulusBoundary a b x)) :
    topMap = (b : ℤ) • LinearMap.id := by
  have hOne : topMap 1 = (b : ℤ) := by
    simpa [diskBoundary, diskEdgeMap, annulusBoundary] using congrArg Prod.fst (commutes 1)
  apply LinearMap.ext
  intro x
  calc
    topMap x = topMap (x • (1 : ℤ)) := by simp
    _ = x • topMap 1 := map_smul topMap x 1
    _ = ((b : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) x := by
      simp [hOne, smul_eq_mul, mul_comm]

/-- The product boundary sign is positive at a factor preceded by `i` top two-cells. -/
theorem product_boundary_sign (i : ℕ) : (-1 : ℤ) ^ (2 * i) = 1 := by
  simp [pow_mul]

variable {ι : Type*} [Fintype ι]

/-- Relative cochains in degree `2m - 1`, with bottom-circle and joining-edge coordinates. -/
abbrev PenultimateCochains (ι : Type*) := (ι → ℤ) × (ι → ℤ)

/-- The target in degree `2m` has one product cell. The relative quotient kills top circles. -/
def topCoboundary (a : ι → ℕ) : PenultimateCochains ι →ₗ[ℤ] ℤ :=
  ∑ i, (-(a i : ℤ)) •
    (LinearMap.proj i).comp (LinearMap.fst ℤ (ι → ℤ) (ι → ℤ))

theorem topCoboundary_apply (a : ι → ℕ) (c : PenultimateCochains ι) :
    topCoboundary a c = ∑ i, -(a i : ℤ) * c.1 i := by
  simp [topCoboundary, LinearMap.sum_apply, smul_eq_mul]

/-- Dualizing the signed product boundary gives the top relative coboundary. -/
theorem topCoboundary_product_formula {m : ℕ} (a b : Fin m → ℕ)
    (c : PenultimateCochains (Fin m)) :
    topCoboundary a c = ∑ i : Fin m, (-1 : ℤ) ^ (2 * i.val) *
      ((annulusBoundary (a i) (b i) 1).2.1 * c.1 i +
       (annulusBoundary (a i) (b i) 1).2.2 * c.2 i) := by
  simp [topCoboundary_apply, product_boundary_sign, annulusBoundary]

def coboundaryImage (a : ι → ℕ) : Ideal ℤ := LinearMap.range (topCoboundary a)

def foldingGcd (a : ι → ℕ) : ℕ := Finset.univ.gcd a

private theorem folding_degree_mem_image (a : ι → ℕ) (i : ι) :
    (a i : ℤ) ∈ coboundaryImage a := by
  classical
  change (a i : ℤ) ∈ LinearMap.range (topCoboundary a)
  refine LinearMap.mem_range.mpr ⟨(Pi.single i (-1), 0), ?_⟩
  rw [topCoboundary_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem gcd_mem_image (a : ι → ℕ) (s : Finset ι) :
    ((s.gcd a : ℕ) : ℤ) ∈ coboundaryImage a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.gcd_insert]
    change (((a i).gcd (s.gcd a) : ℕ) : ℤ) ∈ coboundaryImage a
    rw [Nat.gcd_eq_gcd_ab]
    exact (coboundaryImage a).add_mem
      (Ideal.mul_mem_right _ _ (folding_degree_mem_image a i))
      (Ideal.mul_mem_right _ _ ih)

theorem coboundaryImage_eq_span (a : ι → ℕ) :
    coboundaryImage a = Ideal.span ({(foldingGcd a : ℤ)} : Set ℤ) := by
  apply le_antisymm
  · intro z hz
    change z ∈ LinearMap.range (topCoboundary a) at hz
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hz
    rw [topCoboundary_apply]
    refine Submodule.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (Submodule.neg_mem _ ?_)
    exact Ideal.mem_span_singleton.mpr
      (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd (f := a) hi))
  · refine Ideal.span_le.mpr ?_
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact gcd_mem_image a Finset.univ

/-- The next coboundary is zero, so the top group is the quotient by the incoming image. -/
abbrev TopCohomology (a : ι → ℕ) := ℤ ⧸ coboundaryImage a

def cohomologyEquivZMod (a : ι → ℕ) : TopCohomology a ≃+* ZMod (foldingGcd a) :=
  (Ideal.quotEquivOfEq (coboundaryImage_eq_span a)).trans
    (Int.quotientSpanNatEquivZMod (foldingGcd a))

theorem cohomologyEquivZMod_mk (a : ι → ℕ) (z : ℤ) :
    cohomologyEquivZMod a (Ideal.Quotient.mk (coboundaryImage a) z) =
      (z : ZMod (foldingGcd a)) := by
  have hCast : Ideal.Quotient.mk (coboundaryImage a) z = (z : TopCohomology a) := by
    simpa only [Int.cast_id] using map_intCast (Ideal.Quotient.mk (coboundaryImage a)) z
  rw [hCast, map_intCast]

/-- Tensoring the maps on the rank-one top cochains gives the map on product cochains. -/
def tensorTopMap (b : ι → ℕ) : (⨂[ℤ] _ : ι, ℤ) →ₗ[ℤ] (⨂[ℤ] _ : ι, ℤ) :=
  PiTensorProduct.map (fun i => (b i : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

omit [Fintype ι] in
/-- Each factor's boundary square determines its contribution to the product top map. -/
theorem tensorTopMap_eq_of_boundary_squares (a b : ι → ℕ) (f : ι → ℤ →ₗ[ℤ] ℤ)
    (commutes : ∀ i x, diskBoundary (f i x) = diskEdgeMap (annulusBoundary (a i) (b i) x)) :
    tensorTopMap b = PiTensorProduct.map f := by
  have hf : f = fun i => (b i : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
    funext i
    exact factorMap_from_boundary (a i) (b i) (f i) (commutes i)
  rw [hf]
  rfl

/-- The disk-product top class is `1` under the product orientation. -/
def productTopPullback (a b : ι → ℕ) : ℤ →+ TopCohomology a :=
  let e := PiTensorProduct.constantBaseRingEquiv ι ℤ
  (Ideal.Quotient.mk (coboundaryImage a)).toAddMonoidHom.comp
    (e.toAddMonoidHom.comp
      ((tensorTopMap b).toAddMonoidHom.comp e.symm.toAddMonoidHom))

def productOrientationClass (a b : ι → ℕ) : TopCohomology a :=
  productTopPullback a b 1

theorem productOrientationClass_eq_mk (a b : ι → ℕ) :
    productOrientationClass a b =
      Ideal.Quotient.mk (coboundaryImage a) (∏ i, (b i : ℤ)) := by
  let e := PiTensorProduct.constantBaseRingEquiv ι ℤ
  have hGenerator : e.symm 1 = PiTensorProduct.tprod ℤ (fun _ : ι => (1 : ℤ)) := by
    apply e.injective
    simp [e]
  change Ideal.Quotient.mk (coboundaryImage a) (e (tensorTopMap b (e.symm 1))) = _
  rw [hGenerator, tensorTopMap, PiTensorProduct.map_tprod]
  simp [e, smul_eq_mul]

theorem orientationClass_residue (a b : ι → ℕ) :
    cohomologyEquivZMod a (productOrientationClass a b) =
      ((∏ i, b i : ℕ) : ZMod (foldingGcd a)) := by
  rw [productOrientationClass_eq_mk, cohomologyEquivZMod_mk, Int.cast_prod, Nat.cast_prod]
  simp

theorem orientationClass_zero_iff (a b : ι → ℕ) :
    productOrientationClass a b = 0 ↔ foldingGcd a ∣ ∏ i, b i := by
  calc
    productOrientationClass a b = 0 ↔
        cohomologyEquivZMod a (productOrientationClass a b) = 0 := by
      rw [← map_zero (cohomologyEquivZMod a)]
      exact (cohomologyEquivZMod a).injective.eq_iff.symm
    _ ↔ _ := by rw [orientationClass_residue, ZMod.natCast_zmod_eq_zero_iff_dvd]

theorem orientationClass_power_zero_iff (p N m : ℕ) (hp : 1 < p) (hm : 0 < m) :
    productOrientationClass (ι := Fin m) (fun _ => p ^ N) (fun _ => p) = 0 ↔ N ≤ m := by
  rw [orientationClass_zero_iff, Fin.prod_const]
  have hg : foldingGcd (ι := Fin m) (fun _ => p ^ N) = p ^ N := by
    apply Nat.dvd_antisymm
    · exact Finset.gcd_dvd (Finset.mem_univ (⟨0, hm⟩ : Fin m))
    · exact Finset.dvd_gcd fun _ _ => dvd_rfl
  rw [hg]
  exact Nat.pow_dvd_pow_iff_le_right hp

/-- The KKM threshold once the geometric orientation criterion identifies the model class. -/
theorem kkm_power_threshold_of_geometric_criterion
    {J : Type*} [Fintype J] {L : J → Type*}
    [∀ j, Fintype (L j)] [∀ j, Nonempty (L j)]
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → SimplexProduct L} (hF : Continuous F)
    (hSingleton : ∀ l, (rectangularHull F {l}).Nonempty)
    (p N m : ℕ) (hp : 1 < p) (hm : 0 < m)
    (hGeometry : IsUniversal F ↔
      productOrientationClass (ι := Fin m) (fun _ => p ^ N) (fun _ => p) ≠ 0) :
    (HasKKMPrinciple F IsClosed ↔ m < N) ∧ (HasKKMPrinciple F IsOpen ↔ m < N) := by
  have hPower : IsUniversal F ↔ m < N :=
    hGeometry.trans ((not_congr (orientationClass_power_zero_iff p N m hp hm)).trans not_le)
  obtain ⟨hClosed, hOpen⟩ := kkm_iff_universal hF hSingleton
  exact ⟨hClosed.trans hPower, hOpen.trans hPower⟩

#print axioms coboundaryImage_eq_span
#print axioms orientationClass_residue
#print axioms orientationClass_power_zero_iff
#print axioms kkm_power_threshold_of_geometric_criterion

end

end KKM.RelativeCellular
