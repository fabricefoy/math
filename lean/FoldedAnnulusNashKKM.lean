import FullLabelDiskKKM
import FoldedAnnulusCycleNash
import FoldedAnnulusSingleUniversal
import CellularComparison
import FoldedAnnulusProductDegree
import FoldedAnnulusSquareCocycle
import FoldedAnnulusProductOrientation

/-! # Full-label KKM certificates for the cyclic Nash examples -/

open Set
open KKM.RelativeSingular
open scoped BigOperators

namespace KKM.FoldedAnnulus

set_option synthInstance.maxHeartbeats 150000

noncomputable section

/-- The full game gives a coincidence-free competitor for the full-label
disk hulls. Both failures are independent of the cellular comparison. -/
theorem cycle_full_label_kkm_failure (m : ℕ) :
    (¬ FullLabelDisk.HasPrinciple (fun _ : CyclePlayer m => @toDisk (2 ^ (m + 2)) 2) IsClosed) ∧
    (¬ FullLabelDisk.HasPrinciple (fun _ : CyclePlayer m => @toDisk (2 ^ (m + 2)) 2) IsOpen) := by
  let h (x : CycleProfile m) (i : CyclePlayer m) : Disk :=
    cycleTarget i (x (cyclePredecessor i))
  have hh : Continuous h :=
    continuous_pi fun i => (continuous_cycleTarget i).comp (continuous_apply _)
  apply FullLabelDisk.failure_of_avoider (fun _ => continuous_toDisk _ 2)
    (fun _ => toDisk_surjective _ 2 (by decide)) hh
  intro x
  by_contra! hall
  exact cycle_no_simultaneous_targets x hall

private theorem fullLabelUniversal_of_product {ι : Type} [Fintype ι] (a b : ι → ℕ)
    (hU : Ball.IsUniversal (toProductDisk a b)) :
    FullLabelDisk.Universal (fun i => @toDisk (a i) (b i)) := by
  intro h hh
  let coordinates : ComplexProduct ι ≃L[ℝ] (ι → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)
  let competitor (x : ∀ i, Space (a i) (b i)) : productDisk ι :=
    ⟨coordinates.symm (fun i => (h x i : ℂ)), by
      change coordinates (coordinates.symm _) ∈ Metric.closedBall 0 1
      rw [ContinuousLinearEquiv.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => (h x i).property)⟩
  have hc : Continuous competitor := by
    apply Continuous.subtype_mk
    exact coordinates.symm.continuous.comp (continuous_pi fun i =>
      continuous_subtype_val.comp ((continuous_apply i).comp hh))
  obtain ⟨x, hx⟩ := hU competitor hc
  have heq : (fun i => (toDisk (x i) : ℂ)) = fun i => (h x i : ℂ) :=
    coordinates.symm.injective (congrArg Subtype.val hx)
  exact ⟨x, fun i => Subtype.ext (congrFun heq i)⟩

private theorem orientationClass_ne_zero_of_card_lt {ι : Type} [Fintype ι] [Nonempty ι]
    {N : ℕ} (hcard : Fintype.card ι < N) :
    RelativeCellular.productOrientationClass (fun _ : ι => 2 ^ N) (fun _ => 2) ≠ 0 := by
  rw [ne_eq, RelativeCellular.orientationClass_zero_iff]
  have hg : RelativeCellular.foldingGcd (fun _ : ι => 2 ^ N) = 2 ^ N := by
    apply Nat.dvd_antisymm
    · exact Finset.gcd_dvd (Finset.mem_univ (Classical.choice inferInstance : ι))
    · exact Finset.dvd_gcd fun _ _ => dvd_rfl
  rw [hg, Finset.prod_const, Finset.card_univ, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
  exact not_le.mpr hcard

/-- The geometric input needed on a nonempty subproduct. Existing comparison
theorems construct the equation from product chains and a normalized frontier
cocycle. Only a map detecting nonvanishing on this particular pullback is needed. -/
def HasOrientationComparison {ι : Type} [Fintype ι] (a b : ι → ℕ) : Prop :=
  ∃ (n : ℕ) (u : Cochains (TopCat.of (targetBoundary ι)) n)
    (hu : d (TopCat.of (targetBoundary ι)) n u = 0)
    (compare : CohomologySucc (TopCat.of (ProductSpace a b)) (sourceBoundary a b) n
      →ₗ[ℤ] RelativeCellular.TopCohomology a),
    compare (boundaryClassPullback a b n u hu) = RelativeCellular.productOrientationClass a b

theorem hasOrientationComparison_of_chains {ι : Type} [Fintype ι] (a b : ι → ℕ) (n : ℕ)
    (c : CellularComparison.TopChains (TopCat.of (ProductSpace a b)) (sourceBoundary a b) n a)
    (disk : CellularComparison.Chain (TopCat.of (productDisk ι)) (n + 1))
    (sphere : CellularComparison.Chain (TopCat.of (targetBoundary ι)) n)
    (hDisk : CellularComparison.boundary disk = CellularComparison.push
      (inclusion (TopCat.of (productDisk ι)) (targetBoundary ι)) sphere)
    (w : CellularComparison.Chain (TopCat.of (productDisk ι)) (n + 2))
    (e : CellularComparison.Chain (TopCat.of (targetBoundary ι)) (n + 1))
    (hMap : CellularComparison.push (productPairMap a b).ambient c.top =
      (∏ i, (b i : ℤ)) • disk + CellularComparison.boundary w +
        CellularComparison.push (inclusion (TopCat.of (productDisk ι)) (targetBoundary ι)) e)
    (u : Cochains (TopCat.of (targetBoundary ι)) n)
    (hu : d (TopCat.of (targetBoundary ι)) n u = 0)
    (hNorm : CellularComparison.eval sphere u = 1) :
    HasOrientationComparison a b :=
  ⟨n, u, hu, CellularComparison.compare c,
    CellularComparison.compare_foldedAnnulus_orientation a b n c disk sphere hDisk w e hMap
      u hu hNorm⟩

/-- The empty and singleton subproducts satisfy both principles unconditionally.
For a singleton the ordinary circle winding obstruction suffices. -/
theorem cycle_small_full_label_kkm {m : ℕ} (active : Finset (CyclePlayer m))
    (hcard : active.card ≤ 1) :
    FullLabelDisk.HasPrinciple (fun _ : active => @toDisk (2 ^ (m + 2)) 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : active => @toDisk (2 ^ (m + 2)) 2) IsOpen := by
  classical
  have hU : FullLabelDisk.Universal (fun _ : active => @toDisk (2 ^ (m + 2)) 2) := by
    by_cases hne : active.Nonempty
    · have hone : active.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hne)
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
      have hnotdvd : ¬ (2 : ℕ) ^ (m + 2) ∣ 2 := by
        intro hdvd
        have he := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
          (show (2 : ℕ) ^ (m + 2) ∣ 2 ^ 1 by simpa using hdvd)
        omega
      have hsingle := toDisk_universal_of_not_dvd (by positivity) hnotdvd
      intro h hh
      let j : ({i} : Finset (CyclePlayer m)) := ⟨i, Finset.mem_singleton_self i⟩
      let competitor (x : CycleFactor m) : Disk := h (fun _ => x) j
      have hc : Continuous competitor :=
        (continuous_apply j).comp (hh.comp (continuous_pi fun _ => continuous_id))
      obtain ⟨x, hx⟩ := hsingle competitor hc
      refine ⟨fun _ => x, fun k => ?_⟩
      have hk : k = j := Subtype.ext (Finset.mem_singleton.mp k.2)
      rw [hk]
      exact hx
    · have hEmpty : ∀ i : active, False := fun i => hne ⟨i, i.2⟩
      intro h _
      exact ⟨fun i => (hEmpty i).elim, fun i => (hEmpty i).elim⟩
  have hclosed := FullLabelDisk.closed_of_universal hU
  exact ⟨hclosed, FullLabelDisk.open_of_closed (fun _ => continuous_toDisk _ 2) hclosed⟩

private theorem cycle_proper_card_lt {m : ℕ} (active : Finset (CyclePlayer m))
    (hproper : active ≠ Finset.univ) : active.card < m + 2 := by
  simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.subset_univ active) hproper)

theorem two_player_proper_full_label_kkm (active : Finset (CyclePlayer 0))
    (hproper : active ≠ Finset.univ) :
    FullLabelDisk.HasPrinciple (fun _ : active => @toDisk 4 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : active => @toDisk 4 2) IsOpen := by
  apply cycle_small_full_label_kkm active
  have hlt := cycle_proper_card_lt active hproper
  omega

set_option maxHeartbeats 1600000 in
private theorem fullLabelKKM_of_orientationComparison {ι : Type} [Fintype ι] (a b : ι → ℕ)
    (hcomp : HasOrientationComparison a b)
    (hnonzero : RelativeCellular.productOrientationClass a b ≠ 0) :
    FullLabelDisk.HasPrinciple (fun i => @toDisk (a i) (b i)) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun i => @toDisk (a i) (b i)) IsOpen := by
  obtain ⟨n, u, hu, read, heq⟩ := hcomp
  have hpull : boundaryClassPullback a b n u hu ≠ 0 := by
    intro hz
    apply hnonzero
    rw [← heq, hz, map_zero]
  have hU := fullLabelUniversal_of_product a b
    (universal_of_boundaryClassPullback_ne_zero a b n u hu hpull)
  have hclosed := FullLabelDisk.closed_of_universal hU
  exact ⟨hclosed, FullLabelDisk.open_of_closed (fun i => continuous_toDisk (a i) (b i)) hclosed⟩

set_option maxHeartbeats 1500000 in
/-- Every proper subproduct passes both full-label principles once the actual
orientation comparison on that subproduct is available. Empty and singleton
subproducts need no comparison. -/
theorem cycle_proper_full_label_kkm_of_comparison {m : ℕ} (active : Finset (CyclePlayer m))
    (hproper : active ≠ Finset.univ)
    (hcomparison : 1 < active.card →
      HasOrientationComparison (fun _ : active => 2 ^ (m + 2)) (fun _ => 2)) :
    FullLabelDisk.HasPrinciple (fun _ : active => @toDisk (2 ^ (m + 2)) 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : active => @toDisk (2 ^ (m + 2)) 2) IsOpen := by
  classical
  by_cases hlarge : 1 < active.card
  · have hne : active.Nonempty := Finset.card_pos.mp (by omega)
    haveI : Nonempty (↑active : Type) := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨⟨i, hi⟩⟩
    have hcard : Fintype.card (↑active : Type) < m + 2 := by
      simpa using cycle_proper_card_lt active hproper
    exact fullLabelKKM_of_orientationComparison _ _ (hcomparison hlarge)
      (orientationClass_ne_zero_of_card_lt hcard)
  · exact cycle_small_full_label_kkm active (le_of_not_gt hlarge)


set_option maxHeartbeats 1500000 in
private theorem square_orientationComparison (a b : Fin 2 → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : HasOrientationComparison a b := by
  refine ⟨3, diskSquareOrientationCocycle, d_diskSquareOrientationCocycle,
    CellularComparison.compare (foldedProductTopChains 1 a b ha), ?_⟩
  exact compare_foldedProduct_orientation 1 a b ha hb diskSquareOrientationCocycle
    d_diskSquareOrientationCocycle eval_diskSquareOrientationCocycle

/-- The two-fold product of X(8,2) satisfies both full-label KKM principles. -/
theorem eight_two_square_fullLabelKKM :
    FullLabelDisk.HasPrinciple (fun _ : Fin 2 => @toDisk 8 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : Fin 2 => @toDisk 8 2) IsOpen :=
  fullLabelKKM_of_orientationComparison (fun _ => 8) (fun _ => 2)
    (square_orientationComparison (fun _ => 8) (fun _ => 2)
      (fun _ => (by decide : 0 < (8 : ℕ))) (fun _ => (by decide : 0 < (2 : ℕ))))
    (orientationClass_ne_zero_of_card_lt (N := 3) (by decide : Fintype.card (Fin 2) < 3))


/-- The actual comparison holds for every nonempty ordered product. -/
theorem product_orientationComparison (n : ℕ) (a b : Fin (n+1) → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : HasOrientationComparison a b :=
  ⟨2*(n+1)-1, diskProductOrientationCocycle n, d_diskProductOrientationCocycle n,
    CellularComparison.compare (foldedProductTopChains n a b ha),
    compare_foldedProduct_orientation n a b ha hb (diskProductOrientationCocycle n)
      (d_diskProductOrientationCocycle n) (eval_diskProductOrientationCocycle n)⟩

/-- A positive power below the prescribed first failure satisfies both
full-label KKM principles on its ordered product. -/
theorem foldedPower_fullLabelKKM_on_fin (N n : ℕ) (h : n+1 < N) :
    FullLabelDisk.HasPrinciple (fun _ : Fin (n+1) => @toDisk (2^N) 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : Fin (n+1) => @toDisk (2^N) 2) IsOpen := by
  have hc : Fintype.card (Fin (n+1)) < N := by simpa using h
  exact fullLabelKKM_of_orientationComparison (fun _ => 2^N) (fun _ => 2)
    (product_orientationComparison n _ _ (fun _ => pow_pos (by decide : (0 : ℕ) < 2) N)
      (fun _ => (by decide : (0 : ℕ) < 2)))
    (orientationClass_ne_zero_of_card_lt hc)

/-- The three-fold product of X(16,2) satisfies both full-label KKM principles. -/
theorem sixteen_two_cube_fullLabelKKM :
    FullLabelDisk.HasPrinciple (fun _ : Fin 3 => @toDisk 16 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : Fin 3 => @toDisk 16 2) IsOpen :=
  foldedPower_fullLabelKKM_on_fin 4 2 (by decide)

set_option maxHeartbeats 1200000 in
/-- Both full-label KKM principles hold on every proper active subproduct. -/
theorem cycle_proper_full_label_kkm {m : ℕ} (active : Finset (CyclePlayer m))
    (hproper : active ≠ Finset.univ) :
    FullLabelDisk.HasPrinciple (fun _ : active => @toDisk (2 ^ (m + 2)) 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : active => @toDisk (2 ^ (m + 2)) 2) IsOpen := by
  by_cases hsmall : active.card ≤ 1
  · exact cycle_small_full_label_kkm active hsmall
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (show active.card ≠ 0 by omega)
    have hlt : n + 1 < m + 2 := by
      simpa only [hn, Nat.succ_eq_add_one] using cycle_proper_card_lt active hproper
    have hcard : Fintype.card (↑active : Type) = n + 1 := by simp [hn]
    let e : (↑active : Type) ≃ Fin (n+1) := (Fintype.equivFin _).trans (finCongr hcard)
    let f := @toDisk (2 ^ (m + 2)) 2
    have hordered : FullLabelDisk.Universal (fun _ : Fin (n+1) => f) :=
      (FullLabelDisk.kkm_iff_universal
        (fun _ : Fin (n+1) => continuous_toDisk _ 2)
        (fun _ : Fin (n+1) => toDisk_surjective _ 2 (by decide))).1.mp
        (foldedPower_fullLabelKKM_on_fin (m+2) n hlt).1
    have hU := FullLabelDisk.universal_reindex_const e hordered
    have hclosed := FullLabelDisk.closed_of_universal hU
    exact ⟨hclosed, FullLabelDisk.open_of_closed (fun _ => continuous_toDisk _ 2) hclosed⟩

-- A nonconsecutive active set in the four-player game.
example :
    let active : Finset (CyclePlayer 2) := {0, 2, 3}
    FullLabelDisk.HasPrinciple (fun _ : active => @toDisk 16 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : active => @toDisk 16 2) IsOpen := by
  exact cycle_proper_full_label_kkm (m := 2) {0, 2, 3} (by decide)

#print axioms cycle_proper_full_label_kkm

#print axioms foldedPower_fullLabelKKM_on_fin
#print axioms sixteen_two_cube_fullLabelKKM

#print axioms eight_two_square_fullLabelKKM

#print axioms cycle_full_label_kkm_failure
#print axioms cycle_small_full_label_kkm
#print axioms two_player_proper_full_label_kkm
#print axioms cycle_proper_full_label_kkm_of_comparison

/-- The three assertions of the Nash preprint for the same cyclic game and
full-label hulls. Every player count at least two is of the form `m + 2`. -/
theorem cycle_game_paper (m : ℕ) :
    (∀ j : CyclePlayer m, Continuous (fun x => cyclePayoff x j)) ∧
    (∀ (x : CycleProfile m) (j : CyclePlayer m) (r : ℝ)
      (S : Set (CycleFactor m)), S.Nonempty →
      (∀ y ∈ S, r ≤ cyclePayoff (Function.update x j y) j) →
      ∀ y ∈ matchingHull S, r ≤ cyclePayoff (Function.update x j y) j) ∧
    (¬ ∃ x : CycleProfile m, IsCycleNashOn Set.univ x) ∧
    (∀ active : Set (CyclePlayer m), active ≠ Set.univ →
      ∀ outside : CycleProfile m,
        ∃ x : CycleProfile m, (∀ j ∉ active, x j = outside j) ∧
          IsCycleNashOn active x) ∧
    (∀ active : Finset (CyclePlayer m), active ≠ Finset.univ →
      FullLabelDisk.HasPrinciple (fun _ : active => @toDisk (2 ^ (m + 2)) 2) IsClosed ∧
      FullLabelDisk.HasPrinciple (fun _ : active => @toDisk (2 ^ (m + 2)) 2) IsOpen) ∧
    ((¬ FullLabelDisk.HasPrinciple (fun _ : CyclePlayer m => @toDisk (2 ^ (m + 2)) 2) IsClosed) ∧
      (¬ FullLabelDisk.HasPrinciple (fun _ : CyclePlayer m => @toDisk (2 ^ (m + 2)) 2) IsOpen)) :=
  ⟨continuous_cyclePayoff, fun x j r _ => cyclePayoff_quasiconcave x j r,
    cycle_no_pure_nash m, cycle_proper_restriction_has_nash,
    cycle_proper_full_label_kkm, cycle_full_label_kkm_failure m⟩

#print axioms cycle_game_paper

end

end KKM.FoldedAnnulus
