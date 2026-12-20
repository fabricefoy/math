import EinsteinJetGenericity
import EinsteinStationarySecondJet
import Mathlib.Analysis.Calculus.Implicit

/-! The rank and Hausdorff-dimension steps of the stationary Einstein incidence argument. -/

open Set Filter Metric Module
open scoped NNReal Topology

namespace KKM.EinsteinStationaryIncidence

abbrev Pair := ℝ × ℝ
abbrev Residual := Pair × Pair

open EinsteinJetSurjectivity EinsteinStationarySecondJet

/-- A lift of the stationary quadratic variations controls the zeroth
residual, and vertical quartic variations correct the second residual.
The lower-left block of the differential is unrestricted. -/
theorem rank_four_of_stationary_lifts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] Residual) (horizontal : variations → E)
    (vertical : FourthMetricJet ℝ → E)
    (hHorizontal : ∀ J, J.val.2 = 0 → (L (horizontal J)).1 = (chordResidual J).1)
    (hVertical : ∀ B, SymmetricFourth B → (∀ m n b d, ricciHessian B m n b d = 0) →
      L (vertical B) = (0, secondResidual B)) : Function.Surjective L := by
  rintro ⟨⟨a,b⟩, target⟩
  obtain ⟨J,hJ,hZero⟩ := exists_stationary_zeroth_variation a b
  let correction := target - (L (horizontal J)).2
  let B := quarticLift correction
  have hB := quarticLift_spec correction.1 correction.2
  have hSecond : L (vertical B) = (0, correction) := by
    have hB' : SymmetricFourth B ∧ (∀ m n b d, ricciHessian B m n b d = 0) ∧
        secondResidual B = correction := by simpa only [B, Prod.mk.eta] using hB
    rw [hVertical B hB'.1 hB'.2.1, hB'.2.2]
  refine ⟨horizontal J + vertical B, ?_⟩
  rw [map_add, hSecond]
  apply Prod.ext
  · simpa only [Prod.fst_add, add_zero, hHorizontal J hJ] using hZero
  · simp only [Prod.snd_add, correction]
    abel

section Dimension

variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Near a regular zero, the zero set is contained in a Lipschitz image
of a subset of the kernel of the derivative. -/
theorem local_zero_dimH {F : E → Y} {z : E} {L : E →L[ℝ] Y}
    (hz : F z = 0) (hF : HasStrictFDerivAt F L z) (hL : Function.Surjective L) :
    ∃ V ∈ 𝓝 z, dimH (V ∩ F ⁻¹' {0}) ≤ finrank ℝ ↥(LinearMap.ker L) := by
  have hRange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL
  let chart := hF.implicitToPartialHomeomorph F L hRange
  let param := hF.implicitFunction F L hRange (F z)
  have hp := hF.to_implicitFunction hRange
  obtain ⟨U, hU, hLip⟩ := hp.approximates_deriv_on_nhds (c := 1) (Or.inr one_pos)
  have hcoord : Tendsto (fun x => (chart x).2) (𝓝 z) (𝓝 0) := by
    have h := (chart.continuousAt (hF.mem_implicitToPartialHomeomorph_source hRange)).snd.tendsto
    simpa only [chart, hF.implicitToPartialHomeomorph_self] using h
  have hLeft := hF.eq_implicitFunction hRange
  let V : Set E := {x | (chart x).2 ∈ U ∧ hF.implicitFunction F L hRange (F x) (chart x).2 = x}
  have hUevent : ∀ᶠ x in 𝓝 z, (chart x).2 ∈ U := hcoord hU
  have hV : V ∈ 𝓝 z := hUevent.and hLeft
  have hParamLip : LipschitzOnWith (‖(LinearMap.ker L).subtypeL‖₊ + 1) param U := by
    intro x hx y hy
    exact hLip.lipschitz ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨V, hV, (dimH_mono ?_).trans (hParamLip.dimH_image_le.trans ?_)⟩
  · rintro x ⟨⟨hx, hxx⟩, hzero⟩
    have heq : F x = F z := (mem_singleton_iff.mp hzero).trans hz.symm
    exact ⟨(chart x).2, hx, by simpa only [param, heq] using hxx⟩
  · exact (dimH_mono (subset_univ U)).trans_eq (Real.dimH_univ_eq_finrank _)

/-- A subset of a level set consisting of regular points has the
expected Hausdorff codimension, using countably many local charts. -/
theorem dimH_le_of_regular_zeros (F : E → Y) (Z : Set E)
    (hZero : Z ⊆ F ⁻¹' {0})
    (hRegular : ∀ z ∈ Z, ∃ L : E →L[ℝ] Y, HasStrictFDerivAt F L z ∧ Function.Surjective L) :
    dimH Z ≤ (finrank ℝ E - finrank ℝ Y : ℕ) := by
  classical
  have hLocal (z : E) (hz : z ∈ Z) :
      ∃ V ∈ 𝓝 z, dimH (V ∩ Z) ≤ (finrank ℝ E - finrank ℝ Y : ℕ) := by
    obtain ⟨L, hL, hSurj⟩ := hRegular z hz
    obtain ⟨V, hV, hdim⟩ := local_zero_dimH (mem_singleton_iff.mp (hZero hz)) hL hSurj
    have hRank := LinearMap.finrank_range_add_finrank_ker (L : E →ₗ[ℝ] Y)
    have hRange : LinearMap.range (L : E →ₗ[ℝ] Y) = ⊤ := LinearMap.range_eq_top.mpr hSurj
    rw [hRange, finrank_top] at hRank
    change finrank ℝ Y + finrank ℝ ↥(LinearMap.ker L) = finrank ℝ E at hRank
    have hk : finrank ℝ ↥(LinearMap.ker L) = finrank ℝ E - finrank ℝ Y := by
      rw [← hRank, Nat.add_sub_cancel_left]
    exact ⟨V, hV, (dimH_mono (inter_subset_inter_right V hZero)).trans (hk ▸ hdim)⟩
  choose V hV hDim using hLocal
  let W (z : E) := if hz : z ∈ Z then V z hz ∩ Z else ∅
  have hW (z : E) (hz : z ∈ Z) : W z ∈ 𝓝[Z] z := by
    simpa only [W, dif_pos hz] using inter_mem (nhdsWithin_le_nhds (hV z hz)) self_mem_nhdsWithin
  obtain ⟨T, hTZ, hCount, hCover⟩ := TopologicalSpace.countable_cover_nhdsWithin hW
  letI : Countable T := hCount.to_subtype
  have hCov : Z ⊆ ⋃ z : T, W z := by simpa only [iUnion_subtype] using hCover
  refine (dimH_mono hCov).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun z => by simpa only [W, dif_pos (hTZ z.2)] using hDim z (hTZ z.2)

end Dimension

abbrev TestCoordinates := Fin 3 → ℝ

/-- The rank-four incidence conclusion in local coordinates. The
parameter space is compact; each chart uses three real coordinates
and two transverse components for each of the two Jacobi tests. -/
theorem open_dense_good_of_rank_four {E S Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace S] [CompactSpace S] [TopologicalSpace Y] [T2Space Y] [Zero Y]
    (residual : E × S → Y) (hContinuous : Continuous residual)
    (param : ℕ → TestCoordinates → S) (U : ℕ → Set TestCoordinates)
    (hCover : ∀ s : S, ∃ n t, t ∈ U n ∧ param n t = s)
    (F : ℕ → E × TestCoordinates → Residual)
    (hZero : ∀ n x t, t ∈ U n → residual (x, param n t) = 0 → F n (x,t) = 0)
    (hRank : ∀ n x t, t ∈ U n → residual (x, param n t) = 0 →
      ∃ L : (E × TestCoordinates) →L[ℝ] Residual,
        HasStrictFDerivAt (F n) L (x,t) ∧ Function.Surjective L)
    (hDim : 0 < finrank ℝ E) :
    let bad := {x | ∃ s, residual (x,s) = 0}
    dimH bad ≤ (finrank ℝ E - 1 : ℕ) ∧
      IsOpen {x | ∀ s, residual (x,s) ≠ 0} ∧ Dense {x | ∀ s, residual (x,s) ≠ 0} := by
  let bad := {x | ∃ s, residual (x,s) = 0}
  let Z (n : ℕ) : Set (E × TestCoordinates) :=
    {z | z.2 ∈ U n ∧ residual (z.1, param n z.2) = 0}
  have hZ (n : ℕ) : dimH (Prod.fst '' Z n) ≤ (finrank ℝ E - 1 : ℕ) := by
    refine (LipschitzWith.prod_fst.dimH_image_le (Z n)).trans ?_
    have h := dimH_le_of_regular_zeros (F n) (Z n)
      (fun _ hz => hZero n _ _ hz.1 hz.2) (fun _ hz => hRank n _ _ hz.1 hz.2)
    have hDimEq : finrank ℝ (E × TestCoordinates) - finrank ℝ Residual = finrank ℝ E - 1 := by
      simp [Module.finrank_prod, TestCoordinates, Residual, Pair]
    rw [hDimEq] at h
    exact h
  have hProject : bad ⊆ ⋃ n, Prod.fst '' Z n := by
    rintro x ⟨s,hs⟩
    obtain ⟨n,t,ht,rfl⟩ := hCover s
    exact mem_iUnion.mpr ⟨n,(x,t),⟨ht,hs⟩,rfl⟩
  have hBound : dimH bad ≤ (finrank ℝ E - 1 : ℕ) := by
    apply (dimH_mono hProject).trans
    rw [dimH_iUnion]
    exact iSup_le hZ
  have hClosed : IsClosed bad := by
    have hEq : bad = Prod.fst '' {p : E × S | residual p = 0} := by
      ext x
      constructor
      · rintro ⟨s,hs⟩
        exact ⟨(x,s),hs,rfl⟩
      · rintro ⟨⟨x,s⟩,hs,rfl⟩
        exact ⟨s,hs⟩
    rw [hEq]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hContinuous continuous_const)
  have hGood : {x | ∀ s, residual (x,s) ≠ 0} = badᶜ := by
    ext x
    simp [bad]
  change dimH bad ≤ _ ∧ _
  rw [hGood]
  refine ⟨hBound, hClosed.isOpen_compl, dense_compl_of_dimH_lt_finrank (hBound.trans_lt ?_)⟩
  exact_mod_cast Nat.sub_lt hDim Nat.one_pos

/-- The same conclusion with rank supplied by the two checked stationary
Jacobi variations. The chart hypothesis only identifies the derivatives
on the lifted directions. -/
theorem open_dense_good_of_stationary_lifts {E S Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace S] [CompactSpace S] [TopologicalSpace Y] [T2Space Y] [Zero Y]
    (residual : E × S → Y) (hContinuous : Continuous residual)
    (param : ℕ → TestCoordinates → S) (U : ℕ → Set TestCoordinates)
    (hCover : ∀ s : S, ∃ n t, t ∈ U n ∧ param n t = s)
    (F : ℕ → E × TestCoordinates → Residual)
    (hZero : ∀ n x t, t ∈ U n → residual (x, param n t) = 0 → F n (x,t) = 0)
    (hLifts : ∀ n x t, t ∈ U n → residual (x, param n t) = 0 →
      ∃ (L : (E × TestCoordinates) →L[ℝ] Residual) (horizontal : variations → E)
        (vertical : FourthMetricJet ℝ → E),
        HasStrictFDerivAt (F n) L (x,t) ∧
        (∀ J, J.val.2 = 0 → (L (horizontal J, 0)).1 = (chordResidual J).1) ∧
        (∀ B, SymmetricFourth B → (∀ m n b d, ricciHessian B m n b d = 0) →
          L (vertical B, 0) = (0, secondResidual B)))
    (hDim : 0 < finrank ℝ E) :
    let bad := {x | ∃ s, residual (x,s) = 0}
    dimH bad ≤ (finrank ℝ E - 1 : ℕ) ∧
      IsOpen {x | ∀ s, residual (x,s) ≠ 0} ∧ Dense {x | ∀ s, residual (x,s) ≠ 0} := by
  apply open_dense_good_of_rank_four residual hContinuous param U hCover F hZero _ hDim
  intro n x t ht hbad
  obtain ⟨L, horizontal, vertical, hD, hH, hV⟩ := hLifts n x t ht hbad
  let jetDerivative := L.toLinearMap.comp (LinearMap.inl ℝ E TestCoordinates)
  have hp : Function.Surjective jetDerivative := rank_four_of_stationary_lifts jetDerivative horizontal vertical hH hV
  refine ⟨L, hD, fun y => ?_⟩
  obtain ⟨v, hv⟩ := hp y
  exact ⟨(v,0), hv⟩

end KKM.EinsteinStationaryIncidence
