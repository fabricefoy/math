import ChenTeoDiskDomains

open Set Filter
open scoped Topology ContDiff
open ChenTeo.CollapsedOrbit
namespace ChenTeo.DiskGluing
noncomputable section
set_option maxHeartbeats 2000000

def diskWindow : Set (ℂ × ℂ) :=
  {p | ‖p.1‖^2 < widthX ∧ ‖p.2‖^2 < widthY}

def cartOfPolar (p : PolarPair) : ℂ × ℂ :=
  (diskPoint (p.1.1 : ℝ) p.1.2, diskPoint (p.2.1 : ℝ) p.2.2)

def polarOfCart (p : ℂ × ℂ) : PolarPair :=
  ((⟨‖p.1‖, norm_nonneg _⟩, Circle.exp p.1.arg),
   (⟨‖p.2‖, norm_nonneg _⟩, Circle.exp p.2.arg))

theorem cartOfPolar_polarOfCart (p : ℂ × ℂ) : cartOfPolar (polarOfCart p) = p := by
  apply Prod.ext <;> change (↑‖_‖ : ℂ) * ↑(Circle.exp _) = _ <;>
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

theorem polarOfCart_mem {p : ℂ × ℂ} (hp : p ∈ diskWindow) :
    polarOfCart p ∈ polarWindow := hp

theorem diskRead_eq_cart (c : Cell) (p : CutOrbit) :
    diskRead c p = cartOfPolar (polarRead c p) := rfl

theorem diskRead_norm (c : Cell) (p : CutOrbit) :
    ‖(diskRead c p).1‖^2 = rx c p ∧ ‖(diskRead c p).2‖^2 = ry c p := by
  rw [diskRead_eq_cart]
  change ‖diskPoint (Real.sqrt (rx c p)) _‖^2 = _ ∧
    ‖diskPoint (Real.sqrt (ry c p)) _‖^2 = _
  rw [norm_diskPoint (Real.sqrt_nonneg _) _, norm_diskPoint (Real.sqrt_nonneg _) _,
    Real.sq_sqrt (rx_nonneg _ _), Real.sq_sqrt (ry_nonneg _ _)]
  exact ⟨rfl,rfl⟩

theorem diskRead_mem {c : Cell} {p : CutOrbit} (hp : p ∈ CellPreimage c) :
    diskRead c p ∈ diskWindow := by
  change ‖(diskRead c p).1‖^2 < widthX ∧ ‖(diskRead c p).2‖^2 < widthY
  rw [(diskRead_norm c p).1, (diskRead_norm c p).2]
  exact hp

theorem diskRead_surj (c : Cell) (p : ℂ × ℂ) (hp : p ∈ diskWindow) :
    ∃ q : CutOrbit, q ∈ CellPreimage c ∧ diskRead c q = p := by
  let t : polarWindow := ⟨polarOfCart p, polarOfCart_mem hp⟩
  let q := (polarCell c).symm t
  refine ⟨q.val, q.property, ?_⟩
  rw [diskRead_eq_cart]
  change cartOfPolar (((polarCell c) q).val) = p
  rw [show (polarCell c) q = t from (polarCell c).apply_symm_apply t]
  exact cartOfPolar_polarOfCart p

theorem first_nonzero_iff (c : Cell) (p : CutOrbit) :
    (diskRead c p).1 ≠ 0 ↔ 0 < rx c p := by
  rw [← (diskRead_norm c p).1]
  exact ⟨fun h => sq_pos_of_pos (norm_pos_iff.mpr h),
    fun h hz => by simpa [hz] using h⟩

theorem second_nonzero_iff (c : Cell) (p : CutOrbit) :
    (diskRead c p).2 ≠ 0 ↔ 0 < ry c p := by
  rw [← (diskRead_norm c p).2]
  exact ⟨fun h => sq_pos_of_pos (norm_pos_iff.mpr h),
    fun h hz => by simpa [hz] using h⟩

theorem leftRight_overlap_iff {p : CutOrbit} (hp : p ∈ CellPreimage .lowerLeft) :
    diskRead .lowerLeft p ∈ xOverlap ↔ p ∈ CellPreimage .lowerRight := by
  have hw := diskRead_mem hp
  change (diskRead .lowerLeft p).1 ≠ 0 ∧ _ ↔ _
  rw [first_nonzero_iff]
  change (0 < rx .lowerLeft p ∧ _ ∧ _) ↔
    (rx .lowerRight p < widthX ∧ ry .lowerRight p < widthY)
  rw [rx_right, ry_right]
  have hx := rx_nonneg .lowerLeft p
  constructor
  · rintro ⟨h,_,_⟩
    exact ⟨by linarith, hp.2⟩
  · intro h
    exact ⟨by linarith [h.1], hw⟩

theorem rightUpper_overlap_iff {p : CutOrbit} (hp : p ∈ CellPreimage .lowerRight) :
    diskRead .lowerRight p ∈ yOverlap ↔ p ∈ CellPreimage .upperRight := by
  have hw := diskRead_mem hp
  change (diskRead .lowerRight p).2 ≠ 0 ∧ _ ↔ _
  rw [second_nonzero_iff]
  change (0 < ry .lowerRight p ∧ _ ∧ _) ↔
    (rx .upperRight p < widthX ∧ ry .upperRight p < widthY)
  rw [rx_upper, ry_upper]
  constructor
  · rintro ⟨h,_,_⟩
    exact ⟨hp.1, by linarith⟩
  · intro h
    exact ⟨by linarith [h.2], hw⟩

theorem rightLeft_overlap_iff {p : CutOrbit} (hp : p ∈ CellPreimage .lowerRight) :
    diskRead .lowerRight p ∈ xOverlap ↔ p ∈ CellPreimage .lowerLeft := by
  change (diskRead .lowerRight p).1 ≠ 0 ∧ _ ↔ _
  rw [first_nonzero_iff]
  rw [(diskRead_norm .lowerRight p).1, (diskRead_norm .lowerRight p).2]
  change (0 < rx .lowerRight p ∧ rx .lowerRight p < widthX ∧ ry .lowerRight p < widthY) ↔
    (rx .lowerLeft p < widthX ∧ ry .lowerLeft p < widthY)
  rw [rx_right, ry_right]
  constructor
  · rintro ⟨h,_,_⟩
    exact ⟨by linarith, hp.2⟩
  · intro h
    exact ⟨by linarith [h.1], by simpa only [rx_right, ry_right] using
      (show rx .lowerRight p < widthX ∧ ry .lowerRight p < widthY from hp)⟩

theorem upperRight_overlap_iff {p : CutOrbit} (hp : p ∈ CellPreimage .upperRight) :
    diskRead .upperRight p ∈ yOverlap ↔ p ∈ CellPreimage .lowerRight := by
  have hw := diskRead_mem hp
  change (diskRead .upperRight p).2 ≠ 0 ∧ _ ↔ _
  rw [second_nonzero_iff]
  change (0 < ry .upperRight p ∧ _ ∧ _) ↔
    (rx .lowerRight p < widthX ∧ ry .lowerRight p < widthY)
  rw [ry_upper]
  constructor
  · rintro ⟨h,_,_⟩
    exact ⟨hp.1, by linarith⟩
  · intro h
    exact ⟨by linarith [h.2], hw⟩

theorem leftUpper_overlap_iff {p : CutOrbit} (hp : p ∈ CellPreimage .lowerLeft) :
    diskRead .lowerLeft p ∈ xyOverlap ↔ p ∈ CellPreimage .upperRight := by
  have hh : rx .lowerLeft p < widthX ∧ ry .lowerLeft p < widthY := hp
  simp only [xyOverlap, xOverlap, yOverlap, mem_inter_iff, mem_setOf_eq,
    first_nonzero_iff, second_nonzero_iff, (diskRead_norm _ _).1,
    (diskRead_norm _ _).2]
  change ((_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _)) ↔
    rx .upperRight p < widthX ∧ ry .upperRight p < widthY
  rw [rx_upper, rx_right, ry_upper, ry_right]
  constructor
  · rintro ⟨⟨hx,_,_⟩,hy,_,_⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨by linarith, hh⟩, by linarith, hh⟩

theorem upperLeft_overlap_iff {p : CutOrbit} (hp : p ∈ CellPreimage .upperRight) :
    diskRead .upperRight p ∈ xyOverlap ↔ p ∈ CellPreimage .lowerLeft := by
  have hh : rx .upperRight p < widthX ∧ ry .upperRight p < widthY := hp
  simp only [xyOverlap, xOverlap, yOverlap, mem_inter_iff, mem_setOf_eq,
    first_nonzero_iff, second_nonzero_iff, (diskRead_norm _ _).1,
    (diskRead_norm _ _).2]
  change ((_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _)) ↔
    rx .lowerLeft p < widthX ∧ ry .lowerLeft p < widthY
  rw [rx_upper, rx_right, ry_upper, ry_right] at hh ⊢
  constructor
  · rintro ⟨⟨hx,_,_⟩,hy,_,_⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨by linarith, hh⟩, by linarith, hh⟩

theorem leftRight_analyticOn : AnalyticOnNhd ℝ leftRight xOverlap :=
  fun _ hp => analytic_leftRight hp.1 hp.2.1

theorem rightLeft_analyticOn : AnalyticOnNhd ℝ rightLeft xOverlap :=
  fun _ hp => analytic_rightLeft hp.1 hp.2.1

theorem rightUpper_analyticOn : AnalyticOnNhd ℝ rightUpper yOverlap :=
  fun _ hp => analytic_rightUpper hp.1 hp.2.2

theorem upperRight_analyticOn : AnalyticOnNhd ℝ upperRight yOverlap :=
  fun _ hp => analytic_upperRight hp.1 hp.2.2

theorem leftUpper_analyticOn : AnalyticOnNhd ℝ leftUpper xyOverlap :=
  fun _ hp => leftUpper_analytic hp

theorem upperLeft_analyticOn : AnalyticOnNhd ℝ upperLeft xyOverlap :=
  fun _ hp => upperLeft_analytic hp

#print axioms diskRead_surj
#print axioms leftRight_overlap_iff
#print axioms rightUpper_overlap_iff
#print axioms rightLeft_overlap_iff
#print axioms upperRight_overlap_iff
#print axioms leftUpper_analyticOn
#print axioms upperLeft_analyticOn
end
end ChenTeo.DiskGluing
