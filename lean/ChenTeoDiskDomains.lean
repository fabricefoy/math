import ChenTeoDiskCoordinates

open Set Filter
open scoped Topology ContDiff
open ChenTeo.CollapsedOrbit
namespace ChenTeo.DiskGluing
noncomputable section

def xOverlap : Set (ℂ × ℂ) :=
  {p | p.1 ≠ 0 ∧ ‖p.1‖^2 < widthX ∧ ‖p.2‖^2 < widthY}
def yOverlap : Set (ℂ × ℂ) :=
  {p | p.2 ≠ 0 ∧ ‖p.1‖^2 < widthX ∧ ‖p.2‖^2 < widthY}
def xyOverlap : Set (ℂ × ℂ) := xOverlap ∩ yOverlap

theorem unitInv_norm {z : ℂ} (hz : z ≠ 0) : ‖unitInv z‖ = 1 := by
  simp [unitInv, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), norm_ne_zero_iff.mpr hz]

theorem flip_bounds {d : ℝ} {z : ℂ} (hz : z ≠ 0) (hd : ‖z‖^2 < d) :
    flip d z ≠ 0 ∧ ‖flip d z‖^2 < d := by
  refine ⟨flip_ne_zero hz hd, ?_⟩
  rw [flip_norm hz, Real.sq_sqrt (sub_nonneg.mpr hd.le)]
  have := sq_pos_of_pos (norm_pos_iff.mpr hz)
  linarith

theorem leftRight_maps : MapsTo leftRight xOverlap xOverlap := by
  intro p hp
  obtain ⟨hn,hx,hy⟩ := hp
  obtain ⟨hf,hd⟩ := flip_bounds hn hx
  exact ⟨hf, hd, by simpa [leftRight, norm_mul, unit_norm hn] using hy⟩

theorem rightLeft_maps : MapsTo rightLeft xOverlap xOverlap := by
  intro p hp
  obtain ⟨hn,hx,hy⟩ := hp
  obtain ⟨hf,hd⟩ := flip_bounds hn hx
  exact ⟨hf, hd, by simpa [rightLeft, norm_mul, unitInv_norm hn] using hy⟩

theorem rightUpper_maps : MapsTo rightUpper yOverlap yOverlap := by
  intro p hp
  obtain ⟨hn,hx,hy⟩ := hp
  obtain ⟨hf,hd⟩ := flip_bounds hn hy
  exact ⟨hf, by simpa [rightUpper, norm_mul, unitInv_norm hn] using hx, hd⟩

theorem upperRight_maps : MapsTo upperRight yOverlap yOverlap := by
  intro p hp
  obtain ⟨hn,hx,hy⟩ := hp
  obtain ⟨hf,hd⟩ := flip_bounds hn hy
  exact ⟨hf, by simpa [upperRight, norm_mul, unit_norm hn] using hx, hd⟩

theorem leftRight_y_nonzero {p : ℂ × ℂ} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0) :
    (leftRight p).2 ≠ 0 :=
  mul_ne_zero (norm_ne_zero_iff.mp (by rw [unit_norm hx]; norm_num)) hy

theorem upperRight_x_nonzero {p : ℂ × ℂ} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0) :
    (upperRight p).1 ≠ 0 :=
  mul_ne_zero (norm_ne_zero_iff.mp (by rw [unit_norm hy]; norm_num)) hx

theorem leftUpper_analytic {p : ℂ × ℂ} (hp : p ∈ xyOverlap) :
    AnalyticAt ℝ leftUpper p := by
  obtain ⟨⟨hx,hX,hY⟩,⟨hy,_,_⟩⟩ := hp
  have hY' : ‖(leftRight p).2‖^2 < widthY := by
    simpa [leftRight, norm_mul, unit_norm hx] using hY
  exact (analytic_rightUpper (leftRight_y_nonzero hx hy) hY').comp
    (analytic_leftRight hx hX)

theorem upperLeft_analytic {p : ℂ × ℂ} (hp : p ∈ xyOverlap) :
    AnalyticAt ℝ upperLeft p := by
  obtain ⟨⟨hx,hX,hY⟩,⟨hy,_,_⟩⟩ := hp
  have hX' : ‖(upperRight p).1‖^2 < widthX := by
    simpa [upperRight, norm_mul, unit_norm hy] using hX
  exact (analytic_rightLeft (upperRight_x_nonzero hx hy) hX').comp
    (analytic_upperRight hy hY)

theorem xOverlap_open : IsOpen xOverlap :=
  ((isOpen_ne.preimage continuous_fst).inter
    ((isOpen_lt (continuous_norm.comp continuous_fst |>.pow 2) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd |>.pow 2) continuous_const)))

theorem yOverlap_open : IsOpen yOverlap :=
  ((isOpen_ne.preimage continuous_snd).inter
    ((isOpen_lt (continuous_norm.comp continuous_fst |>.pow 2) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd |>.pow 2) continuous_const)))

theorem xyOverlap_open : IsOpen xyOverlap := xOverlap_open.inter yOverlap_open

#print axioms leftRight_maps
#print axioms rightUpper_maps
#print axioms leftUpper_analytic
#print axioms upperLeft_analytic
end
end ChenTeo.DiskGluing
