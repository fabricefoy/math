import InterpolationGeoPrimitive
import InterpolationGeoCosine

open scoped Classical
open Real Filter
open scoped Topology
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open Set MeasureTheory
open scoped Interval
local notation "I₀" => Set.Icc (0:ℝ) 1

open KKM KKM.OscillatoryMetric KKM.OscillatoryCollarSplit KKM.OscillatorySplitMinimization
open KKM.CoordinateMetricJet KKM.ShortGeodesicChart KKM.GaussLemma KKM.NormalChartLength KKM.AmbientChartDistance
open KKM.OscillatoryChordHeight KKM.ClippedChordHeight
open private eq_at_zero_of_deriv_zero from GaussLemma
open private conn from OscillatoryChordHeight
open private unitMetric metric_vertical form from OscillatoryCollarSplit
open private sumSq verticalSum from OscillatorySplitMinimization

variable {a δ ell : ℝ} {q v : ℝ → X}
private abbrev J := Set.Icc (0:ℝ) 1

namespace ArcData
variable (H : ArcData a δ ell q v)
include H


omit H in
lemma tilt (t l r x : ℝ) (ht : t ∈ J)
    (h : |x-Program.mix t l r| ≤ 20*((1-t)*t)*ell^2)
    {δ : ℝ} (hd : 0 < δ) :
    |x/δ-Program.mix t (l/δ) (r/δ)| ≤ 32*δ*((1-t)*t)*(ell/δ)^2 := by
  rw [show x/δ-Program.mix t (l/δ) (r/δ) = (x-Program.mix t l r)/δ by unfold Program.mix; ring,
    abs_div,abs_of_pos hd]
  apply (div_le_div_of_nonneg_right h hd.le).trans
  have hk := mul_nonneg (sub_nonneg.mpr ht.2) ht.1
  have he : 32*δ*((1-t)*t)*(ell/δ)^2 = 32*((1-t)*t)*ell^2/δ := by field_simp; ring
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg hk (sq_nonneg ell)]) hd.le

lemma center (z) (hz : z ∈ J) :
    |q z 0/δ-Program.mix z (q 0 0/δ) (q 1 0/δ)| ≤ 32*δ*((1-z)*z)*(ell/δ)^2 :=
  tilt z _ _ _ hz (H.accel_interpolation 0 (.inl rfl) z hz).1 H.period

end ArcData
open ArcData

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G} {l : ↥live → ℝ}

/-- Gates carry chart curves and velocities, with physical speed equal to
the metric distance. The parent labels fix the orientation. -/
structure Segments (R : Program N live G) (a : ℝ) (l : ↥live → ℝ) where
  point : Fin N → X
  base : ∀ i, R.coord i = fun b => if b then point i 1 else point i 0
  top : ∀ i, R.height i = point i 2
  q : ↥live → ℝ → X
  v : ↥live → ℝ → X
  arc : ∀ g, ArcData a R.unit (R.unit*l g) (q g) (v g)
  left : ∀ g, q g 0 = point (R.parent g false)
  right : ∀ g, q g 1 = point (R.parent g true)
  gate : ∀ g, q g (R.frac g) = point g.val

namespace Segments
open Program
variable (S : Segments R a l)
include S

lemma link (g : ↥live) :
    R.X (R.parent g false) = S.q g 0 0/R.unit ∧
    R.X (R.parent g true) = S.q g 1 0/R.unit ∧
    R.X g.val = S.q g (R.frac g) 0/R.unit ∧
    R.dy g = (S.q g 1 1-S.q g 0 1)/R.unit := by
  simp [Program.X, Program.dy,Program.Y,S.base,S.left,S.right,S.gate,sub_div]

lemma speed (g : ↥live) : |R.dx g| ≤ 2*l g := by
  obtain ⟨h0,h1,_⟩ := S.link g
  rw [Program.dx,h0,h1,← sub_div,abs_div,abs_of_pos R.hu,div_le_iff₀ R.hu]
  have h := (S.arc g).endpoint_speed 0 (.inl rfl) 1 ⟨zero_le_one,le_rfl⟩ 0 ⟨le_rfl,zero_le_one⟩
  simpa only [sub_zero,abs_one,mul_one,one_mul,mul_left_comm,mul_comm,mul_assoc] using h

lemma center (g : ↥live) :
    |R.X g.val-Program.mix (R.frac g) (R.X (R.parent g false)) (R.X (R.parent g true))| ≤
      32*R.unit*R.variance g*l g^2 := by
  obtain ⟨h0,h1,h2,_⟩ := S.link g
  rw [h0,h1,h2]
  simpa only [mul_div_cancel_left₀ _ R.hu.ne',Program.variance] using
    (S.arc g).center (R.frac g) ⟨R.lo _,R.hi _⟩

lemma exists_chord (g : ↥live) : Nonempty (R.Chord a l g) := by
  let H := S.arc g
  obtain ⟨Z,p,hZ,hp⟩ := H.primitive_eq
  let Y := fun z => S.q g z 1^2
  obtain ⟨hY,hsh⟩ := H.fraction (R.frac g) ⟨R.lo _,R.hi _⟩
  obtain ⟨h0,h1,_,h2⟩ := S.link g
  have hd := R.hu
  constructor
  refine ⟨mass Y (R.frac g)/mass Y 1,Z,fun z => S.q g z 0/R.unit,
    fun z => S.v g z 1/R.unit,?_,?_,?_,?_,?_,hZ,hsh,p*mass Y 1,?_,?_⟩
  · intro z hz
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [(H.controls z hz).2.1]
  · intro z hz w hw
    rw [← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [H.endpoint_speed 0 (.inl rfl) z hz w hw]
  · intro z hz w hw
    rw [← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    have h := H.base_acc 1 (.inr rfl) z hz w hw
    apply h.trans
    have hu := (S.arc g).short
    nlinarith only [mul_le_mul_of_nonneg_right hu
      (mul_nonneg (mul_nonneg hd.le (sq_nonneg (l g))) (abs_nonneg (z-w)))]
  · intro z hz
    have h := H.accel_interpolation 0 (.inl rfl) z hz
    rw [h0,h1,← show Program.mix z (S.q g 0 0) (S.q g 1 0) / R.unit =
      Program.mix z (S.q g 0 0/R.unit) (S.q g 1 0/R.unit) by
        unfold Program.mix; ring,←sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    have ht : (1-z)*z ≤ 1/4 := by nlinarith [sq_nonneg (z-1/2)]
    linarith only [h.1,mul_le_mul_of_nonneg_right ht (sq_nonneg (R.unit*l g)),
      sq_nonneg (R.unit*l g)]
  · intro z hz
    rw [h2,←sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [(H.accel_interpolation 1 (.inr rfl) z hz).2]
  · simpa only [adjusted,corrected,Program.X,S.top,S.base,S.left,S.right,if_false,
      Bool.false_eq_true,Y] using hp 1 ⟨zero_le_one,le_rfl⟩
  · rw [show mass Y (R.frac g)/mass Y 1*(p*mass Y 1) = p*mass Y (R.frac g) by
      have hh : 0 < mass Y 1 := hY
      field_simp; ring]
    simpa only [adjusted,corrected,Program.X,S.top,S.base,S.left,S.gate,if_false,
      Bool.false_eq_true,Y] using hp (R.frac g) ⟨R.lo _,R.hi _⟩

end Segments
end Witness
end Excursion
