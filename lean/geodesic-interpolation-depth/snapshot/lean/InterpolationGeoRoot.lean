import InterpolationGeoSweep

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open KKM.InterpolationTreeClipping KKM.InterpolationTreeClipping.Oracle
open ReplayFlow JoinInstruction
open scoped unitInterval
variable {N : ℕ} {L : Finset (Fin N)}

namespace Tape
variable {M : Type} [MetricSpace M] {D : Tape N L} {g : Interpolation M} {z : Fin N → M}

variable {out : Fin N} {w : Fin N → ℝ}

theorem Balance.test (h : D.Balance out w) (f : Fin N → ℝ) :
    (∑ i, w i*f i) = f out + ∑ j : L, w j.val*D.mean f j := by
  conv_lhs => arg 2; ext i; rw [h i,add_mul]
  rw [sum_add_distrib]
  simp only [sum_mul,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [kernel,mean,Program.mix,mul_add,add_mul,mul_assoc,←mul_sum]
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,if_pos (mem_univ _),if_pos (mem_univ _)]

theorem Balance.bill (h : D.Balance out w) (f : Fin N → ℝ) :
    (∑ i : L, w i.val*(D.mean f i-f i.val)) = (∑ i ∈ Lᶜ, w i*f i) - f out := by
  have hh := h.test f
  rw [← sum_add_sum_compl L, sum_subtype L (fun _ => Iff.rfl)] at hh
  simp only [mul_sub,sum_sub_distrib]
  linarith

theorem Balance.terminal (h : D.Balance out w) : ∑ i ∈ Lᶜ, w i = 1 := by
  have hh := h.bill (fun _ => 1)
  simp [mean,Program.mix] at hh
  linarith

theorem Balance.compare (h : D.Balance out w) (hw : ∀ i, 0 ≤ w i)
    (f : Fin N → ℝ) (fee : ↥L → ℝ) (B : ℝ) (base : ∀ i ∉ L, f i ≤ B)
    (hi : ∀ j, f j.val ≤ D.mean f j + fee j) :
    f out ≤ B + ∑ j : L, w j.val*fee j := by
  have hh := h.bill f
  have ht : (∑ i ∈ Lᶜ, w i*f i) ≤ B := by
    conv_rhs => rw [← one_mul B,← h.terminal, sum_mul]
    exact sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (base v (mem_compl.mp hv)) (hw _))
  have hf := sum_le_sum (s := univ) (fun j (_ : j ∈ univ) =>
    mul_le_mul_of_nonneg_left (show f (j:↥L).val-D.mean f j ≤ fee j by linarith [hi j]) (hw j.val))
  simp only [mul_sub,sum_sub_distrib] at hf hh
  linarith only [ht,hf,hh]

theorem Balance.energy (h : D.Balance out w) (hw : ∀ i, 0 ≤ w i)
    (hc : LowerSquareComparison g) (hz : D.Realizes g z)
    (o : M) {B : ℝ} (hb : ∀ i, dist (z i) o ≤ B) :
    (∑ j : L, w j.val * D.tau j * D.chord z j^2) + dist (z out) o ^ 2 ≤ B^2 := by
  let f := fun i => dist (z i) o ^ 2
  have hcost (i : ↥L) : D.tau i * D.chord z i^2 ≤ D.mean f i - f i.val := by
    dsimp [f,mean,Program.mix]
    rw [hz i]
    exact hc o _ _ _
  have he := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hcost j) (hw j.val)
  rw [h.bill f] at he
  have hterm : (∑ i ∈ Lᶜ, w i*f i) ≤ B^2 := by
    conv_rhs => rw [← one_mul (B^2),← h.terminal, sum_mul]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (hb v) 2) (hw _)
  rw [add_comm,← le_sub_iff_add_le']
  simp only [mul_assoc]
  exact he.trans (sub_le_sub hterm le_rfl)

/-- Start the expansion at the queried vertex, including a single generator. -/
theorem reroot (D : Tape N L) (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (hz : D.Realizes g z) (o : M) {B : ℝ} (hb : ∀ v, dist (z v) o ≤ B)
    (f : Fin N → ℝ) (seed : ∀ i ∉ L, f i = 0)
    {K : ℝ} (hk : 0 ≤ K)
    (localFee : ∀ i, f i.val ≤ D.mean f i + K*(D.tau i * D.chord z i^2)) (v : Fin N) :
    f v ≤ K*B^2 := by
  obtain ⟨w,hw,h,_⟩ := D.expand hc hs hz v o hb
  have he := h.energy hw hc hz o hb
  apply (h.compare hw f _ 0 (fun i hi => (seed i hi).le) localFee).trans
  rw [zero_add]
  calc
    _ = K * ∑ i : L, w i.val*D.tau i * D.chord z i^2 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [he,sq_nonneg (dist (z v) o)]) hk

end Tape
end Witness
end Excursion
