import InterpolationCapScale
import InterpolationHeatPotential

open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

/-- Constants chosen once for the metric family. C is the chord cutoff. -/
structure Fixed (fan : ℝ) where
  hf : 0 < fan
  h : ℝ
  u : ℝ
  C : ℝ
  θ : ℝ
  v : ℝ
  E : ℝ
  geo : ℝ
  hh : 0 < h
  hi : h ≤ fan/8
  hu : 0 < u
  hu' : u ≤ 1
  hc : 1+(600:ℝ)^2/u ≤ C
  target : 64*(5*u) ≤ h
  hθ : 0 < θ
  hθ' : θ ≤ 1/4
  angle : θ*(1+4*600^2) ≤ h/16
  fee : 4 ≤ E
  discard : θ⁻¹*(1+E)*(5*u) ≤ h/32
  hv : 0 < v
  transverse : 4096*(θ⁻¹)^2*(1+4*600^2)*v ≤ h^2
  hg : 1 ≤ geo
  init : 128*(1+670) ≤ fan*geo
  big : 8 ≤ fan*geo^2
  chord : 1600*(1+C)*600^2 ≤ fan*geo

variable {fan A : ℝ}

namespace Fixed

theorem exists_fixed (hf : 0 < fan) : Nonempty (Fixed fan) := by
  let h := min 1 (fan/8)
  have hh : 0 < h := by unfold h; positivity
  let θ := min (1/4) (h/16/(1+4*600^2))
  have ht : 0 < θ := by unfold θ; positivity
  let E := 1000*(1+(min 1 (fan/16))⁻¹+h⁻¹)
  have he : 4 ≤ E := by
    have hh' : 0 < min 1 (fan/16) := by positivity
    unfold E
    linarith only [inv_pos.mpr hh',inv_pos.mpr hh]
  have hE : 0 < E := by linarith
  let u := min 1 (min (h/320) ((h/32)/(θ⁻¹*(1+E)*5)))
  have hu : 0 < u := by unfold u; positivity
  let C := 1+600^2/u
  let v := min 1 (h^2/(4096*(θ⁻¹)^2*(1+4*600^2)))
  let geo := 1+(128*(1+670)+8+1600*(1+C)*600^2)/fan
  have hC : 0 < C := by unfold C; positivity
  have hg : 1 ≤ geo := le_add_of_nonneg_right (by positivity)
  have h0 : fan*geo = fan + (128*(1+670)+8+1600*(1+C)*600^2) := by
    unfold geo; field_simp
  refine ⟨⟨hf,h,u,C,θ,v,E,geo,hh,min_le_right ..,hu,min_le_left ..,le_rfl,?_,ht,
    min_le_left ..,?_,he,?_,?_,?_,hg,?_,?_,?_⟩⟩
  · have v₁ : u ≤ h/320 := le_trans (min_le_right ..) (min_le_left ..)
    linarith only [v₁]
  · exact (le_div_iff₀ (by norm_num : (0:ℝ)<1+4*600^2)).mp (min_le_right _ _)
  · rw [←mul_assoc, mul_comm]
    have h₁ : u ≤ (h/32)/(θ⁻¹*(1+E)*5) := le_trans (min_le_right ..) (min_le_right ..)
    linarith only [(le_div_iff₀ (by positivity)).mp h₁]
  · unfold v; positivity
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · linarith only [h0,hf,hC]
  · have h₂ : geo ≤ geo^2 := by nlinarith
    linarith only [h0,hf,hC,mul_le_mul_of_nonneg_left h₂ hf.le]
  · linarith only [h0,hf]

variable (X : Fixed fan)

def charge (A : ℝ) := allowance fan 600 X.C X.u A
def coin (A : ℝ) := probFloor X.u 600 (600^2) A
def weight (A : ℝ) := min 1 (4*X.u/(X.C*A))

lemma cap : 0 < X.C := by
  have := X.hu
  exact lt_of_lt_of_le (by positivity) X.hc
lemma initial : 0 < launchFloor fan X.C := by
  have := X.hf
  have := X.cap
  unfold launchFloor loadFloor; positivity

lemma valid (ha : 1 ≤ A) : 1 ≤ X.charge A ∧ 0 < X.coin A ∧ 0 < X.weight A := by
  have hu := X.hu
  have hp : 0 < A := by linarith
  have hc := X.cap
  have hf := X.hf
  refine ⟨?_,by unfold coin probFloor; positivity,by unfold weight; positivity⟩
  have hw := X.initial
  have hl : launchFloor fan X.C ≤ 1 := min_le_left _ _
  have h₁ := margin_le hu (by norm_num : (1:ℝ) ≤ 600) hp
  have h₂ := margin_pos hu (by norm_num : (1:ℝ) ≤ 600) hp
  have h₃ : 1 ≤ room 600 X.C := by
    unfold room buffer
    linarith
  unfold charge allowance
  rw [le_div_iff₀ (by positivity)]
  have ha' := mul_le_mul hl (pow_le_one₀ (n:=2) h₂.le h₁) (sq_nonneg _) zero_le_one
  have hc₂ : 1 ≤ room 600 X.C^2 := one_le_pow₀ h₃
  linarith only [ha',hc₂]

end Fixed

end Excursion.Uniform
