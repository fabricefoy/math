import InterpolationUniformBlocks
open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

variable {fan A : ℝ}
namespace Plan
variable {X : Fixed fan} (D : Plan X A)

lemma cfg_M : 4 ≤ D.M := by
  have hh := X.hh
  have hc := D.c_pos
  rw [D.eqM]; exact le_add_of_nonneg_right (by positivity)

lemma budget :
    2*(1+D.c+(1+2/D.ρ^2+2/D.ρ)*D.c) ≤ (D.L:ℝ)*D.d := by
  rw [←div_le_iff₀ D.d_pos,D.eqL,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

lemma spread : 16*(D.M+1) ≤ (D.J:ℝ)*D.e := by
  rw [←div_le_iff₀ D.e_pos,D.eqJ,Nat.cast_add,Nat.cast_ofNat]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))

lemma capS {s : ℝ} (hs : D.S ≤ s) :
    X.geo ≤ s ∧ 32*X.θ⁻¹*D.c ≤ X.h*s ∧
    D.c*D.star/D.price ≤ s^2 ∧
    2*D.c*√D.star/D.t ≤ s := by
  unfold S at hs
  simp only [max_le_iff,Real.sqrt_le_iff] at hs
  exact ⟨hs.1,(by rw [mul_comm X.h]; exact (div_le_iff₀ X.hh).mp hs.2.2.2),hs.2.1.2,hs.2.2.1⟩

lemma treasury {s : ℝ} (hs : D.S ≤ s) (i : ℕ) (hi : i < D.L) :
    (D.n i:ℝ)/(launchFloor fan X.C*s^2) ≤ D.p/2 ∧
    D.c^2*((D.n i:ℝ)/(launchFloor fan X.C*s^2)) ≤ X.h/128 ∧
    √(D.n i:ℝ)*(D.c/s) ≤ D.t/2 := by
  obtain ⟨geo,_,square,linear⟩ := D.capS hs
  have pos := X.initial
  have ht := D.t_pos
  have hc := D.c_pos
  have sh : 0 < s := zero_lt_one.trans_le (X.hg.trans geo)
  have hj := D.size i hi
  have h₂ : D.c*D.star ≤ s^2*D.limit :=
    ((div_le_iff₀ D.price_pos).mp square).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg _))
  have h₃ := mul_le_mul_of_nonneg_left hj hc.le
  have h₄ : (D.n i:ℝ)/(launchFloor fan X.C*s^2) ≤ D.limit := by
    have hcap : 1 / launchFloor fan X.C ≤ D.c := by
      have hu := X.hu
      have ha := D.ha
      have hm := margin_le hu (by norm_num : (1:ℝ) ≤ 600) (zero_lt_one.trans_le ha)
      have hg := margin_pos hu (by norm_num : (1:ℝ) ≤ 600) (zero_lt_one.trans_le ha)
      have he : 1 ≤ room 600 X.C := by have := X.cap; unfold room buffer; linarith
      rw [D.eqc,Fixed.charge,allowance,div_le_div_iff₀ pos (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=2) hg.le hm) pos.le,
        mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) he) pos.le, pos]
    rw [div_le_iff₀ (by positivity)]
    have h₅ := mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp hcap)
      (Nat.cast_nonneg (α:=ℝ) (D.n i))
    linarith only [h₅,mul_le_mul_of_nonneg_right (h₃.trans h₂) pos.le]
  refine ⟨h₄.trans (min_le_left ..),?_,?_⟩
  · have hlim : D.limit ≤ X.h/(128*D.c^2) := le_trans (min_le_right ..) (min_le_left ..)
    linarith only [(le_div_iff₀ (by positivity)).mp (h₄.trans hlim)]
  · rw [←mul_div_assoc,div_le_iff₀ sh]
    linarith only [(div_le_iff₀ ht).mp linear,mul_le_mul_of_nonneg_right (sqrt_le_sqrt hj) hc.le]

end Plan

end Excursion.Uniform
