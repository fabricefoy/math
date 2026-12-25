import InterpolationUniformBlocks
open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

variable {fan A : ℝ}
namespace Plan
variable {X : Fixed fan} (D : Plan X A)

/-- The first two charges account for the ceiling of the early time. -/
lemma contact_test {n s c α ε q t : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hc : 0 < c) (ha : 0 < α)
    (he : 0 < ε) (hq : 0 < q)
    (big : 4/ε ≤ n) (wide : 1/α^2 ≤ n)
    (eps : ε ≤ (α*q/(4*c))^2) (trim : t ≤ α*q/(4*ε))
    (drift : √n*(c/s) ≤ t/2) :
    0 < ⌈α*√n⌉₊ ∧ (⌈α*√n⌉₊:ℝ) ≤ 2*α*√n ∧
      c * (√(⌈ε*n⌉₊:ℝ)+(⌈ε*n⌉₊:ℝ)/s)/⌈α*√n⌉₊ ≤ q := by
  have hv : 4 ≤ ε*n := by simpa [mul_comm] using (div_le_iff₀ he).mp big
  have hi : 1 ≤ α*√n := by
    have hn' := (div_le_iff₀ (sq_pos_of_pos ha)).mp wide
    have := Real.sqrt_nonneg n
    nlinarith only [sq_sqrt hn.le, hn',show 0 < α*√n by positivity,
      show (α*√n)^2 = n*α^2 by rw [mul_pow,sq_sqrt hn.le,mul_comm]]
  have hceil := Nat.le_ceil (α*√n)
  have hlo : 0 < (⌈α*√n⌉₊:ℝ) := by positivity
  have up : (⌈ε*n⌉₊:ℝ) ≤ 2*ε*n := by
    linarith only [hv,Nat.ceil_lt_add_one (show 0 ≤ ε*n by positivity)]
  have hh : √(⌈ε*n⌉₊:ℝ) ≤ 2*√ε*√n := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,sq_sqrt he.le,sq_sqrt hn.le]
    linarith only [up,hv]
  have cut : 4*c*√ε ≤ α*q :=
    (le_div_iff₀' (by positivity)).mp ((sqrt_le_iff.mpr ⟨by positivity,eps⟩))
  have center : 4*ε*t ≤ α*q := (le_div_iff₀' (by positivity)).mp trim
  refine ⟨by exact_mod_cast hlo,?_,?_⟩
  · linarith only [hi,Nat.ceil_lt_add_one (show 0 ≤ α*√n by positivity)]
  rw [div_le_iff₀ hlo]
  have hcent := mul_le_mul_of_nonneg_left drift (show 0 ≤ 2*ε*√n by positivity)
  rw [show 2*ε*√n*(√n*(c/s)) = c*(2*ε*n/s) by
    rw [show 2*ε*√n*(√n*(c/s)) = 2*ε*(√n)^2*(c/s) by ring, sq_sqrt hn.le]; ring] at hcent
  linarith only [mul_le_mul_of_nonneg_left hh hc.le, mul_le_mul_of_nonneg_right cut (sqrt_nonneg n),
    hcent, mul_le_mul_of_nonneg_right center (sqrt_nonneg n),
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right up hs.le) hc.le,
    mul_le_mul_of_nonneg_left hceil hq.le, show 0 < α*q*√n by positivity]

lemma window {s : ℝ} (hs : 0 < s) (i : ℕ) (drift : √(D.n i:ℝ)*(D.c/s) ≤ D.t/2) :
    ∃ (k : ℕ) (B : ℝ), 0 < k ∧ 0 < B ∧
      D.c * (√(⌈D.ε*((D.n i):ℝ)⌉₊:ℝ)+(⌈D.ε*((D.n i):ℝ)⌉₊:ℝ)/s)/k ≤ D.b*D.β/16 ∧
      8*(D.n i:ℝ)*D.c/B^2 ≤ D.b*D.β/16 ∧ B ≤ D.B₁*√(D.n i:ℝ) ∧
      (k:ℝ) ≤ 2*D.α*√(D.n i:ℝ) := by
  have hc := D.c_pos
  have hb := D.B₁_pos
  have hq := D.q_pos
  have hn : 0 < (D.n i:ℝ) := by exact_mod_cast (D.basic i).1
  obtain ⟨hk,hlen,hit⟩ := contact_test hn hs hc D.α_pos D.ε_pos hq
    (D.initial_length.2.1.trans (D.basic i).2)
    (D.initial_length.2.2.1.trans (D.basic i).2)
    (D.eqε.le.trans (min_le_right ..))
    (by rw [D.eqt]; exact le_trans (min_le_right ..) ((min_le_right ..).trans (min_le_right ..))) drift
  refine ⟨_,_,hk,by positivity,hit.trans D.eqq.le,?_,le_rfl,hlen⟩
  rw [← D.eqq,div_le_iff₀ (by positivity),mul_pow,sq_sqrt hn.le]
  have box : 8*D.c/D.q ≤ D.B₁^2 := (sqrt_le_iff.mp (show √(8*D.c/D.q) ≤ D.B₁ by
    rw [D.eqB₁]; exact le_add_of_nonneg_left zero_le_one)).2
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp box) hn.le]

end Plan

end Excursion.Uniform
