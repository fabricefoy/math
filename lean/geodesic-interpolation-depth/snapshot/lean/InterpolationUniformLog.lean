import InterpolationUniformTest
open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

variable {fan A : ℝ}
namespace Plan
variable {X : Fixed fan} (D : Plan X A)

lemma log_min₀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (min x y) = min (log x) (log y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (Real.log_le_log hx h)]
  rw [min_eq_right h,min_eq_right (Real.log_le_log hy h)]

lemma log_max₀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (max x y) = max (log x) (log y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (Real.log_le_log hx h)]
  rw [max_eq_left h,max_eq_left (Real.log_le_log hy h)]

lemma round_log {x : ℝ} (hx : 0 < x) (j : ℕ) (hj : j ≤ 2) :
    log ((⌈x⌉₊:ℝ)+j) ≤ log 4 + max 0 (log x) := by
  have h₀ : 0 < (⌈x⌉₊:ℝ) := by positivity
  have h₁ : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  have h := Nat.ceil_lt_add_one hx.le
  have h₂ : (⌈x⌉₊:ℝ)+j ≤ 4 * max 1 x := by linarith only [h,h₁,le_max_left 1 x,le_max_right 1 x]
  rw [←Real.log_one,←log_max₀ zero_lt_one hx,
    ←Real.log_mul (by norm_num : (4:ℝ)≠0) (by positivity : max 1 x ≠ 0)]
  exact Real.log_le_log (by positivity) h₂

lemma log_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (x+y) ≤ log 2 + max (log x) (log y) := by
  have h₀ : x+y ≤ 2 * max x y := by linarith only [le_max_left x y,le_max_right x y]
  rw [←log_max₀ hx hy, ←Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : max x y ≠ 0)]
  exact Real.log_le_log (by positivity) h₀

macro "cost_rw" : tactic => `(tactic|
  simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_pow,Real.log_sqrt,
    Real.log_inv,Real.log_one,log_min₀,log_max₀,Real.log_exp,Nat.cast_ofNat])

/-- Only these prices are allowed to depend on the witness. -/
structure Overhead (X : Fixed fan) (H : ℝ) : Prop where
  one : 1 ≤ H
  chord : log X.C ≤ H
  step : -log X.u ≤ H
  cap : log (X.charge 1) ≤ H
  transverse : -log X.v ≤ H
  loss : -log X.h ≤ H
  angle : -log X.θ ≤ H
  geo : log X.geo ≤ H
  k2 : log 2 ≤ H
  k3 : log 3 ≤ H
  k4 : log 4 ≤ H
  k8 : log 8 ≤ H
  k16 : log 16 ≤ H
  k32 : log 32 ≤ H
  k64 : log 64 ≤ H
  k100 : log 100 ≤ H
  k128 : log 128 ≤ H
  k1000 : log 1000 ≤ H
  k600 : log 600 ≤ H
  k10 : log 10 ≤ H

theorem overhead (X : Fixed fan) : ∃ H, Overhead X H := by
  have z : ∀ᶠ H : ℝ in Filter.atTop, Overhead X H := by
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ),
      Filter.eventually_ge_atTop (log X.C),
      Filter.eventually_ge_atTop (-log X.u),
      Filter.eventually_ge_atTop (log (X.charge 1)),
      Filter.eventually_ge_atTop (-log X.v),
      Filter.eventually_ge_atTop (-log X.h),
      Filter.eventually_ge_atTop (-log X.θ),
      Filter.eventually_ge_atTop (log X.geo),
      Filter.eventually_ge_atTop (log 2),
      Filter.eventually_ge_atTop (log 3),
      Filter.eventually_ge_atTop (log 4),
      Filter.eventually_ge_atTop (log 8),
      Filter.eventually_ge_atTop (log 16),
      Filter.eventually_ge_atTop (log 32),
      Filter.eventually_ge_atTop (log 64),
      Filter.eventually_ge_atTop (log 100),
      Filter.eventually_ge_atTop (log 128),
      Filter.eventually_ge_atTop (log 1000),
      Filter.eventually_ge_atTop (log 600),
      Filter.eventually_ge_atTop (log 10)]
      with H m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19
    exact ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15,m16,m17,m18,m19⟩
  exact z.exists

variable {H : ℝ} (T : Overhead X H)
include T

lemma charge_price : log D.c ≤ 4*log A+H := by
  have hc := fourth_power X.hu (by norm_num : (1:ℝ) ≤ 600) D.ha X.hf X.cap
  have h0 := zero_lt_one.trans_le (X.valid (le_refl 1)).1
  have hp := zero_lt_one.trans_le D.ha
  have hh := Real.log_le_log D.c_pos (D.c_def.le.trans hc)
  change log D.c ≤ log (X.charge 1 * A^4) at hh
  rw [Real.log_mul h0.ne' (by positivity),Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,T.cap]

lemma coin_price : -log D.β ≤ log A + 6*H := by
  have := X.hu
  have hp := zero_lt_one.trans_le D.ha
  rw [D.eqβ,Fixed.coin,probFloor]
  cost_rw
  rw [neg_le,le_min_iff]
  constructor <;> linarith only [T.step,T.k600,T.k4,T.one,Real.log_nonneg D.ha]

lemma load_price : -log D.a₀ ≤ log A + 3*H := by
  have := X.hu
  have h' := X.cap
  have hp := zero_lt_one.trans_le D.ha
  rw [D.eqa₀,Fixed.weight]
  cost_rw
  rw [neg_le,le_min_iff]
  constructor <;> linarith only [T.step,T.chord,T.one,Real.log_nonneg D.ha,
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]

lemma visit_price : -log D.b ≤ 8*log A+4*H := by
  have h := X.hh
  have hu := D.c_pos
  rw [D.eqb]
  cost_rw
  rw [neg_le,le_min_iff]
  constructor <;> linarith only [T.loss,T.k8,T.k64,D.charge_price T,T.one,Real.log_nonneg D.ha]

lemma ell_price : -log D.ell ≤ 4*log A+3*H := by
  have hu := D.c_pos
  have h := X.hv
  rw [D.eqell]
  cost_rw
  linarith only [D.charge_price T,T.transverse,T.k8]

lemma q_price : -log D.q ≤ 9*log A+11*H := by
  have hb := D.b_pos
  have hβ := D.β_pos
  rw [D.eqq]
  cost_rw
  linarith only [D.coin_price T,D.visit_price T,T.k16]

lemma M_price : log D.M ≤ 12*log A+6*H := by
  have hh := X.hh
  have hc := D.c_pos
  rw [D.eqM]
  refine (log_pair (by norm_num) (by positivity)).trans ?_
  cost_rw
  rw [←le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [D.charge_price T,T.k4,T.k128,T.loss,T.k2,log_nonneg D.ha,T.one]

end Plan

end Excursion.Uniform
