import InterpolationUniformFixed
open scoped Classical
open Excursion Excursion.Program Real InterpolationHeat
noncomputable section
namespace Excursion.Uniform
set_option maxHeartbeats 2400000

variable {fan A : ℝ}

/-- The finite inputs of (F7). The chord cutoff X.C is fixed. The allowance c
depends on A. L counts candidate blocks of initial length m₀. -/
structure Plan (X : Fixed fan) (A : ℝ) where
  ha : 1 ≤ A
  c : ℝ
  β : ℝ
  a₀ : ℝ
  b : ℝ
  M : ℝ
  ell : ℝ
  q : ℝ
  B₁ : ℝ
  α : ℝ
  ε : ℝ
  r : ℝ
  br : ℝ
  e : ℝ
  p : ℝ
  ρ : ℝ
  t : ℝ
  d : ℝ
  J : ℕ
  m₀ : ℕ
  L : ℕ
  eqc : c = X.charge A
  eqβ : β = X.coin A
  eqa₀ : a₀ = X.weight A
  eqb : b = min (1/8) (X.h/(64*c^2))
  eqM : M = 4+128*c^3/X.h
  eqell : ell = X.v/(8*c)
  eqq : q = b*β/16
  eqB₁ : B₁ = 1+√(8*c/q)
  eqα : α = min (1/2) (b*β*a₀/(100*c*(B₁+1)))
  eqε : ε = min (1/8) ((α*q/(4*c))^2)
  eqr : r = exp (-24)*ε^5
  eqbr : br = r^4/10^8
  eqe : e = min 1 (min (X.v/(8*c)) (ell*br/8))
  eqp : p = min (X.v/(8*c^2)) (b*β*(1/64)/8)
  eqρ : ρ = min 1 (√ell/2 * min (r^3/10^8) (min (r/4) (√br/2)))
  eqt : t = min (X.v/(16*c^2)) (min (q*r*√ell/8) (min (b*β*(1/64)*ell*br/(32*ρ)) (α*q/(4*ε))))
  eqd : d = min 1 (min ((p*e/(4*Graph.CM M))^2) (min (p*e/(4*Graph.CM M)) (min (t/2) (q/4))))
  eqJ : J = ⌈16*(M+1)/e⌉₊+2
  eqm₀ : m₀ = ⌈max (1/br) (max (4/ε) (max (1/α^2) (64*X.θ⁻¹*c/X.h)))⌉₊
  eqL : L = ⌈2*(1+c+(1+2/ρ^2+2/ρ)*c)/d⌉₊+1

namespace Plan
variable {X : Fixed fan} (D : Plan X A)

theorem make (X : Fixed fan) (ha : 1 ≤ A) : Nonempty (Plan X A) := by
  let c : ℝ := X.charge A
  let β : ℝ := X.coin A
  let a₀ : ℝ := X.weight A
  let b : ℝ := min (1/8) (X.h/(64*c^2))
  let M : ℝ := 4+128*c^3/X.h
  let ell : ℝ := X.v/(8*c)
  let q : ℝ := b*β/16
  let B₁ : ℝ := 1+√(8*c/q)
  let α : ℝ := min (1/2) (b*β*a₀/(100*c*(B₁+1)))
  let ε : ℝ := min (1/8) ((α*q/(4*c))^2)
  let r : ℝ := exp (-24)*ε^5
  let br : ℝ := r^4/10^8
  let e : ℝ := min 1 (min (X.v/(8*c)) (ell*br/8))
  let p : ℝ := min (X.v/(8*c^2)) (b*β*(1/64)/8)
  let ρ : ℝ := min 1 (√ell/2 * min (r^3/10^8) (min (r/4) (√br/2)))
  let t : ℝ := min (X.v/(16*c^2)) (min (q*r*√ell/8) (min (b*β*(1/64)*ell*br/(32*ρ)) (α*q/(4*ε))))
  let d : ℝ := min 1 (min ((p*e/(4*Graph.CM M))^2) (min (p*e/(4*Graph.CM M)) (min (t/2) (q/4))))
  let J : ℕ := ⌈16*(M+1)/e⌉₊+2
  let m₀ : ℕ := ⌈max (1/br) (max (4/ε) (max (1/α^2) (64*X.θ⁻¹*c/X.h)))⌉₊
  let L : ℕ := ⌈2*(1+c+(1+2/ρ^2+2/ρ)*c)/d⌉₊+1
  exact ⟨⟨ha,c,β,a₀,b,M,ell,q,B₁,α,ε,r,br,e,p,ρ,t,d,J,m₀,L,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

lemma c_one : 1 ≤ D.c := by rw [D.eqc]; exact (X.valid D.ha).1
lemma c_pos : 0 < D.c := zero_lt_one.trans_le D.c_one
lemma β_pos : 0 < D.β := by rw [D.eqβ]; exact (X.valid D.ha).2.1
lemma a_pos : 0 < D.a₀ := by rw [D.eqa₀]; exact (X.valid D.ha).2.2
lemma b_pos : 0 < D.b := by
  rw [D.eqb]
  have posc := D.c_pos
  have poshh := X.hh
  positivity

lemma M_pos : 0 < D.M := by
  rw [D.eqM]
  have posc := D.c_pos
  have poshh := X.hh
  positivity

lemma ell_pos : 0 < D.ell := by
  rw [D.eqell]
  have posc := D.c_pos
  have poshv := X.hv
  positivity

lemma q_pos : 0 < D.q := by
  rw [D.eqq]
  have posβ := D.β_pos
  have posb := D.b_pos
  positivity

lemma B₁_pos : 0 < D.B₁ := by
  rw [D.eqB₁]
  have posc := D.c_pos
  have posq := D.q_pos
  positivity

lemma α_pos : 0 < D.α := by
  rw [D.eqα]
  have posc := D.c_pos
  have posB := D.B₁_pos
  have posa := D.a_pos
  have posb := D.b_pos
  have posβ := D.β_pos
  positivity

lemma ε_pos : 0 < D.ε := by
  rw [D.eqε]
  have posc := D.c_pos
  have posα := D.α_pos
  have posq := D.q_pos
  positivity

lemma r_pos : 0 < D.r := by
  rw [D.eqr]
  have posε := D.ε_pos
  positivity

lemma br_pos : 0 < D.br := by
  rw [D.eqbr]
  have posr := D.r_pos
  positivity

lemma e_pos : 0 < D.e := by
  rw [D.eqe]
  have posc := D.c_pos
  have poshv := X.hv
  have posell := D.ell_pos
  have posbr := D.br_pos
  positivity

lemma p_pos : 0 < D.p := by
  rw [D.eqp]
  have posc := D.c_pos
  have poshv := X.hv
  have posb := D.b_pos
  have posβ := D.β_pos
  positivity

lemma ρ_pos : 0 < D.ρ := by
  rw [D.eqρ]
  have posell := D.ell_pos
  have posr := D.r_pos
  have posbr := D.br_pos
  positivity

lemma t_pos : 0 < D.t := by
  rw [D.eqt]
  have posc := D.c_pos
  have poshv := X.hv
  have posq := D.q_pos
  have posb := D.b_pos
  have posβ := D.β_pos
  have posr := D.r_pos
  have posell := D.ell_pos
  have posbr := D.br_pos
  have posρ := D.ρ_pos
  have posα := D.α_pos
  have posε := D.ε_pos
  positivity

lemma d_pos : 0 < D.d := by
  rw [D.eqd]
  have posp := D.p_pos
  have pose := D.e_pos
  have posM := D.M_pos
  have post := D.t_pos
  have posq := D.q_pos
  unfold Graph.CM Block.L; positivity

end Plan

end Excursion.Uniform
