import InterpolationCapFinish

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real Finset
noncomputable section
namespace Excursion.Program.Prepared
set_option maxHeartbeats 2000000

variable {N : ℕ} {live G : Finset (Fin N)} {R : Program N live G}
variable {l : ↥live → ℝ} {a s A P u C fan h b β br r θ E₁ u₀ : ℝ}

variable (D : R.Prepared a l s A P u C fan h)
include D
/-- Uniform numerical tests over the candidate horizons. Selection, launch,
acceptance, ownership and capacity are all internal to the implication. -/
theorem scale_contradiction (hc : 1+P^2/u ≤ C) (hu : u ≤ 1) (ha : 1 ≤ A)
    {J L : ℕ} (hj : 0 < J) (hP : 0 < L) (m : ℕ → ℕ)
    (hm : ∀ i, 0 < m i) {rho d M e ell p : ℝ} (t : ℝ)
    (hr : 0 < rho)
    (hJ : 2 ≤ J) (next : ∀ i, m (i+1) = J*m i+J*m i)
    (budget : 2*(1+(allowance fan P C u A)+(1+2/rho^2+2/rho)*(allowance fan P C u A)) ≤ (L:ℝ)*d)
    (hl : 0 < ell) (hM : 4 ≤ M) (he : e ≤ 1) (hp : 0 < e)
    (hf : 16*(M+1) ≤ (J:ℝ)*e)
    (hsq : d ≤ (p*e/(4*Graph.CM M))^2) (hlin : d ≤ p*e/(4*Graph.CM M))
    (hW : ∀ i < L, ((J*m i:ℕ):ℝ)/(launchFloor fan C*s^2) ≤ p/2)
    (deficit : ∀ i < L, (allowance fan P C u A)^2*(((J*m i:ℕ):ℝ)/(launchFloor fan C*s^2)) ≤ h/128)
    (horizon : ∀ i < L, √((J*m i:ℕ):ℝ)*((allowance fan P C u A)/s) ≤ t/2)
    (hd : d ≤ t/2)
    (fine : e ≤ ell*br/8)
    (prefixLoss : p ≤ b*β*(1/64)/8)
    (tailLoss : t ≤ b*β*(1/64)*ell*br/(32*rho))
    (rangeCut : rho ≤ √ell/2 * min (r^3/10^8) (min (r/4) (√br/2)))
    (feeOne : 4 ≤ E₁)
    (theta : 0 < θ)
    (small : θ ≤ 1/4)
    (angle : θ*(1+4*P^2) ≤ h/16)
    (discard : θ⁻¹*(1+E₁)*(5*u) ≤ h/32)
    (minorPos : 0 < u₀)
    (transverse : 4096*(θ⁻¹)^2*(1+4*P^2)*u₀ ≤ h^2)
    (rank : 64*(allowance fan P C u A)^2*b ≤ h)
    (ceilingFee : 128*(allowance fan P C u A)^3 ≤ h*M)
    (floor : 8*(allowance fan P C u A)*ell ≤ u₀)
    (accuracy : e ≤ u₀/(8*(allowance fan P C u A)))
    (exception : p ≤ u₀/(8*(allowance fan P C u A)^2))
    (cutoff : t ≤ u₀/(16*(allowance fan P C u A)^2))
    (length : ∀ i < L, 64*θ⁻¹*(allowance fan P C u A) ≤ ((J*m i:ℕ):ℝ)*h)
    (space : 32*θ⁻¹*(allowance fan P C u A) ≤ h*s)
    (hb : 0 < b) (hβ : 0 < β) (coin : β ≤ probFloor u P (P^2) A)
    {ε : ℝ} (he₀ : 0 < ε) (he' : ε ≤ 1/8)
    (radius : r = exp (-24)*ε^5) (hbr : br ≤ r^4/10^8) (hbr' : 0 < br)
    (mesh : ∀ i < L, 1/((J*m i:ℕ):ℝ) ≤ r^4/10^8)
    (smallScore : d ≤ (b*β/16)/4)
    (center : t ≤ (b*β/16)*r*√ell/8)
    {a₀ B₁ α : ℝ} (positive : 0 < a₀) (load : ∀ v ∈ G, a₀ ≤ s*R.visits v)
    (box₀ : 0 ≤ B₁) (ha₀ : 0 ≤ α)
    (cut : α ≤ b*β*a₀/(100*(allowance fan P C u A)*(B₁+1)))
    (window : ∀ i < L, ∃ (k : ℕ) (B : ℝ), 0 < k ∧ 0 < B ∧
      (allowance fan P C u A) * (√(⌈ε*((J*m i:ℕ):ℝ)⌉₊:ℝ)+(⌈ε*((J*m i:ℕ):ℝ)⌉₊:ℝ)/s)/k ≤ b*β/16 ∧
      8*((J*m i:ℕ):ℝ)*(allowance fan P C u A)/B^2 ≤ b*β/16 ∧
      B ≤ B₁*√((J*m i:ℕ):ℝ) ∧ (k:ℝ) ≤ 2*α*√((J*m i:ℕ):ℝ)) : False := by
  have den := D.floor_pos
  have hs := D.budget.scale
  have comp (i : ℕ) (hi : i < L) := (div_le_div_of_nonneg_left
    (Nat.cast_nonneg (α:=ℝ) (J*m i)) (by positivity) D.mass).trans (hW i hi)
  obtain ⟨i,hi,U,hn,hM',hr',hl',he₁,hp',size,same,ht',_,_,test⟩ :=
    D.choose hc hu ha hj hP m hm b β br r t hr hJ next budget hl hM he hp hf hsq hlin comp
      horizon hd fine prefixLoss tailLoss rangeCut
  obtain ⟨k,B,hk,hB,cost,width,box,recent⟩ := window i hi
  have terms := D.terms hc hu ha
  have budget₁ : U.c^2*((U.n:ℝ)/R.graph.totalLoad) ≤ h/128 := by
    rw [size,hn]
    exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (by positivity) D.mass) (sq_nonneg _)) (deficit i hi)
  have init := D.data U same.symm (by rw [size]; exact terms) feeOne theta small angle discard
    minorPos transverse (by rw [size]; exact rank) (by rw [hM']; exact hM)
    (by rw [size,hM']; exact ceilingFee) (by rw [size,hl']; exact floor) (by rw [he₁]; exact hp)
    (by rw [size,he₁]; exact accuracy) (by rw [size,hp']; exact exception)
    (by rw [size,ht']; exact cutoff) (by rw [size,hn]; exact length i hi)
    budget₁ (by rw [size,same]; exact space)
  refine D.finite_contradiction U init hc hu ha size hb hβ coin he₀ he' radius hbr hbr' ?_
    hj hn ?_ smallScore ?_ ?_ k hk hB ?_ ?_ positive load ?_ box₀ ha₀ ?_ ?_
  · change 1/(U.n:ℝ) ≤ _
    rw [hn]; exact mesh i hi
  · rw [hr']; exact test
  · rw [ht',hl']; exact center
  · rw [hn]; linarith only [comp i hi,prefixLoss,mul_pos hb hβ]
  · rw [size,hn]; exact cost
  · rw [size,hn]; exact width
  · rw [hn]; exact box
  · rw [hn]; exact recent
  · rw [size]; exact cut

end Excursion.Program.Prepared
