import InterpolationGateBudget

open scoped BigOperators

namespace KKM.InterpolationTreeClipping.Oracle.ReplayFlow

private theorem gate_band_point {B A s w t l : ℝ}
    (hB : 0 < B) (hA : 0 < A) (hs : 0 < s)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hl : 0 ≤ l) :
    w * t * l ≤
      (if B / (8*A*s) ≤ l ∧ l ≤ 8*B/s ∧ 1/(64*A*s) ≤ w ∧ w ≤ 8/s
       then w*t*l else 0) +
      (s/8)*(w^2*t*l) + (s/(8*B))*(w*t*l^2) + (B/(4*A*s^2))*t := by
  let good := B / (8*A*s) ≤ l ∧ l ≤ 8*B/s ∧ 1/(64*A*s) ≤ w ∧ w ≤ 8/s
  change w*t*l ≤ (if good then w*t*l else 0) + _ + _ + _
  have h₁ : 0 ≤ (s/8)*(w^2*t*l) := by positivity
  have h₂ : 0 ≤ (s/(8*B))*(w*t*l^2) := by positivity
  have h₃ : 0 ≤ (B/(4*A*s^2))*t := by positivity
  by_cases hg : good
  · rw [if_pos hg]
    linarith only [h₁,h₂,h₃]
  rw [if_neg hg, zero_add]
  by_cases hshort : l < B/(8*A*s)
  · have hbase : w ≤ (s/8)*w^2 + 2/s := by
      have h : w*s ≤ ((s/8)*w^2 + 2/s)*s := by
        rw [add_mul, div_mul_cancel₀ _ hs.ne']
        nlinarith only [sq_nonneg (s*w - 4)]
      exact (mul_le_mul_right hs).mp h
    have hsmall : (2/s)*l ≤ B/(4*A*s^2) := calc
      _ ≤ (2/s)*(B/(8*A*s)) :=
        mul_le_mul_of_nonneg_left hshort.le (by positivity)
      _ = _ := by field_simp; ring
    have hspread := mul_le_mul_of_nonneg_right hbase (mul_nonneg ht hl)
    have hlast := mul_le_mul_of_nonneg_right hsmall ht
    nlinarith only [hspread, hlast, h₂]
  by_cases hlong : 8*B/s < l
  · have hh : 1 ≤ (s/(8*B))*l := by
      have h := mul_le_mul_of_nonneg_left hlong.le (show 0 ≤ s/(8*B) by positivity)
      calc
        1 = (s/(8*B))*(8*B/s) := by field_simp
        _ ≤ _ := h
    have hprod := mul_le_mul_of_nonneg_right hh (show 0 ≤ w*t*l by positivity)
    nlinarith only [hprod,h₁,h₃]
  by_cases hlight : w < 1/(64*A*s)
  · have hh : w*l ≤ B/(4*A*s^2) := calc
      _ ≤ (1/(64*A*s))*(8*B/s) :=
        mul_le_mul hlight.le (le_of_not_gt hlong) hl (by positivity)
      _ = B/(8*A*s^2) := by field_simp; ring
      _ ≤ _ := by
        have h : 0 ≤ B/(8*A*s^2) := by positivity
        linarith only [h, show B/(4*A*s^2) = 2*(B/(8*A*s^2)) by ring]
    have hprod := mul_le_mul_of_nonneg_right hh ht
    nlinarith only [hprod,h₁,h₂]
  have hheavy : 8/s < w := lt_of_not_ge fun hh =>
    hg ⟨le_of_not_gt hshort, le_of_not_gt hlong, le_of_not_gt hlight, hh⟩
  have hh : 1 ≤ (s/8)*w := by
    calc
      1 = (s/8)*(8/s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hheavy.le (by positivity)
  have hprod := mul_le_mul_of_nonneg_right hh (show 0 ≤ w*t*l by positivity)
  nlinarith only [hprod,h₂,h₃]

/-- A gate budget at the cubic scale and a large linear height charge force
a macroscopic share of that charge onto a common band of masses and lengths. -/
theorem gate_band_charge {I : Type*} (G : Finset I) (w τ l : I → ℝ)
    {B A s : ℝ} (hB : 0 < B) (hA : 0 < A) (hs : 0 < s)
    (hw : ∀ i ∈ G, 0 ≤ w i) (ht : ∀ i ∈ G, τ i ∈ Set.Ioc 0 (1/4))
    (hl : ∀ i ∈ G, 0 ≤ l i)
    (hpair : ∑ i ∈ G, w i ^ 2 * τ i * l i ≤ B)
    (hvar : ∑ i ∈ G, w i * τ i * l i ^ 2 ≤ B^2)
    (hcount : ∑ i ∈ G, τ i ≤ A*s^3/4)
    (hcharge : B*s/2 ≤ ∑ i ∈ G, w i * τ i * l i) : by
    classical
    let good i := B/(8*A*s) ≤ l i ∧ l i ≤ 8*B/s ∧ 1/(64*A*s) ≤ w i ∧ w i ≤ 8/s
    exact (3*B*s/16 ≤ ∑ i ∈ G.filter good, w i * τ i * l i) ∧
      3*s^3/256 ≤ ((G.filter good).card : ℝ) := by
  classical
  let good i := B/(8*A*s) ≤ l i ∧ l i ≤ 8*B/s ∧ 1/(64*A*s) ≤ w i ∧ w i ≤ 8/s
  change (3*B*s/16 ≤ ∑ i ∈ G.filter good, w i * τ i * l i) ∧
      3*s^3/256 ≤ ((G.filter good).card : ℝ)
  have hsum := Finset.sum_le_sum (s := G) (fun i hi =>
    gate_band_point hB hA hs (hw i hi) (ht i hi).1.le (hl i hi))
  change (∑ i ∈ G, w i * τ i * l i) ≤
    ∑ i ∈ G, ((if good i then w i*τ i*l i else 0) +
      (s/8)*(w i ^ 2*τ i*l i) + (s/(8*B))*(w i*τ i*l i^2) + (B/(4*A*s^2))*τ i) at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_filter] at hsum
  have hp := mul_le_mul_of_nonneg_left hpair (show 0 ≤ s/8 by positivity)
  have hv := mul_le_mul_of_nonneg_left hvar (show 0 ≤ s/(8*B) by positivity)
  have hn := mul_le_mul_of_nonneg_left hcount (show 0 ≤ B/(4*A*s^2) by positivity)
  rw [show s/(8*B)*B^2 = B*s/8 by field_simp; ring] at hv
  rw [show B/(4*A*s^2)*(A*s^3/4) = B*s/16 by field_simp; ring] at hn
  have hgood : 3*B*s/16 ≤ ∑ i ∈ G.filter good, w i * τ i * l i := by
    linarith only [hcharge, hsum, hp, hv, hn]
  refine ⟨hgood, ?_⟩
  have hterm (i) (hi : i ∈ G.filter good) : w i * τ i * l i ≤ 16*B/s^2 := by
    obtain ⟨hi, hgi⟩ := Finset.mem_filter.mp hi
    calc
      _ ≤ ((8/s)*(1/4))*(8*B/s) :=
        mul_le_mul (mul_le_mul hgi.2.2.2 (ht i hi).2 (ht i hi).1.le (by positivity))
          hgi.2.1 (hl i hi) (by positivity)
      _ = _ := by field_simp; ring
  have hcap : (∑ i ∈ G.filter good, w i * τ i * l i) ≤
      ((G.filter good).card : ℝ)*(16*B/s^2) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
  apply (mul_le_mul_right (show 0 < 16*B/s^2 by positivity)).mp
  calc
    _ = 3*B*s/16 := by field_simp; ring
    _ ≤ _ := hgood.trans hcap


/-- Two reference splits can share an oriented edge only if their
displacement errors cover the difference of the prescribed displacements. -/
theorem shared_edge_error {edge left right eLeft eRight : ℝ}
    (hleft : |edge - left| ≤ eLeft) (hright : |edge - right| ≤ eRight) :
    |left - right| ≤ eLeft + eRight := by
  calc
    |left - right| = |(left - edge) + (edge - right)| := by ring_nf
    _ ≤ |left - edge| + |edge - right| := abs_add_le _ _
    _ ≤ eLeft + eRight := add_le_add (by rwa [abs_sub_comm]) hright

open Set Metric
open private gate_linear_budget gateFraction_nonneg gateFraction_budget targetWeight_nonneg
  gateSum_factor blend from InterpolationGateBudget

variable {ι J : Type} [Fintype J] [DecidableEq J]
variable {X : Type*} [MetricSpace X]

/-- A replay that reaches the height ceiling with a cubic-scale gate budget
needs cubically many gates whose parent distance and collected mass are on
the inverse-depth-square-root scale. -/
theorem replay_gate_band {g : Interpolation X} (hc : LowerSquareComparison g)
    (hv : EndpointSpeed g) (input : ι → X) (seed : J → ι)
    (step : ℕ → J → JoinInstruction J) (n : ℕ) (out : J)
    {o : X} {B C A s : ℝ} (hB : 0 < B) (hC : 0 < C) (hA : 0 < A) (hs : 0 < s)
    (f : X → ℝ) (hf : LinearChordDefect g (closedBall o B) f C)
    (hin : ∀ i, input (seed i) ∈ closedBall o B)
    (hzero : ∀ i, f (input (seed i)) ≤ 0)
    (hn : (mixingGateCount step n : ℝ) ≤ A*s^3)
    (hheight : C*B*s/2 ≤ f (values g input seed step n out)) : by
    classical
    let x := values g input seed step
    let w (p : ℕ × J) := cutWeight step (p.1+1) (n-(p.1+1)) (targetWeight out) p.2
    let τ (p : ℕ × J) := gateFraction step p.1 p.2
    let l (p : ℕ × J) := gateLength x step p.1 p.2
    let G := (Finset.range n ×ˢ (Finset.univ : Finset J)).filter (fun p => 0 < τ p)
    let band p := B/(8*A*s) ≤ l p ∧ l p ≤ 8*B/s ∧ 1/(64*A*s) ≤ w p ∧ w p ≤ 8/s
    exact (3*B*s/16 ≤ ∑ p ∈ G.filter band, w p * τ p * l p) ∧
      3*s^3/256 ≤ ((G.filter band).card : ℝ) := by
  classical
  let x := values g input seed step
  let w (p : ℕ × J) := cutWeight step (p.1+1) (n-(p.1+1)) (targetWeight out) p.2
  let τ (p : ℕ × J) := gateFraction step p.1 p.2
  let l (p : ℕ × J) := gateLength x step p.1 p.2
  let F := Finset.range n ×ˢ (Finset.univ : Finset J)
  let G := F.filter (fun p => 0 < τ p)
  have hτ (p : ℕ × J) : 0 ≤ τ p := gateFraction_nonneg step _ _
  have hreplay (u : (ℕ × J) → ℝ) (hu : ∀ p, τ p = 0 → u p = 0) :
      ∑ p ∈ G, u p = ∑ p ∈ F, u p := by
    change (∑ p ∈ F.filter (fun p => 0 < τ p), u p) = ∑ p ∈ F, u p
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : 0 < τ p
    · rw [if_pos hp]
    · rw [if_neg hp, hu p (le_antisymm (le_of_not_gt hp) (hτ p))]
  have hpair := gate_pair_budget hc hv input seed step n out
    (fun i => mem_closedBall.mp (hin i))
  have hvar := gate_linear_budget (g := g) input seed step n out (fun y => dist y o ^ 2)
    (fun j i => τ (j,i) * l (j,i) ^ 2) (B^2)
    (fun i => pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp (hin i)) _)
    (fun j i => by
      have h := hc o (x j (step j i).left) (x j (step j i).right) (step j i).fraction
      dsimp only [blend, τ, l, gateFraction, gateLength]
      change (1-((step j i).fraction : ℝ))*((step j i).fraction : ℝ) *
        dist (x j (step j i).left) (x j (step j i).right)^2 + _ ≤ _
      simpa only [splitCost, x, values, mul_assoc] using (le_sub_iff_add_le.mp h))
  have hbvar : gateSum step n (targetWeight out) (fun j i v => v * τ (j,i) * l (j,i)^2) ≤ B^2 := by
    have hh := (le_add_of_nonneg_right (sq_nonneg (dist (x n out) o))).trans hvar
    simpa only [x, mul_assoc] using hh
  have hlinear : f (x n out) ≤
      C * gateSum step n (targetWeight out) (fun j i v => v * (τ (j,i) * l (j,i))) := by
    have h := gate_linear_budget (g := g) input seed step n out f
      (fun j i => -C * (τ (j,i) * l (j,i))) 0 hzero (fun j i => by
        have H := hf _ (values_mem_ball (g := g) input seed step hin j (step j i).left)
          _ (values_mem_ball (g := g) input seed step hin j (step j i).right) (step j i).fraction
        dsimp only [blend, τ, l, gateFraction, gateLength, x]
        rw [mul_comm ((step j i).fraction : ℝ) (1-((step j i).fraction : ℝ))] at H
        rw [values]
        linarith only [H])
    have heq : gateSum step n (targetWeight out) (fun j i v => v * (-C * (τ (j,i) * l (j,i)))) =
        -C * gateSum step n (targetWeight out) (fun j i v => v * (τ (j,i) * l (j,i))) := by
      rw [← gateSum_factor]
      simp only [mul_left_comm]
    rw [heq] at h
    linarith only [h]
  have hscaled : C*(B*s/2) ≤ _ :=
    (le_of_eq (by ring : C*(B*s/2) = C*B*s/2)).trans (hheight.trans hlinear)
  have hcharge := le_of_mul_le_mul_left hscaled hC
  have hfrac := (gateFraction_budget step n (targetWeight out)).trans
    (div_le_div_of_nonneg_right hn (by norm_num))
  apply gate_band_charge G w τ l hB hA hs
  · exact fun p _ => cutWeight_nonneg step _ _ (targetWeight_nonneg out) _
  · intro p hp
    refine ⟨(Finset.mem_filter.mp hp).2, ?_⟩
    dsimp [τ, gateFraction]
    nlinarith only [sq_nonneg (((step p.1 p.2).fraction : ℝ)-1/2)]
  · exact fun _ _ => dist_nonneg
  · rw [hreplay _ (fun p hp => by simp [hp])]
    simpa only [F, Finset.sum_product, gateSum, w, τ, l, x] using hpair
  · rw [hreplay _ (fun p hp => by simp [hp])]
    simpa only [F, Finset.sum_product, gateSum, w] using hbvar
  · rw [hreplay _ (fun _ hp => hp)]
    simpa only [F, Finset.sum_product, gateSum, τ] using hfrac
  · rw [hreplay _ (fun p hp => by simp [hp])]
    simpa only [F, Finset.sum_product, gateSum, w, mul_assoc] using hcharge

end KKM.InterpolationTreeClipping.Oracle.ReplayFlow
