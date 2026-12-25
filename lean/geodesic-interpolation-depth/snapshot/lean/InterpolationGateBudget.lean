import ReusableInterpolation
import InterpolationShallowHeight
import Mathlib.Analysis.MeanInequalities

/-! A pairwise-distance budget for shared interpolation gates. -/

open Set Metric
open scoped unitInterval BigOperators

namespace KKM.InterpolationTreeClipping.Oracle

noncomputable section

namespace JoinInstruction

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Move each output's mass to its two selected parents. Repeated parents
receive the sum of the corresponding contributions. -/
def pull (step : A → JoinInstruction A) (w : A → ℝ) (a : A) : ℝ :=
  ∑ b, w b * ((if (step b).left = a then (1 : ℝ) - (step b).fraction else 0) +
    (if (step b).right = a then (step b).fraction.val else 0))

theorem pull_nonneg (step : A → JoinInstruction A) {w : A → ℝ}
    (hw : ∀ b, 0 ≤ w b) (a : A) : 0 ≤ pull step w a := by
  unfold pull
  apply Finset.sum_nonneg
  intro b _
  apply mul_nonneg (hw b) (add_nonneg _ _)
  · split_ifs
    · exact sub_nonneg.mpr (step b).fraction.2.2
    · exact le_rfl
  · split_ifs
    · exact (step b).fraction.2.1
    · exact le_rfl

theorem sum_pull_mul (step : A → JoinInstruction A) (w u : A → ℝ) :
    ∑ a, pull step w a * u a =
      ∑ b, w b * ((1 - (step b).fraction) * u (step b).left +
        (step b).fraction * u (step b).right) := by
  unfold pull
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [add_mul, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem pull_total (step : A → JoinInstruction A) (w : A → ℝ) :
    ∑ a, pull step w a = ∑ b, w b := by
  simpa only [mul_one, sub_add_cancel, one_mul] using sum_pull_mul step w (fun _ => 1)

end JoinInstruction

namespace ReplayFlow

open JoinInstruction

variable {ι A : Type} [Fintype A] [DecidableEq A]
variable {X : Type*} [MetricSpace X]

def splitLength (x y : X) (t : I) : ℝ := (1-(t : ℝ)) * (t : ℝ) * dist x y

/-- Evaluate the given replay schedule before discarding zero mass references. -/
def values (g : Interpolation X) (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) : ℕ → A → X
  | 0 => input ∘ seed
  | m+1 => fun a => g.interp (values g input seed step m (step m a).left)
      (values g input seed step m (step m a).right) (step m a).fraction

/-- Pull the output weights back across d layers to the cut at level k. -/
def cutWeight (step : ℕ → A → JoinInstruction A) (k : ℕ) : ℕ → (A → ℝ) → A → ℝ
  | 0, w => w
  | d+1, w => cutWeight step k d (pull (step (k+d)) w)

theorem cutWeight_total (step : ℕ → A → JoinInstruction A) (k d : ℕ) (w : A → ℝ) :
    ∑ a, cutWeight step k d w a = ∑ a, w a := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => rw [cutWeight, ih, pull_total]


/-- The expected distance between two independent draws from a finite cut. -/
def pairPotential (x : A → X) (w : A → ℝ) : ℝ :=
  ∑ i, w i * ∑ j, w j * dist (x i) (x j)

/-- Sum a function of the collected mass and the two parents of each gate. -/
def gateSum (step : ℕ → A → JoinInstruction A) (n : ℕ) (w : A → ℝ)
    (cost : ℕ → A → ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ i, cost j i (cutWeight step (j+1) (n-(j+1)) w i)

theorem gateSum_succ (step : ℕ → A → JoinInstruction A) (n : ℕ) (w : A → ℝ)
    (cost : ℕ → A → ℝ → ℝ) :
    gateSum step (n+1) w cost =
      gateSum step n (JoinInstruction.pull (step n) w) cost + ∑ i, cost n i (w i) := by
  unfold gateSum
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have h : n+1-(j+1) = (n-(j+1))+1 := by
      have := Finset.mem_range.mp hj
      omega
    change (∑ i, cost j i (cutWeight step (j+1) (n+1-(j+1)) w i)) = _
    rw [h, cutWeight, show j+1 + (n-(j+1)) = n by
      have := Finset.mem_range.mp hj
      omega]
  · simp [cutWeight]

theorem cutWeight_nonneg (step : ℕ → A → JoinInstruction A) (j n : ℕ)
    {w : A → ℝ} (hw : ∀ i, 0 ≤ w i) (a : A) :
    0 ≤ cutWeight step j n w a := by
  induction n generalizing w with
  | zero => exact hw a
  | succ n ih => exact ih (JoinInstruction.pull_nonneg _ hw)

private def blend (t : I) (a b : ℝ) : ℝ := (1 - (t : ℝ))*a + (t : ℝ)*b

private theorem blend_mono (t : I) {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    blend t a b ≤ blend t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left hb t.2.1)

private theorem dist_chord_le {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (x y z : X) (t : I) :
    dist (g.interp x y t) z ≤ blend t (dist x z) (dist y z) := by
  have hself : g.interp z z t = z := by
    apply dist_eq_zero.mp
    rw [(hs z z t).1, dist_self, mul_zero]
  simpa only [blend, hself] using paired_dist_le_of_lower hc hs x y z z t

theorem pairPotential_pull {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (step : A → JoinInstruction A) (x : A → X)
    (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) :
    pairPotential (fun i => g.interp (x (step i).left) (x (step i).right) (step i).fraction) w +
      2 * (∑ i, w i ^ 2 * splitLength (x (step i).left) (x (step i).right) (step i).fraction) ≤
      pairPotential x (JoinInstruction.pull step w) := by
  classical
  let L (i : A) := x (step i).left
  let R (i : A) := x (step i).right
  let t (i : A) := (step i).fraction
  let q (i : A) := g.interp (L i) (R i) (t i)
  let H (i j : A) :=
    blend (t i) (blend (t j) (dist (L i) (L j)) (dist (L i) (R j)))
      (blend (t j) (dist (R i) (L j)) (dist (R i) (R j)))
  have hexpand : pairPotential x (JoinInstruction.pull step w) =
      ∑ i, w i * ∑ j, w j * H i j := by
    unfold pairPotential
    rw [JoinInstruction.sum_pull_mul]
    simp only [JoinInstruction.sum_pull_mul, H, blend, L, R, t, Finset.mul_sum,
      ← Finset.sum_add_distrib, mul_add]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hpair (i j : A) : dist (q i) (q j) +
        (if i = j then 2 * splitLength (L i) (R i) (t i) else 0) ≤ H i j := by
    by_cases hij : i = j
    · subst j
      simp only [if_pos rfl, dist_self, zero_add, H, blend, splitLength]
      rw [dist_comm (R i) (L i)]
      ring_nf
      rfl
    · rw [if_neg hij, add_zero]
      apply (dist_chord_le hc hs _ _ _ _).trans
      apply blend_mono
      · rw [dist_comm (L i) (q j), dist_comm (L i) (L j), dist_comm (L i) (R j)]
        exact dist_chord_le hc hs _ _ _ _
      · rw [dist_comm (R i) (q j), dist_comm (R i) (L j), dist_comm (R i) (R j)]
        exact dist_chord_le hc hs _ _ _ _
  rw [hexpand]
  change pairPotential q w + 2 * (∑ i, w i ^ 2 * splitLength (L i) (R i) (t i)) ≤ _
  calc
    _ = ∑ i, w i * ∑ j, w j * (dist (q i) (q j) +
        (if i = j then 2 * splitLength (L i) (R i) (t i) else 0)) := by
      unfold pairPotential
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpair i j) (hw j)) (hw i)


private theorem gateSum_add_le (step : ℕ → A → JoinInstruction A)
    (cost : ℕ → A → ℝ → ℝ) (V : ℕ → (A → ℝ) → ℝ)
    (hstep : ∀ j w, (∀ i, 0 ≤ w i) →
      (∑ i, cost j i (w i)) + V (j+1) w ≤ V j (pull (step j) w))
    (n : ℕ) (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) :
    gateSum step n w cost + V n w ≤ V 0 (cutWeight step 0 n w) := by
  induction n generalizing w with
  | zero => simp [gateSum, cutWeight]
  | succ n ih =>
    rw [gateSum_succ, add_assoc, cutWeight, zero_add]
    exact (add_le_add_left (hstep n w hw) _).trans (ih _ (pull_nonneg _ hw))

private theorem gateSum_factor (step : ℕ → A → JoinInstruction A) (n : ℕ)
    (w : A → ℝ) (f : ℕ → A → ℝ → ℝ) (c : ℝ) :
    gateSum step n w (fun j i v => c * f j i v) = c * gateSum step n w f := by
  simp only [gateSum, Finset.mul_sum]

def gateLength (x : ℕ → A → X) (step : ℕ → A → JoinInstruction A) (j : ℕ) (i : A) : ℝ :=
  dist (x j (step j i).left) (x j (step j i).right)

def gateFraction (step : ℕ → A → JoinInstruction A) (j : ℕ) (i : A) : ℝ :=
  (1 - ((step j i).fraction : ℝ)) * ((step j i).fraction : ℝ)

/-- Count gates with a fraction strictly between zero and one. Endpoint copies are free. -/
def mixingGateCount (step : ℕ → A → JoinInstruction A) (n : ℕ) : ℕ :=
  ((Finset.range n ×ˢ (Finset.univ : Finset A)).filter
    (fun p => 0 < gateFraction step p.1 p.2)).card

omit [DecidableEq A] in
theorem mixingGateCount_le (step : ℕ → A → JoinInstruction A) (n : ℕ) :
    mixingGateCount step n ≤ n * Fintype.card A := by
  simpa [mixingGateCount] using Finset.card_filter_le
    (s := Finset.range n ×ˢ (Finset.univ : Finset A)) (fun p => 0 < gateFraction step p.1 p.2)

/-- A sequential program updates one register per instruction and retains the others. -/
def singleWrite (slot : ℕ → A) (instruction : ℕ → JoinInstruction A)
    (j : ℕ) (i : A) : JoinInstruction A :=
  if i = slot j then instruction j else ⟨i,i,⟨0,by constructor <;> norm_num⟩⟩

theorem mixingGateCount_singleWrite (slot : ℕ → A) (instruction : ℕ → JoinInstruction A)
    (n : ℕ) : mixingGateCount (singleWrite slot instruction) n ≤ n := by
  calc
    _ ≤ ((Finset.range n).image (fun j => (j, slot j))).card := by
      apply Finset.card_le_card
      intro p hp
      have h := Finset.mem_filter.mp hp
      have hj := (Finset.mem_product.mp h.1).1
      have hi : p.2 = slot p.1 := by
        by_contra hne
        simpa [gateFraction, singleWrite, hne] using h.2
      exact Finset.mem_image.mpr ⟨p.1,hj,Prod.ext rfl hi.symm⟩
    _ ≤ n := Finset.card_image_le.trans (by simp)

omit [Fintype A] [DecidableEq A] in
private theorem gateFraction_nonneg (step : ℕ → A → JoinInstruction A) (j : ℕ) (i : A) :
    0 ≤ gateFraction step j i :=
  mul_nonneg (sub_nonneg.mpr (step j i).fraction.2.2) (step j i).fraction.2.1

private theorem gateFraction_budget (step : ℕ → A → JoinInstruction A)
    (n : ℕ) (w : A → ℝ) :
    gateSum step n w (fun j i _ => gateFraction step j i) ≤ mixingGateCount step n / (4 : ℝ) := by
  classical
  rw [gateSum, ← Finset.sum_product (f := fun p : ℕ × A => gateFraction step p.1 p.2)]
  unfold mixingGateCount
  rw [show ∀ z : ℕ, (z : ℝ)/4 = (z : ℝ)*(1/4) by intro; ring,
    ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : 0 < gateFraction step v.1 v.2
  · rw [if_pos hv]
    unfold gateFraction
    nlinarith [sq_nonneg (((step v.1 v.2).fraction : ℝ)-1/2)]
  · rw [if_neg hv]
    exact le_of_not_gt hv

/-- The target gives unit mass to one output; lower cut weights are induced. -/
def targetWeight (target : A) (a : A) : ℝ := if a = target then 1 else 0

omit [Fintype A] in
private theorem targetWeight_nonneg (a i : A) : 0 ≤ targetWeight a i := by
  unfold targetWeight
  split <;> norm_num

theorem gate_pair_budget {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) (n : ℕ) (out : A)
    {o : X} {B : ℝ} (hin : ∀ i, dist (input (seed i)) o ≤ B) :
    gateSum step n (targetWeight out) (fun j i w =>
      w^2 * gateFraction step j i * gateLength (values g input seed step) step j i) ≤ B := by
  let x := values g input seed step
  let cost j i (w : ℝ) := w^2 * gateFraction step j i * gateLength x step j i
  have h := gateSum_add_le step (fun j i w => 2 * cost j i w)
    (fun j w => pairPotential (x j) w) (fun j w hw => by
      rw [← Finset.mul_sum, add_comm]
      simpa only [x, cost, gateFraction, gateLength, splitLength, mul_assoc] using
        pairPotential_pull hc hs (step j) (x j) w hw) n (targetWeight out) (targetWeight_nonneg out)
  rw [gateSum_factor] at h
  dsimp only at h
  have hzero : pairPotential (x n) (targetWeight out) = 0 := by
    simp [pairPotential, targetWeight, Finset.sum_ite_eq', Finset.mul_sum]
  rw [hzero, add_zero] at h
  let w₀ := cutWeight step 0 n (targetWeight out)
  have hw₀ := cutWeight_nonneg step 0 n (targetWeight_nonneg out)
  have htot : ∑ i, w₀ i = 1 := by simp [w₀, cutWeight_total, targetWeight]
  have hp : pairPotential (x 0) w₀ ≤ 2*B := calc
    _ ≤ ∑ i, w₀ i * ∑ j, w₀ j * (2*B) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw₀ i)
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw₀ j)
      have hd := dist_triangle (input (seed i)) o (input (seed j))
      rw [dist_comm o] at hd
      change dist (input (seed i)) (input (seed j)) ≤ 2*B
      linarith [hin i, hin j]
    _ = _ := by simp only [← Finset.sum_mul, htot, one_mul]
  linarith [h.trans hp]

private theorem gate_linear_budget {g : Interpolation X}
    (input : ι → X) (seed : A → ι) (step : ℕ → A → JoinInstruction A) (n : ℕ) (out : A)
    (f : X → ℝ) (cost : ℕ → A → ℝ) (B : ℝ)
    (hin : ∀ i, f (input (seed i)) ≤ B)
    (hstep : ∀ j i, cost j i + f (values g input seed step (j+1) i) ≤
      blend (step j i).fraction
        (f (values g input seed step j (step j i).left))
        (f (values g input seed step j (step j i).right))) :
    gateSum step n (targetWeight out) (fun j i w => w * cost j i) +
      f (values g input seed step n out) ≤ B := by
  let V j (w : A → ℝ) := ∑ i, w i * f (values g input seed step j i)
  have h := gateSum_add_le step (fun j i w => w * cost j i) V (fun j w hw => by
    simp only [V, ← Finset.sum_add_distrib, ← mul_add, JoinInstruction.sum_pull_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstep j i) (hw i))
      n (targetWeight out) (targetWeight_nonneg out)
  have htarget : V n (targetWeight out) = f (values g input seed step n out) := by
    simp [V, targetWeight, ite_mul]
  rw [htarget] at h
  refine h.trans ?_
  let w₀ := cutWeight step 0 n (targetWeight out)
  have htot : ∑ i, w₀ i = 1 := by simp [w₀, cutWeight_total, targetWeight]
  calc
    V 0 w₀ ≤ ∑ i, w₀ i * B := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hin i)
        (cutWeight_nonneg step 0 n (targetWeight_nonneg out) i)
    _ = B := by rw [← Finset.sum_mul, htot, one_mul]


private theorem triple_holder_budget {J : Type} (s : Finset J) (u a b c : J → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hfactor : ∀ i ∈ s, a i * b i * c i = u i ^ 3)
    {U V W : ℝ} (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hA : ∑ i ∈ s, a i ≤ U) (hB : ∑ i ∈ s, b i ≤ V) (hC : ∑ i ∈ s, c i ≤ W) :
    (∑ i ∈ s, u i)^3 ≤ U*V*W := by
  let r := (U*V*W) ^ ((1 : ℝ)/3)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hrcube : r^3 = U*V*W := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ U*V*W)]
    norm_num
  have hpoint (i : J) (hi : i ∈ s) : u i / r ≤ (1/3 : ℝ) * (a i/U + b i/V + c i/W) := by
    have h := Real.geom_mean_le_arith_mean3_weighted
      (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (0 : ℝ) ≤ 1/3)
      (by norm_num : (0 : ℝ) ≤ 1/3)
      (div_nonneg (ha i hi) hU.le) (div_nonneg (hb i hi) hV.le)
      (div_nonneg (hc i hi) hW.le) (by norm_num)
    rw [← Real.mul_rpow (div_nonneg (ha i hi) hU.le) (div_nonneg (hb i hi) hV.le),
      ← Real.mul_rpow (mul_nonneg (div_nonneg (ha i hi) hU.le) (div_nonneg (hb i hi) hV.le)) (div_nonneg (hc i hi) hW.le),
      div_mul_div_comm, div_mul_div_comm, hfactor i hi,
      Real.div_rpow (pow_nonneg (hu i hi) _) (by positivity), ← Real.rpow_natCast_mul (hu i hi)] at h
    norm_num at h
    linarith
  have hsum : (∑ i ∈ s, u i) / r ≤ 1 := calc
    _ = ∑ i ∈ s, u i / r := Finset.sum_div _ _ _
    _ ≤ ∑ i ∈ s, (1/3 : ℝ)*(a i / U + b i / V + c i / W) :=
      Finset.sum_le_sum fun i hi => hpoint i hi
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, ← Finset.sum_div]
      have h₁ := (div_le_one hU).2 hA
      have h₂ := (div_le_one hV).2 hB
      have h₃ := (div_le_one hW).2 hC
      linarith
  rw [← hrcube]
  exact pow_le_pow_left₀ (Finset.sum_nonneg hu) ((div_le_one hr).mp hsum) _

/-- The gate budget bounds the total collected mass times the linear split length. -/
theorem gate_length_cube_le {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) (n : ℕ) (out : A)
    {o : X} {B T : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hin : ∀ i, dist (input (seed i)) o ≤ B)
    (hcount : mixingGateCount step n / (4 : ℝ) ≤ T) :
    (gateSum step n (targetWeight out) (fun j i w =>
      w * gateFraction step j i * gateLength (values g input seed step) step j i))^3 ≤ B^3*T := by
  let x := values g input seed step
  let f := gateFraction step
  let ℓ := gateLength x step
  let w := targetWeight out
  have hpair := gate_pair_budget hc hs input seed step n out hin
  have hvar := gate_linear_budget (g := g) input seed step n out (fun y => dist y o ^ 2)
    (fun j i => f j i * ℓ j i ^ 2) (B^2) (fun i => pow_le_pow_left₀ dist_nonneg (hin i) _)
    (fun j i => by
      have h := hc o (x j (step j i).left) (x j (step j i).right) (step j i).fraction
      dsimp only [blend, f, ℓ, gateFraction, gateLength]
      change (1-((step j i).fraction : ℝ))*((step j i).fraction : ℝ) *
        dist (x j (step j i).left) (x j (step j i).right)^2 + _ ≤ _
      simpa only [splitCost, x, values, mul_assoc] using (le_sub_iff_add_le.mp h))
  have hbvar : gateSum step n w (fun j i v => v * f j i * ℓ j i ^ 2) ≤ B^2 := by
    have hh := (le_add_of_nonneg_right (sq_nonneg (dist (x n out) o))).trans hvar
    simpa only [x, w, mul_assoc] using hh
  have hfrac := (gateFraction_budget step n w).trans hcount
  let s := Finset.range n ×ˢ (Finset.univ : Finset A)
  let mass (p : ℕ × A) := cutWeight step (p.1+1) (n-(p.1+1)) w p.2
  have hw p : 0 ≤ mass p := cutWeight_nonneg step _ _ (targetWeight_nonneg out) _
  have hf (p : ℕ × A) : 0 ≤ f p.1 p.2 := gateFraction_nonneg step _ _
  have hl (p : ℕ × A) : 0 ≤ ℓ p.1 p.2 := dist_nonneg
  have h := triple_holder_budget s
    (fun p => mass p * f p.1 p.2 * ℓ p.1 p.2)
    (fun p => (mass p)^2 * f p.1 p.2 * ℓ p.1 p.2)
    (fun p => mass p * f p.1 p.2 * (ℓ p.1 p.2)^2)
    (fun p => f p.1 p.2)
    (fun p _ => mul_nonneg (mul_nonneg (hw p) (hf p)) (hl p))
    (fun p _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hf p)) (hl p))
    (fun p _ => mul_nonneg (mul_nonneg (hw p) (hf p)) (sq_nonneg _))
    (fun p _ => hf p) (fun p _ => by ring)
    hB (pow_pos hB _) hT
    (by simpa only [s, Finset.sum_product, gateSum, mass, w, f, ℓ, x] using hpair)
    (by simpa only [s, Finset.sum_product, gateSum, mass] using hbvar)
    (by simpa only [s, Finset.sum_product, gateSum, f] using hfrac)
  rw [show B * B^2 * T = B^3*T by ring] at h
  simpa only [s, Finset.sum_product, gateSum, mass, w, f, ℓ, x] using h

omit [Fintype A] [DecidableEq A] in
theorem values_mem_ball {g : Interpolation X} (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) {o : X} {B : ℝ}
    (hin : ∀ i, input (seed i) ∈ closedBall o B) (j : ℕ) (i : A) :
    values g input seed step j i ∈ closedBall o B := by
  induction j generalizing i with
  | zero => exact hin i
  | succ j ih => exact g.mem_closedBall (ih _) (ih _) _

/-- With at most (m^{3/2}/2) counted joins, the replay satisfies the depth-(m) height ceiling. -/
theorem gate_height_le {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (input : ι → X) (seed : A → ι)
    (step : ℕ → A → JoinInstruction A) (n : ℕ) (out : A)
    {o : X} {B C m : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hm : 0 < m)
    (f : X → ℝ) (hf : LinearChordDefect g (closedBall o B) f C)
    (hin : ∀ i, input (seed i) ∈ closedBall o B) (hzero : ∀ i, f (input (seed i)) ≤ 0)
    (hcount : 4 * (mixingGateCount step n : ℝ)^2 ≤ m^3) :
    f (values g input seed step n out) ≤ C * B * Real.sqrt m / 2 := by
  let T := (Real.sqrt m / 2)^3
  have hr : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hr2 : (Real.sqrt m)^2 = m := Real.sq_sqrt hm.le
  have ht : 0 < T := by dsimp [T]; positivity
  have hcount' : mixingGateCount step n / (4 : ℝ) ≤ T := by
    apply le_of_sq_le_sq _ ht.le
    have he : T^2 = m^3/64 := by
      dsimp [T]
      rw [show ((Real.sqrt m / 2)^3)^2 = ((Real.sqrt m)^2)^3/64 by ring, hr2]
    rw [he]
    nlinarith only [hcount]
  have hcube := gate_length_cube_le hc hs input seed step n out hB ht
    (fun i => mem_closedBall.mp (hin i)) hcount'
  let x := values g input seed step
  let ℓ := fun j i => gateFraction step j i * gateLength x step j i
  have hlinear : f (x n out) ≤ C * gateSum step n (targetWeight out) (fun j i w => w * ℓ j i) := by
    have H := gate_linear_budget (g := g) input seed step n out f
      (fun j i => -C * ℓ j i) 0 hzero (fun j i => by
        have H := hf _ (values_mem_ball (g := g) input seed step hin j (step j i).left)
          _ (values_mem_ball (g := g) input seed step hin j (step j i).right) (step j i).fraction
        dsimp only [blend, ℓ, gateFraction, gateLength, x]
        rw [mul_comm ((step j i).fraction : ℝ) (1-((step j i).fraction : ℝ))] at H
        rw [values]
        linarith only [H])
    have heq : gateSum step n (targetWeight out) (fun j i w => w * (-C * ℓ j i)) =
        -C * gateSum step n (targetWeight out) (fun j i w => w * ℓ j i) := by
      rw [← gateSum_factor]
      simp only [mul_left_comm]
    rw [heq] at H
    linarith only [H]
  have hcubed : (gateSum step n (targetWeight out) (fun j i w => w * ℓ j i))^3 ≤
      (B * (Real.sqrt m/2))^3 := by
    rw [mul_pow]
    simpa only [T, ℓ, x, mul_assoc] using hcube
  have hle : gateSum step n (targetWeight out) (fun j i w => w * ℓ j i) ≤ B*(Real.sqrt m/2) := by
    apply le_of_not_gt
    intro hlt
    have H := pow_lt_pow_left₀ hlt (by positivity : 0 ≤ B*(Real.sqrt m/2)) (by decide : 3 ≠ 0)
    exact (not_lt_of_ge hcubed) H
  exact hlinear.trans ((mul_le_mul_of_nonneg_left hle hC).trans_eq (by ring))

end ReplayFlow
end
end KKM.InterpolationTreeClipping.Oracle
