import InterpolationTwoValueCycles

open Set
open scoped BigOperators unitInterval

namespace KKM.InterpolationReturnNonadditivity

/-- A common change of height at the destination has no effect on the
two-slot test. Charge the individual errors of the three actual words. -/
theorem shifted_return_test {a b shift eAA eAB eBB u v : ℝ}
    (haa : 2*a+shift+eAA = u ∨ 2*a+shift+eAA = v)
    (hab : a+b+shift+eAB = u ∨ a+b+shift+eAB = v)
    (hbb : 2*b+shift+eBB = u ∨ 2*b+shift+eBB = v) :
    |a-b| ≤ |eAA|+|eAB|+|eBB| := by
  have haaLo := neg_abs_le eAA
  have haaHi := le_abs_self eAA
  have habLo := neg_abs_le eAB
  have habHi := le_abs_self eAB
  have hbbLo := neg_abs_le eBB
  have hbbHi := le_abs_self eBB
  apply abs_le.mpr
  rcases haa with haa | haa <;> rcases hab with hab | hab <;> rcases hbb with hbb | hbb <;>
    constructor <;> linarith only
      [haa, hab, hbb, haaLo, haaHi, habLo, habHi, hbbLo, hbbHi,
        abs_nonneg eAA, abs_nonneg eAB, abs_nonneg eBB]

/-- Conversion from a return-word error to its transported error.
A conditional probability floor suffices for the selected words. -/
theorem weighted_return_test {a b shift eAA eAB eBB u v w pAA pAB pBB p : ℝ}
    (hp : 0 < p) (hw : 0 ≤ w)
    (hAA : p ≤ pAA) (hAB : p ≤ pAB) (hBB : p ≤ pBB)
    (haa : 2*a+shift+eAA = u ∨ 2*a+shift+eAA = v)
    (hab : a+b+shift+eAB = u ∨ a+b+shift+eAB = v)
    (hbb : 2*b+shift+eBB = u ∨ 2*b+shift+eBB = v) :
    w*|a-b| ≤ (w*pAA*|eAA|+w*pAB*|eAB|+w*pBB*|eBB|)/p := by
  apply (le_div_iff₀ hp).2
  have h := mul_le_mul_of_nonneg_left (shifted_return_test haa hab hbb)
    (mul_nonneg hw hp.le)
  have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hAA (abs_nonneg eAA))
    (mul_le_mul_of_nonneg_right hAB (abs_nonneg eAB)))
    (mul_le_mul_of_nonneg_right hBB (abs_nonneg eBB))
  have H := mul_le_mul_of_nonneg_left hsum hw
  linarith only [h, H]

/-- Mass-centered residuals couple to the difference of the two expected
child centers. This term can have either sign. -/
theorem two_slot_center_pairing (m n l r p q : ℝ) (h : m+n ≠ 0) :
    let C := (m*l+n*r)/(m+n)
    m*(l-C)*p+n*(r-C)*q = (m*n/(m+n))*(r-l)*(q-p) := by
  dsimp only
  field_simp
  ring

/-- Two constant-height sheets separate into disjoint columns and then
rejoin. The physical means are exact, while the centered residual defects
have square sum `2*g^2` over a whole block of two cuts. -/
theorem alternating_sheet_center_control (g : ℝ) :
    let physicalMean (y : ℝ) := (y+y)/2
    let separatedCenter (y : ℝ) := y
    let sharedCenter := ((-g)+g)/2
    let low := -g-sharedCenter
    let high := g-sharedCenter
    physicalMean (-g) = -g ∧ physicalMean g = g ∧
    (low*(separatedCenter (-g))+high*(separatedCenter g))/2 = g^2 ∧
    ((low-0)^2+(high-0)^2)/2+((0-low)^2+(0-high)^2)/2 = 2*g^2 := by
  dsimp only
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Symmetric steps of sizes one and two commute, so taking them in
opposite order puts the two sheets back on the same distribution. -/
theorem symmetric_steps_commute (f : ℤ → ℝ) (x k l : ℤ) :
    ((f (x-k-l)+f (x-k+l))/2+(f (x+k-l)+f (x+k+l))/2)/2 =
    ((f (x-l-k)+f (x-l+k))/2+(f (x+l-k)+f (x+l+k))/2)/2 := by
  rw [show x-l-k = x-k-l by omega, show x-l+k = x+k-l by omega,
      show x+l-k = x-k+l by omega, show x+l+k = x+k+l by omega]
  ring

/-- At the intermediate cut the unit and double steps have distinct
parities, when the starting columns have a common parity. -/
theorem intermediate_sheets_disjoint {x y : ℤ} (h : x % 2 = y % 2) :
    x-1 ≠ y-2 ∧ x-1 ≠ y+2 ∧ x+1 ≠ y-2 ∧ x+1 ≠ y+2 := by omega

open KKM.InterpolationTreeClipping.Oracle.ReplayFlow in
open KKM.InterpolationTwoValueCycles in
/-- With a bounded endpoint potential, only the remaining edge error
needs weighted absolute control. -/
theorem charge_with_endpoint_correction (c : ℝ → ℝ)
    {K M t l r z slope phi dy e : ℝ}
    (hK : 0 ≤ K) (ht : t ∈ Icc 0 1) (hs : |slope| ≤ M)
    (hdy : dy = slope*(r-l)+phi+e)
    (hc : ∀ x, |c x| ≤ 1) (hlip : ∀ x y, |c x-c y| ≤ K*|x-y|) :
    let x := (1-t)*l+t*r
    let A := c x-((1-t)*c l+t*c r)
    |(A/(r-l))*dy - (slope*c z-((1-t)*(slope*c l)+t*(slope*c r)))|
      ≤ M*K*|x-z|+2*K*(t*(1-t))*|phi|+2*K*(t*(1-t))*|e| := by
  let x := (1-t)*l+t*r
  let A := c x-((1-t)*c l+t*c r)
  let P := slope*c z-((1-t)*(slope*c l)+t*(slope*c r))
  change |(A/(r-l))*dy-P| ≤ _
  rw [show (A/(r-l))*dy-P =
    ((A/(r-l))*(slope*(r-l)+phi)-P)+(A/(r-l))*e by rw [hdy]; ring]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact phase_charge_from_state_potential c hK ht hs rfl hc hlip
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (phase_secant_bound c hK ht hlip) (abs_nonneg _)

/-- Choose one complete test window at no more than its weighted average
error. Zero-mass windows play no part in the choice. -/
theorem choose_weighted_window {Idx : Type*} (s : Finset Idx) (w err : Idx → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < ∑ i ∈ s, w i) :
    ∃ i ∈ s, 0 < w i ∧ (∑ j ∈ s, w j)*err i ≤ ∑ j ∈ s, w j*err j := by
  let total := ∑ j ∈ s, w j
  let avg := (∑ j ∈ s, w j*err j)/total
  have htotal : 0 < total := hm
  by_contra! H
  have hsome : ∃ i ∈ s, 0 < w i := by
    by_contra! h
    have h0 := Finset.sum_nonpos h
    linarith only [hm, h0]
  have hle (i : Idx) (hi : i ∈ s) : w i*avg ≤ w i*err i := by
    rcases (hw i hi).eq_or_lt with hzero | hp
    · simp [← hzero]
    · exact (mul_lt_mul_of_pos_left ((div_lt_iff₀ htotal).2
        (by simpa only [mul_comm] using H i hi hp)) hp).le
  obtain ⟨i, hi, hp⟩ := hsome
  have hstrict : w i*avg < w i*err i := by
    exact mul_lt_mul_of_pos_left ((div_lt_iff₀ htotal).2
      (by simpa only [mul_comm] using H i hi hp)) hp
  have hsum := Finset.sum_lt_sum hle ⟨i, hi, hstrict⟩
  rw [← Finset.sum_mul] at hsum
  have hEq : total*avg = ∑ j ∈ s, w j*err j := by
    dsimp only [avg]
    field_simp
  exact (lt_irrefl _ (hEq ▸ hsum))

/-- Weighted defects of a bounded endpoint correction can be controlled
even when its value changes appreciably at individual transitions. -/
theorem weighted_potential_defect {Idx : Type*} (s : Finset Idx) (w d e du : Idx → ℝ)
    (gamma cap : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, du i = d i+e i+gamma)
    (ht : |∑ i ∈ s, w i*du i| ≤ cap) :
    (∑ i ∈ s, w i*|du i|) ≤ cap+2*(∑ i ∈ s, w i*(|d i|+|e i|)) := by
  have he (i : Idx) (hi : i ∈ s) : |d i+e i| ≤ |d i|+|e i| := abs_add_le _ _
  have hsum : (∑ i ∈ s, w i*|d i+e i|) ≤ ∑ i ∈ s, w i*(|d i|+|e i|) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
  have hd := KKM.InterpolationTwoValueCycles.drift_from_defect s w
    (fun i => d i+e i) du gamma cap hw h ht
  have hu : (∑ i ∈ s, w i*|du i|) ≤
      ∑ i ∈ s, (w i*(|d i|+|e i|)+w i*|gamma|) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [h i hi, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add_right (he i hi) _)) (hw i hi)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ |gamma|] at hu
  linarith only [hu, hd, hsum]

/-- The phase weight on the difference of two edge errors is bounded by
the cost charged on the individual branches. -/
theorem phase_branch_error {t l r : ℝ} (ht : t ∈ Icc 0 1) :
    t*(1-t)*|r-l| ≤ (1-t)*|l|+t*|r| := by
  have hq : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hp : 0 ≤ t*(1-t) := mul_nonneg ht.1 hq
  have hl : t*(1-t) ≤ 1-t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hq
  have hr : t*(1-t) ≤ t := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (by linarith only [ht.1] : 1-t ≤ 1) ht.1
  calc
    _ ≤ t*(1-t)*(|r|+|l|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hp
    _ = t*(1-t)*|l|+t*(1-t)*|r| := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hr (abs_nonneg _))

/-- The two orders of unit and double steps have second moment increment
`5*T^2` over a block. -/
theorem sheet_block_second_moment (x T : ℝ) :
    ((x-T-2*T)^2+(x-T+2*T)^2+(x+T-2*T)^2+(x+T+2*T)^2)/4 =
      x^2+5*T^2 := by ring

/-- The alternating change of center persists on any fixed positive share
of surviving mass over diffusive depth. -/
theorem sheet_block_energy (active : ℕ → ℝ) (n : ℕ) (g : ℝ)
    (h : ∀ j ∈ Finset.range n, (3:ℝ)/4 ≤ active j) :
    (3:ℝ)/2*(n:ℝ)*g^2 ≤ ∑ j ∈ Finset.range n, active j*(2*g^2) := by
  calc
    _ = ∑ _j ∈ Finset.range n, ((3:ℝ)/4)*(2*g^2) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (h j hj) (mul_nonneg (by norm_num) (sq_nonneg g))

end KKM.InterpolationReturnNonadditivity
