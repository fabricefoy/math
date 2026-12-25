import InterpolationMarkedFlow

namespace InterpolationStripFlow

open InterpolationFrontier

/-- A shifted distance changes the external evaluation points by opposite
translations in the two ordered cross terms. -/
def shiftedPairGain {A : Type*} (atoms : Finset A) (v y : A → ℝ)
    (x l r p w d selfGain : ℝ) : ℝ :=
  selfGain + w * ∑ i ∈ atoms, v i * distanceGain x l r p (y i-d) +
    w * ∑ i ∈ atoms, v i * distanceGain x l r p (y i+d)

/-- The self term can be dropped for a nonzero shift. The two bands account
for the two ordered cross terms. -/
theorem shifted_gain_bands {A : Type*} (atoms : Finset A) (v y : A → ℝ)
    {x l r p w d selfGain : ℝ}
    (hv : ∀ i ∈ atoms, 0 ≤ v i) (hw : 0 ≤ w) (hs : 0 ≤ selfGain)
    (hp : 1/3 ≤ p) (hp₁ : p ≤ 2/3) (hl : l ≤ x) (hr : x ≤ r)
    (hlen : 2 ≤ r-l) (hx : x = (1-p)*l+p*r) :
    (4/9)*w*((∑ i ∈ atoms, if y i-d = x then v i else 0) +
      (∑ i ∈ atoms, if y i+d = x then v i else 0)) ≤
      shiftedPairGain atoms v y x l r p w d selfGain := by
  classical
  have hq : 2/9 ≤ p*(1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp₁)]
  have hb : 4/9 ≤ p*(1-p)*(r-l) := by
    have h := mul_le_mul hq hlen (by norm_num : 0 ≤ (2:ℝ)) (by linarith : 0 ≤ p*(1-p))
    norm_num at h
    exact h
  have hsum (a : ℝ) :
      (4/9)*(∑ i ∈ atoms, if y i+a = x then v i else 0) ≤
        ∑ i ∈ atoms, v i * distanceGain x l r p (y i+a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases he : y i+a = x
    · rw [if_pos he, he, distanceGain_same hl hr hx, mul_comm (4/9 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hv i hi)
    · rw [if_neg he, mul_zero]
      exact mul_nonneg (hv i hi)
        (distanceGain_nonneg (by linarith) (by linarith) hx)
  have hleft := mul_le_mul_of_nonneg_left (hsum (-d)) hw
  have hright := mul_le_mul_of_nonneg_left (hsum d) hw
  simp only [← sub_eq_add_neg] at hleft
  unfold shiftedPairGain
  nlinarith

/-- Jensen for the two independent children of the same atom. Both
differences have mean zero, leaving the constant shift as their mean. -/
theorem shifted_self_nonneg {l r p d : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    |d| ≤ ((1-p)^2+p^2)*|d| + (1-p)*p*(|d+(r-l)|+|d-(r-l)|) := by
  have h : 2*|d| ≤ |d+(r-l)|+|d-(r-l)| := by
    have h := abs_add_le (d+(r-l)) (d-(r-l))
    rw [show d+(r-l)+(d-(r-l)) = 2*d by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    exact h
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr hp₁) hp)
  nlinarith

/-- The initial atom already has shifted potential |d|. The available
increase in the shifted potential is just the horizontal span. -/
theorem shifted_budget (potential w band : ℕ → ℝ) (N : ℕ) (span : ℝ)
    (hstep : ∀ j < N, (4/9)*w j*band j ≤ potential (j+1)-potential j)
    (hspan : potential N-potential 0 ≤ span) :
    ∑ j ∈ Finset.range N, w j*band j ≤ (9/4)*span := by
  have h : (4/9)*(∑ j ∈ Finset.range N, w j*band j) ≤ span := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (f := potential)] at *
    exact (Finset.sum_le_sum (fun j hj => by
      simpa [mul_assoc] using hstep j (Finset.mem_range.mp hj))).trans hspan
  linarith

abbrev Vertex := ℤ × ℤ × ℤ

def rawStep (v : Vertex) (d : ℤ) : Vertex :=
  (v.1+1+(if v.1%4 = 0 ∧ d = 1 then 4 else 0), v.2.1+d,
    v.2.2+(if v.1%2 = 0 then d else -d))

def Edge (v z : Vertex) : Prop := z = rawStep v (-1) ∨ z = rawStep v 1

def returns (j n : ℤ) : Vertex :=
  (n, if n%4 = 1 then -1 else if n%4 = 3 then 1 else 0,
    4*j-(if n%4 = 0 then 0 else if n%4 = 2 then 2 else 1))

theorem return_edge (j n : ℤ) : Edge (returns j n) (returns j (n+1)) := by
  have h : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases h with h | h | h | h
  · left
    have h' : (n+1)%4 = 1 := by omega
    have h₂ : n%2 = 0 := by omega
    simp [returns, rawStep, h, h', h₂]
    omega
  · right
    have h' : (n+1)%4 = 2 := by omega
    have h₂ : n%2 = 1 := by omega
    simp [returns, rawStep, h, h', h₂]
    omega
  · right
    have h' : (n+1)%4 = 3 := by omega
    have h₂ : n%2 = 0 := by omega
    simp [returns, rawStep, h, h', h₂]
    omega
  · left
    have h' : (n+1)%4 = 0 := by omega
    have h₂ : n%2 = 1 := by omega
    simp [returns, rawStep, h, h', h₂]

theorem return_strip (j n : ℤ) : |(returns j n).2.1| ≤ 1 := by
  unfold returns
  dsimp
  split_ifs <;> norm_num

theorem return_disjoint {i j n m : ℤ} (e : returns i n = returns j m) : i = j := by
  have ht : n = m := congrArg Prod.fst e
  subst m
  have hy := congrArg (fun v : Vertex => v.2.2) e
  simp only [returns] at hy
  omega

theorem return_anchor (j k : ℤ) : returns j (4*k) = (4*k, 0, 4*j) := by
  have h : (4*k)%4 = 0 := by omega
  simp [returns, h]

def Reach := Relation.ReflTransGen Edge

theorem bridge_down (t y : ℤ) (ht : t%4 = 0) :
    Reach (t,0,y) (t+4,0,y-4) := by
  have e0 : Edge (t,0,y) (t+1,-1,y-1) := by
    left
    have h₄ : (t)%4 = 0 := by omega
    have h₂ : (t)%2 = 0 := by omega
    simp [rawStep, h₄, h₂]
    omega
  have e1 : Edge (t+1,-1,y-1) (t+2,0,y-2) := by
    right
    have h₄ : (t+1)%4 = 1 := by omega
    have h₂ : (t+1)%2 = 1 := by omega
    simp [rawStep, h₄, h₂]
    omega
  have e2 : Edge (t+2,0,y-2) (t+3,-1,y-3) := by
    left
    have h₄ : (t+2)%4 = 2 := by omega
    have h₂ : (t+2)%2 = 0 := by omega
    simp [rawStep, h₄, h₂]
    omega
  have e3 : Edge (t+3,-1,y-3) (t+4,0,y-4) := by
    right
    have h₄ : (t+3)%4 = 3 := by omega
    have h₂ : (t+3)%2 = 1 := by omega
    simp [rawStep, h₄, h₂]
    omega
  exact (((Relation.ReflTransGen.single e0).tail e1).tail e2).tail e3

theorem bridge_up (t y : ℤ) (ht : t%4 = 0) :
    Reach (t,0,y) (t+8,0,y+4) := by
  have e0 : Edge (t,0,y) (t+5,1,y+1) := by
    right
    have h₄ : (t)%4 = 0 := by omega
    have h₂ : (t)%2 = 0 := by omega
    simp [rawStep, h₄, h₂]
    omega
  have e1 : Edge (t+5,1,y+1) (t+6,0,y+2) := by
    left
    have h₄ : (t+5)%4 = 1 := by omega
    have h₂ : (t+5)%2 = 1 := by omega
    simp [rawStep, h₄, h₂]
    omega
  have e2 : Edge (t+6,0,y+2) (t+7,1,y+3) := by
    right
    have h₄ : (t+6)%4 = 2 := by omega
    have h₂ : (t+6)%2 = 0 := by omega
    simp [rawStep, h₄, h₂]
    omega
  have e3 : Edge (t+7,1,y+3) (t+8,0,y+4) := by
    left
    have h₄ : (t+7)%4 = 3 := by omega
    have h₂ : (t+7)%2 = 1 := by omega
    simp [rawStep, h₄, h₂]
    omega
  exact (((Relation.ReflTransGen.single e0).tail e1).tail e2).tail e3

/-- Every positive transverse channel has vertices on both sides of the
origin in reachability, before any topological order is selected. -/
theorem channel_straddles (j : ℕ) :
    Reach (returns (j : ℤ) (-4*(j : ℤ))) (0,0,0) ∧
      Reach (0,0,0) (returns (j : ℤ) (8*(j : ℤ))) := by
  have h₁ : -4*(j : ℤ) = 4*(-(j : ℤ)) := by ring
  have h₂ : 8*(j : ℤ) = 4*(2*(j : ℤ)) := by ring
  rw [h₁, h₂, return_anchor, return_anchor]
  rw [← h₁, ← h₂]
  clear h₁ h₂
  induction j with
  | zero =>
    change Reach (0,0,0) (0,0,0) ∧ Reach (0,0,0) (0,0,0)
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | succ j ih =>
    have hd := bridge_down (-4*((j+1 : ℕ) : ℤ)) (4*((j+1 : ℕ) : ℤ)) (by omega)
    have hu := bridge_up (8*(j : ℤ)) (4*(j : ℤ)) (by omega)
    rw [show -4*((j+1 : ℕ) : ℤ)+4 = -4*(j : ℤ) by omega,
      show 4*((j+1 : ℕ) : ℤ)-4 = 4*(j : ℤ) by omega] at hd
    rw [show 8*(j : ℤ)+8 = 8*((j+1 : ℕ) : ℤ) by omega,
      show 4*(j : ℤ)+4 = 4*((j+1 : ℕ) : ℤ) by omega] at hu
    exact ⟨hd.trans ih.1, ih.2.trans hu⟩

/-- The cut may be any total topological order. Only its before-root
predicate is used, so no real-valued representation of that order is needed. -/
theorem channel_crosses (past : Vertex → Prop) [DecidablePred past]
    (hdown : ∀ v z, Edge v z → past z → past v)
    (hroot : ¬ past (0,0,0)) (hanc : ∀ v, Reach v (0,0,0) → v ≠ (0,0,0) → past v)
    (j : ℕ) (hj : 0 < j) :
    ∃ n : ℤ, past (returns (j : ℤ) n) ∧ ¬ past (returns (j : ℤ) (n+1)) := by
  obtain ⟨hpre, hpost⟩ := channel_straddles j
  have hpre' : past (returns (j : ℤ) (-4*(j : ℤ))) := by
    apply hanc _ hpre
    intro he
    have ht := congrArg Prod.fst he
    simp only [returns] at ht
    omega
  have hclosed {v z : Vertex} (he : Reach v z) : past z → past v := by
    induction he with
    | refl => exact id
    | tail _ hd ih => exact fun h => ih (hdown _ _ hd h)
  have hpost' : ¬ past (returns (j : ℤ) (8*(j : ℤ))) :=
    fun h => hroot (hclosed hpost h)
  by_contra! h
  have walk (k : ℕ) : past (returns (j : ℤ) (-4*(j : ℤ)+(k:ℤ))) := by
    induction k with
    | zero => simpa using hpre'
    | succ k ih =>
      simpa [Nat.cast_succ, add_assoc] using h _ ih
  have he := walk (12*j)
  apply hpost'
  convert he using 2
  omega

/-- Strict convexity certificate for the bounded test used to compare
an incoming load with the average of its block predecessors. -/
theorem reciprocal_jensen_defect {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    (1+x)⁻¹-(1+m)⁻¹+(x-m)/(1+m)^2 =
      (x-m)^2/((1+m)^2*(1+x)) := by
  have hx' : (1+x) ≠ 0 := by positivity
  have hm' : (1+m) ≠ 0 := by positivity
  field_simp
  ring

theorem path_load_floor (H : ℕ → ℝ) (hstep : ∀ n, H n/2 ≤ H (n+1)) (n : ℕ) :
    H 0 / (2:ℝ)^n ≤ H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← div_div]
    exact (div_le_div_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 2)).trans (hstep n)

/-- Each chosen crossing gives a distinct edge. An edge lower bound changes
the number of channels into a bound on total flux. -/
theorem channel_flux_ge (indices : Finset ℤ) (n : ℤ → ℤ) (F : Vertex × Vertex → ℝ)
    {c : ℝ} (h : ∀ j ∈ indices, c ≤ F (returns j (n j), returns j (n j+1))) :
    (indices.card : ℝ)*c ≤
      ∑ e ∈ indices.image (fun j => (returns j (n j), returns j (n j+1))), F e := by
  classical
  have hinj : Function.Injective (fun j => (returns j (n j), returns j (n j+1))) := by
    intro i j e
    exact return_disjoint (congrArg Prod.fst e)
  rw [Finset.sum_image (hinj.injOn)]
  calc
    _ = ∑ _ ∈ indices, c := by simp
    _ ≤ _ := Finset.sum_le_sum h

end InterpolationStripFlow
