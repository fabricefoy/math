import InterpolationJointSlope

open scoped BigOperators

namespace KKM.InterpolationSparseSlope

/-- Replay a word starting at a specified cut. The two successor maps may
change with the cut. -/
def followWord {V : Type*} (next : ℕ → V → Bool → V) :
    List Bool → ℕ → V → V
  | [], _, v => v
  | b :: bs, j, v => followWord next bs (j+1) (next j v b)

/-- Regularity only along the selected word, including cut changes. -/
def cleanWord {V S : Type*} (next : ℕ → V → Bool → V)
    (stateNext : ℕ → S → Bool → S) (label : ℕ → V → S) :
    List Bool → ℕ → V → Prop
  | [], _, _ => True
  | b :: bs, j, v =>
    label (j+1) (next j v b) = stateNext j (label j v) b ∧
      cleanWord next stateNext label bs (j+1) (next j v b)

/-- A clean word preserves the transported label even when other
traversals are exceptional. -/
theorem followWord_label {V S : Type*} (next : ℕ → V → Bool → V)
    (stateNext : ℕ → S → Bool → S) (label : ℕ → V → S)
    (word : List Bool) (j : ℕ) (v : V)
    (h : cleanWord next stateNext label word j v) :
    label (j+word.length) (followWord next word j v) =
      followWord stateNext word j (label j v) := by
  induction word generalizing j v with
  | nil => simp [followWord]
  | cons b bs ih =>
    simp only [followWord, List.length_cons]
    rw [show j+(bs.length+1)=j+1+bs.length by omega, ih _ _ h.2, h.1]

/-- The same clean word from two matching labels gives matching labels
at the future cut. -/
theorem clean_words_match {V S : Type*} (next : ℕ → V → Bool → V)
    (stateNext : ℕ → S → Bool → S) (label : ℕ → V → S)
    (word : List Bool) (j : ℕ) (v w : V)
    (hv : cleanWord next stateNext label word j v)
    (hw : cleanWord next stateNext label word j w) (h : label j v = label j w) :
    label (j+word.length) (followWord next word j v) =
      label (j+word.length) (followWord next word j w) := by
  rw [followWord_label next stateNext label word j v hv,
    followWord_label next stateNext label word j w hw, h]

/-- Two start labels agree if there are more sheets than states. -/
theorem pair_of_matching_sheets {S : Type*} [Fintype S] {k : ℕ}
    (hk : Fintype.card S < k) (label : Fin k → S) :
    ∃ i j, i ≠ j ∧ label i = label j :=
  Fintype.exists_ne_map_eq_of_card_lt label (by simpa using hk)

/-- Each bad start supplies a charged exception of mass at least the
starting floor times the lower probability of the offending word. -/
theorem bad_start_count {I : Type*} (bad : Finset I) (charge : I → ℝ)
    (floor prob budget : ℝ)
    (hfloor : ∀ i ∈ bad, floor*prob ≤ charge i)
    (hbudget : ∑ i ∈ bad, charge i ≤ budget) :
    (bad.card : ℝ)*floor*prob ≤ budget := by
  calc
    _ = ∑ _i ∈ bad, floor*prob := by simp [mul_assoc]
    _ ≤ ∑ i ∈ bad, charge i := Finset.sum_le_sum hfloor
    _ ≤ _ := hbudget

/-- A bound on the number of windows that use an edge gives the same
bound on how often its error can be charged. -/
theorem charged_overlap {I E : Type*} (wins : Finset I) (edges : Finset E)
    (count : I → E → ℝ) (err : E → ℝ) (H : ℝ)
    (herr : ∀ e ∈ edges, 0 ≤ err e)
    (hoverlap : ∀ e ∈ edges, ∑ i ∈ wins, count i e ≤ H) :
    (∑ i ∈ wins, ∑ e ∈ edges, count i e*err e) ≤ H*(∑ e ∈ edges, err e) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun e he => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hoverlap e he) (herr e he)

/-- A price paid in every good window yields a lower bound for the
original error after accounting for overlap. -/
theorem retained_window_price {I E : Type*} (wins : Finset I) (edges : Finset E)
    (count : I → E → ℝ) (err : E → ℝ) (H price : ℝ)
    (herr : ∀ e ∈ edges, 0 ≤ err e)
    (hoverlap : ∀ e ∈ edges, ∑ i ∈ wins, count i e ≤ H)
    (hprice : ∀ i ∈ wins, price ≤ ∑ e ∈ edges, count i e*err e) :
    (wins.card : ℝ)*price ≤ H*(∑ e ∈ edges, err e) := by
  calc
    _ = ∑ _i ∈ wins, price := by simp
    _ ≤ ∑ i ∈ wins, ∑ e ∈ edges, count i e*err e := Finset.sum_le_sum hprice
    _ ≤ _ := charged_overlap wins edges count err H herr hoverlap

/-- A long enough strip makes four bounded correction values negligible
beside a fixed gap in the measured secants. -/
theorem matched_strip_price {n : ℕ} {T gap C delta price : ℝ}
    (hlarge : 8*C*delta ≤ (n : ℝ)*gap*T)
    (hbound : (n : ℝ)*gap*T-4*(C*delta) ≤ price) :
    (n : ℝ)*gap*T/2 ≤ price := by
  linarith only [hlarge,hbound]

/-- Pointwise slope separation on an interval gives the signed
separation of its two transverse secants. -/
theorem separated_secants (f g df dg : ℝ → ℝ) {l r s₀ s₁ : ℝ}
    (hlr : l ≤ r)
    (hf : ∀ x ∈ Set.Icc l r, HasDerivAt f (df x) x)
    (hg : ∀ x ∈ Set.Icc l r, HasDerivAt g (dg x) x)
    (h₀ : ∀ x ∈ Set.Icc l r, s₀ ≤ df x)
    (h₁ : ∀ x ∈ Set.Icc l r, dg x ≤ s₁) :
    (s₀-s₁)*(r-l) ≤ (f r-f l)-(g r-g l) := by
  have hF := (convex_Icc l r).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (C := s₀) (fun x hx => by
      rw [(hf x (interior_subset hx)).deriv]
      exact h₀ x (interior_subset hx))
    l ⟨le_rfl,hlr⟩ r ⟨hlr,le_rfl⟩ hlr
  have hG := (convex_Icc l r).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (C := s₁) (fun x hx => by
      rw [(hg x (interior_subset hx)).deriv]
      exact h₁ x (interior_subset hx))
    l ⟨le_rfl,hlr⟩ r ⟨hlr,le_rfl⟩ hlr
  rw [sub_mul]
  exact sub_le_sub hF hG

end KKM.InterpolationSparseSlope
