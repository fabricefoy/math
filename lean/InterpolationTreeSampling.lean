import InterpolationTreeDirectional
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

/-! Finite product sampling and its exact Hilbert-space variance for balanced
interpolation trees. The original leaf law retains each leaf occurrence. -/

open Set
open scoped BigOperators unitInterval InnerProductSpace

namespace KKM.InterpolationTreeClipping

noncomputable section

namespace FiniteSampling

variable {ι κ A : Type*} [Fintype ι] [Fintype κ]

/-- Expectation with real weights and values in a real module. -/
def expect [AddCommMonoid A] [Module ℝ A] (w : ι → ℝ) (f : ι → A) : A :=
  ∑ i, w i • f i

def product (w : ι → ℝ) (v : κ → ℝ) (i : ι × κ) : ℝ := w i.1*v i.2

theorem expect_const [AddCommMonoid A] [Module ℝ A] {w : ι → ℝ} (hw : ∑ i, w i = 1) (a : A) :
    expect w (fun _ => a) = a := by
  rw [expect,← Finset.sum_smul,hw,one_smul]

theorem expect_add [AddCommMonoid A] [Module ℝ A] (w : ι → ℝ) (f g : ι → A) :
    expect w (fun i => f i+g i) = expect w f+expect w g := by
  simp only [expect,smul_add,Finset.sum_add_distrib]

theorem expect_smul [AddCommMonoid A] [Module ℝ A] (w : ι → ℝ) (c : ℝ) (f : ι → A) :
    expect w (fun i => c • f i) = c • expect w f := by
  simp only [expect,Finset.smul_sum,smul_comm (w _) c]

theorem expect_mono {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {f h : ι → ℝ} (hle : ∀ i, f i ≤ h i) :
    expect w f ≤ expect w h := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hle i) (hw i)

theorem product_total {w : ι → ℝ} {v : κ → ℝ} (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    ∑ ij, product w v ij = 1 := by
  simp only [Fintype.sum_prod_type,product,← Finset.mul_sum,hv,mul_one,hw]

theorem expect_product_left [AddCommMonoid A] [Module ℝ A] (w : ι → ℝ) {v : κ → ℝ}
    (hv : ∑ j, v j = 1) (f : ι → A) :
    expect (product w v) (fun ij => f ij.1) = expect w f := by
  simp only [expect,Fintype.sum_prod_type,product,mul_smul,← Finset.smul_sum,← Finset.sum_smul,
    hv,one_smul]

theorem expect_product_right [AddCommMonoid A] [Module ℝ A] {w : ι → ℝ} (hw : ∑ i, w i = 1)
    (v : κ → ℝ) (f : κ → A) :
    expect (product w v) (fun ij => f ij.2) = expect v f := by
  simp only [expect,Fintype.sum_prod_type_right,product,mul_smul,← Finset.sum_smul,hw,one_smul]

theorem exists_le_expect {w f : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1) :
    ∃ i, f i ≤ expect w f := by
  classical
  by_contra! h
  have hi : ∃ i, 0 < w i := by
    by_contra! h'
    have he : (∑ i, w i) = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h' i) (hw i)
    rw [h₁] at he
    norm_num at he
  obtain ⟨i,hi⟩ := hi
  have hlt : expect w (fun _ => expect w f) < expect w f := by
    apply Finset.sum_lt_sum
    · exact fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw j)
    · exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (h i) hi⟩
  rw [expect_const h₁] at hlt
  exact lt_irrefl _ hlt

theorem expect_le_sqrt_second {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (f : ι → ℝ) :
    expect w f ≤ Real.sqrt (expect w (fun i => f i^2)) := by
  let m := expect w f
  have hn : 0 ≤ expect w (fun i => (f i-m)^2) := by
    rw [← expect_const h₁ 0]
    exact expect_mono hw fun i => sq_nonneg _
  have he : expect w (fun i => (f i-m)^2) = expect w (fun i => f i^2)-m^2 := by
    have hh : (fun i => (f i-m)^2) = (fun i => (f i^2 + (-2*m) • f i) + m^2) := by
      funext i
      simp only [smul_eq_mul]
      ring
    rw [hh,expect_add,expect_add,expect_smul,expect_const h₁,smul_eq_mul]
    change _ + -2*m*m + m^2 = _
    ring
  rw [he] at hn
  have hs : 0 ≤ expect w (fun i => f i^2) := by linarith [sq_nonneg m]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hs]
  linarith only [hn]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem expect_inner_product (w : ι → ℝ) (v : κ → ℝ) (f : ι → E) (h : κ → E) :
    expect (product w v) (fun ij => ⟪f ij.1,h ij.2⟫_ℝ) = ⟪expect w f,expect v h⟫_ℝ := by
  simp only [expect,Fintype.sum_prod_type,product,smul_eq_mul,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A complete binary sample of depth d consists of 2^d independent draws.
Its weight is the product of the weights of its leaves. -/
def Draw (ι : Type*) : ℕ → Type _
  | 0 => ι
  | d+1 => Draw ι d × Draw ι d

instance drawFintype (ι : Type*) [Fintype ι] (d : ℕ) : Fintype (Draw ι d) := by
  induction d with
  | zero => exact ‹Fintype ι›
  | succ d ih => exact @instFintypeProd (Draw ι d) (Draw ι d) ih ih

def drawWeight (w : ι → ℝ) (d : ℕ) : Draw ι d → ℝ :=
  match d with
  | 0 => w
  | d+1 => product (drawWeight w d) (drawWeight w d)

omit [Fintype ι] in
theorem drawWeight_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (d : ℕ) :
    ∀ s, 0 ≤ drawWeight w d s := by
  induction d with
  | zero => exact hw
  | succ d ih =>
    intro s
    change 0 ≤ drawWeight w d s.1 * drawWeight w d s.2
    exact mul_nonneg (ih _) (ih _)

theorem drawWeight_total {w : ι → ℝ} (hw : ∑ i, w i = 1) (d : ℕ) :
    ∑ s, drawWeight w d s = 1 := by
  induction d with
  | zero => exact hw
  | succ d ih => exact product_total ih ih

def half : I := ⟨1/2,by norm_num,by norm_num⟩

def drawTree {X : Type*} (x : ι → X) (d : ℕ) : Draw ι d → Tree X :=
  match d with
  | 0 => fun i => .leaf (x i)
  | n+1 => fun s => .join half (drawTree x n s.1) (drawTree x n s.2)

theorem expect_scalar_draw {X : Type*} {w : ι → ℝ} (hw : ∑ i, w i = 1)
    (x : ι → X) (f : X → ℝ) (d : ℕ) :
    expect (drawWeight w d) (fun s => (drawTree x d s).average f) = expect w (f ∘ x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let a := fun s : Draw ι d => (drawTree x d s).average f
    change expect (product (drawWeight w d) (drawWeight w d))
      (fun s => (1-(1/2:ℝ))*a s.1+(1/2:ℝ)*a s.2) = _
    simp only [← smul_eq_mul (1-(1/2:ℝ)),← smul_eq_mul (1/2:ℝ),expect_add,expect_smul,
      expect_product_left _ (drawWeight_total hw d),expect_product_right (drawWeight_total hw d)]
    change (1-(1/2:ℝ))*expect (drawWeight w d) a+(1/2:ℝ)*expect (drawWeight w d) a = _
    rw [show expect (drawWeight w d) a = expect w (f ∘ x) from ih]
    ring

theorem expect_vector_draw {X : Type*} {w : ι → ℝ} (hw : ∑ i, w i = 1)
    (x : ι → X) (f : X → E) (d : ℕ) :
    expect (drawWeight w d) (fun s => (drawTree x d s).vectorAverage f) = expect w (f ∘ x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let a := fun s : Draw ι d => (drawTree x d s).vectorAverage f
    change expect (product (drawWeight w d) (drawWeight w d))
      (fun s => (1-(1/2:ℝ)) • a s.1+(1/2:ℝ) • a s.2) = _
    simp only [expect_add,expect_smul,
      expect_product_left _ (drawWeight_total hw d),expect_product_right (drawWeight_total hw d)]
    rw [show expect (drawWeight w d) a = expect w (f ∘ x) from ih,← add_smul,sub_add_cancel,one_smul]

private theorem vectorAverage_sub_const {X : Type*} (T : Tree X) (f : X → E) (m : E) :
    T.vectorAverage (fun x => f x-m) = T.vectorAverage f-m := by
  induction T with
  | leaf x => rfl
  | join t l r il ir =>
    simp only [Tree.vectorAverage,il,ir]
    module

private theorem sq_midpoint (x y : E) :
    ‖(1/2:ℝ) • x+(1/2:ℝ) • y‖^2 = (1/4:ℝ)*(‖x‖^2+‖y‖^2+2*⟪x,y⟫_ℝ) := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

/-- The mean-zero independent halves have zero expected cross term. -/
theorem centered_variance {X : Type*} {w : ι → ℝ} (hw : ∑ i, w i = 1)
    (x : ι → X) (f : X → E) (h0 : expect w (f ∘ x) = 0) (d : ℕ) :
    expect (drawWeight w d) (fun s => ‖(drawTree x d s).vectorAverage f‖^2) =
      expect w (fun i => ‖f (x i)‖^2)/(2:ℝ)^d := by
  induction d with
  | zero => rw [pow_zero,div_one]; rfl
  | succ d ih =>
    let a := fun s : Draw ι d => (drawTree x d s).vectorAverage f
    let w' := drawWeight w d
    have ha : expect w' a = 0 := (expect_vector_draw hw x f d).trans h0
    have hcross := expect_inner_product w' w' a a
    rw [ha,inner_zero_left] at hcross
    change expect (product w' w') (fun s => ‖(1-(1/2:ℝ)) • a s.1+(1/2:ℝ) • a s.2‖^2) = _
    simp_rw [show (1-(1/2:ℝ)) = (1/2:ℝ) by norm_num,sq_midpoint]
    have htot : ∑ s, w' s = 1 := drawWeight_total hw d
    simp only [← smul_eq_mul (1/4:ℝ),← smul_eq_mul (2:ℝ),expect_add,expect_smul,
      hcross,smul_zero,add_zero]
    rw [expect_product_left w' htot (fun s => ‖a s‖^2),
      expect_product_right htot w' (fun s => ‖a s‖^2),smul_eq_mul]
    have hh : expect w' (fun s => ‖a s‖^2) = _ := ih
    rw [hh,pow_succ]
    ring

/-- Finite iid Hilbert mean-square error, bounded by the uncentered second
moment divided by the sample size 2^d. -/
theorem variance_le {X : Type*} {w : ι → ℝ} (h₁ : ∑ i, w i = 1)
    (x : ι → X) (f : X → E) (d : ℕ) :
    let m := expect w (f ∘ x)
    expect (drawWeight w d) (fun s => ‖(drawTree x d s).vectorAverage f-m‖^2) ≤
      expect w (fun i => ‖f (x i)‖^2)/(2:ℝ)^d := by
  dsimp only
  let m := expect w (f ∘ x)
  let F := fun z => f z-m
  have h0 : expect w (F ∘ x) = 0 := by
    have he : (F ∘ x) = fun i => f (x i)+(-m) := by funext i; simp [F,sub_eq_add_neg]
    rw [he,expect_add,expect_const h₁]
    exact add_neg_cancel m
  have hm : expect w (fun i => ‖F (x i)‖^2) = expect w (fun i => ‖f (x i)‖^2)-‖m‖^2 := by
    have hh' : (fun i => ‖F (x i)‖^2) =
        fun i => ‖f (x i)‖^2+(-2:ℝ) • ⟪f (x i),m⟫_ℝ+‖m‖^2 := by
      funext i
      simp [F,norm_sub_sq_real,smul_eq_mul]
      ring
    rw [hh',expect_add,expect_add,expect_smul,expect_const h₁]
    have hh : expect w (fun i => ⟪f (x i),m⟫_ℝ) = ‖m‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [m,expect,sum_inner,real_inner_smul_left,smul_eq_mul,Function.comp_apply]
    rw [hh,smul_eq_mul]
    ring
  have he := centered_variance h₁ x F h0 d
  simp only [F,vectorAverage_sub_const] at he
  change expect _ (fun s => ‖(drawTree x d s).vectorAverage f-m‖^2) ≤ _
  rw [he,hm]
  exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)

theorem mean_error_le {X : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (x : ι → X) (f : X → E) (d : ℕ) :
    expect (drawWeight w d) (fun s => ‖(drawTree x d s).vectorAverage f-expect w (f ∘ x)‖) ≤
      Real.sqrt (expect w (fun i => ‖f (x i)‖^2)/(2:ℝ)^d) :=
  (expect_le_sqrt_second (drawWeight_nonneg hw d) (drawWeight_total h₁ d) _).trans
    (Real.sqrt_le_sqrt (variance_le h₁ x f d))

end FiniteSampling

namespace Tree

open FiniteSampling

variable {X : Type*}

/-- Leaves are indexed by occurrences, so repeated labels retain their mass. -/
def LeafIndex : Tree X → Type
  | leaf _ => Unit
  | join _ l r => Sum l.LeafIndex r.LeafIndex

instance leafFintype (T : Tree X) : Fintype T.LeafIndex := by
  induction T with
  | leaf _ => exact inferInstanceAs (Fintype Unit)
  | join t l r il ir =>
    letI := il
    letI := ir
    exact inferInstanceAs (Fintype (l.LeafIndex ⊕ r.LeafIndex))

def leafLabel (T : Tree X) : T.LeafIndex → X :=
  match T with
  | leaf x => fun _ => x
  | join _ l r => Sum.elim l.leafLabel r.leafLabel

def leafWeight (T : Tree X) : T.LeafIndex → ℝ :=
  match T with
  | leaf _ => fun _ => 1
  | join t l r => Sum.elim (fun i => (1-(t:ℝ))*l.leafWeight i) (fun i => (t:ℝ)*r.leafWeight i)

theorem leafWeight_nonneg (T : Tree X) (i : T.LeafIndex) : 0 ≤ T.leafWeight i := by
  induction T with
  | leaf x => exact zero_le_one
  | join t l r il ir =>
    cases i with
    | inl j => exact mul_nonneg (sub_nonneg.mpr t.2.2) (il j)
    | inr j => exact mul_nonneg t.2.1 (ir j)

theorem leafLabel_mem {T : Tree X} {S : Set X} (hS : T.LeavesIn S) (i : T.LeafIndex) :
    T.leafLabel i ∈ S := by
  induction T with
  | leaf _ => exact hS
  | join t l r il ir =>
    cases i with
    | inl j => exact il hS.1 j
    | inr j => exact ir hS.2 j

private theorem leaf_expect_join [AddCommMonoid A] [Module ℝ A] (t : I) (l r : Tree X) (f : X → A) :
    expect (join t l r).leafWeight (f ∘ (join t l r).leafLabel) =
      (1-(t:ℝ)) • expect l.leafWeight (f ∘ l.leafLabel)+(t:ℝ) • expect r.leafWeight (f ∘ r.leafLabel) := by
  unfold expect
  change (∑ i : l.LeafIndex ⊕ r.LeafIndex, (join t l r).leafWeight i • f ((join t l r).leafLabel i)) = _
  simp only [Fintype.sum_sum_type,leafWeight,leafLabel,Sum.elim_inl,Sum.elim_inr,mul_smul,
    Finset.smul_sum,Function.comp_apply]

theorem leaf_expect_scalar (T : Tree X) (f : X → ℝ) :
    expect T.leafWeight (f ∘ T.leafLabel) = T.average f := by
  induction T with
  | leaf x => change (∑ _ : Unit, (1:ℝ)*f x) = f x; simp
  | join t l r il ir => rw [leaf_expect_join,il,ir]; rfl

theorem leafWeight_total (T : Tree X) : ∑ i, T.leafWeight i = 1 := by
  have h := leaf_expect_scalar T (fun _ => 1)
  simpa only [expect,Function.comp_apply,smul_eq_mul,mul_one,average_const] using h

theorem leaf_expect_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Tree X) (f : X → E) :
    expect T.leafWeight (f ∘ T.leafLabel) = T.vectorAverage f := by
  induction T with
  | leaf x => change (∑ _ : Unit, (1:ℝ) • f x) = f x; simp
  | join t l r il ir => rw [leaf_expect_join,il,ir]; rfl

end Tree

end
end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.FiniteSampling.mean_error_le
