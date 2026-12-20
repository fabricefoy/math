import BernsteinMidpoint
import TensorBernsteinData

/-! Dimension-independent lower Bernstein certificates. -/

open scoped BigOperators

namespace KKM.TensorBernstein

open ChenTeo.BernsteinMidpoint

def Rel {α β : Type} (r : α → β → Prop) : {ds : List ℕ} → Tensor α ds → Tensor β ds → Prop
  | [], a, b => r a b
  | _ :: _, a, b => ∀ j : Fin (_+1), Rel r a[j] b[j]

theorem every_zip {α β : Type} (p : α → β → Bool) {ds : List ℕ}
    (a : Tensor α ds) (b : Tensor β ds) (h : every id (zip p a b) = true) :
    Rel (fun c d => p c d = true) a b := by
  induction ds with
  | nil => exact h
  | cons n ns ih =>
    intro j
    apply ih
    have H := (Array.all_eq_true.mp h) j (by simp)
    simpa only [zip,Vector.getElem_toArray,Vector.getElem_ofFn] using H

noncomputable def value : {ds : List ℕ} → Tensor ℝ ds → (ℕ → ℝ) → ℝ
  | [], a, _ => a
  | n :: _, a, x =>
      casteljau n (x 0) (fun j => if h : j < n+1 then value a[j] (fun k => x (k+1)) else 0) 0

def InCube (x : ℕ → ℝ) := ∀ k, x k ∈ Set.Icc 0 1

private theorem basis_nonneg {n j : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ basis n j x := by
  unfold basis
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))

theorem casteljau_mono {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 1) {a b : ℕ → ℝ}
    (h : ∀ j ≤ n, a j ≤ b j) :
    casteljau n x a 0 ≤ casteljau n x b 0 := by
  simp only [eval_casteljau,Nat.zero_add]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (basis_nonneg hx)

theorem value_mono {ds : List ℕ} (a b : Tensor ℝ ds) (h : Rel (· ≤ ·) a b)
    (x : ℕ → ℝ) (hx : InCube x) : value a x ≤ value b x := by
  induction ds generalizing x with
  | nil => exact h
  | cons n ns ih =>
    apply casteljau_mono (hx 0)
    intro j hj
    have hj' : j < n+1 := by omega
    simp only [dif_pos hj']
    exact ih _ _ (h ⟨j,hj'⟩) _ (fun k => hx (k+1))

theorem value_pos {ds : List ℕ} (a : Tensor ℤ ds)
    (ha : every (fun c : ℤ => 0 < c) a = true)
    (x : ℕ → ℝ) (hx : InCube x) : 0 < value (map Int.cast a) x := by
  induction ds generalizing x with
  | nil =>
    change (0 : ℝ) < (a : ℝ)
    exact_mod_cast (show (0:ℤ) < a from of_decide_eq_true ha)
  | cons n ns ih =>
    apply casteljau_pos _ _ (hx 0)
    intro j _ hj
    have hj' : j < n+1 := by omega
    simp only [dif_pos hj',map,Vector.getElem_map]
    exact ih a[j] ((Array.all_eq_true.mp ha) j (by simpa using hj')) _ (fun k => hx (k+1))

private theorem mean_le (a b : ℤ) : (mean a b : ℝ) ≤ ((a : ℝ)+b)/2 := by
  have h := Int.ediv_mul_le (a+b) (by decide : (2 : ℤ) ≠ 0)
  unfold mean
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact_mod_cast h

private def addWeighted (a b : ℝ) {ds : List ℕ} :
    Tensor ℝ ds → Tensor ℝ ds → Tensor ℝ ds :=
  zip (fun c d => a*c+b*d)

private theorem value_weighted (a b : ℝ) {ds : List ℕ} (f g : Tensor ℝ ds) (x : ℕ → ℝ) :
    value (addWeighted a b f g) x = a*value f x+b*value g x := by
  induction ds generalizing x with
  | nil => rfl
  | cons n ns ih =>
    rw [value,value,value,← casteljau_linear]
    apply casteljau_congr
    intro j _ hj
    have h : j < n+1 := by omega
    simp only [dif_pos h,addWeighted,zip,Vector.getElem_ofFn]
    exact ih _ _ _

private theorem map_mid_le {ds : List ℕ} (f g : Tensor ℤ ds) :
    Rel (· ≤ ·) (map Int.cast (mid f g)) (addWeighted (1/2) (1/2) (map Int.cast f) (map Int.cast g)) := by
  induction ds with
  | nil =>
    change (mean f g : ℝ) ≤ (1/2)*(f:ℝ)+(1/2)*(g:ℝ)
    linarith [mean_le f g]
  | cons n ns ih =>
    intro j
    simpa [mid,addWeighted,zip,map] using ih f[j] g[j]

theorem value_mid_le {ds : List ℕ} (f g : Tensor ℤ ds) (x : ℕ → ℝ) (hx : InCube x) :
    value (map Int.cast (mid f g)) x ≤ (value (map Int.cast f) x + value (map Int.cast g) x)/2 := by
  have h := value_mono _ _ (map_mid_le f g) x hx
  rw [value_weighted] at h
  linarith

end KKM.TensorBernstein


namespace KKM.TensorBernstein

open ChenTeo.BernsteinMidpoint

private theorem clampIndex_of_le {n j : ℕ} (h : j ≤ n) :
    clampIndex n j = ⟨j,Nat.lt_succ_of_le h⟩ := Fin.ext (min_eq_left h)

private noncomputable def rowValue {n : ℕ} {ds : List ℕ}
    (a : Vector (Tensor ℤ ds) (n+1)) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  value (map Int.cast a[clampIndex n j]) x

private theorem outer_value {n : ℕ} {ds : List ℕ} (a : Vector (Tensor ℤ ds) (n+1)) (x : ℕ → ℝ) :
    value (map Int.cast a : Tensor ℝ (n :: ds)) x =
      casteljau n (x 0) (rowValue a (fun k => x (k+1))) 0 := by
  apply casteljau_congr
  intro j _ hj
  have hj' : j ≤ n := by simpa using hj
  simp [rowValue,map,clampIndex_of_le hj',Nat.lt_succ_of_le hj']

private theorem casteljau_mono_on {n j : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    {a b : ℕ → ℝ} (h : ∀ k, j ≤ k → k ≤ j+n → a k ≤ b k) :
    casteljau n x a j ≤ casteljau n x b j := by
  simp only [eval_casteljau]
  apply Finset.sum_le_sum
  intro k hk
  have he := Finset.mem_range.mp hk
  exact mul_le_mul_of_nonneg_left (h _ (by omega) (by omega)) (basis_nonneg hx)

private theorem row_midpoint_le {n : ℕ} {ds : List ℕ}
    (a : Vector (Tensor ℤ ds) (n+1)) (x : ℕ → ℝ) (hx : InCube x)
    {k fuel j : ℕ} (hk : k ≤ fuel) (hj : j+k ≤ n) :
    rowValue ((rows a fuel)[k]?.getD a) x j ≤ casteljau k (1/2) (rowValue a x) j := by
  induction k generalizing a fuel j with
  | zero =>
    cases fuel <;> simp [rows,casteljau]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [rows,List.getElem?_cons_succ,casteljau]
      -- The row lookup is in bounds, so its default can be replaced.
      have hlen (b : Vector (Tensor ℤ ds) (n+1)) (N : ℕ) : (rows b N).length = N+1 := by
        induction N generalizing b with
        | zero => rfl
        | succ m ih => simp [rows,ih]
      have hIn : k < (rows (stepRow a) fuel).length := by rw [hlen]; omega
      have hget : ((rows (stepRow a) fuel)[k]?).getD a =
          ((rows (stepRow a) fuel)[k]?).getD (stepRow a) := by simp [List.getElem?_eq_getElem hIn]
      rw [hget]
      apply (ih _ (by omega) (by omega)).trans
      refine casteljau_mono_on (by norm_num) ?_
      intro i _ hi
      have h₀ : i ≤ n := by omega
      simp only [rowValue,stepRow,Vector.getElem_ofFn,clampIndex_of_le h₀]
      have hmid := value_mid_le a[i] a[clampIndex n (i+1)] x hx
      simp [step,rowValue,clampIndex_of_le h₀, Nat.add_comm 1 i]
      have h₁ : i+1 ≤ n := by omega
      simp only [clampIndex_of_le h₁] at hmid ⊢
      exact hmid.trans_eq (by change (_ + value (map Int.cast a[i+1]) x) / 2 = _; ring)

private noncomputable def half (a : ℕ) (right : Bool) (x : ℕ → ℝ) : ℕ → ℝ :=
  Function.update x a (if right then (1+x a)/2 else x a/2)

private theorem outerChild_le {n : ℕ} {ds : List ℕ} (r : Bool)
    (a : Vector (Tensor ℤ ds) (n+1)) (x : ℕ → ℝ) (hx : InCube x) :
    value (map Int.cast (outerChild r a) : Tensor ℝ (n::ds)) x ≤ value (map Int.cast a : Tensor ℝ (n::ds)) (half 0 r x) := by
  have ht : (fun k => half 0 r x (k+1)) = fun k => x (k+1) := by
    funext k
    simp [half]
  rw [outer_value,outer_value,ht]
  cases r
  · rw [show half 0 false x 0 = x 0/2 by simp [half],← value_left]
    apply casteljau_mono (hx 0)
    intro j hj
    simp only [rowValue,outerChild,Vector.getElem_ofFn,Bool.false_eq_true,if_false,
      clampIndex_of_le hj,left]
    simpa [rowValue,clampIndex_of_le hj,clampIndex] using
      row_midpoint_le a _ (fun k => hx (k+1)) (j := 0) hj (by omega)
  · rw [show half 0 true x 0 = (1+x 0)/2 by simp [half],← value_right]
    apply casteljau_mono (hx 0)
    intro j hj
    simp only [rowValue,outerChild,Vector.getElem_ofFn,if_true,clampIndex_of_le hj,right]
    simpa [rowValue,clampIndex_of_le hj] using
      row_midpoint_le a _ (fun k => hx (k+1)) (j := j) (k := n-j) (Nat.sub_le _ _) (by omega)

theorem child_le {ds : List ℕ} (a : Tensor ℤ ds) (axis : ℕ) (r : Bool) (x : ℕ → ℝ) (hx : InCube x) :
    value (map Int.cast (child axis r a)) x ≤ value (map Int.cast a) (half axis r x) := by
  induction ds generalizing axis x with
  | nil => cases axis <;> exact (show (a:ℝ) ≤ (a:ℝ) from le_rfl)
  | cons n ns ih =>
    cases axis with
    | zero => exact outerChild_le r a x hx
    | succ k =>
      rw [outer_value,outer_value,show half (k+1) r x 0 = x 0 by simp [half]]
      apply casteljau_mono (hx 0)
      intro j hj
      simp only [rowValue,child,map,Vector.getElem_map,clampIndex_of_le hj]
      have eq : (fun i => half (k+1) r x (i+1)) = half k r (fun i => x (i+1)) := by
        funext i
        by_cases he : i = k
        · subst i; simp [half]
        · simp [half,Function.update_of_ne he,Function.update_of_ne (by omega : i+1 ≠ k+1)]
      rw [eq]
      simpa using ih a[j] k _ (fun i => hx (i+1))

theorem positive_of_children {ds : List ℕ} (a : Tensor ℤ ds) (axis : ℕ)
    (hl : ∀ x, InCube x → 0 < value (map Int.cast (child axis false a)) x)
    (hr : ∀ x, InCube x → 0 < value (map Int.cast (child axis true a)) x)
    (x : ℕ → ℝ) (hx : InCube x) : 0 < value (map Int.cast a) x := by
  by_cases h : x axis ≤ 1/2
  · let y := Function.update x axis (2*x axis)
    have hy : InCube y := by
      intro k
      by_cases he : k = axis
      · subst k; simpa [y,Set.mem_Icc] using And.intro (show 0 ≤ 2*x axis by linarith [(hx axis).1])
          (show 2*x axis ≤ 1 by linarith)
      · simpa only [y,Function.update_of_ne he] using hx k
    have eq : half axis false y = x := by
      funext k
      by_cases he : k = axis
      · subst k; simp [half,y]
      · simp [half,y,Function.update_of_ne he]
    exact (hl _ hy).trans_le (eq ▸ child_le a axis false y hy)
  · let y := Function.update x axis (2*x axis-1)
    have hy : InCube y := by
      intro k
      by_cases he : k = axis
      · subst k
        simp only [y,Function.update_self,Set.mem_Icc]
        exact ⟨by linarith,by linarith [(hx axis).2]⟩
      · simpa only [y,Function.update_of_ne he] using hx k
    have eq : half axis true y = x := by
      funext k
      by_cases he : k = axis
      · subst k; simp [half,y]
      · simp [half,y,Function.update_of_ne he]
    exact (hr _ hy).trans_le (eq ▸ child_le a axis true y hy)

end KKM.TensorBernstein


namespace KKM.TensorBernstein

open ChenTeo.BernsteinMidpoint

theorem casteljau_const (n : ℕ) (t v : ℝ) (j : ℕ) :
    casteljau n t (fun _ => v) j = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [casteljau]
    have h : step t (fun _ => v) = fun _ => v := by funext k; simp only [step]; ring
    rw [h,ih]

private theorem intcast_mono {ds : List ℕ} (a b : Tensor ℤ ds)
    (h : Rel (· ≤ ·) a b) : Rel (· ≤ ·) (map (Int.cast : ℤ → ℝ) a) (map (Int.cast : ℤ → ℝ) b) := by
  induction ds with
  | nil => change (a:ℝ) ≤ (b:ℝ); exact_mod_cast (show a ≤ b from h)
  | cons n ns ih =>
    intro j
    simpa [map] using ih _ _ (h j)

private theorem relLe {ds : List ℕ} (a b : Tensor ℤ ds)
    (h : Rel (fun c d : ℤ => decide (c ≤ d) = true) a b) : Rel (· ≤ ·) a b := by
  induction ds with
  | nil =>
    change a ≤ b
    exact of_decide_eq_true (show decide (a ≤ b) = true from h)
  | cons n ns ih =>
    intro j
    exact ih _ _ (h j)

theorem face_le {ds : List ℕ} (a : Tensor ℤ ds) (axis : ℕ) (r : Bool)
    (hd : dominated axis r a = true) (x : ℕ → ℝ) (hx : InCube x) :
    value (map Int.cast (face axis r a)) x ≤ value (map Int.cast a) x := by
  induction ds generalizing axis x with
  | nil => cases axis <;> exact (show (a:ℝ) ≤ (a:ℝ) from le_rfl)
  | cons n ns ih =>
    cases axis with
    | zero =>
      change (a.toArray.all _) = true at hd
      rw [show value (map Int.cast (face 0 r a)) x =
          value (map Int.cast a[endpoint n r]) (fun i => x (i+1)) by simp [face,value,map,casteljau]]
      rw [outer_value]
      conv_lhs => rw [← casteljau_const n (x 0) (value (map Int.cast a[endpoint n r]) (fun i => x (i+1))) 0]
      apply casteljau_mono (hx 0)
      intro j hj
      have h := (Array.all_eq_true.mp hd) j (by simpa using Nat.lt_succ_of_le hj)
      simp only [Vector.getElem_toArray] at h
      simp only [rowValue,clampIndex_of_le hj]
      have hr := every_zip (fun u v : ℤ => decide (u ≤ v)) a[endpoint n r] a[j] h
      simpa using value_mono _ _ (intcast_mono _ _ (relLe _ _ hr)) _ (fun i => hx (i+1))
    | succ k =>
      change (a.toArray.all (dominated k r)) = true at hd
      rw [outer_value,outer_value]
      apply casteljau_mono (hx 0)
      intro j hj
      have h := (Array.all_eq_true.mp hd) j (by simpa using Nat.lt_succ_of_le hj)
      simp only [Vector.getElem_toArray] at h
      simp only [rowValue,clampIndex_of_le hj,face,Vector.getElem_map]
      simpa using ih a[j] k h _ (fun i => hx (i+1))

theorem verify_sound {fuel : ℕ} {ds : List ℕ} {a : Tensor ℤ ds} {code tail : List Nat}
    (h : verify fuel a code = some tail) (x : ℕ → ℝ) (hx : InCube x) :
    0 < value (map Int.cast a) x := by
  induction fuel generalizing ds code tail x with
  | zero => simp [verify] at h
  | succ fuel ih =>
    cases code with
    | nil => simp [verify] at h
    | cons k ks =>
      simp only [verify] at h
      split at h
      · split at h
        · exact value_pos a ‹_› x hx
        · simp at h
      · split at h
        · change (verify fuel (child (k-1) false a) ks).bind _ = some tail at h
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨middle,hm,ht⟩ := h
          exact positive_of_children a (k-1) (fun y hy => ih hm y hy) (fun y hy => ih ht y hy) x hx
        · let r := decide (15 ≤ k)
          let axis := if r then k-15 else k-8
          change (if dominated axis r a then verify fuel (face axis r a) ks else none) = some tail at h
          by_cases hd : dominated axis r a = true
          · rw [if_pos hd] at h
            exact (ih h x hx).trans_le (face_le a axis r hd x hx)
          · simp [hd] at h

end KKM.TensorBernstein

