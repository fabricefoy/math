import TensorBernstein
import IntegerPowerPolynomial

namespace KKM.TensorBernstein

open ChenTeo.BernsteinMidpoint IntegerPowerPolynomial

/-- Coefficient of a monomial in degree-n Bernstein coordinates, scaled by n!. -/
def weight (n j e : ℕ) : ℤ := (j.choose e : ℤ) * ((e.factorial : ℤ) * (n-e).factorial)

private theorem weight_eval (n e : ℕ) (x : ℝ) (he : e ≤ n) :
    casteljau n x (fun j => (weight n j e : ℝ)) 0 = (n.factorial : ℝ) * x^e := by
  simp only [eval_casteljau,zero_add]
  let f (j : ℕ) := basis n j x * (weight n j e : ℝ)
  change (∑ j ∈ Finset.range (n+1), f j) = _
  rw [show n+1 = e + (n-e+1) by omega,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range e, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f,weight,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  rw [hz,zero_add]
  have shift (j : ℕ) (hj : j ∈ Finset.range (n-e+1)) :
      f (e+j) = ((n.factorial : ℝ)*x^e) * basis (n-e) j x := by
    have hje : j ≤ n-e := by have := Finset.mem_range.mp hj; omega
    have hc := Nat.choose_mul (show e+j ≤ n by omega) (show e ≤ e+j by omega)
    rw [show n - e = n-e by rfl,show e+j-e = j by omega] at hc
    have hfac := Nat.choose_mul_factorial_mul_factorial he
    have hc' : (n.choose (e+j) : ℝ) * ((e+j).choose e : ℝ) =
        (n.choose e : ℝ) * ((n-e).choose j : ℝ) := by exact_mod_cast hc
    have hfac' : (n.choose e : ℝ) * e.factorial * (n-e).factorial = n.factorial := by
      exact_mod_cast hfac
    simp only [f,basis,weight,Int.cast_mul,Int.cast_natCast,pow_add,
      show n - (e+j) = n-e-j by omega]
    linear_combination (x^e*x^j*(1-x)^(n-e-j)*((e.factorial:ℝ)*(n-e).factorial))*hc' +
      (x^e*x^j*(1-x)^(n-e-j)*((n-e).choose j:ℝ))*hfac'
  rw [Finset.sum_congr rfl shift,← Finset.mul_sum]
  have hu : (∑ j ∈ Finset.range (n-e+1), basis (n-e) j x) = 1 := by
    simpa only [eval_casteljau,mul_one] using (casteljau_const (n-e) x 1 0)
  rw [hu,mul_one]

def fits : List ℕ → List ℕ → Bool
  | [], e => e.isEmpty
  | _ :: ds, [] => fits ds []
  | n :: ds, j :: js => decide (j ≤ n) && fits ds js

def degreeScale (ds : List ℕ) : ℕ := (ds.map Nat.factorial).prod

theorem degreeScale_pos (ds : List ℕ) : 0 < degreeScale ds := by
  induction ds with
  | nil => decide
  | cons n ns ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

def constTensor (c : ℤ) : (ds : List ℕ) → Tensor ℤ ds
  | [] => c
  | n :: ds => Vector.replicate (n+1) (constTensor c ds)

private theorem value_const (c : ℤ) (ds : List ℕ) (x : ℕ → ℝ) :
    value (map Int.cast (constTensor c ds)) x = c := by
  induction ds generalizing x with
  | nil => rfl
  | cons n ns ih =>
    rw [value]
    have h : casteljau n (x 0) (fun _ => (c:ℝ)) 0 = c := casteljau_const ..
    rw [← h]
    apply casteljau_congr
    intro k _ hk
    have hk' : k < n+1 := by omega
    simp [hk',map,constTensor,ih]

def addTensor {ds : List ℕ} : Tensor ℤ ds → Tensor ℤ ds → Tensor ℤ ds := zip (·+·)
def scaleTensor {ds : List ℕ} (c : ℤ) : Tensor ℤ ds → Tensor ℤ ds := map (c*·)

theorem value_add {ds : List ℕ} (p q : Tensor ℤ ds) (x : ℕ → ℝ) :
    value (map Int.cast (addTensor p q)) x = value (map Int.cast p) x + value (map Int.cast q) x := by
  induction ds generalizing x with
  | nil => exact Int.cast_add _ _
  | cons n ns ih =>
    have hadd (f g : ℕ → ℝ) :
        casteljau n (x 0) (fun k => f k + g k) 0 = casteljau n (x 0) f 0 + casteljau n (x 0) g 0 := by
      simpa using casteljau_linear n (x 0) 1 1 f g 0
    rw [value,value,value,← hadd]
    apply casteljau_congr
    intro k _ hk
    have h : k < n+1 := by omega
    simp only [h,dif_pos,one_mul,map,addTensor,zip,Vector.getElem_map,Vector.getElem_ofFn]
    exact ih _ _ _

theorem value_scale {ds : List ℕ} (c : ℤ) (p : Tensor ℤ ds) (x : ℕ → ℝ) :
    value (map Int.cast (scaleTensor c p)) x = (c:ℝ)*value (map Int.cast p) x := by
  induction ds generalizing x with
  | nil => exact Int.cast_mul _ _
  | cons n ns ih =>
    rw [value,value,← add_zero ((c:ℝ)*casteljau _ _ _ 0)]
    rw [← zero_mul (casteljau n (x 0) (fun _ => 0) 0),← casteljau_linear]
    apply casteljau_congr
    intro k _ hk
    have h : k < n+1 := by omega
    simp only [h,dif_pos,zero_mul,add_zero,map,scaleTensor,Vector.getElem_map]
    exact ih _ _

private def band (j : ℕ) : Poly → Poly
  | [] => []
  | (e,c) :: p => if e.headD 0 = j then (e.tail,c) :: band j p else band j p

private theorem fits_parts (n : ℕ) (ds e : List ℕ) (h : fits (n::ds) e = true) :
    e.headD 0 ≤ n ∧ fits ds e.tail = true := by
  cases e <;> simp_all [fits]

private theorem band_fits (n j : ℕ) (ds : List ℕ) (p : Poly)
    (h : p.all (fun t => fits (n::ds) t.1) = true) :
    (band j p).all (fun t => fits ds t.1) = true := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨e,c⟩ := t
    simp only [List.all_cons,Bool.and_eq_true] at h
    by_cases h' : e.headD 0 = j
    · simp only [band,if_pos h',List.all_cons,(fits_parts n ds e h.1).2,ih h.2,Bool.and_self]
    · simp only [band,if_neg h',ih h.2]

private theorem eval_band (n : ℕ) (ds : List ℕ) (p : Poly) (x : ℕ → ℝ)
    (h : p.all (fun t => fits (n::ds) t.1) = true) :
    (∑ j ∈ Finset.range (n+1), x 0 ^ j * eval (fun k => x (k+1)) (band j p)) = eval x p := by
  induction p with
  | nil => simp [band,eval]
  | cons a p ih =>
    obtain ⟨e,c⟩ := a
    simp only [List.all_cons,Bool.and_eq_true] at h
    let f (j : ℕ) := if e.headD 0 = j then
      x 0 ^ j * ((c:ℝ) * monomial e.tail (fun k => x (k+1))) else 0
    have hsplit (j : ℕ) :
        x 0 ^ j * eval (fun k => x (k+1)) (band j ((e,c)::p)) =
          f j + x 0 ^ j * eval (fun k => x (k+1)) (band j p) := by
      by_cases h' : e.headD 0 = j <;> simp only [band,f,h',if_true,if_false,eval,mul_add,zero_add]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j),Finset.sum_add_distrib,ih h.2]
    rw [Finset.sum_eq_single (e.headD 0)]
    · simp [f,eval]
      cases e with
      | nil => simp [monomial]
      | cons e es => simp [monomial]; ring
    · intro j _ hj
      simp only [f,if_neg (Ne.symm hj)]
    · intro h'
      exact (h' (Finset.mem_range.mpr (Nat.lt_succ_of_le (fits_parts n ds e h.1).1))).elim

private def sumTensor {ds : List ℕ} (f : ℕ → Tensor ℤ ds) : ℕ → Tensor ℤ ds
  | 0 => constTensor 0 ds
  | k+1 => addTensor (sumTensor f k) (f k)

private theorem value_sumTensor {ds : List ℕ} (f : ℕ → Tensor ℤ ds) (x : ℕ → ℝ) (n : ℕ) :
    value (map Int.cast (sumTensor f n)) x =
      ∑ k ∈ Finset.range n, value (map Int.cast (f k)) x := by
  induction n with
  | zero => simp [sumTensor,value_const]
  | succ n ih => rw [sumTensor,value_add,ih,Finset.sum_range_succ]

/-- Apply the one-variable coefficient transform one axis at a time. -/
def coefficients : (ds : List ℕ) → Poly → Tensor ℤ ds
  | [], p => (p.map Prod.snd).sum
  | n :: ds, p =>
    let tails := Vector.ofFn (n := n+1) fun j => coefficients ds (band j p)
    Vector.ofFn fun k => sumTensor (fun j =>
      if h : j < n+1 then scaleTensor (weight n k j) tails[j] else constTensor 0 ds) (n+1)

theorem coefficients_eval (ds : List ℕ) (p : Poly) (x : ℕ → ℝ)
    (h : p.all (fun t => fits ds t.1) = true) :
    value (map Int.cast (coefficients ds p)) x = (degreeScale ds : ℝ)*eval x p := by
  induction ds generalizing p x with
  | nil =>
    simp only [degreeScale,List.map_nil,List.prod_nil,Nat.cast_one,one_mul,coefficients,map,value]
    induction p with
    | nil => simp [eval]
    | cons a p ih =>
      obtain ⟨e,c⟩ := a
      simp only [List.all_cons,Bool.and_eq_true] at h
      have he : e = [] := by cases e <;> simp_all [fits]
      subst e
      simp [eval,monomial,ih h.2]
  | cons n ds ih =>
    let y (k : ℕ) := x (k+1)
    let E (j : ℕ) := (degreeScale ds : ℝ)*eval y (band j p)
    have row (k : ℕ) (hk : k < n+1) :
        value (map Int.cast ((coefficients (n::ds) p : Vector _ (n+1))[k])) y =
          ∑ j ∈ Finset.range (n+1), E j * (weight n k j : ℝ) := by
      simp only [coefficients,Vector.getElem_ofFn,value_sumTensor]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [dif_pos hj',value_scale,ih _ _ (band_fits n j ds p h),mul_comm]
    simp only [value,eval_casteljau,zero_add]
    calc
      _ = ∑ k ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
          E j * (basis n k (x 0) * (weight n k j : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        simp only [dif_pos hk',map,Vector.getElem_map,row k hk',Finset.mul_sum,y]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ j ∈ Finset.range (n+1), E j * ((n.factorial : ℝ)*x 0^j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.mul_sum]
        congr 1
        simpa only [eval_casteljau,zero_add] using weight_eval n j (x 0)
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by
        rw [← eval_band n ds p x h,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [E,y,degreeScale,List.map_cons,List.prod_cons,Nat.cast_mul]
        rw [← degreeScale.eq_def ds]
        ring

def absMax : {ds : List ℕ} → Tensor ℤ ds → ℕ
  | [], c => c.natAbs
  | _ :: _, cs => cs.toArray.foldl (fun m c => max m (absMax c)) 0

def lattice : ℤ := 10^15

def roundDown {ds : List ℕ} (M : ℕ) (c : Tensor ℤ ds) : Tensor ℤ ds :=
  map (fun z => z*lattice/M) c

private theorem roundDown_rel {ds : List ℕ} (M : ℕ) (hM : 0 < M) (c : Tensor ℤ ds) :
    Rel (· ≤ ·) (map (Int.cast : ℤ → ℝ) (roundDown M c))
      (map (fun z : ℤ => (lattice:ℝ)/M*z) c) := by
  induction ds with
  | nil =>
    change (((c*lattice / (M:ℤ) : ℤ) : ℝ)) ≤ (lattice:ℝ)/M*c
    have h := Int.ediv_mul_le (c*lattice) (by exact_mod_cast hM.ne' : (M:ℤ) ≠ 0)
    have hr : (0:ℝ) < M := by exact_mod_cast hM
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm (lattice:ℝ)]
    exact_mod_cast h
  | cons n ns ih =>
    intro j
    simpa [roundDown,map] using ih c[j]

theorem value_real_scale {ds : List ℕ} (c : ℝ) (p : Tensor ℤ ds) (x : ℕ → ℝ) :
    value (map (fun z : ℤ => c*z) p) x = c*value (map Int.cast p) x := by
  induction ds generalizing x with
  | nil => rfl
  | cons n ns ih =>
    rw [value,value,← add_zero (c*casteljau _ _ _ 0)]
    rw [← zero_mul (casteljau n (x 0) (fun _ => 0) 0),← casteljau_linear]
    apply casteljau_congr
    intro k _ hk
    have h : k < n+1 := by omega
    simp only [h,dif_pos,zero_mul,add_zero,map,Vector.getElem_map]
    exact ih _ _

def checkPower (ds : List ℕ) (p : Poly) (code : List Nat) : Bool :=
  p.all (fun t => fits ds t.1) &&
    let cs := coefficients ds p
    let M := absMax cs
    decide (0 < M) && (verify 40 (roundDown M cs) code == some [])

theorem checkPower_sound (ds : List ℕ) (p : Poly) (code : List Nat)
    (h : checkPower ds p code = true) (x : ℕ → ℝ) (hx : InCube x) : 0 < eval x p := by
  let cs := coefficients ds p
  let M := absMax cs
  change (p.all (fun t => fits ds t.1) &&
      (decide (0 < M) && (verify 40 (roundDown M cs) code == some []))) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hp,hM,hverify⟩ := h
  have hm : 0 < M := of_decide_eq_true hM
  have hv := verify_sound (eq_of_beq hverify) x hx
  have hl := hv.trans_le (value_mono _ _ (roundDown_rel M hm cs) x hx)
  rw [value_real_scale,coefficients_eval ds p x hp] at hl
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hl
    (div_nonneg (by norm_num [lattice]) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

end KKM.TensorBernstein
