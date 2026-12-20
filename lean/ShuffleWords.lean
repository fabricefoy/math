import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Span.Basic

/-! # The signed shuffle boundary on ordered vertex lists -/

namespace KKM.ShuffleWords

open Finsupp
open scoped BigOperators

noncomputable section

abbrev Words (V : Type*) := List V →₀ ℤ

abbrev basis {V : Type*} (xs : List V) : Words V := single xs 1

def extend {V W : Type*} (f : List V → Words W) : Words V →ₗ[ℤ] Words W :=
  Finsupp.lsum ℤ (fun xs => LinearMap.toSpanSingleton ℤ _ (f xs))

@[simp] theorem extend_basis {V W : Type*} (f : List V → Words W) (xs : List V) :
    extend f (basis xs) = f xs := by simp [extend]

private theorem single_eq_smul_basis {V : Type*} (xs : List V) (n : ℤ) :
    single xs n = n • basis xs := by simp [basis]

private theorem ext_word {V W : Type*} {f g : Words V →ₗ[ℤ] Words W}
    (h : ∀ xs, f (basis xs) = g (basis xs)) : f = g := by
  apply Finsupp.lhom_ext
  intro xs n
  rw [single_eq_smul_basis, map_smul, map_smul, h]

theorem on_basis_linear {V : Type*} {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : Words V →ₗ[ℤ] M} (h : ∀ l, f (basis l) = g (basis l)) : f = g := by
  apply Finsupp.lhom_ext
  intro l n
  rw [single_eq_smul_basis, map_zsmul, map_zsmul, h l]

/-- Applying a linear map to a word chain can be checked on the words in its support. -/
theorem on_support_linear {V : Type*} {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f g : Words V →ₗ[ℤ] M) (c : Words V)
    (h : ∀ xs ∈ c.support, f (basis xs) = g (basis xs)) : f c = g c := by
  have hp := Finsupp.sum_single c
  rw [← hp, map_finsuppSum, map_finsuppSum]
  apply Finsupp.sum_congr
  intro xs hx
  rw [single_eq_smul_basis, map_zsmul, map_zsmul, h xs hx]

def prepend {V : Type*} (x : V) : Words V →ₗ[ℤ] Words V :=
  extend fun xs => basis (x :: xs)

/-- The alternating deletion boundary, augmented in dimension zero. -/
def faces {V : Type*} : List V → Words V
  | [] => 0
  | x :: xs => basis xs - prepend x (faces xs)

/-- The signed sum of all staircase shuffles. A first right step passes all remaining left steps. -/
def shuffle {V W : Type*} : List V → List W → Words (V × W)
  | [], _ => 0
  | _, [] => 0
  | [x], [y] => basis [(x,y)]
  | x :: xs, y :: ys => prepend (x,y)
      (shuffle xs (y :: ys) + (-1 : ℤ) ^ xs.length • shuffle (x :: xs) ys)
termination_by xs ys => xs.length + ys.length

@[simp] theorem shuffle_nil_left {V W : Type*} (ys : List W) :
    shuffle ([] : List V) ys = 0 := by simp [shuffle]

@[simp] theorem shuffle_nil_right {V W : Type*} (xs : List V) :
    shuffle xs ([] : List W) = 0 := by cases xs <;> simp [shuffle]

private theorem shuffle_cons_of_left {V W : Type*} (x z : V) (xs : List V) (y : W)
    (ys : List W) :
    shuffle (x :: z :: xs) (y :: ys) = prepend (x,y)
      (shuffle (z :: xs) (y :: ys) + (-1 : ℤ) ^ (z :: xs).length • shuffle (x :: z :: xs) ys) := by
  cases ys <;> simp [shuffle]

private theorem shuffle_cons_of_right {V W : Type*} (x : V) (xs : List V) (y z : W)
    (ys : List W) :
    shuffle (x :: xs) (y :: z :: ys) = prepend (x,y)
      (shuffle xs (y :: z :: ys) + (-1 : ℤ) ^ xs.length • shuffle (x :: xs) (z :: ys)) := by
  cases xs <;> simp [shuffle]

/-- Extend alternating deletion linearly. -/
def del {V : Type*} : Words V →ₗ[ℤ] Words V := extend faces

/-- Shuffle a chain of words with a fixed right word. -/
def left {V W : Type*} (ys : List W) : Words V →ₗ[ℤ] Words (V × W) :=
  extend fun xs => shuffle xs ys

/-- Shuffle a fixed left word with a chain of words. -/
def right {V W : Type*} (xs : List V) : Words W →ₗ[ℤ] Words (V × W) :=
  extend (shuffle xs)

@[simp] theorem del_basis {V : Type*} (xs : List V) : del (basis xs) = faces xs :=
  extend_basis _ _
@[simp] theorem left_basis {V W : Type*} (xs : List V) (ys : List W) :
    left ys (basis xs) = shuffle xs ys := extend_basis _ _
@[simp] theorem right_basis {V W : Type*} (xs : List V) (ys : List W) :
    right xs (basis ys) = shuffle xs ys := extend_basis _ _
@[simp] private theorem prefix_basis {V : Type*} (x : V) (xs : List V) :
    prepend x (basis xs) = basis (x :: xs) := extend_basis _ _

theorem del_prefix {V : Type*} (x : V) (c : Words V) :
    del (prepend x c) = c - prepend x (del c) := by
  have h : (del : Words V →ₗ[ℤ] Words V).comp (prepend x) =
      LinearMap.id - (prepend x).comp del := by
    apply ext_word
    intro xs
    simp [faces]
  exact LinearMap.congr_fun h c

def mapWord {V W : Type*} (f : V → W) : Words V →ₗ[ℤ] Words W :=
  extend fun xs => basis (xs.map f)

@[simp] theorem mapWord_basis {V W : Type*} (f : V → W) (xs : List V) :
    mapWord f (basis xs) = basis (xs.map f) := extend_basis _ _

theorem mapWord_prefix {V W : Type*} (f : V → W) (x : V) (c : Words V) :
    mapWord f (prepend x c) = prepend (f x) (mapWord f c) := by
  have h : (mapWord f).comp (prepend x) = (prepend (f x)).comp (mapWord f) := by
    apply ext_word
    intro xs
    simp
  exact LinearMap.congr_fun h c

private theorem shuffle_singleton_right {V W : Type*} (x : V) (xs : List V) (y : W) :
    shuffle (x :: xs) [y] = basis ((x :: xs).map (fun z => (z,y))) := by
  induction xs generalizing x with
  | nil => rw [shuffle]; rfl
  | cons z zs ih =>
    rw [shuffle_cons_of_left, shuffle_nil_right, smul_zero, add_zero, ih, prefix_basis]
    rfl

private theorem shuffle_singleton_left {V W : Type*} (x : V) (y : W) (ys : List W) :
    shuffle [x] (y :: ys) = basis ((y :: ys).map (fun z => (x,z))) := by
  induction ys generalizing y with
  | nil => rw [shuffle]; rfl
  | cons z zs ih =>
    rw [shuffle_cons_of_right, shuffle_nil_left, List.length_nil, pow_zero, one_smul,
      zero_add, ih, prefix_basis]
    rfl

theorem shuffle_singleton_right_eq {V W : Type*} (xs : List V) (y : W) (hx : xs ≠ []) :
    shuffle xs [y] = basis (xs.map (fun x => (x,y))) := by
  cases xs with
  | nil => exact (hx rfl).elim
  | cons x xs => exact shuffle_singleton_right x xs y

theorem shuffle_one_two {V W : Type*} (a b : V) (x y z : W) :
    shuffle [a,b] [x,y,z] =
      basis [(a,x),(b,x),(b,y),(b,z)] -
      basis [(a,x),(a,y),(b,y),(b,z)] +
      basis [(a,x),(a,y),(a,z),(b,z)] := by
  simp [shuffle, map_add, map_sub, map_smul, sub_eq_add_neg, add_assoc]

theorem faces_map {V W : Type*} (f : V → W) (xs : List V) :
    faces (xs.map f) = mapWord f (faces xs) := by
  induction xs with
  | nil => simp [faces]
  | cons x xs ih =>
    simp only [List.map_cons, faces, map_sub, mapWord_basis, mapWord_prefix, ih]

theorem prepend_support {V : Type*} (v : V) (c : Words V) (l : List V)
    (hl : l ∈ (prepend v c).support) : ∃ t ∈ c.support, l = v :: t := by
  classical
  by_contra h
  apply Finsupp.mem_support_iff.mp hl
  rw [show prepend v c = c.sum (fun t n => n • basis (v :: t)) by
    rw [prepend, extend, Finsupp.lsum_apply]
    rfl]
  unfold Finsupp.sum
  simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro t ht
  simp only [Finsupp.single_apply, if_neg (show v :: t ≠ l from fun ht' => h ⟨t, ht, ht'.symm⟩),
    smul_zero]

private theorem homogeneous_faces {V : Type*} (xs : List V) (ys : List V)
    (hy : ys ∈ (faces xs).support) : ys.length + 1 = xs.length := by
  classical
  induction xs generalizing ys with
  | nil => simp [faces] at hy
  | cons x xs ih =>
    change ys ∈ (basis xs - prepend x (faces xs)).support at hy
    have hm := Finsupp.support_sub hy
    rcases Finset.mem_union.mp hm with h | h
    · have he : ys = xs := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      simp [he]
    · obtain ⟨w, hw, rfl⟩ := prepend_support _ _ _ h
      simpa using ih w hw

private theorem left_prepend_faces {V W : Type*} (x : V) (xs : List V) (y w : W)
    (ys : List W) :
    left (y :: w :: ys) (prepend x (faces xs)) =
      prepend (x,y)
        (left (y :: w :: ys) (faces xs) +
          (-1 : ℤ) ^ (xs.length - 1) • left (w :: ys) (prepend x (faces xs))) := by
  let f := (left (V := V) (y :: w :: ys)).comp (prepend x)
  let g := (prepend (x,y)).comp
    (left (V := V) (y :: w :: ys) +
      (-1 : ℤ) ^ (xs.length - 1) • (left (V := V) (w :: ys)).comp (prepend x))
  change f (faces xs) = g (faces xs)
  apply on_support_linear
  intro z hz
  have hn : z.length = xs.length - 1 := by have := homogeneous_faces xs z hz; omega
  simp only [f, g, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    prefix_basis, left_basis, ← hn]
  exact shuffle_cons_of_right x z y w ys

private theorem right_prepend {V W : Type*} (x z : V) (xs : List V) (y : W) (c : Words W) :
    right (x :: z :: xs) (prepend y c) =
      prepend (x,y) (right (z :: xs) (prepend y c) + (-1 : ℤ) ^ (z :: xs).length •
        right (x :: z :: xs) c) := by
  let f := (right (W := W) (x :: z :: xs)).comp (prepend y)
  let g := (prepend (x,y)).comp
    ((right (W := W) (z :: xs)).comp (prepend y) +
      (-1 : ℤ) ^ (z :: xs).length • right (W := W) (x :: z :: xs))
  change f c = g c
  suffices h : f = g from LinearMap.congr_fun h c
  apply ext_word
  intro ys
  simp only [f, g, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    prefix_basis, right_basis]
  exact shuffle_cons_of_left x z xs y ys

private theorem left_singleton_faces {V W : Type*} (x z : V) (xs : List V) (y : W) :
    left [y] (faces (x :: z :: xs)) = mapWord (fun t => (t,y)) (faces (x :: z :: xs)) := by
  apply on_support_linear
  intro l hl
  cases l with
  | nil =>
    have h := homogeneous_faces _ _ hl
    simp at h
  | cons t ts => simpa only [left_basis, mapWord_basis] using shuffle_singleton_right t ts y

private theorem right_singleton_faces {V W : Type*} (x : V) (y w : W) (ys : List W) :
    right [x] (faces (y :: w :: ys)) = mapWord (fun t => (x,t)) (faces (y :: w :: ys)) := by
  apply on_support_linear
  intro l hl
  cases l with
  | nil =>
    have h := homogeneous_faces _ _ hl
    simp at h
  | cons t ts => simpa only [right_basis, mapWord_basis] using shuffle_singleton_left x t ts

/-- The signed staircase boundary for any pair of nonempty words of positive total degree. -/
theorem del_shuffle {V W : Type*} (x : V) (xs : List V) (y : W) (ys : List W)
    (h : xs ≠ [] ∨ ys ≠ []) :
    del (shuffle (x :: xs) (y :: ys)) =
      left (y :: ys) (faces (x :: xs)) +
        (-1 : ℤ) ^ xs.length • right (x :: xs) (faces (y :: ys)) := by
  match xs, ys with
  | [], [] => exact (h.elim (fun h => h rfl) (fun h => h rfl)).elim
  | [], w :: ws =>
    rw [shuffle_singleton_left, del_basis, faces_map, right_singleton_faces]
    simp only [List.length_nil, pow_zero, one_smul, faces, map_zero, sub_zero,
      left_basis, shuffle_nil_left, zero_add]
  | z :: zs, [] =>
    rw [shuffle_singleton_right, del_basis, faces_map, left_singleton_faces]
    simp only [faces, map_zero, sub_zero, right_basis, shuffle_nil_right, smul_zero, add_zero]
  | z :: zs, w :: ws =>
    rw [shuffle_cons_of_left, del_prefix, map_add, map_smul,
      del_shuffle z zs y (w :: ws) (Or.inr (by simp)),
      del_shuffle x (z :: zs) w ws (Or.inl (by simp))]
    have hsign : (-1 : ℤ) ^ (z :: zs).length = -((-1 : ℤ) ^ zs.length) := by simp [pow_succ]
    have hl := left_prepend_faces x (z :: zs) y w ws
    simp only [List.length_cons, Nat.add_sub_cancel] at hl
    have hr := right_prepend x z zs y (faces (w :: ws))
    conv_rhs =>
      rw [show faces (x :: z :: zs) = basis (z :: zs) - prepend x (faces (z :: zs)) from rfl,
        show faces (y :: w :: ws) = basis (w :: ws) - prepend y (faces (w :: ws)) from rfl,
        map_sub, map_sub, left_basis, right_basis]
      rw [hl, hr]
    conv_lhs =>
      rw [show faces (x :: z :: zs) = basis (z :: zs) - prepend x (faces (z :: zs)) from rfl,
        show faces (y :: w :: ws) = basis (w :: ws) - prepend y (faces (w :: ws)) from rfl,
        map_sub, map_sub, left_basis, right_basis]
    simp only [hsign, neg_smul, smul_sub, smul_add, smul_neg, map_add, map_sub, map_smul, map_neg]
    abel
termination_by xs.length + ys.length

/-- Every word in a shuffle has the expected number of vertices. -/
theorem shuffle_length {V W : Type*} (xs : List V) (ys : List W) (t : List (V × W))
    (ht : t ∈ (shuffle xs ys).support) : t.length + 1 = xs.length + ys.length := by
  classical
  match xs, ys with
  | [], _ => simp at ht
  | _, [] => simp at ht
  | [x], [y] =>
    simp only [shuffle] at ht
    have he : t = [(x,y)] := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
    simp [he]
  | x :: z :: xs, y :: ys =>
    rw [shuffle_cons_of_left] at ht
    obtain ⟨l, hl, rfl⟩ := prepend_support _ _ _ ht
    rcases Finset.mem_union.mp (Finsupp.support_add hl) with h | h
    · have := shuffle_length (z :: xs) (y :: ys) l h
      simp only [List.length_cons] at *
      omega
    · have h' : l ∈ (shuffle (x :: z :: xs) ys).support :=
        Finsupp.support_smul h
      have := shuffle_length (x :: z :: xs) ys l h'
      simp only [List.length_cons] at *
      omega
  | [x], y :: w :: ys =>
    rw [shuffle_cons_of_right, shuffle_nil_left, List.length_nil, pow_zero, one_smul, zero_add] at ht
    obtain ⟨l, hl, rfl⟩ := prepend_support _ _ _ ht
    have := shuffle_length [x] (w :: ys) l hl
    simp only [List.length_cons, List.length_nil] at *
    omega
termination_by xs.length + ys.length

theorem shuffle_map {V V' W W' : Type*} (f : V → V') (g : W → W')
    (xs : List V) (ys : List W) :
    shuffle (xs.map f) (ys.map g) = mapWord (Prod.map f g) (shuffle xs ys) := by
  match xs, ys with
  | [], _ => simp
  | _, [] => simp
  | [x], [y] => simp [shuffle]
  | x :: z :: xs, y :: ys =>
    simp only [List.map_cons, shuffle_cons_of_left, mapWord_prefix, map_add, map_smul, List.length_map]
    rw [show (f z :: List.map f xs).length = (z :: xs).length by simp]
    rw [← shuffle_map f g (z :: xs) (y :: ys), ← shuffle_map f g (x :: z :: xs) ys]
    rfl
  | [x], y :: w :: ys =>
    simp only [List.map_cons, shuffle_cons_of_right, shuffle_nil_left, zero_add, mapWord_prefix,
      pow_zero, List.length_nil, one_smul]
    rw [← shuffle_map f g [x] (w :: ys)]
    simp [Prod.map]
termination_by xs.length + ys.length

/-- Alternating deletion as a sum indexed by the deleted vertex. -/
theorem faces_eq_sum {V : Type*} (xs : List V) :
    faces xs = ∑ i : Fin xs.length, (-1 : ℤ) ^ i.val • basis (xs.eraseIdx i.val) := by
  induction xs with
  | nil => simp [faces]
  | cons x xs ih =>
    rw [show (x :: xs).length = xs.length + 1 from rfl, Fin.sum_univ_succ]
    simp only [faces, List.eraseIdx_cons_zero, Fin.val_zero, pow_zero, one_smul,
      Fin.val_succ, List.eraseIdx_cons_succ]
    rw [ih, map_sum]
    simp only [map_smul, prefix_basis, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
      sub_eq_add_neg]

theorem faces_eq_sum_of_length {V : Type*} (l : List V) {n : ℕ} (h : l.length = n) :
    faces l = ∑ i : Fin n, (-1 : ℤ) ^ i.val • basis (l.eraseIdx i.val) := by
  subst n
  exact faces_eq_sum l

theorem del_shuffle_of_length {V W : Type*} (xs : List V) (ys : List W)
    (hx : 0 < xs.length) (hy : 0 < ys.length) (h : 2 < xs.length + ys.length) :
    del (shuffle xs ys) =
      left ys (faces xs) + (-1 : ℤ) ^ (xs.length - 1) • right xs (faces ys) := by
  cases xs with
  | nil => simp at hx
  | cons x xs =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      have hne : xs ≠ [] ∨ ys ≠ [] := by
        by_cases hxs : xs = []
        · right
          intro hys
          simp [hxs, hys] at h
        · exact Or.inl hxs
      simpa using del_shuffle x xs y ys hne


/-- A word is degenerate when it repeats two consecutive vertices. -/
def AdjacentRepeat {V : Type*} (l : List V) : Prop :=
  ∃ before a after, l = before ++ a :: a :: after

def readWord {V : Type*} (f : List V → ℤ) : Words V →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun l => LinearMap.toSpanSingleton ℤ _ (f l))

@[simp] theorem readWord_basis {V : Type*} (f : List V → ℤ) (l : List V) :
    readWord f (basis l) = f l := by simp [readWord]

private theorem readWord_prepend {V : Type*} (f : List V → ℤ) (x : V) (c : Words V) :
    readWord f (prepend x c) = readWord (fun l => f (x :: l)) c := by
  have h : (readWord f).comp (prepend x) = readWord (fun l => f (x :: l)) := by
    apply on_basis_linear
    simp
  exact LinearMap.congr_fun h c

private theorem shuffle_support_starts {V W : Type*} (x : V) (xs : List V)
    (y : W) (ys : List W) (l : List (V × W)) (hl : l ∈ (shuffle (x::xs) (y::ys)).support) :
    ∃ t, l = (x,y) :: t := by
  cases xs with
  | nil =>
    rw [shuffle_singleton_left] at hl
    have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hl)
    exact ⟨ys.map (fun z => (x,z)), h⟩
  | cons z zs =>
    rw [shuffle_cons_of_left] at hl
    obtain ⟨t, _, ht⟩ := prepend_support _ _ _ hl
    exact ⟨t, ht⟩

/-- Cutting a shuffle at the original left dimension kills all terms
except the path that takes every left step first. -/
theorem read_shuffle_cut {V W : Type*} (L : List V → ℤ) (R : List W → ℤ)
    (hL : ∀ l, AdjacentRepeat l → L l = 0) (x : V) (xs : List V)
    (y : W) (ys : List W) :
    readWord (fun l : List (V × W) =>
      L ((l.take (xs.length+1)).map Prod.fst) *
        R ((l.drop xs.length).map Prod.snd)) (shuffle (x::xs) (y::ys)) =
      L (x::xs) * R (y::ys) := by
  induction xs generalizing x L with
  | nil =>
    rw [shuffle_singleton_left, readWord_basis]
    simp
  | cons z zs ih =>
    rw [shuffle_cons_of_left, readWord_prepend, map_add, map_zsmul]
    have leftEq : readWord (fun l : List (V × W) =>
        L ((((x,y)::l).take ((z::zs).length+1)).map Prod.fst) *
          R ((((x,y)::l).drop (z::zs).length).map Prod.snd))
        (shuffle (z::zs) (y::ys)) = L (x::z::zs) * R (y::ys) := by
      change readWord (fun l : List (V × W) =>
        L (x :: (l.take (zs.length+1)).map Prod.fst) *
          R ((l.drop zs.length).map Prod.snd)) (shuffle (z::zs) (y::ys)) = _
      apply ih (fun l => L (x::l)) _ z
      rintro l ⟨pre, a, post, rfl⟩
      exact hL _ ⟨x::pre, a, post, rfl⟩
    have rightEq : readWord (fun l : List (V × W) =>
        L ((((x,y)::l).take ((z::zs).length+1)).map Prod.fst) *
          R ((((x,y)::l).drop (z::zs).length).map Prod.snd))
        (shuffle (x::z::zs) ys) = 0 := by
      cases ys with
      | nil => rw [shuffle_nil_right, map_zero]
      | cons y' ys =>
        refine on_support_linear _ 0 _ fun l hl => ?_
        obtain ⟨t,rfl⟩ := shuffle_support_starts x (z::zs) y' ys l hl
        rw [readWord_basis, LinearMap.zero_apply]
        change L (x::x::(t.take zs.length).map Prod.fst) * _ = 0
        have hz : L (x::x::(t.take zs.length).map Prod.fst) = 0 := hL _ ⟨[],x,_,rfl⟩
        rw [hz, zero_mul]
    rw [leftEq, rightEq, smul_zero, add_zero]

#print axioms del_shuffle


end

end KKM.ShuffleWords
