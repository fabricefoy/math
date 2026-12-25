import ShuffleWords

/-! # Barycentric subdivision and its coning homotopy on vertex lists -/

open Finsupp
open scoped BigOperators

namespace KKM.ShuffleWords

noncomputable section

private theorem del_faces {V : Type*} (l : List V) : del (faces l) = 0 := by
  induction l with
  | nil => simp [faces]
  | cons x l ih => simp [faces, del_prefix, ih]

private theorem support_faces_length {V : Type*} (l t : List V) (ht : t ∈ (faces l).support) :
    t.length = l.length - 1 := by
  classical
  by_contra h
  apply (Finsupp.mem_support_iff.mp ht)
  rw [faces_eq_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hne : l.eraseIdx i.val ≠ t := fun he => h (by
    rw [← he, List.length_eraseIdx_of_lt i.isLt])
  simp [Finsupp.single_apply, hne]

private theorem extend_basis_id {V : Type*} :
    extend (basis : List V → Words V) = LinearMap.id := by
  apply on_basis_linear
  intro l
  exact extend_basis basis l

/-- Subdivide an ordered simplex by coning the subdivided faces to its centre. -/
def subdivideWord {V : Type*} (centre : List V → V) :
    ℕ → List V → Words V
  | 0, l => basis l
  | n+1, l => prepend (centre l) (extend (subdivideWord centre n) (faces l))

/-- The homotopy from the identity to subdivision, defined by coning the
difference left after the homotopies on the faces. -/
def subdivideHomotopyWord {V : Type*} (centre : List V → V) :
    ℕ → List V → Words V
  | 0, _ => 0
  | n+1, l => prepend (centre l)
      (subdivideWord centre (n+1) l - basis l -
        extend (subdivideHomotopyWord centre n) (faces l))

theorem del_subdivideWord {V : Type*} (centre : List V → V) (n : ℕ)
    (l : List V) (hl : l.length = n+2) :
    del (subdivideWord centre (n+1) l) = extend (subdivideWord centre n) (faces l) := by
  induction n generalizing l with
  | zero =>
    rw [subdivideWord, del_prefix]
    change extend basis (faces l) - prepend (centre l) (del (extend basis (faces l))) =
      extend basis (faces l)
    rw [extend_basis_id, LinearMap.id_apply, del_faces, map_zero, sub_zero]
  | succ n ih =>
    rw [subdivideWord, del_prefix]
    suffices h : del (extend (subdivideWord centre (n+1)) (faces l)) = 0 by
      rw [h, map_zero, sub_zero]
    have h := on_support_linear
      (del.comp (extend (subdivideWord centre (n+1))))
      ((extend (subdivideWord centre n)).comp del) (faces l) (fun t ht => by
        simp only [LinearMap.comp_apply, extend_basis, del_basis]
        apply ih t
        have := support_faces_length l t ht
        omega)
    simpa [del_faces] using h

theorem del_subdivideHomotopyWord {V : Type*} (centre : List V → V) (n : ℕ)
    (l : List V) (hl : l.length = n+2) :
    del (subdivideHomotopyWord centre (n+1) l) =
      subdivideWord centre (n+1) l - basis l -
        extend (subdivideHomotopyWord centre n) (faces l) := by
  induction n generalizing l with
  | zero =>
    rw [subdivideHomotopyWord, del_prefix]
    have hz : (extend (fun _ : List V => (0 : Words V))) = 0 := by
      apply on_basis_linear
      intro t
      simp
    have hh : del (extend (subdivideHomotopyWord centre 0) (faces l)) = 0 := by
      change del (extend (fun _ : List V => (0 : Words V)) (faces l)) = 0
      rw [hz, LinearMap.zero_apply, map_zero]
    have hs : del (subdivideWord centre 1 l) = faces l := by
      rw [del_subdivideWord centre 0 l hl]
      change extend basis (faces l) = _
      rw [extend_basis_id, LinearMap.id_apply]
    simp only [map_sub, hs, del_basis, hh, sub_self, sub_zero, map_zero]
  | succ n ih =>
    rw [subdivideHomotopyWord, del_prefix]
    have h := on_support_linear
      (del.comp (extend (subdivideHomotopyWord centre (n+1))))
      (extend (subdivideWord centre (n+1)) - LinearMap.id -
        (extend (subdivideHomotopyWord centre n)).comp del)
      (faces l) (fun t ht => by
        simp only [LinearMap.comp_apply, extend_basis, del_basis, LinearMap.sub_apply,
          LinearMap.id_apply]
        apply ih t
        have := support_faces_length l t ht
        omega)
    have he : del (extend (subdivideHomotopyWord centre (n+1)) (faces l)) =
        extend (subdivideWord centre (n+1)) (faces l) - faces l := by
      simpa [del_faces] using h
    have hz : del (subdivideWord centre (n+1+1) l - basis l -
        extend (subdivideHomotopyWord centre (n+1)) (faces l)) = 0 := by
      rw [map_sub del, map_sub del, del_subdivideWord centre (n+1) l hl, del_basis, he,
        sub_self]
    rw [hz, map_zero, sub_zero]

theorem support_extend {V W : Type*} (f : List V → Words W) (c : Words V) (t : List W)
    (ht : t ∈ (extend f c).support) : ∃ l ∈ c.support, t ∈ (f l).support := by
  classical
  by_contra h
  apply Finsupp.mem_support_iff.mp ht
  rw [show extend f c = c.sum (fun l n => n • f l) by rfl]
  unfold Finsupp.sum
  simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro l hl
  have hz : f l t = 0 := Finsupp.not_mem_support_iff.mp (fun hmem => h ⟨l,hl,hmem⟩)
  simp [hz]

theorem support_faces_erase {V : Type*} (l t : List V) (ht : t ∈ (faces l).support) :
    ∃ i : Fin l.length, t = l.eraseIdx i.val := by
  classical
  by_contra h
  apply Finsupp.mem_support_iff.mp ht
  rw [faces_eq_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hne : l.eraseIdx i.val ≠ t := fun he => h ⟨i,he.symm⟩
  simp [Finsupp.single_apply,hne]

theorem support_subdivideWord_length {V : Type*} (centre : List V → V) (n : ℕ)
    (l t : List V) (hl : l.length = n+1) (ht : t ∈ (subdivideWord centre n l).support) :
    t.length = n+1 := by
  induction n generalizing l t with
  | zero =>
    have he := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
    exact he ▸ hl
  | succ n ih =>
    rw [subdivideWord] at ht
    obtain ⟨w, hw, rfl⟩ := prepend_support _ _ _ ht
    obtain ⟨u, hu, hw⟩ := support_extend _ _ _ hw
    have hlen : u.length = n+1 := by have := support_faces_length l u hu; omega
    simp [ih u w hlen hw]

theorem support_subdivideHomotopyWord_length {V : Type*} (centre : List V → V) (n : ℕ)
    (l t : List V) (hl : l.length = n+1)
    (ht : t ∈ (subdivideHomotopyWord centre n l).support) : t.length = n+2 := by
  classical
  induction n generalizing l t with
  | zero => simp [subdivideHomotopyWord] at ht
  | succ n ih =>
    rw [subdivideHomotopyWord] at ht
    obtain ⟨w, hw, rfl⟩ := prepend_support _ _ _ ht
    rcases Finset.mem_union.mp (Finsupp.support_sub hw) with ha | hb
    · rcases Finset.mem_union.mp (Finsupp.support_sub ha) with hc | hd
      · simp [support_subdivideWord_length centre _ l w hl hc]
      · have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hd)
        simp [he, hl]
    · obtain ⟨u, hu, hw⟩ := support_extend _ _ _ hb
      have hlen : u.length = n+1 := by have := support_faces_length l u hu; omega
      simp [ih u w hlen hw]

private theorem map_extend_faces {V W : Type*} (f : V → W) (A : List V → Words V)
    (B : List W → Words W) (l : List V)
    (h : ∀ w ∈ (faces l).support, mapWord f (A w) = B (w.map f)) :
    mapWord f (extend A (faces l)) = extend B (faces (l.map f)) := by
  rw [faces_map]
  exact on_support_linear ((mapWord f).comp (extend A)) ((extend B).comp (mapWord f))
    (faces l) (fun w hw => by simp [h w hw])

theorem map_subdivideWord {V W : Type*} (f : V → W)
    (centreV : List V → V) (centreW : List W → W)
    (hcentre : ∀ l : List V, l ≠ [] → f (centreV l) = centreW (l.map f))
    (n : ℕ) (l : List V) (hl : l.length = n+1) :
    mapWord f (subdivideWord centreV n l) = subdivideWord centreW n (l.map f) := by
  induction n generalizing l with
  | zero => simp [subdivideWord]
  | succ n ih =>
    rw [subdivideWord, subdivideWord, mapWord_prefix, hcentre l (by rintro rfl; simp at hl),
      map_extend_faces]
    intro w hw
    apply ih
    have := support_faces_length l w hw
    omega

theorem map_subdivideHomotopyWord {V W : Type*} (f : V → W)
    (centreV : List V → V) (centreW : List W → W)
    (hcentre : ∀ l : List V, l ≠ [] → f (centreV l) = centreW (l.map f))
    (n : ℕ) (l : List V) (hl : l.length = n+1) :
    mapWord f (subdivideHomotopyWord centreV n l) =
      subdivideHomotopyWord centreW n (l.map f) := by
  induction n generalizing l with
  | zero => simp [subdivideHomotopyWord]
  | succ n ih =>
    rw [subdivideHomotopyWord, subdivideHomotopyWord, mapWord_prefix,
      hcentre l (by rintro rfl; simp at hl), map_sub (mapWord f), map_sub (mapWord f), mapWord_basis,
      map_subdivideWord f centreV centreW hcentre _ _ hl, map_extend_faces]
    intro w hw
    apply ih
    have := support_faces_length l w hw
    omega

/-- Vertices of a subdivided simplex are centres of nested faces, all
containing a common vertex of the input. -/
theorem support_subdivideWord_common {V : Type*} (centre : List V → V)
    (hsingle : ∀ x, centre [x] = x) (n : ℕ) (l t : List V)
    (hl : l.length = n+1) (ht : t ∈ (subdivideWord centre n l).support) :
    ∃ w ∈ l, ∀ v ∈ t, ∃ s : List V, s.Sublist l ∧ w ∈ s ∧ v = centre s := by
  induction n generalizing l t with
  | zero =>
    have he := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
    subst t
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨x, by simp, fun v hv => ⟨[x], List.Sublist.refl _, by simp, by simpa [hsingle] using hv⟩⟩
  | succ n ih =>
    rw [subdivideWord] at ht
    obtain ⟨w, hw, rfl⟩ := prepend_support _ _ _ ht
    obtain ⟨u, hu, hw⟩ := support_extend _ _ _ hw
    obtain ⟨i, rfl⟩ := support_faces_erase l u hu
    have hlen : (l.eraseIdx i.val).length = n+1 := by
      have := support_faces_length l (l.eraseIdx i.val) hu
      omega
    have sub : (l.eraseIdx i.val).Sublist l := List.eraseIdx_sublist _ _
    obtain ⟨a, ha, hw⟩ := ih _ _ hlen hw
    refine ⟨a, sub.subset ha, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨l, List.Sublist.refl _, sub.subset ha, rfl⟩
    · obtain ⟨s, hs, hmem, he⟩ := hw v hv
      exact ⟨s, hs.trans sub, hmem, he⟩

end

end KKM.ShuffleWords
