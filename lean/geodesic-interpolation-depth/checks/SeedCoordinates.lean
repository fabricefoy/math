import OscillatoryKleinFan

open scoped unitInterval
open KKM.OscillatoryKleinFan KKM.MatrixPowerMeanKlein
open private κ base_fan triangle_disk κ_fromKlein fromKlein κ_injective
  baseChordFor base_mix base_mem_triangle mat mat_pos mat_det
  from OscillatoryKleinFan

namespace SeedAudit

private lemma endpoint {R c : ℝ} (f : Plane → ℝ)
    (aff : ∀ p q t, f (mix p q t) = (1-t)*f p + t*f q)
    (bound : ∀ p ∈ triangle R, f p ≤ c) {x y : Base}
    (hx : κ x ∈ triangle R) (hy : κ y ∈ triangle R) (t : I)
    (h : f (κ ((baseChordFor x y).point t)) = c) :
    f (κ x) = c ∨ f (κ y) = c := by
  rw [base_mix, aff] at h
  have ht := fraction_bounds t.2
    (zero_lt_one.trans_le (traceHalf_ge_one (mat_pos x) (mat_det x)))
    (zero_lt_one.trans_le (traceHalf_ge_one (mat_pos y) (mat_det y)))
  by_contra! hn
  have h₁ := lt_of_le_of_ne (bound _ hx) hn.1
  have h₂ := lt_of_le_of_ne (bound _ hy) hn.2
  rcases ht.1.eq_or_lt with e | e
  · rw [← e] at h
    linarith
  · nlinarith only [h,mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr ht.2),
      mul_lt_mul_of_pos_left h₂ e]

/-- All three exposed vertices occur among the chosen seeds. -/
theorem vertices {R : ℝ} (hR : 0 < R) (hr : R ≤ 1/1000) :
    ∃ x y z : Base, seeds R = {flatLift x,flatLift y,flatLift z} ∧
      ({κ x,κ y,κ z} : Set Plane) =
        {(-6*R,-6*R),(18*R,-6*R),(-6*R,18*R)} := by
  let h := base_fan hR hr
  let x := h.choose
  let y := h.choose_spec.choose
  let z := h.choose_spec.choose_spec.choose
  refine ⟨x,y,z,by rw [seeds,dif_pos ⟨hR,hr⟩],?_⟩
  obtain ⟨hx,hy,hz,_,cover⟩ := h.choose_spec.choose_spec.choose_spec
  have exposed (p : Plane) (hp : p ∈ triangle R) (f : Plane → ℝ)
      (aff : ∀ u v t, f (mix u v t) = (1-t)*f u + t*f v)
      (upper : ∀ u ∈ triangle R, f u ≤ f p)
      (unique : ∀ u ∈ triangle R, f u = f p → u = p) :
      p ∈ ({κ x,κ y,κ z} : Set Plane) := by
    obtain ⟨s,t,hit⟩ := cover (fromKlein p (triangle_disk hr hp)) (by rw [κ_fromKlein]; exact hp)
    have ht := congrArg κ hit
    rw [κ_fromKlein] at ht
    rcases endpoint f aff upper hx (base_mem_triangle hy hz s) t (congrArg f ht) with a | a
    · exact Or.inl (unique _ hx a).symm
    rcases endpoint f aff upper hy hz s a with b | b
    · exact Or.inr (Or.inl (unique _ hy b).symm)
    · exact Or.inr (Or.inr (unique _ hz b).symm)
  symm
  apply Set.eq_of_subset_of_ncard_le _ _ (by simp)
  · simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    refine ⟨exposed _ ?_ (fun u => -(u.1+u.2)) ?_ ?_ ?_,
      exposed _ ?_ Prod.fst ?_ ?_ ?_,exposed _ ?_ Prod.snd ?_ ?_ ?_⟩
    · refine ⟨?_,?_,?_⟩ <;> dsimp <;> linarith
    · intro u v t; simp [mix]; ring
    · rintro u ⟨h₁,h₂,h₃⟩; dsimp; linarith
    · rintro u ⟨h₁,h₂,h₃⟩ eq; apply Prod.ext <;> dsimp at * <;> linarith
    · refine ⟨?_,?_,?_⟩ <;> dsimp <;> linarith
    · intro u v t; rfl
    · rintro u ⟨h₁,h₂,h₃⟩; dsimp; linarith
    · rintro u ⟨h₁,h₂,h₃⟩ eq; apply Prod.ext <;> dsimp at * <;> linarith
    · refine ⟨?_,?_,?_⟩ <;> dsimp <;> linarith
    · intro u v t; rfl
    · rintro u ⟨h₁,h₂,h₃⟩; dsimp; linarith
    · rintro u ⟨h₁,h₂,h₃⟩ eq; apply Prod.ext <;> dsimp at * <;> linarith
  · have h₁ : (-6*R,-6*R) ≠ (18*R,-6*R) := by intro he; have := congrArg Prod.fst he; dsimp at this; linarith
    have h₂ : (-6*R,-6*R) ≠ (-6*R,18*R) := by intro he; have := congrArg Prod.snd he; dsimp at this; linarith
    have h₃ : (18*R,-6*R) ≠ (-6*R,18*R) := by intro he; have := congrArg Prod.fst he; dsimp at this; linarith
    have bound : ({κ x,κ y,κ z} : Set Plane).ncard ≤ 3 := by
      apply (Set.ncard_insert_le _ _).trans
      apply Nat.add_le_add_right
      apply (Set.ncard_insert_le _ _).trans
      rw [Set.ncard_singleton]
    have h : ({(-6*R,-6*R),(18*R,-6*R),(-6*R,18*R)} : Set Plane).ncard = 3 := by
      rw [Set.ncard_insert_of_not_mem (show (-6*R,-6*R) ∉ ({(18*R,-6*R),(-6*R,18*R)} : Set Plane)
            from fun bad => bad.elim h₁ h₂),
          Set.ncard_insert_of_not_mem (show (18*R,-6*R) ∉ ({(-6*R,18*R)} : Set Plane) from h₃),
          Set.ncard_singleton]
    exact bound.trans h.ge

#print axioms vertices
end SeedAudit
