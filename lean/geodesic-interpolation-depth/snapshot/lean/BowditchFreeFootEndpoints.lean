import BowditchLineJets

/-! Transverse endpoint identities for a normal Jacobi field. -/

open Set Real
open scoped InnerProductSpace

namespace KKM.BowditchProjectionSmooth

private abbrev I := Icc (0 : ℝ) 1

private theorem eq_initial_of_deriv_zero
    {f : ℝ → ℝ} (hf : ∀ s ∈ I, HasDerivWithinAt f 0 I s) {s : ℝ} (hs : s ∈ I) :
    f s = f 0 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf (fun _ _ => le_rfl) s hs
  simpa only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using h

/-- Remove the linear radial part of a Jacobi field whose initial value is
orthogonal to the normal. The input pairings use the full field. -/
theorem transverse_freeFoot_endpoints
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : ℝ → E →L[ℝ] E) (J DJ : ℝ → E) (e : E) (r dr ddr dp speed : ℝ)
    (he : ‖e‖ = 1)
    (hJ : ∀ s ∈ I, HasDerivWithinAt J (DJ s) I s)
    (hDJ : ∀ s ∈ I, HasDerivWithinAt DJ (-(C s (J s))) I s)
    (hk : ∀ s ∈ I, C s e = 0)
    (hsym : ∀ s ∈ I, ∀ u v, ⟪C s u,v⟫_ℝ = ⟪u,C s v⟫_ℝ)
    (hsec : ∀ s ∈ I, ∀ v, ⟪v,e⟫_ℝ = 0 → ⟪C s v,v⟫_ℝ ≤ -r^2*‖v‖^2)
    (h0 : ⟪J 0,e⟫_ℝ = 0) (h1 : ⟪J 1,e⟫_ℝ = dr)
    (hp0 : ⟪DJ 0,J 0⟫_ℝ = 0) (hn0 : ‖J 0‖ = |dp|)
    (hn1 : ‖J 1‖^2 = speed^2) (hp1 : ⟪DJ 1,J 1⟫_ℝ = r*ddr+dr^2) :
    ∃ j dj : ℝ → E,
      (∀ s ∈ I, HasDerivWithinAt j (dj s) I s) ∧
      (∀ s ∈ I, HasDerivWithinAt dj (-(C s (j s))) I s) ∧
      (∀ s ∈ I, ⟪C s (j s),j s⟫_ℝ ≤ -r^2*‖j s‖^2) ∧
      ⟪dj 0,j 0⟫_ℝ = 0 ∧ ‖j 0‖ = |dp| ∧
      ‖j 1‖^2 = speed^2-dr^2 ∧ ⟪dj 1,j 1⟫_ℝ = r*ddr := by
  let a := ⟪DJ 0,e⟫_ℝ
  have ha (s : ℝ) (hs : s ∈ I) : ⟪DJ s,e⟫_ℝ = a := by
    apply eq_initial_of_deriv_zero (f := fun s => ⟪DJ s,e⟫_ℝ) _ hs
    intro u hu
    simpa only [inner_zero_right,zero_add,inner_neg_left,hsym u hu (J u) e,hk u hu,neg_zero]
      using (hDJ u hu).inner ℝ (hasDerivWithinAt_const u I e)
  have hb (s : ℝ) (hs : s ∈ I) : ⟪J s,e⟫_ℝ - s*a = 0 := by
    rw [eq_initial_of_deriv_zero (f := fun s => ⟪J s,e⟫_ℝ - s*a) _ hs, h0, zero_mul, sub_zero]
    intro u hu
    simpa only [inner_zero_right,zero_add,id_eq,one_mul,ha u hu,sub_self] using
      ((hJ u hu).inner ℝ (hasDerivWithinAt_const u I e)).sub
        (((hasDerivAt_id u).mul_const a).hasDerivWithinAt (s := I))
  have oneI : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have ha' : a = dr := (sub_eq_zero.mp (by simpa only [h1,one_mul] using hb 1 oneI)).symm
  have hee : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,he]; norm_num
  let j (s : ℝ) := J s-(s*dr) • e
  let dj (s : ℝ) := DJ s-dr • e
  refine ⟨j,dj,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    simpa only [j,dj,id_eq,one_mul] using (hJ s hs).sub
      ((((hasDerivAt_id s).mul_const dr).smul_const e).hasDerivWithinAt (s := I))
  · intro s hs
    simpa only [j,dj,map_sub,map_smul,hk s hs,smul_zero,sub_zero] using
      (hDJ s hs).sub (hasDerivWithinAt_const s I (dr • e))
  · intro s hs
    apply hsec s hs
    simpa only [j,inner_sub_left,real_inner_smul_left,hee,mul_one,ha'] using hb s hs
  · simp only [dj,j,zero_mul,zero_smul,sub_zero,inner_sub_left,real_inner_smul_left,
      show ⟪e,J 0⟫_ℝ = 0 from (real_inner_comm _ _).trans h0, h0, mul_zero, sub_zero, hp0]
  · simpa only [j,zero_mul,zero_smul,sub_zero] using hn0
  · simp only [j,one_mul,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,he,one_pow,mul_one,
      sq_abs,real_inner_smul_right,h1,hn1]
    ring
  · have hc : ⟪DJ 1,e⟫_ℝ = dr := (ha 1 oneI).trans ha'
    simp only [dj,j,one_mul,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hee,mul_one,hc,show ⟪e,J 1⟫_ℝ = dr from (real_inner_comm _ _).trans h1,h1,hp1]
    ring

end KKM.BowditchProjectionSmooth
