import SprayGeneralThicknessFamily

/-! Selecting a fixed planar pair and two interior evaluation times. -/
open Set Filter Metric
open scoped Topology ContDiff
namespace KKM.SprayGeneralThickness
open QuarticFinslerThickness SpraySecondStageThickness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem raw_eq {P : E → ℝ} (hh : ∀ (s : ℝ) (v : E), P (s • v) = s^2 * P v)
    (L : Plane →L[ℝ] E) (v : Plane) {x t : ℝ} (hx : 0 < x) (ht : t ∈ Ioo (0:ℝ) 1) :
    raw P (L (1,0)) (L v) ((x,x),t) =
      x*(1-x)*P (L (1,0)) + x*(1-x)*P (L v) +
      x*x*profileK (P ∘ L) (1,0) v ((1-t)/t) := by
  have h₁ := ht.1.ne'
  have h₂ := sub_ne_zero.mpr ht.2.ne'
  have H := leading_height hh (L (1,0)) (L v) x x t hx.ne' hx.ne' h₁ h₂
  rw [show x*(1-t)/(x*t) = (1-t)/t by field_simp; ring] at H
  have H' : profileK (P ∘ L) (1,0) v ((1-t)/t) =
      profileK P (L (1,0)) (L v) ((1-t)/t) := by
    simp only [profileK,Function.comp_apply,map_sub,map_smul]
  rw [H',← H]
  simp only [raw,left,right]
  field_simp
  ring

private theorem good_interval {x l h : ℝ} (hx : 0 < x)
    (hl : 0 < l ∧ l < 1 ∧ x/l < 1 ∧ x/(1-l) < 1)
    (hh : 0 < h ∧ h < 1 ∧ x/h < 1 ∧ x/(1-h) < 1) :
    ∀ t ∈ Icc l h, Good ((x,x),t) := by
  intro t ht
  have h0 := hl.1.trans_le ht.1
  have h1 := ht.2.trans_lt hh.2.1
  have hL := (div_lt_one (sub_pos.mpr hh.2.1)).mp hh.2.2.2
  have hR := (div_lt_one hl.1).mp hl.2.2.1
  exact ⟨⟨h0,h1⟩,⟨div_pos hx (sub_pos.mpr h1),(div_lt_one (sub_pos.mpr h1)).mpr
    (hL.trans_le (sub_le_sub_left ht.2 1))⟩,
    ⟨div_pos hx h0,(div_lt_one h0).mpr (hR.trans_le ht.1)⟩⟩

theorem select_pair [FiniteDimensional ℝ E] (P : E → ℝ) (L : Plane →L[ℝ] E)
    (hL : Function.Injective L)
    (hh : ∀ (s : ℝ) (v : E), P (s • v) = s^2 * P v)
    (hd : DifferentiableAt ℝ P (L (1,0)))
    (hn : ¬ ∃ a b c : ℝ, ∀ z : Plane, P (L z) = a*z.1^2 + b*z.1*z.2 + c*z.2^2) :
    ∃ U ∈ range L, ∃ V ∈ range L, ∃ π : E →L[ℝ] Plane, π U = (1,0) ∧ π V = (0,1) ∧
      ∃ (c : Plane) (l h : ℝ), l ≤ h ∧ (∀ t ∈ Icc l h, Good (c,t)) ∧
        raw P U V (c,l) ≠ raw P U V (c,h) := by
  have hq : ∀ (s : ℝ) (z : Plane), (P ∘ L) (s • z) = s^2 * (P ∘ L) z := by
    intro s z
    simp only [Function.comp_apply,map_smul,hh]
  have hpath : DifferentiableAt ℝ (fun s : ℝ => L ((1,0) + s • (0,1))) 0 := by fun_prop
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => (P ∘ L) ((1,0) + s • (0,1))) 0 := by
    apply DifferentiableAt.comp (f := fun s : ℝ => L ((1,0) + s • (0,1))) (g := P) 0
    · simpa using hd
    · exact hpath
  obtain ⟨v,hv,x,l,h,hx,hl,ht,hnq⟩ := nonquadratic_interior_times hq hdiff.hasDerivAt hn
  obtain ⟨R,hR⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  let B := R.toContinuousLinearMap
  have hB (z : Plane) : B (L z) = z := congrArg (fun f : Plane →ₗ[ℝ] Plane => f z) hR
  have hπ : ∃ π : E →L[ℝ] Plane, π (L (1,0)) = (1,0) ∧ π (L v) = (0,1) := by
    rcases hv with rfl|rfl
    · exact ⟨B,hB _,hB _⟩
    · refine ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (-(ContinuousLinearMap.snd ℝ ℝ ℝ))).comp B,?_,?_⟩ <;> simp [hB]
  obtain ⟨π,hU,hV⟩ := hπ
  refine ⟨L (1,0),mem_range_self _,L v,mem_range_self _,π,hU,hV,(x,x),?_⟩
  have hne : raw P (L (1,0)) (L v) ((x,x),l) ≠ raw P (L (1,0)) (L v) ((x,x),h) := by
    rw [raw_eq hh L v hx ⟨hl.1,hl.2.1⟩,raw_eq hh L v hx ⟨ht.1,ht.2.1⟩]
    exact fun he => hnq (mul_left_cancel₀ (mul_ne_zero hx.ne' hx.ne') (add_left_cancel he))
  rcases le_total l h with hle|hle
  · exact ⟨l,h,hle,good_interval hx hl ht,hne⟩
  · exact ⟨h,l,hle,good_interval hx ht hl,hne.symm⟩

end
end KKM.SprayGeneralThickness
