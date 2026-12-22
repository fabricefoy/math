import QuarticFinslerModelHull
import Mathlib.Data.Fin.VecNotation

open Set
open scoped unitInterval

namespace QuarticFinslerFiveArcs

open KKM.HullStageDescent

noncomputable section

private def ends : Fin 5 → Point × Point :=
  ![(modelA, modelB), (modelA, modelC), (modelB, modelC),
    (modelFoot 1, modelC), (modelFoot (-1), modelC)]

private def vertex : Fin 3 → Point := ![modelA, modelB, modelC]

private def arcAt (i : Fin 5) (t : ℝ) : Point := join (ends i).1 (ends i).2 t

private def direction (i : Fin 5) : Plane := (ends i).2.1 - (ends i).1.1

private theorem arcAt_mem {i : Fin 5} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcAt i t ∈ modelFiveArcs := by
  have h : arcAt i t ∈ arc (ends i).1 (ends i).2 := ⟨⟨t, ht⟩, rfl⟩
  fin_cases i <;> simp only [modelFiveArcs, mem_union]
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem modelFiveArcs_cases {x : Point} (hx : x ∈ modelFiveArcs) :
    (∃ j, vertex j = x) ∨ ∃ i t, t ∈ Ioo (0 : ℝ) 1 ∧ arcAt i t = x := by
  suffices h : ∃ (i : Fin 5) (t : I), arcAt i t = x by
    obtain ⟨i, t, rfl⟩ := h
    rcases t.prop.1.eq_or_lt with ht | ht
    · have ht₀ : (t : ℝ) = 0 := ht.symm
      fin_cases i
      · exact Or.inl ⟨0, by simp [arcAt, ends, ht₀, join, vertex]⟩
      · exact Or.inl ⟨0, by simp [arcAt, ends, ht₀, join, vertex]⟩
      · exact Or.inl ⟨1, by simp [arcAt, ends, ht₀, join, vertex]⟩
      · exact Or.inr ⟨0, 3 / 8, by norm_num, by
          norm_num [arcAt, ends, ht₀, join, modelFoot, modelA, modelB, profile, sq, smul_eq_mul]⟩
      · exact Or.inr ⟨0, 5 / 8, by norm_num, by
          norm_num [arcAt, ends, ht₀, join, modelFoot, modelA, modelB, profile, sq, smul_eq_mul]⟩
    · rcases t.prop.2.eq_or_lt with ht' | ht'
      · fin_cases i
        · exact Or.inl ⟨1, by simp [arcAt, ends, ht', join, vertex]⟩
        all_goals exact Or.inl ⟨2, by simp [arcAt, ends, ht', join, vertex]⟩
      · exact Or.inr ⟨i, t, ⟨ht, ht'⟩, rfl⟩
  simp only [modelFiveArcs, mem_union, arc, mem_range] at hx
  rcases hx with ((((⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩) | ⟨t, ht⟩) | ⟨t, ht⟩)
  · exact ⟨0, t, ht⟩
  · exact ⟨1, t, ht⟩
  · exact ⟨2, t, ht⟩
  · exact ⟨3, t, ht⟩
  · exact ⟨4, t, ht⟩

private theorem join_on_same_arc (i : Fin 5) {s t u : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    join (arcAt i s) (arcAt i t) u ∈ modelFiveArcs := by
  rw [arcAt, arcAt, model_join_subarc]
  apply arcAt_mem (i := i)
  constructor <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) hs.1,
    mul_nonneg hu.1 ht.1, mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.2),
    mul_nonneg hu.1 (sub_nonneg.mpr ht.2)]

private theorem ends_mem (i : Fin 5) : (ends i).1 ∈ modelClosure ∧ (ends i).2 ∈ modelClosure := by
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : arcAt i u ∈ modelClosure :=
    subset_closure (modelFiveArcs_subset_hull (arcAt_mem hu))
  refine ⟨?_, ?_⟩
  · simpa [arcAt, join] using he 0 (by norm_num)
  · simpa [arcAt, join] using he 1 (by norm_num)

private theorem det_partner_direction {s : ℝ} (h : s = 1 ∨ s = -1) (i : Fin 5) :
    det (direction i) (partner s (direction i)) ≠ 0 := by
  rcases h with rfl | rfl <;> fin_cases i <;>
    norm_num [direction, ends, modelA, modelB, modelC, modelFoot, det, partner]

private theorem arc_interiors_collinear (i j : Fin 5) (hij : i ≠ j) {s t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : det ((arcAt j t).1 - (arcAt i s).1) (direction i) = 0) :
    ∃ v ∈ Icc (0 : ℝ) 1, arcAt i v = arcAt j t := by
  fin_cases i <;> fin_cases j
  all_goals try contradiction
  all_goals norm_num [arcAt, direction, ends, join, det, smul_eq_mul,
      modelA, modelB, modelC, modelFoot] at h
  all_goals have ht1 := ht.1
  all_goals have ht2 := ht.2
  all_goals try (exfalso; nlinarith only [h, ht1, ht2])
  · have hv : t = 3 / 8 := by linarith
    exact ⟨0, by norm_num, by
      norm_num [arcAt, ends, join, hv, modelA, modelB, modelFoot, profile, sq, smul_eq_mul]⟩
  · have hv : t = 5 / 8 := by linarith
    exact ⟨0, by norm_num, by
      norm_num [arcAt, ends, join, hv, modelA, modelB, modelFoot, profile, sq, smul_eq_mul]⟩

private theorem partner_interiors_impossible (i j : Fin 5) (hij : i ≠ j) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {v : Plane} (h₀ : v ≠ 0)
    (hi : det (partner s (direction i)) v = 0)
    (hj : det (partner s (direction j)) v = 0) : False := by
  rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j
  all_goals try contradiction
  all_goals norm_num [direction, ends, modelA, modelB, modelC, modelFoot, det, partner] at hi hj
  all_goals exact h₀ (Prod.ext (show v.1 = 0 by linarith only [hi,hj])
    (show v.2 = 0 by linarith only [hi,hj]))

private theorem join_two_interiors (i j : Fin 5) {s t u : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    {n : Point →L[ℝ] ℝ} (hn : n ≠ 0)
    (h : ∀ x ∈ modelClosure, n (logVector (join (arcAt i s) (arcAt j t) u) x) ≤ 0) :
    join (arcAt i s) (arcAt j t) u ∈ modelFiveArcs := by
  have hs' := Ioo_subset_Icc_self hs
  have ht' := Ioo_subset_Icc_self ht
  have hu' := Ioo_subset_Icc_self hu
  by_cases hij : i = j
  · subst j
    exact join_on_same_arc i hs' ht' hu'
  by_cases h₁ : det ((arcAt j t).1 - (arcAt i s).1) (direction i) = 0
  · obtain ⟨v, hv, he⟩ := arc_interiors_collinear i j hij ht h₁
    rw [← he]
    exact join_on_same_arc i hs' hv hu'
  by_cases h₂ : det ((arcAt i s).1 - (arcAt j t).1) (direction j) = 0
  · obtain ⟨v, hv, he⟩ := arc_interiors_collinear j i (Ne.symm hij) hs h₂
    rw [← he]
    exact join_on_same_arc j hv ht' hu'
  exfalso
  let sign : ℝ := if 0 < n ((0 : Plane), 1) then 1 else -1
  have hsign : sign = 1 ∨ sign = -1 := by unfold sign; split <;> simp
  have hp := model_join_partner (ends_mem i).1 (ends_mem i).2
    (subset_closure (modelFiveArcs_subset_hull (arcAt_mem ht'))) hs hu hn h h₁
  have huR : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hR : ∀ x ∈ modelClosure, n (logVector (join (arcAt j t) (arcAt i s) (1-u)) x) ≤ 0 :=
    fun x hx => by rw [model_join_reverse]; exact h x hx
  have hq := model_join_partner (ends_mem j).1 (ends_mem j).2
    (subset_closure (modelFiveArcs_subset_hull (arcAt_mem hs'))) ht huR hn hR h₂
  have hb := hq.2 (det_partner_direction hsign j)
  have ha := hp.2 (det_partner_direction hsign i)
  have hv : (arcAt j t).1 - (arcAt i s).1 ≠ 0 := by
    intro he
    exact h₁ (by rw [he]; simp [det])
  apply partner_interiors_impossible i j hij hsign hv ha
  have he : det (partner sign (direction j)) ((arcAt j t).1 - (arcAt i s).1) =
      -det (partner sign (direction j)) ((arcAt i s).1 - (arcAt j t).1) := by
    simp [det]
    ring
  rw [he]
  change det (partner sign (direction j)) ((arcAt i s).1 - (arcAt j t).1) = 0 at hb
  rw [hb, neg_zero]

private theorem join_left_endpoint (i : Fin 5) {s u : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    join (arcAt i s) (ends i).1 u ∈ modelFiveArcs := by
  simpa [arcAt, join] using join_on_same_arc i hs (t := 0) (by norm_num) hu

private theorem join_right_endpoint (i : Fin 5) {s u : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    join (arcAt i s) (ends i).2 u ∈ modelFiveArcs := by
  simpa [arcAt, join] using join_on_same_arc i hs (t := 1) (by norm_num) hu

private theorem vertex_mem (j : Fin 3) : vertex j ∈ modelGenerators := by
  fin_cases j <;> simp [modelGenerators, vertex]

private theorem join_interior_vertex (i : Fin 5) (j : Fin 3) {s u : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    {n : Point →L[ℝ] ℝ} (hn : n ≠ 0)
    (h : ∀ x ∈ modelClosure, n (logVector (join (arcAt i s) (vertex j) u) x) ≤ 0) :
    join (arcAt i s) (vertex j) u ∈ modelFiveArcs := by
  have hs' := Ioo_subset_Icc_self hs
  have hu' := Ioo_subset_Icc_self hu
  let sign : ℝ := if 0 < n ((0 : Plane), 1) then 1 else -1
  have hsign : sign = 1 ∨ sign = -1 := by unfold sign; split <;> simp
  have hgen : vertex j ∈ modelClosure := subset_closure
    (subset_iUnion (stage modelInterp modelGenerators) 0 (vertex_mem j))
  have hp : det ((vertex j).1 - (arcAt i s).1) (direction i) ≠ 0 →
      det (partner sign (direction i)) ((vertex j).1 - (arcAt i s).1) = 0 := by
    intro hd
    exact (model_join_partner (ends_mem i).1 (ends_mem i).2 hgen hs hu hn h hd).2
      (det_partner_direction hsign i)
  fin_cases i <;> fin_cases j
  all_goals try exact join_left_endpoint _ hs' hu'
  all_goals try exact join_right_endpoint _ hs' hu'
  all_goals have hc := hp (by
    norm_num [vertex, arcAt, direction, ends, join, det, smul_eq_mul,
      modelA, modelB, modelC, modelFoot] <;> intro he <;> linarith only [he,hs.1,hs.2])
  all_goals try
    (exfalso
     rcases hsign with hsign | hsign <;> rw [hsign] at hc <;>
       norm_num [vertex, arcAt, direction, ends, join, det, partner, smul_eq_mul,
         modelA, modelB, modelC, modelFoot] at hc <;>
       nlinarith only [hc, hs.1, hs.2])
  rcases hsign with hsign | hsign
  · rw [hsign] at hc
    norm_num [vertex, arcAt, direction, ends, join, det, partner, smul_eq_mul,
      modelA, modelB, modelC, modelFoot] at hc
    have he : s = 3 / 8 := by linarith
    have hf : arcAt 0 (3 / 8) = modelFoot 1 := by
      norm_num [arcAt, ends, join, profile, sq, smul_eq_mul, modelA, modelB, modelFoot]
    change join (arcAt 0 s) modelC u ∈ modelFiveArcs
    rw [he, hf]
    exact arcAt_mem (i := 3) hu'
  · rw [hsign] at hc
    norm_num [vertex, arcAt, direction, ends, join, det, partner, smul_eq_mul,
      modelA, modelB, modelC, modelFoot] at hc
    have he : s = 5 / 8 := by linarith
    have hf : arcAt 0 (5 / 8) = modelFoot (-1) := by
      norm_num [arcAt, ends, join, profile, sq, smul_eq_mul, modelA, modelB, modelFoot]
    change join (arcAt 0 s) modelC u ∈ modelFiveArcs
    rw [he, hf]
    exact arcAt_mem (i := 4) hu'

private theorem join_self (p : Point) (u : ℝ) : join p p u = p := by
  ext <;> simp [join, profile, sq, smul_eq_mul] <;> ring

private theorem join_vertices (i j : Fin 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    join (vertex i) (vertex j) u ∈ modelFiveArcs := by
  have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
  have hrev (p q : Point) : join q p u = join p q (1 - u) := by
    simpa using model_join_reverse p q (1 - u)
  fin_cases i <;> fin_cases j
  · rw [join_self]
    simpa [vertex, arcAt, ends, join] using (arcAt_mem (i := 0) (t := 0) (by norm_num))
  · exact arcAt_mem (i := 0) hu
  · exact arcAt_mem (i := 1) hu
  · rw [hrev]
    exact arcAt_mem (i := 0) hu'
  · rw [join_self]
    simpa [vertex, arcAt, ends, join] using (arcAt_mem (i := 0) (t := 1) (by norm_num))
  · exact arcAt_mem (i := 2) hu
  · rw [hrev]
    exact arcAt_mem (i := 1) hu'
  · rw [hrev]
    exact arcAt_mem (i := 2) hu'
  · rw [join_self]
    simpa [vertex, arcAt, ends, join] using (arcAt_mem (i := 1) (t := 1) (by norm_num))

private theorem model_supported_join {p q : Point} (hp : p ∈ modelFiveArcs) (hq : q ∈ modelFiveArcs)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {n : Point →L[ℝ] ℝ} (hn : n ≠ 0)
    (h : ∀ x ∈ modelClosure, n (logVector (join p q t) x) ≤ 0) :
    join p q t ∈ modelFiveArcs := by
  rcases modelFiveArcs_cases hp with ⟨i, rfl⟩ | ⟨i, s, hs, rfl⟩ <;>
    rcases modelFiveArcs_cases hq with ⟨j, rfl⟩ | ⟨j, u, hu, rfl⟩
  · exact join_vertices i j (Ioo_subset_Icc_self ht)
  · have htR : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hR : ∀ x ∈ modelClosure, n (logVector (join (arcAt j u) (vertex i) (1-t)) x) ≤ 0 :=
      fun x hx => by rw [model_join_reverse]; exact h x hx
    simpa only [model_join_reverse] using join_interior_vertex j i hu htR hn hR
  · exact join_interior_vertex i j hs ht hn h
  · exact join_two_interiors i j hs hu ht hn h

private theorem supported_stage_in_five_arcs (m : ℕ) :
    ∀ x ∈ stage modelInterp modelGenerators m, ∀ n : Point →L[ℝ] ℝ, n ≠ 0 →
      (∀ z ∈ modelClosure, n (logVector x z) ≤ 0) → x ∈ modelFiveArcs := by
  induction m with
  | zero =>
    intro x hx _ _ _
    change x ∈ modelGenerators at hx
    simp [modelGenerators] at hx
    rcases hx with rfl | rfl | rfl
    · simpa [arcAt, ends, join] using (arcAt_mem (i := 0) (t := 0) (by norm_num))
    · simpa [arcAt, ends, join] using (arcAt_mem (i := 0) (t := 1) (by norm_num))
    · simpa [arcAt, ends, join] using (arcAt_mem (i := 1) (t := 1) (by norm_num))
  | succ m ih =>
    intro x hx n hn hs
    rcases hx with hx | ⟨p, hp, q, hq, t, rfl⟩
    · exact ih x hx n hn hs
    rcases t.prop.1.eq_or_lt with ht | ht
    · have he : modelInterp p q t = p := by simp [modelInterp, join, ← ht]
      rw [he] at hs ⊢
      exact ih p hp n hn hs
    rcases t.prop.2.eq_or_lt with ht' | ht'
    · have he : modelInterp p q t = q := by simp [modelInterp, join, ht']
      rw [he] at hs ⊢
      exact ih q hq n hn hs
    have hpQ : p ∈ modelClosure := subset_closure (mem_iUnion.mpr ⟨m, hp⟩ : p ∈ modelHull)
    have hqQ : q ∈ modelClosure := subset_closure (mem_iUnion.mpr ⟨m, hq⟩ : q ∈ modelHull)
    have hR := model_log_support_to_right hpQ hqQ hn t ht hs
    let v : I := ⟨1 - t, ⟨sub_nonneg.mpr t.prop.2, by linarith [t.prop.1]⟩⟩
    have hrev : modelInterp q p v = modelInterp p q t := model_join_reverse p q t
    have hL := model_log_support_to_right hqQ hpQ hn v
      (show 0 < 1 - (t : ℝ) from sub_pos.mpr ht') (by rwa [hrev])
    exact model_supported_join (ih p hp _ hL.1 hL.2) (ih q hq _ hR.1 hR.2)
      ⟨ht, ht'⟩ hn hs

/-- Exact five-arc boundary and nonclosedness for the printed quartic model. -/
theorem model_five_arc_theorem :
    IsCompact modelClosure ∧ modelHull ∩ frontier modelClosure = modelFiveArcs ∧
      ¬ IsClosed modelHull := by
  have he : modelHull ∩ frontier modelClosure = modelFiveArcs := by
    refine Subset.antisymm ?_ modelFiveArcs_subset_attained_frontier
    rintro x ⟨hx, hfront⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn, hs⟩ := model_frontier_has_log_support hfront
    exact supported_stage_in_five_arcs m x hm n hn hs
  refine ⟨isCompact_modelClosure, he, ?_⟩
  intro hclosed
  obtain ⟨x, hx, _, hxoff⟩ := exists_model_frontier_off_five_arcs
  have hCL : closure modelClosure = modelClosure := (show IsClosed modelClosure from isClosed_closure).closure_eq
  have hmemQ : x ∈ modelClosure := hCL ▸ hx.1
  have hmem : x ∈ modelHull := hclosed.closure_eq ▸ hmemQ
  exact hxoff (he ▸ (show x ∈ modelHull ∩ frontier modelClosure from ⟨hmem, hx⟩))

#print axioms model_five_arc_theorem

end

end QuarticFinslerFiveArcs
