import KKMProductSquareInterval

/-! Real halfspace certificates and the two KKM counterfamilies. -/

open Set
open scoped BigOperators

namespace KKM.SquareInterval

open Subhull

noncomputable section

def corner : Fin 4 → ℝ × ℝ := ![(1,1),(1,-1),(-1,1),(-1,-1)]
def height : Fin 4 → ℝ := ![1,-1,-2,2]
def verticalSign : Fin 4 → ℝ := ![1,-1,-1,1]

def marked : Fin 4 ↪ Q × J where
  toFun i := (⟨corner i,by fin_cases i <;> norm_num [corner,Prod.le_def]⟩,
    ⟨height i,by fin_cases i <;> norm_num [height]⟩)
  inj' := by
    intro i j h
    have he : height i = height j := congrArg (fun p : Q × J => (p.2 : ℝ)) h
    fin_cases i <;> fin_cases j <;> norm_num [height] at he ⊢

def score (i : Fin 4) (x : Q × J) : ℝ :=
  (corner i).1 * x.1.1.1 + (corner i).2 * x.1.1.2 + verticalSign i * x.2.1

theorem continuous_score (i : Fin 4) : Continuous (score i) := by
  unfold score
  fun_prop

private theorem corner_image (S : Finset (Fin 4)) :
    Subtype.val '' ((S.map marked).image Prod.fst : Set Q) = corner '' (S : Set (Fin 4)) := by
  classical
  simp only [Finset.coe_image,Finset.coe_map,Set.image_image]
  rfl

private theorem height_image (S : Finset (Fin 4)) :
    Subtype.val '' ((S.map marked).image Prod.snd : Set J) = height '' (S : Set (Fin 4)) := by
  classical
  simp only [Finset.coe_image,Finset.coe_map,Set.image_image]
  rfl

private theorem height_projection_card (S : Finset (Fin 4)) :
    ((S.map marked).image Prod.snd).card = S.card := by
  classical
  have hinj : Function.Injective (fun i => (marked i).2) := by
    intro i j h
    have he : height i = height j := congrArg (fun z : J => (z : ℝ)) h
    fin_cases i <;> fin_cases j <;> norm_num [height] at he ⊢
  rw [Finset.map_eq_image,Finset.image_image]
  exact Finset.card_image_of_injective _ hinj

private theorem eq_on_corner_hull {S : Finset (Fin 4)} {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (corner '' (S : Set (Fin 4))))
    (f : ℝ × ℝ →ₗ[ℝ] ℝ) (c : ℝ) (hf : ∀ i ∈ S, f (corner i) = c) :
    f p = c :=
  by
  apply convexHull_min _ (convex_hyperplane f.isLinear c) hp
  rintro _ ⟨i,hi,rfl⟩
  exact hf i hi

private theorem nonneg_on_corner_hull {S : Finset (Fin 4)} {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (corner '' (S : Set (Fin 4))))
    (f : ℝ × ℝ →ₗ[ℝ] ℝ) (hf : ∀ i ∈ S, 0 ≤ f (corner i)) :
    0 ≤ f p :=
  by
  apply convexHull_min _ (convex_halfSpace_ge f.isLinear 0) hp
  rintro _ ⟨i,hi,rfl⟩
  exact hf i hi

private theorem horizontal_bounds {S : Finset (Fin 4)} {x y : ℝ}
    (hp : (x,y) ∈ convexHull ℝ (corner '' (S : Set (Fin 4)))) :
    (2 ∉ S → 3 ∉ S → x = 1) ∧ (0 ∉ S → 1 ∉ S → x = -1) ∧
    (1 ∉ S → 3 ∉ S → y = 1) ∧ (0 ∉ S → 2 ∉ S → y = -1) ∧
    (3 ∉ S → 0 ≤ x+y) ∧ (2 ∉ S → 0 ≤ x-y) ∧
    (1 ∉ S → 0 ≤ -x+y) ∧ (0 ∉ S → 0 ≤ -x-y) := by
  let fst := LinearMap.fst ℝ ℝ ℝ
  let snd := LinearMap.snd ℝ ℝ ℝ
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h₂ h₃
    apply eq_on_corner_hull hp fst 1
    intro i hi
    fin_cases i <;> first | exact (h₂ hi).elim | exact (h₃ hi).elim | norm_num [corner,fst]
  · intro h₀ h₁
    apply eq_on_corner_hull hp fst (-1)
    intro i hi
    fin_cases i <;> first | exact (h₀ hi).elim | exact (h₁ hi).elim | norm_num [corner,fst]
  · intro h₁ h₃
    apply eq_on_corner_hull hp snd 1
    intro i hi
    fin_cases i <;> first | exact (h₁ hi).elim | exact (h₃ hi).elim | norm_num [corner,snd]
  · intro h₀ h₂
    apply eq_on_corner_hull hp snd (-1)
    intro i hi
    fin_cases i <;> first | exact (h₀ hi).elim | exact (h₂ hi).elim | norm_num [corner,snd]
  · intro h₃
    apply nonneg_on_corner_hull hp (fst+snd)
    intro i hi
    fin_cases i <;> first | exact (h₃ hi).elim | norm_num [corner,fst,snd]
  · intro h₂
    apply nonneg_on_corner_hull hp (fst-snd)
    intro i hi
    fin_cases i <;> first | exact (h₂ hi).elim | norm_num [corner,fst,snd]
  · intro h₁
    apply nonneg_on_corner_hull hp (-fst+snd)
    intro i hi
    fin_cases i <;> first | exact (h₁ hi).elim | norm_num [corner,fst,snd]
  · intro h₀
    apply nonneg_on_corner_hull hp (-fst-snd)
    intro i hi
    fin_cases i <;> first | exact (h₀ hi).elim | norm_num [corner,fst,snd]

private theorem vertical_bounds {S : Finset (Fin 4)} {z : J}
    (hz : z ∈ intervalHull ((S.map marked).image Prod.snd)) :
    (1 ∉ S → 2 ∉ S → 1 ≤ (z : ℝ)) ∧ (0 ∉ S → 3 ∉ S → (z : ℝ) ≤ -1) ∧
    (2 < S.card → ((0 ∈ S ∨ 3 ∈ S) ∧ 1 ≤ (z : ℝ)) ∨
      ((1 ∈ S ∨ 2 ∈ S) ∧ (z : ℝ) ≤ -1)) := by
  classical
  by_cases hsmall : S.card ≤ 2
  · have hh : z ∈ ordinaryIntervalHull ((S.map marked).image Prod.snd) := by
      simpa only [intervalHull,height_projection_card,if_pos hsmall] using hz
    change (z : ℝ) ∈ convexHull ℝ (Subtype.val '' ((S.map marked).image Prod.snd : Set J)) at hh
    rw [height_image] at hh
    refine ⟨?_,?_,fun h => (Nat.not_lt_of_ge hsmall h).elim⟩
    · intro h₁ h₂
      apply convexHull_min _ (convex_Ici (𝕜 := ℝ) 1) hh
      rintro _ ⟨i,hi,rfl⟩
      fin_cases i <;> first | exact (h₁ hi).elim | exact (h₂ hi).elim | norm_num [height]
    · intro h₀ h₃
      apply convexHull_min _ (convex_Iic (𝕜 := ℝ) (-1)) hh
      rintro _ ⟨i,hi,rfl⟩
      fin_cases i <;> first | exact (h₀ hi).elim | exact (h₃ hi).elim | norm_num [height]
  · have hh : z ∈ ((S.map marked).image Prod.snd : Finset J) := by
      simpa only [intervalHull,height_projection_card,if_neg hsmall,Finset.mem_coe] using hz
    obtain ⟨p,hp,hpz⟩ := Finset.mem_image.mp hh
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    have hz' : (z : ℝ) = height i := (congrArg (fun z : J => (z : ℝ)) hpz).symm
    rw [hz']
    refine ⟨?_,?_,fun _ => ?_⟩
    · intro h₁ h₂
      fin_cases i <;> first | exact (h₁ hi).elim | exact (h₂ hi).elim | norm_num [height]
    · intro h₀ h₃
      fin_cases i <;> first | exact (h₀ hi).elim | exact (h₃ hi).elim | norm_num [height]
    · fin_cases i
      · exact Or.inl ⟨Or.inl hi,by norm_num [height]⟩
      · exact Or.inr ⟨Or.inl hi,by norm_num [height]⟩
      · exact Or.inr ⟨Or.inr hi,by norm_num [height]⟩
      · exact Or.inl ⟨Or.inr hi,by norm_num [height]⟩

private theorem card_eq_count (S : Finset (Fin 4)) :
    S.card = (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 1 else 0) +
      (if 2 ∈ S then 1 else 0) + (if 3 ∈ S then 1 else 0) := by
  classical
  have h : (∑ i : Fin 4, if i ∈ S then (1 : ℕ) else 0) = S.card := by
    rw [Finset.sum_boole (fun i => i ∈ S), Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  rw [Fin.sum_univ_four] at h
  omega

private theorem score_zero (p : Q × J) :
    score 0 p = p.1.1.1 + p.1.1.2 + p.2.1 := by
  change (1:ℝ)*p.1.1.1+1*p.1.1.2+1*p.2.1 = _
  ring

private theorem score_one (p : Q × J) :
    score 1 p = p.1.1.1 - p.1.1.2 - p.2.1 := by
  change (1:ℝ)*p.1.1.1+(-1)*p.1.1.2+(-1)*p.2.1 = _
  ring

private theorem score_two (p : Q × J) :
    score 2 p = -p.1.1.1 + p.1.1.2 - p.2.1 := by
  change (-1:ℝ)*p.1.1.1+1*p.1.1.2+(-1)*p.2.1 = _
  ring

private theorem score_three (p : Q × J) :
    score 3 p = -p.1.1.1 - p.1.1.2 + p.2.1 := by
  change (-1:ℝ)*p.1.1.1+(-1)*p.1.1.2+1*p.2.1 = _
  ring

set_option maxHeartbeats 1000000 in
theorem covering_margin (S : Finset (Fin 4)) (hS : S.Nonempty) {p : Q × J}
    (hp : p ∈ productHull (S.map marked)) : ∃ i ∈ S, 1 ≤ score i p := by
  classical
  rcases hp with ⟨hp,hz⟩
  change p.1.1 ∈ convexHull ℝ (Subtype.val '' ((S.map marked).image Prod.fst : Set Q)) at hp
  rw [corner_image] at hp
  obtain ⟨hx₁,hx₂,hy₁,hy₂,hxy₁,hxy₂,hxy₃,hxy₄⟩ := horizontal_bounds hp
  obtain ⟨hz₁,hz₂,hz₃⟩ := vertical_bounds hz
  have hn : 0 ∈ S ∨ 1 ∈ S ∨ 2 ∈ S ∨ 3 ∈ S := by
    obtain ⟨i,hi⟩ := hS
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  have hcard := card_eq_count S
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  rw [score_zero] at h₀
  rw [score_one] at h₁
  rw [score_two] at h₂
  rw [score_three] at h₃
  clear h hp hz hS
  generalize p.1.1.1 = x at *
  generalize p.1.1.2 = y at *
  generalize (p.2 : ℝ) = z at *
  by_cases a : 0 ∈ S <;> by_cases b : 1 ∈ S <;>
    by_cases c : 2 ∈ S <;> by_cases d : 3 ∈ S <;>
    norm_num [a,b,c,d] at * <;>
    try linarith
  all_goals
    rcases hz₃ (by omega) with hl | hr <;> linarith

theorem score_sum (p : Q × J) : (∑ i, score i p) = 0 := by
  rw [Fin.sum_univ_four]
  rw [score_zero,score_one,score_two,score_three]
  ring

private theorem threshold_covers (G : Fin 4 → Set (Q × J)) (hg : ∀ i p, 1 ≤ score i p → p ∈ G i) :
    Covers (fun S => productHull (S.map marked)) G := by
  intro S hS p hp
  obtain ⟨i,hi,hm⟩ := covering_margin S hS hp
  exact ⟨i,hi,hg i p hm⟩

private theorem no_threshold_intersection (G : Fin 4 → Set (Q × J))
    (h : ∀ i p, p ∈ G i → 0 < score i p) : (⋂ i, G i) = ∅ := by
  refine Set.eq_empty_iff_forall_not_mem.mpr fun p hp => ?_
  have hs := Finset.sum_pos (fun i _ => h i p (Set.mem_iInter.mp hp i)) Finset.univ_nonempty
  rw [score_sum] at hs
  exact lt_irrefl _ hs

theorem square_interval_counterfamilies :
    (∃ G : (Q × J) → Set (Q × J), (∀ p, IsOpen (G p)) ∧ Covers productHull G ∧
      (∀ p ∉ Set.range marked, G p = univ) ∧
      (∀ i, G (marked i) = {p | 0 < score i p}) ∧ (⋂ i, G (marked i)) = ∅) ∧
    (∃ G : (Q × J) → Set (Q × J), (∀ p, IsClosed (G p)) ∧ Covers productHull G ∧
      (∀ p ∉ Set.range marked, G p = univ) ∧
      (∀ i, G (marked i) = {p | (1/2 : ℝ) ≤ score i p}) ∧ (⋂ i, G (marked i)) = ∅) := by
  constructor
  · let G (i : Fin 4) := {p | 0 < score i p}
    obtain ⟨H,ho,hc,hout,he⟩ := extend_restricted_witness_exact productHull marked IsOpen isOpen_univ G
      (fun i => isOpen_lt continuous_const (continuous_score i))
      (threshold_covers G (fun _ _ hp => zero_lt_one.trans_le hp))
    exact ⟨H,ho,hc,hout,he,by simp only [he,no_threshold_intersection G (fun _ _ h => h)]⟩
  · let G (i : Fin 4) := {p | (1/2 : ℝ) ≤ score i p}
    obtain ⟨H,ho,hc,hout,he⟩ := extend_restricted_witness_exact productHull marked IsClosed isClosed_univ G
      (fun i => isClosed_le continuous_const (continuous_score i))
      (threshold_covers G (fun _ _ hp => (by norm_num : (1/2 : ℝ) ≤ 1).trans hp))
    exact ⟨H,ho,hc,hout,he,by simp only [he,
      no_threshold_intersection G (fun _ _ h => (by norm_num : (0 : ℝ) < 1/2).trans_le h)]⟩

theorem square_interval_product_fails :
    ¬ Principle productHull IsOpen ∧ ¬ Principle productHull IsClosed := by
  obtain ⟨⟨G,hG,hcover,_,_,hempty⟩,⟨H,hH,hcover',_,_,hempty'⟩⟩ := square_interval_counterfamilies
  classical
  let S : Finset (Q × J) := Finset.univ.map marked
  have hn : S.Nonempty := Finset.univ_nonempty.map
  have hm (i : Fin 4) : marked i ∈ S := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  constructor
  · intro h
    obtain ⟨p,hp⟩ := h G hG hcover S hn
    have hh := Set.mem_iInter.mpr (fun i => hp (marked i) (hm i))
    rwa [hempty] at hh
  · intro h
    obtain ⟨p,hp⟩ := h H hH hcover' S hn
    have hh := Set.mem_iInter.mpr (fun i => hp (marked i) (hm i))
    rwa [hempty'] at hh

end
end KKM.SquareInterval
