import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Analysis.Normed.Operator.Banach

/-! Lebesgue covering dimension for compact spaces via finite open covers. -/

open Set MeasureTheory

namespace KKM.CoveringDimension

noncomputable section

universe u

/-- Every point belongs to at most `n + 1` members of the indexed family. -/
def OrderLE {X ι : Type*} (n : ℕ) (U : ι → Set X) : Prop :=
  ∀ e : Fin (n+2) ↪ ι, ¬ ∃ x, ∀ j, x ∈ U (e j)

/-- The finite-open-cover definition of Lebesgue covering dimension at most `n`. -/
def DimLE (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ {ι : Type u} [Fintype ι] (U : ι → Set X), (∀ i, IsOpen (U i)) →
    (⋃ i, U i) = univ →
    ∃ (κ : Type u) (_ : Fintype κ) (V : κ → Set X) (f : κ → ι),
      (∀ j, IsOpen (V j)) ∧ (⋃ j, V j) = univ ∧ (∀ j, V j ⊆ U (f j)) ∧ OrderLE n V

private theorem enlarge_closed_refinement {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Fintype ι] (n : ℕ) (F U : ι → Set X)
    (hF : ∀ i, IsClosed (F i)) (hU : ∀ i, IsOpen (U i)) (hsub : ∀ i, F i ⊆ U i)
    (hord : OrderLE n F) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, F i ⊆ V i) ∧
      (∀ i, V i ⊆ U i) ∧ OrderLE n V := by
  classical
  have aux (e : Fin (n+2) ↪ ι) :
      ∃ W : Fin (n+2) → Set X, (∀ j, IsOpen (W j)) ∧
        (∀ j, F (e j) ⊆ W j) ∧ ¬ ∃ x, ∀ j, x ∈ W j := by
    have hc : (univ : Set X) ⊆ ⋃ j, (F (e j))ᶜ := by
      intro x _
      by_contra! hm
      exact hord e ⟨x,fun j => by simpa using fun hx => hm (mem_iUnion.mpr ⟨j,hx⟩)⟩
    obtain ⟨B,hB,_,hcl,_⟩ := exists_subset_iUnion_closure_subset_t2space
      isCompact_univ (fun j => (hF (e j)).isOpen_compl) (fun _ _ => Set.toFinite _) hc
    refine ⟨fun j => (closure (B j))ᶜ,fun _ => isClosed_closure.isOpen_compl,?_,?_⟩
    · intro j x hx h
      exact hcl j h hx
    · rintro ⟨x,hx⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hB (mem_univ x))
      exact hx j (subset_closure hj)
  choose W hW hcontain hempty using aux
  let V (i : ι) : Set X :=
    U i ∩ ⋂ (e : Fin (n+2) ↪ ι), ⋂ (j : Fin (n+2)), ⋂ (_ : e j = i), W e j
  refine ⟨V,?_,?_,fun _ => inter_subset_left,?_⟩
  · intro i
    exact (hU i).inter (isOpen_iInter_of_finite fun e =>
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => hW e j)
  · intro i x hx
    exact ⟨hsub i hx,mem_iInter.mpr fun e => mem_iInter.mpr fun j =>
      mem_iInter.mpr fun h => hcontain e j (h.symm ▸ hx)⟩
  · intro e
    rintro ⟨x,hx⟩
    exact hempty e ⟨x,fun j => mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (hx j).2 e) j) rfl⟩

private def selectCoords {m : ℕ} {ι : Type*} [Fintype ι] (e : Fin m ↪ ι) :
    (ι → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)

private theorem selectCoords_surj {m : ℕ} {ι : Type*} [Fintype ι] (e : Fin m ↪ ι) :
    Function.Surjective (selectCoords e) := by
  classical
  intro y
  let r := Function.extend e y (fun _ => (0 : ℝ))
  refine ⟨r,funext fun j => ?_⟩
  change r (e j) = y j
  exact e.injective.extend_apply _ _ _

private theorem radii_without_common_spheres {X ι : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] (n : ℕ) (hd : dimH (univ : Set X) ≤ n)
    (c : ι → X) {l r : ℝ} (hlr : l < r) :
    ∃ ρ : ι → ℝ, (∀ i, ρ i ∈ Ioo l r) ∧
      ∀ e : Fin (n+1) ↪ ι, ¬ ∃ x, ∀ j, dist x (c (e j)) = ρ (e j) := by
  classical
  let D (e : Fin (n+1) ↪ ι) (x : X) (j : Fin (n+1)) := dist x (c (e j))
  have hlip (e : Fin (n+1) ↪ ι) : LipschitzWith 1 (D e) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j => by
      simpa only [D,Real.dist_eq] using abs_dist_sub_le x y (c (e j))
  let G (e : Fin (n+1) ↪ ι) : Set (ι → ℝ) :=
    (selectCoords e) ⁻¹' (range (D e))ᶜ
  have hdisj (e : Fin (n+1) ↪ ι) : Dense (range (D e))ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [Module.finrank_pi, Fintype.card_fin]
    exact ((hlip e).dimH_range_le.trans hd).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have hopen (e : Fin (n+1) ↪ ι) : IsOpen (G e) :=
    ((isCompact_range (hlip e).continuous).isClosed.isOpen_compl).preimage
      (selectCoords e).continuous
  have hG (e : Fin (n+1) ↪ ι) : Dense (G e) := by
    have hop := (selectCoords e).isOpenMap (selectCoords_surj e)
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨z,hzr,hz⟩ := (hdisj e).inter_open_nonempty _ (hop _ hU) (hne.image _)
    obtain ⟨x,hx,rfl⟩ := hzr
    exact ⟨x,hx,hz⟩
  have hbox : IsOpen {ρ : ι → ℝ | ∀ i, ρ i ∈ Ioo l r} := by
    rw [show {ρ : ι → ℝ | ∀ i, ρ i ∈ Ioo l r} = ⋂ i, (Function.eval i) ⁻¹' Ioo l r by
      ext ρ; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have hbox_ne : ({ρ : ι → ℝ | ∀ i, ρ i ∈ Ioo l r} : Set (ι → ℝ)).Nonempty :=
    ⟨fun _ => (l+r)/2,fun _ => ⟨by linarith,by linarith⟩⟩
  obtain ⟨ρ,hint,hρ⟩ := (dense_iInter_of_isOpen hopen hG).inter_open_nonempty _ hbox hbox_ne
  refine ⟨ρ,hint,fun e ⟨x,hx⟩ => ?_⟩
  exact (mem_iInter.mp hρ e) ⟨x,funext hx⟩

private theorem first_ball_order {X ι : Type*} [MetricSpace X] [Fintype ι] [LinearOrder ι]
    (n : ℕ) (c : ι → X) (r : ι → ℝ)
    (hr : ∀ e : Fin (n+1) ↪ ι, ¬ ∃ x, ∀ j, dist x (c (e j)) = r (e j)) :
    OrderLE n (fun i => Metric.closedBall (c i) (r i) ∩
      ⋂ j : ι, ⋂ (_ : j < i), (Metric.ball (c j) (r j))ᶜ) := by
  classical
  intro e
  rintro ⟨x,hx⟩
  let S := Finset.univ.map e
  have hS : S.Nonempty := Finset.univ_nonempty.map
  let k := S.max' hS
  have hk : k ∈ S := Finset.max'_mem S hS
  have hs : (S.erase k).card = n+1 := by
    rw [Finset.card_erase_of_mem hk]
    simp [S]
  let emb : Fin (n+1) ↪ ι :=
    ((finCongr (by simpa only [Fintype.card_coe] using hs.symm)).trans (Fintype.equivFin ↥(S.erase k)).symm).toEmbedding.trans
      ⟨Subtype.val,Subtype.val_injective⟩
  apply hr emb
  refine ⟨x,fun j => ?_⟩
  change dist x (c (emb j)) = r (emb j)
  have hm : emb j ∈ S.erase k := by
    dsimp [emb]
    exact Subtype.property _
  obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hm
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
  obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hk
  apply le_antisymm
  · exact ha ▸ (hx a).1
  · have hlt : emb j < k := lt_of_le_of_ne (Finset.le_max' S _ hi) hne
    exact le_of_not_gt (mem_iInter.mp (mem_iInter.mp (hx b).2 (emb j)) (hb.symm ▸ hlt))

/-- For a compact metric space the Hausdorff dimension bounds the Lebesgue covering dimension. -/
theorem dimLE_of_dimH_le (X : Type u) [MetricSpace X] [CompactSpace X] (n : ℕ)
    (hd : dimH (univ : Set X) ≤ n) : DimLE X n := by
  classical
  intro ι _ U hU hcover
  have hc : (univ : Set X) ⊆ ⋃ i, U i := by simp [hcover]
  obtain ⟨δ,hδ,hδcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hc
  obtain ⟨C,_,hC,hCb⟩ := (isCompact_univ (X := X)).finite_cover_balls (show 0 < δ/3 by positivity)
  letI : Fintype C := hC.fintype
  letI : LinearOrder C := LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  let c (j : C) : X := j.1
  obtain ⟨r,hr,hsphere⟩ := radii_without_common_spheres n hd c
    (show δ/3 < 2*δ/3 by linarith)
  let B (j : C) := Metric.ball (c j) (r j)
  have hB : (univ : Set X) ⊆ ⋃ j, B j := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hCb hx)
    obtain ⟨hyC,hyb⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y,hyC⟩,(show dist x y < δ/3 from hyb).trans (hr ⟨y,hyC⟩).1⟩
  choose f hf using fun j : C => hδcover (c j) (mem_univ _)
  let F (j : C) : Set X :=
    Metric.closedBall (c j) (r j) ∩ ⋂ k : C, ⋂ (_ : k < j), (B k)ᶜ
  have hF (j : C) : IsClosed (F j) := Metric.isClosed_closedBall.inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isOpen_ball.isClosed_compl)
  have hsub (j : C) : F j ⊆ U (f j) := fun x hx =>
    hf j ((show dist x (c j) ≤ r j from hx.1).trans_lt ((hr j).2.trans (by linarith)))
  obtain ⟨V,hV,hFV,hVU,horder⟩ :=
    enlarge_closed_refinement n F (U ∘ f) hF (fun j => hU (f j)) hsub
      (first_ball_order n c r hsphere)
  refine ⟨C,inferInstance,V,f,hV,Set.eq_univ_iff_forall.mpr ?_,hVU,horder⟩
  intro x
  let T := Finset.univ.filter fun j : C => x ∈ B j
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hB (mem_univ x))
  have ht : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := T.min' ht
  have hj := (Finset.mem_filter.mp (T.min'_mem ht)).2
  apply mem_iUnion.mpr
  refine ⟨j,hFV j ⟨Metric.ball_subset_closedBall hj,mem_iInter.mpr fun k =>
    mem_iInter.mpr fun hk hx => ?_⟩⟩
  exact (not_lt_of_ge (T.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))) hk

end
end KKM.CoveringDimension
