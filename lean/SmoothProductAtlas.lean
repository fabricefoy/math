import EqualProductAssembly
import GibbonsHawkingLinearJet

open private KKM.GibbonsHawkingLinearJet.pullBilinear from GibbonsHawkingLinearJet
open Set
open scoped ContDiff
open KKM.ManifoldLength

namespace KKM.SmoothProductAtlas

noncomputable section

variable {I J M N E F P : Type}
  [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

def chart (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (C : P ≃L[ℝ] E × F) (i : I × J) : PartialHomeomorph (M × N) P :=
  ((A.chart i.1).prod (B.chart i.2)).trans C.symm.toHomeomorph.toPartialHomeomorph

theorem chart_source (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (C : P ≃L[ℝ] E × F) (i : I × J) :
    (chart A B C i).source = (A.chart i.1).source ×ˢ (B.chart i.2).source := by
  simp [chart,PartialHomeomorph.trans_source]

theorem chart_target (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (C : P ≃L[ℝ] E × F) (i : I × J) :
    (chart A B C i).target = C ⁻¹' ((A.chart i.1).target ×ˢ (B.chart i.2).target) := by
  simp [chart,PartialHomeomorph.trans_target]

private def proj₁ (C : P ≃L[ℝ] E × F) : P →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E F).comp C.toContinuousLinearMap

private def proj₂ (C : P ≃L[ℝ] E × F) : P →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ E F).comp C.toContinuousLinearMap

def metric (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (C : P ≃L[ℝ] E × F) (i : I × J) (x : P) : P →L[ℝ] P →L[ℝ] ℝ :=
  KKM.GibbonsHawkingLinearJet.pullBilinear (proj₁ C) (ContinuousLinearMap.id ℝ ℝ) (A.g i.1 ((C x).1)) +
  KKM.GibbonsHawkingLinearJet.pullBilinear (proj₂ C) (ContinuousLinearMap.id ℝ ℝ) (B.g i.2 ((C x).2))

theorem metric_apply (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (C : P ≃L[ℝ] E × F) (i : I × J) (x u v : P) :
    metric A B C i x u v =
      A.g i.1 (C x).1 (C u).1 (C v).1 + B.g i.2 (C x).2 (C u).2 (C v).2 := rfl

private theorem metric_smooth (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (C : P ≃L[ℝ] E × F) (i : I × J) (x : P) (hx : x ∈ (chart A B C i).target) :
    ContDiffAt ℝ ∞ (metric A B C i) x := by
  rw [chart_target] at hx
  let L := KKM.GibbonsHawkingLinearJet.pullBilinear (proj₁ C) (ContinuousLinearMap.id ℝ ℝ)
  let K := KKM.GibbonsHawkingLinearJet.pullBilinear (proj₂ C) (ContinuousLinearMap.id ℝ ℝ)
  have hL : ContDiff ℝ ∞ (⇑L) := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := P →L[ℝ] P →L[ℝ] ℝ) L
  have hK : ContDiff ℝ ∞ (⇑K) := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := F →L[ℝ] F →L[ℝ] ℝ) (F := P →L[ℝ] P →L[ℝ] ℝ) K
  exact (hL.contDiffAt.comp x ((A.g_smooth _ _ hx.1).comp x
    (proj₁ C).contDiff.contDiffAt)).add (hK.contDiffAt.comp x ((B.g_smooth _ _ hx.2).comp x
      (proj₂ C).contDiff.contDiffAt))

private theorem metric_pos (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (C : P ≃L[ℝ] E × F) (i : I × J) (x : P) (hx : x ∈ (chart A B C i).target)
    (v : P) (hv : v ≠ 0) : 0 < metric A B C i x v v := by
  rw [chart_target] at hx
  rw [metric_apply]
  by_cases h₁ : (C v).1 = 0
  · have h₂ : (C v).2 ≠ 0 := by
      intro h₂
      apply hv
      apply C.injective
      rw [map_zero]
      exact Prod.ext h₁ h₂
    simpa only [h₁,map_zero,ContinuousLinearMap.zero_apply,zero_add] using B.g_pos _ _ hx.2 _ h₂
  · apply add_pos_of_pos_of_nonneg (A.g_pos _ _ hx.1 _ h₁)
    by_cases h₂ : (C v).2 = 0
    · simp [h₂]
    · exact (B.g_pos _ _ hx.2 _ h₂).le

private theorem transition (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (C : P ≃L[ℝ] E × F) (i j : I × J) (x : P) (hx : x ∈ (chart A B C i).target)
    (hy : (chart A B C i).symm x ∈ (chart A B C j).source) :
    ContDiffAt ℝ ∞ (chart A B C j ∘ (chart A B C i).symm) x ∧
      ∀ u v, metric A B C j (chart A B C j ((chart A B C i).symm x))
        (fderiv ℝ (chart A B C j ∘ (chart A B C i).symm) x u)
        (fderiv ℝ (chart A B C j ∘ (chart A B C i).symm) x v) = metric A B C i x u v := by
  rw [chart_target] at hx
  rw [chart_source] at hy
  let t := chart A B C j ∘ (chart A B C i).symm
  let L := A.chart j.1 ∘ (A.chart i.1).symm
  let K := B.chart j.2 ∘ (B.chart i.2).symm
  have hL : ContDiffAt ℝ ∞ L (C x).1 := A.transition _ _ _ hx.1 hy.1
  have hK : ContDiffAt ℝ ∞ K (C x).2 := B.transition _ _ _ hx.2 hy.2
  have he (y : P) : C (t y) = (L (C y).1,K (C y).2) := C.apply_symm_apply _
  have ht : ContDiffAt ℝ ∞ t x :=
    C.symm.contDiff.contDiffAt.comp x
      ((hL.comp x (proj₁ C).contDiff.contDiffAt).prodMk
        (hK.comp x (proj₂ C).contDiff.contDiffAt))
  have hd₁ : (proj₁ C).comp (fderiv ℝ t x) =
      (fderiv ℝ L (C x).1).comp (proj₁ C) := by
    have heq : proj₁ C ∘ t = L ∘ proj₁ C :=
      funext fun y => congrArg Prod.fst (he y)
    have hp := (proj₁ C).hasFDerivAt.comp x (ht.differentiableAt (by simp)).hasFDerivAt
    exact (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun heq.symm))).unique
      ((hL.differentiableAt (by simp)).hasFDerivAt.comp x (proj₁ C).hasFDerivAt)
  have hd₂ : (proj₂ C).comp (fderiv ℝ t x) =
      (fderiv ℝ K (C x).2).comp (proj₂ C) := by
    have heq : proj₂ C ∘ t = K ∘ proj₂ C :=
      funext fun y => congrArg Prod.snd (he y)
    have hp := (proj₂ C).hasFDerivAt.comp x (ht.differentiableAt (by simp)).hasFDerivAt
    exact (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun heq.symm))).unique
      ((hK.differentiableAt (by simp)).hasFDerivAt.comp x (proj₂ C).hasFDerivAt)
  refine ⟨ht,fun u v => ?_⟩
  change metric A B C j (t x) (fderiv ℝ t x u) (fderiv ℝ t x v) = metric A B C i x u v
  simp only [metric_apply,he,Prod.fst,Prod.snd]
  have h₁ (w : P) : (C (fderiv ℝ t x w)).1 = fderiv ℝ L (C x).1 (C w).1 :=
    DFunLike.congr_fun hd₁ w
  have h₂ (w : P) : (C (fderiv ℝ t x w)).2 = fderiv ℝ K (C x).2 (C w).2 :=
    DFunLike.congr_fun hd₂ w
  rw [h₁,h₁,h₂,h₂]
  exact congrArg₂ (· + ·) (A.overlap _ _ _ hx.1 hy.1 _ _) (B.overlap _ _ _ hx.2 hy.2 _ _)

/-- The product of two smooth metric atlases in a linearly equivalent
inner-product model space. The metric and transitions are the actual products. -/
def product (A : SmoothRiemannianAtlas I E M) (B : SmoothRiemannianAtlas J F N)
    (C : P ≃L[ℝ] E × F) : SmoothRiemannianAtlas (I × J) P (M × N) where
  chart := chart A B C
  covers p := by
    obtain ⟨i,hi⟩ := A.covers p.1
    obtain ⟨j,hj⟩ := B.covers p.2
    exact ⟨(i,j),chart_source A B C (i,j) ▸ ⟨hi,hj⟩⟩
  g := metric A B C
  g_smooth := metric_smooth A B C
  g_symm i x hx u v := by
    rw [chart_target] at hx
    simp only [metric_apply]
    exact congrArg₂ (· + ·) (A.g_symm _ _ hx.1 _ _) (B.g_symm _ _ hx.2 _ _)
  g_pos := metric_pos A B C
  transition i j x hx hy := (transition A B C i j x hx hy).1
  overlap i j x hx hy := (transition A B C i j x hx hy).2

#print axioms product
end
end KKM.SmoothProductAtlas
