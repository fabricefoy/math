import InnamiContractedPatch
import Mathlib.Analysis.Calculus.FDeriv.Add

open Set Filter
open scoped Topology

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The differential of a nonzero radial contraction is injective when
    the normal-coordinate differentials are injective. -/
theorem radial_strict {ex lg : E → E} {q : E} {s : ℝ} (hs : s ≠ 0)
    {A B : E →L[ℝ] E}
    (hl : HasStrictFDerivAt lg A q) (ha : Function.Injective A)
    (he : HasStrictFDerivAt ex B (s • lg q)) (hb : Function.Injective B) :
    ∃ D : E →L[ℝ] E, HasStrictFDerivAt (fun z => ex (s • lg z)) D q ∧
      Function.Injective D := by
  refine ⟨B.comp (s • A), he.comp q (hl.const_smul s), ?_⟩
  intro u v huv
  apply ha
  apply (smul_right_injective E hs)
  exact hb huv

/-- The coordinate form of a patch center. The radial curves in its
    normal coordinates are the short geodesics of the supplied model. -/
def PatchCenter (ex lg : E → E → E) (Q : Set E) (d : ℕ) (y : E) : Prop :=
  y ∈ Q ∧
    Module.finrank ℝ (Submodule.span ℝ (lg y '' Q)) = d ∧
    ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 y,
      z ∈ Q ↔ ∃ v : Submodule.span ℝ (lg y '' Q),
        v ∈ Metric.ball 0 r ∧ ex y (v : E) = z

variable [FiniteDimensional ℝ E]

/-- Contract an open seed in a smooth normal-coordinate model. The
    differentiability and inverse properties are explicit interface
    hypotheses. -/
theorem patch_centers_dense_of_seed
    (ex lg : E → E → E) (Q : Set E) (x : E) (hx : x ∈ Q)
    (w : Submodule.span ℝ (lg x '' Q))
    (hw : (w : E) ∈ lg x '' Q)
    (hseed : ∀ᶠ v : Submodule.span ℝ (lg x '' Q) in 𝓝 w, ex x (v : E) ∈ Q)
    (hmax : ∀ y ∈ Q, Module.finrank ℝ (Submodule.span ℝ (lg y '' Q)) ≤
      Module.finrank ℝ (Submodule.span ℝ (lg x '' Q)))
    (hinv : ∀ y ∈ Q, ∀ q ∈ Q, ex y (lg y q) = q)
    (hzero : ∀ y ∈ Q, lg y y = 0)
    (hlog : ∀ y ∈ Q, HasStrictFDerivAt (lg y) (ContinuousLinearMap.id ℝ E) y)
    (hld : ∀ y ∈ Q, ∀ q ∈ Q, ∃ D : E →L[ℝ] E,
      HasStrictFDerivAt (lg y) D q ∧ Function.Injective D)
    (hed : ∀ y ∈ Q, ∀ q ∈ Q, ∃ D : E →L[ℝ] E,
      HasStrictFDerivAt (ex y) D (lg y q) ∧ Function.Injective D)
    (hscale : ∀ y ∈ Q, ∀ q ∈ Q, ∀ s ∈ Ioo (0 : ℝ) 1,
      ex y (s • lg y q) ∈ Q ∧ lg y (ex y (s • lg y q)) = s • lg y q)
    (hedscale : ∀ y ∈ Q, ∀ q ∈ Q, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∃ D : E →L[ℝ] E, HasStrictFDerivAt (ex y) D (s • lg y q) ∧
        Function.Injective D)
    (he0 : ∀ y ∈ Q, ContinuousAt (ex y) 0 ∧ ex y 0 = y) :
    ∀ p ∈ Q, p ∈ closure {y | PatchCenter ex lg Q
      (Module.finrank ℝ (Submodule.span ℝ (lg x '' Q))) y} := by
  classical
  obtain ⟨a, ha, haw⟩ := hw
  have hax : ex x (w : E) = a := by rw [← haw, hinv x hx a ha]
  obtain ⟨De, hDe, hiDe⟩ := hed x hx a ha
  have hDex : HasStrictFDerivAt (ex x) De (w : E) := haw ▸ hDe
  intro p hp
  let c (s : ℝ) := ex p (s • lg p a)
  have hc0 : c 0 = p := by simpa [c] using (he0 p hp).2
  have hc : ContinuousAt c 0 := by
    have ht : ContinuousAt (fun s : ℝ => s • lg p a) 0 :=
      continuousAt_id.smul continuousAt_const
    simpa only [c, Function.comp_def] using
      (he0 p hp).1.comp_of_eq ht (by simp)
  apply mem_closure_of_radial c hc hc0
  intro s hs
  have hy : c s ∈ Q := (hscale p hp a ha s hs).1
  obtain ⟨Dl, hDl, hiDl⟩ := hld p hp a ha
  obtain ⟨Db, hDb, hiDb⟩ := hedscale p hp a ha s hs
  obtain ⟨Dc, hDc, hiDc⟩ := radial_strict (ne_of_gt hs.1) hDl hiDl hDb hiDb
  have hDc' : HasStrictFDerivAt (fun z => ex p (s • lg p z)) Dc
      (ex x (w : E)) := hax ▸ hDc
  have hCQ : ∀ q ∈ Q, ex p (s • lg p q) ∈ Q :=
    fun q hq => (hscale p hp q hq s hs).1
  obtain ⟨hlow, hpatch⟩ := contracted_patch Q
    (Submodule.span ℝ (lg x '' Q)) (Submodule.span ℝ (lg (c s) '' Q))
    (ex x) (ex (c s)) (lg (c s)) (fun z => ex p (s • lg p z)) w
    De Dc hDex hiDe hDc' hiDc hseed hCQ
    (by simpa only [hax] using hlog (c s) hy)
    (by simpa only [hax] using hzero (c s) hy)
    (by
      intro q hq
      exact ⟨Submodule.subset_span ⟨q, hq, rfl⟩, hinv (c s) hy q hq⟩)
    (hmax (c s) hy)
  refine ⟨hy, le_antisymm (hmax (c s) hy) ?_, ?_⟩
  · simpa only [hax] using hlow
  · simpa only [hax] using hpatch

end Innami
