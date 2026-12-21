import InnamiAtlasConvex
import InnamiAtlasDimension
import InnamiCoordinateTheorem

open Set Filter
open scoped Topology ENNReal

namespace Innami

open KKM.ManifoldLength

variable {E M ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M] [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The common-chart version of the patch lemma. The chord representation
    and normal-map regularity are explicit geometric inputs. The intrinsic
    dimension comparison is supplied by `atlas_dimH_local` in a
    normalized comparison ball. -/
theorem innami_manifold
    (A : MetricAtlas ι E M) (i : ι) (Q : Set M) (p : M)
    (hp : p ∈ Q) (hQ : Q ⊆ (A.chart i).source)
    (ex lg : E → E → E) (hconv : MinimizingConvex A Q)
    (hchord : ∀ a ∈ Q, ∀ b ∈ Q, ∃ D : AffineChord A a b, D.Minimizing ∧
      ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (D.pos t) =
        ex (A.chart i a) (t • lg (A.chart i a) (A.chart i b)))
    (hleft : ∀ y ∈ A.chart i '' Q, ∀ q ∈ A.chart i '' Q, ∀ t ∈ Ioo (0 : ℝ) 1,
      lg y (ex y (t • lg y q)) = t • lg y q)
    (hmax : ∀ y ∈ A.chart i '' Q,
      Module.finrank ℝ (Submodule.span ℝ (lg y '' (A.chart i '' Q))) ≤
        Module.finrank ℝ (Submodule.span ℝ (lg (A.chart i p) '' (A.chart i '' Q))))
    (hinv : ∀ y ∈ A.chart i '' Q, ∀ q ∈ A.chart i '' Q, ex y (lg y q) = q)
    (hzero : ∀ y ∈ A.chart i '' Q, lg y y = 0)
    (hlog : ∀ y ∈ A.chart i '' Q,
      HasStrictFDerivAt (lg y) (ContinuousLinearMap.id ℝ E) y)
    (hexp0 : HasStrictFDerivAt (ex (A.chart i p)) (ContinuousLinearMap.id ℝ E) 0)
    (hld : ∀ y ∈ A.chart i '' Q, ∀ q ∈ A.chart i '' Q, ∃ D : E →L[ℝ] E,
      HasStrictFDerivAt (lg y) D q ∧ Function.Injective D)
    (hed : ∀ y ∈ A.chart i '' Q, ∀ q ∈ A.chart i '' Q, ∃ D : E →L[ℝ] E,
      HasStrictFDerivAt (ex y) D (lg y q) ∧ Function.Injective D)
    (hedscale : ∀ y ∈ A.chart i '' Q, ∀ q ∈ A.chart i '' Q, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∃ D : E →L[ℝ] E, HasStrictFDerivAt (ex y) D (s • lg y q) ∧
        Function.Injective D)
    (he0 : ∀ y ∈ A.chart i '' Q, ContinuousAt (ex y) 0 ∧ ex y 0 = y)
    (hExpJoint : HasStrictFDerivAt (fun z : E × E => ex z.1 z.2)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (A.chart i p, 0))
    (hLogJoint : HasStrictFDerivAt (fun z : E × E => lg z.1 z.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)
      (A.chart i p, A.chart i p))
    (hsmexp : ∀ v : Submodule.span ℝ (lg (A.chart i p) '' (A.chart i '' Q)),
      (v : E) ∈ lg (A.chart i p) '' (A.chart i '' Q) → ContDiffAt ℝ 1 (ex (A.chart i p)) (v : E))
    (hsmlog : ∀ q ∈ A.chart i '' Q, ContDiffAt ℝ 1 (lg (A.chart i p)) q)
    (hdist : dimH Q = dimH (A.chart i '' Q)) :
    let d := Module.finrank ℝ (Submodule.span ℝ (lg (A.chart i p) '' (A.chart i '' Q)))
    (∀ x ∈ Q, x ∈ closure {y | y ∈ Q ∧ PatchCenter ex lg (A.chart i '' Q) d (A.chart i y)}) ∧
      dimH Q = (d : ℝ≥0∞) := by
  have hs := atlas_normal_scale A i Q ex lg hconv hchord hleft
  have h := innami_coordinate ex lg (A.chart i '' Q) (A.chart i p) ⟨p, hp, rfl⟩
    hmax hinv hzero hlog hexp0 hld hed hs hedscale he0 hExpJoint hLogJoint hsmexp hsmlog
  dsimp only at h ⊢
  exact ⟨chart_dense (A.chart i) hQ _ (fun _ hz => hz.1) h.1, hdist.trans h.2⟩

end Innami
