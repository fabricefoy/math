import SmoothMetricFrames
import EinsteinHodgeFrameTransport
import EinsteinRepeatedAmbientHull
import Mathlib.Topology.Instances.Matrix

open Set Filter
open scoped Topology ContDiff InnerProductSpace Matrix

namespace KKM.SmoothRepeatedWeylFrame

open GaussLemma EinsteinRepeatedJacobi EinsteinWeylFrameDerivative EinsteinRepeatedWeylHull
open EinsteinHodgeFrameTransport
open EinsteinRepeatedAmbientHull ManifoldLength ShortGeodesicChart MaximizingHullContact
open GibbonsHawkingFamily (chiralBlock)
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothing a continuous oriented orthonormal reference frame preserves
the chiral hypotheses and the Weyl-block norm throughout a neighborhood.
The derivative of its logarithmic scale therefore agrees in both frames. -/
theorem smooth_repeated_frame (m : MetricConnection E) (hdim : Module.finrank ℝ E = 4) (p : E) (κ : ℝ)
    (ref : E → I4 → E)
    (hg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ m.g x)
    (hf : ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (ref x))
    (hc : ∀ i, ContinuousAt (fun x => ref x i) p)
    (h0 : ∀ u v, m.g p u v = ⟪u,v⟫_ℝ)
    (hminus : ∀ᶠ x in 𝓝 p, ∀ j k,
      chiralBlock (metricWeylTensor m x (ref x)) (-1) (-1) j k = 0)
    (hrep : ∀ᶠ x in 𝓝 p, ∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock m ref x = repeatedBlock n (2*d/3) (-d/3)) :
    ∃ f : E → I4 → E, (∀ i, ContDiffAt ℝ ∞ (fun x => f x i) p) ∧
      (∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (f x)) ∧
      (∀ᶠ x in 𝓝 p, ∀ j k, chiralBlock (metricWeylTensor m x (f x)) (-1) (-1) j k = 0) ∧
      (∀ᶠ x in 𝓝 p, ∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
        positiveWeylBlock m f x = repeatedBlock n (2*d/3) (-d/3)) ∧
      (fun x => blockNorm (positiveWeylBlock m f x)) =ᶠ[𝓝 p]
        (fun x => blockNorm (positiveWeylBlock m ref x)) := by
  have H := hf.self_of_nhds
  have hb (i j : I4) : ⟪ref p i,ref p j⟫_ℝ = if i = j then 1 else 0 := by
    rw [← h0]
    exact H.ortho i j
  obtain ⟨f,hfp,hfs,horth⟩ := SmoothMetricFrames.exists_smooth_frame m p H.domain hg.self_of_nhds
    h0 4 (ref p) hb
  let Q (x : E) := frameMatrix (m.g x) (ref x) (f x)
  have hQp : Q p = 1 := by
    ext i j
    change m.g p (ref p i) (f p j) = _
    rw [hfp,H.ortho,Matrix.one_apply]
  have hQc : ContinuousAt Q p := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have h₁ : ContinuousAt (fun x => m.g x (ref x i)) p :=
      (continuous_fst.clm_apply continuous_snd).continuousAt.comp
        (hg.self_of_nhds.continuousAt.prodMk (hc i))
    exact (continuous_fst.clm_apply continuous_snd).continuousAt.comp
      (h₁.prodMk (hfs j).continuousAt)
  have hQdet : ContinuousAt (fun x => (Q x).det) p := continuous_id.matrix_det.continuousAt.comp hQc
  have hdet : ∀ᶠ x in 𝓝 p, 0 < (Q x).det :=
    hQdet (Ioi_mem_nhds (show 0 < (Q p).det by rw [hQp,Matrix.det_one]; norm_num))
  have hprop : ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (f x) ∧
      (∀ j k, chiralBlock (metricWeylTensor m x (f x)) (-1) (-1) j k = 0) ∧
      (∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
        positiveWeylBlock m f x = repeatedBlock n (2*d/3) (-d/3)) ∧
      blockNorm (positiveWeylBlock m f x) = blockNorm (positiveWeylBlock m ref x) := by
    filter_upwards [hf,horth,hdet,hminus,hrep] with x hE hO hD hM ⟨n,d,hn,hd,hR⟩
    have ho : (Q x)ᵀ * Q x = 1 := frameMatrix_orthogonal _ _ _ hE.frame hO
    have hD2 : (Q x).det ^ 2 = 1 := by
      have ht := congrArg Matrix.det ho
      simpa [Matrix.det_mul,Matrix.det_transpose,pow_two] using ht
    have hD1 : (Q x).det = 1 := by nlinarith [hD2,hD]
    have hRic := (ricci_change_frame m.Γ x _ _ _ hE.frame hO).trans hE.einstein
    obtain ⟨B,hB,hcoeff⟩ := SmoothMetricFrames.exists_metric_basis (m.g x) hdim hO
    have hExpand (v : E) : ∑ i, m.g x (f x i) v • f x i = v := by
      simpa only [hB,hcoeff] using Basis.sum_repr B v
    let hframe : WeylJacobiCompression.MetricFrame (m.g x) (f x) :=
      ⟨fun i => by simp [hO],hExpand⟩
    obtain ⟨_,hn',htr⟩ := actual_repeated_frame_transport m κ (ref x) (f x) hE.frame hframe hO
      hD1 hE.domain hE.smooth hE.symbols hE.einstein n hn (2*d/3) (-d/3) hM hR
    let n' := hodgeChange 1 (Q x) *ᵥ n
    have hR' : positiveWeylBlock m f x = repeatedBlock n' (2*d/3) (-d/3) := by
      ext i j
      have ht := htr 1 1 i j
      norm_num at ht
      simpa [positiveWeylBlock,n',Q] using ht
    exact ⟨⟨hE.domain,hE.smooth,hE.symbols,hframe,hO,hRic⟩,
      fun i j => by simpa using htr (-1) (-1) i j,
      ⟨n',d,hn',hd,hR'⟩,
      by rw [hR,hR',blockNorm_repeated n hn d,blockNorm_repeated n' hn' d]⟩
  exact ⟨f,hfs,hprop.mono fun _ h => h.1,hprop.mono fun _ h => h.2.1,
    hprop.mono fun _ h => h.2.2.1,hprop.mono fun _ h => h.2.2.2⟩

/-- The ambient hull theorem only needs continuity of the reference frame
used to state the repeated spectrum and the noncritical Weyl norm. -/
theorem ambient_hulls_of_continuous_reference {ι M : Type} [TopologicalSpace M] [T2Space M]
    [CompleteSpace E] [FiniteDimensional ℝ E] (A : MetricAtlas ι E M) (i : ι)
    (hdim : Module.finrank ℝ E = 4) (κ : ℝ) (ref : E → I4 → E)
    (hg : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ (A.metric i).g x)
    (hΓ : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 3 (A.metric i).Γ x)
    (hΓon : ContinuousOn (A.metric i).Γ (A.metric i).domain)
    (h0 : ∀ v w, (A.metric i).g 0 v w = ⟪v,w⟫_ℝ)
    (hE : ∀ᶠ x in 𝓝 (0 : E), EinsteinFrameAt (A.metric i) κ x (ref x))
    (hc : ∀ j, ContinuousAt (fun x => ref x j) (0 : E))
    (hminus : ∀ᶠ x in 𝓝 (0 : E), ∀ j k,
      chiralBlock (metricWeylTensor (A.metric i) x (ref x)) (-1) (-1) j k = 0)
    (hrep : ∀ᶠ x in 𝓝 (0 : E), ∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock (A.metric i) ref x = repeatedBlock n (2*d/3) (-d/3))
    (hcrit : fderiv ℝ
      (fun x => Real.log (blockNorm (positiveWeylBlock (A.metric i) ref x)) / 3) 0 ≠ 0) :
    ∃ (g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (0 : E)) (u v : E),
      OrthonormalPair u v ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := hull A ((A.chart i).symm '' corner g r u v)
        IsCompact (closure H) ∧ ¬ IsClosed H ∧
          ∃ q ∈ closure H, q ∉ H ∧
          ∀ b ∈ closure H, ∀ d ∈ closure H, b ≠ d →
            ∀ D : AffineChord A b d, D.Minimizing →
              ∀ t ∈ Ioo 0 (1 : ℝ), D.pos t ≠ q := by
  obtain ⟨f, hfs, hEf, hmf, hrf, heq⟩ :=
    smooth_repeated_frame (A.metric i) hdim 0 κ ref hg hE hc h0 hminus hrep
  have hlog : (fun x => Real.log (blockNorm (positiveWeylBlock (A.metric i) f x)) / 3) =ᶠ[𝓝 0]
      (fun x => Real.log (blockNorm (positiveWeylBlock (A.metric i) ref x)) / 3) :=
    heq.mono (fun _ h => congrArg (fun n : ℝ => Real.log n / 3) h)
  exact repeated_weyl_ambient_hulls_of_einstein A i hdim κ f hΓ hΓon h0 hEf
    (fun j => (hfs j).of_le (WithTop.coe_le_coe.mpr le_top)) hmf hrf
    (hlog.fderiv_eq (𝕜 := ℝ) ▸ hcrit)

#print axioms smooth_repeated_frame
#print axioms ambient_hulls_of_continuous_reference

end KKM.SmoothRepeatedWeylFrame
