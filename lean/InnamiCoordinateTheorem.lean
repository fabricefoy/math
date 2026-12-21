import InnamiNormalModel
import InnamiDimensionTransport
import InnamiEndpoint

open Set Filter
open scoped Topology ENNReal

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The coordinate version of the patch lemma. The hypotheses specify the
    smooth normal maps and the endpoint interpolation in one chart. -/
theorem innami_coordinate
    (ex lg : E → E → E) (Q : Set E) (x : E) (hx : x ∈ Q)
    (hmax : ∀ y ∈ Q, Module.finrank ℝ (Submodule.span ℝ (lg y '' Q)) ≤
      Module.finrank ℝ (Submodule.span ℝ (lg x '' Q)))
    (hinv : ∀ y ∈ Q, ∀ q ∈ Q, ex y (lg y q) = q)
    (hzero : ∀ y ∈ Q, lg y y = 0)
    (hlog : ∀ y ∈ Q, HasStrictFDerivAt (lg y) (ContinuousLinearMap.id ℝ E) y)
    (hexp0 : HasStrictFDerivAt (ex x) (ContinuousLinearMap.id ℝ E) 0)
    (hld : ∀ y ∈ Q, ∀ q ∈ Q, ∃ D : E →L[ℝ] E,
      HasStrictFDerivAt (lg y) D q ∧ Function.Injective D)
    (hed : ∀ y ∈ Q, ∀ q ∈ Q, ∃ D : E →L[ℝ] E,
      HasStrictFDerivAt (ex y) D (lg y q) ∧ Function.Injective D)
    (hscale : ∀ y ∈ Q, ∀ q ∈ Q, ∀ s ∈ Ioo (0 : ℝ) 1,
      ex y (s • lg y q) ∈ Q ∧ lg y (ex y (s • lg y q)) = s • lg y q)
    (hedscale : ∀ y ∈ Q, ∀ q ∈ Q, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∃ D : E →L[ℝ] E, HasStrictFDerivAt (ex y) D (s • lg y q) ∧
        Function.Injective D)
    (he0 : ∀ y ∈ Q, ContinuousAt (ex y) 0 ∧ ex y 0 = y)
    (hExpJoint : HasStrictFDerivAt (fun z : E × E => ex z.1 z.2)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x, 0))
    (hLogJoint : HasStrictFDerivAt (fun z : E × E => lg z.1 z.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x, x))
    (hsmexp : ∀ v : Submodule.span ℝ (lg x '' Q), (v : E) ∈ lg x '' Q →
      ContDiffAt ℝ 1 (ex x) (v : E))
    (hsmlog : ∀ q ∈ Q, ContDiffAt ℝ 1 (lg x) q) :
    let d := Module.finrank ℝ (Submodule.span ℝ (lg x '' Q))
    (∀ p ∈ Q, p ∈ closure {y | PatchCenter ex lg Q d y}) ∧
      dimH Q = (d : ℝ≥0∞) := by
  classical
  dsimp only
  let S := endpoint ex lg
  have hS := endpoint_strict (hzero x hx) hExpJoint hLogJoint
  have hS0 : ∀ n, S n (x, x) = x := by
    intro n
    simp [S, endpoint, hzero x hx, (he0 x hx).2]
  have hSQ : ∀ n a b, a ∈ Q → b ∈ Q → S n (a, b) ∈ Q :=
    fun n a b ha hb => endpoint_mem hinv (fun a ha b hb t ht =>
      (hscale a ha b hb t ht).1) n a b ha hb
  let V := Submodule.span ℝ (lg x '' Q)
  by_cases hd : Module.finrank ℝ V = 0
  · have hb : V = ⊥ := Submodule.finrank_eq_zero.mp hd
    have hsingle : Q.Subsingleton := by
      have hq : ∀ q ∈ Q, q = x := by
        intro q hq
        have hl : lg x q = 0 := by
          have hm : lg x q ∈ V := Submodule.subset_span ⟨q, hq, rfl⟩
          simpa only [hb, Submodule.mem_bot] using hm
        calc
          q = ex x (lg x q) := (hinv x hx q hq).symm
          _ = x := by rw [hl, (he0 x hx).2]
      exact fun a ha b hb => (hq a ha).trans (hq b hb).symm
    have hpatch := patch_centers_zero ex lg Q x hx hd hinv hzero
      (fun y hy => (he0 y hy).2)
    change (∀ p ∈ Q, p ∈ closure {y | PatchCenter ex lg Q (Module.finrank ℝ V) y}) ∧
      dimH Q = (Module.finrank ℝ V : ℝ≥0∞)
    rw [hd]
    exact ⟨fun p hp => subset_closure (hpatch p hp), by
      simpa using dimH_subsingleton hsingle⟩
  · obtain ⟨v, hv, hvQ⟩ := exists_span_basis (lg x '' Q)
    have hex0 : ex x 0 = x := (he0 x hx).2
    obtain ⟨p, hp, hw, hseed⟩ := positive_disk_in_span hd V v hv rfl Q x hx
      (ex x) (lg x) hex0 hexp0 (hlog x hx) V.orthogonalProjection
      Submodule.orthogonalProjection_mem_subspace_eq_self S hS hS0 hSQ
      (by norm_num : (0 : ℝ) < 1)
      (by
        intro i t ht
        obtain ⟨q, hq, he⟩ := hvQ i
        rw [← he]
        exact (hscale x hx q hq t ht).1)
      (fun q hq => ⟨Submodule.subset_span ⟨q, hq, rfl⟩, hinv x hx q hq⟩)
    have hden := patch_centers_dense_of_seed ex lg Q x hx _ hw hseed hmax
      hinv hzero hlog hld hed hscale hedscale he0
    obtain ⟨q, hq, hqw⟩ := hw
    have hex : ∃ D : E →L[ℝ] E, HasStrictFDerivAt (ex x) D
        (↑(V.orthogonalProjection (lg x
          (interpolate x S (fun i t => ex x (t i • (v i : E)))
            (List.finRange _) p))) : E) ∧ Function.Injective D := by
      obtain ⟨D, hD, hi⟩ := hed x hx q hq
      exact ⟨D, hqw ▸ hD, hi⟩
    have hdim := dimH_of_normal_seed V Q (ex x) (lg x) _ ⟨q, hq, hqw⟩
      (fun z hz => ⟨Submodule.subset_span ⟨z, hz, rfl⟩, hinv x hx z hz⟩)
      hex hseed hsmexp hsmlog
    exact ⟨hden, hdim⟩

end Innami
