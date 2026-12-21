import InnamiPatchAssembly
import InnamiPositiveDisk
import InnamiSpanBasis

open Set Filter
open scoped Topology

namespace Innami

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The positive-dimensional patch conclusion from explicit smooth
    normal-coordinate and endpoint data. This is a coordinate theorem. -/
theorem patch_centers_dense
    (ex lg : E → E → E) (Q : Set E) (x : E) (hx : x ∈ Q)
    (hmax : ∀ y ∈ Q, Module.finrank ℝ (Submodule.span ℝ (lg y '' Q)) ≤
      Module.finrank ℝ (Submodule.span ℝ (lg x '' Q)))
    (hd : Module.finrank ℝ (Submodule.span ℝ (lg x '' Q)) ≠ 0)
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
    (S : ℕ → E × E → E)
    (hS : ∀ n, HasStrictFDerivAt (S n)
      (((n : ℝ) / (n + 1 : ℝ)) • (ContinuousLinearMap.fst ℝ E E) +
        ((n + 1 : ℝ)⁻¹) • (ContinuousLinearMap.snd ℝ E E)) (x, x))
    (hS0 : ∀ n, S n (x, x) = x)
    (hSQ : ∀ n a b, a ∈ Q → b ∈ Q → S n (a, b) ∈ Q) :
    ∀ p ∈ Q, p ∈ closure {y | PatchCenter ex lg Q
      (Module.finrank ℝ (Submodule.span ℝ (lg x '' Q))) y} := by
  classical
  let V := Submodule.span ℝ (lg x '' Q)
  obtain ⟨v, hv, hvQ⟩ := exists_span_basis (lg x '' Q)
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
  exact patch_centers_dense_of_seed ex lg Q x hx _ hw hseed hmax hinv
    hzero hlog hld hed hscale hedscale he0

/-- In dimension zero the convex set is a singleton. -/
theorem patch_centers_zero
    (ex lg : E → E → E) (Q : Set E) (x : E) (hx : x ∈ Q)
    (hd : Module.finrank ℝ (Submodule.span ℝ (lg x '' Q)) = 0)
    (hinv : ∀ y ∈ Q, ∀ q ∈ Q, ex y (lg y q) = q)
    (hzero : ∀ y ∈ Q, lg y y = 0)
    (he0 : ∀ y ∈ Q, ex y 0 = y) :
    ∀ p ∈ Q, PatchCenter ex lg Q 0 p := by
  have hbot : Submodule.span ℝ (lg x '' Q) = ⊥ := Submodule.finrank_eq_zero.mp hd
  have hsingle : ∀ q ∈ Q, q = x := by
    intro q hq
    have hl : lg x q = 0 := by
      have hm : lg x q ∈ Submodule.span ℝ (lg x '' Q) :=
        Submodule.subset_span ⟨q, hq, rfl⟩
      simpa only [hbot, Submodule.mem_bot] using hm
    calc
      q = ex x (lg x q) := (hinv x hx q hq).symm
      _ = x := by rw [hl, he0 x hx]
  intro p hp
  have hqp : ∀ q ∈ Q, q = p := fun q hq => (hsingle q hq).trans (hsingle p hp).symm
  have hb : Submodule.span ℝ (lg p '' Q) = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    simp [hqp q hq, hzero p hp]
  refine ⟨hp, by rw [hb]; simp, 1, by norm_num, ?_⟩
  filter_upwards [] with z
  constructor
  · intro hz
    refine ⟨0, by simp, ?_⟩
    simpa only [Submodule.coe_zero, he0 p hp] using (hqp z hz).symm
  · rintro ⟨v, hv, he⟩
    have hv0 : (v : E) = 0 := by
      have hm := v.property
      simpa only [hb, Submodule.mem_bot] using hm
    rw [hv0, he0 p hp] at he
    exact he ▸ hp

end Innami
