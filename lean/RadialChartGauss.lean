import GaussLemma

open Set Filter
open scoped Topology InnerProductSpace

namespace KKM.GaussLemma.MetricConnection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (m : MetricConnection E)

/-- In exponential coordinates, the Gauss identity follows from affineness
of radial lines, openness of the coordinate domain, and metric compatibility. -/
theorem gauss_of_radial (hopen : IsOpen m.domain)
    (hΓ : ∀ v ∈ m.domain, ∀ s ∈ Icc (0 : ℝ) 1,
      s • v ∈ m.domain ∧ m.Γ (s • v) v v = 0)
    (hzero : ∀ v w, m.g 0 v w = ⟪v,w⟫_ℝ)
    {v : E} (hv : v ∈ m.domain) (w : E) :
    m.g v v w = ⟪v,w⟫_ℝ := by
  let q (a s : ℝ) : E := s • (v + a • w)
  let u (a _ : ℝ) : E := v + a • w
  let Y (s : ℝ) : E := s • w
  let W (_ : ℝ) : E := w
  have hvar : ∀ᶠ a : ℝ in 𝓝 0, v + a • w ∈ m.domain := by
    have hh : ContinuousAt (fun a : ℝ => v + a • w) 0 := by fun_prop
    exact hh.eventually (hopen.mem_nhds (by simpa using hv))
  have hgeo : ∀ᶠ a : ℝ in 𝓝 0,
      (∀ s ∈ Icc 0 (1 : ℝ), q a s ∈ m.domain) ∧
      (∀ s ∈ Icc 0 (1 : ℝ), HasDerivWithinAt (q a) (u a s) (Icc 0 1) s) ∧
      ∀ s ∈ Icc 0 (1 : ℝ), HasDerivWithinAt (u a)
        (-(m.Γ (q a s) (u a s) (u a s))) (Icc 0 1) s := by
    filter_upwards [hvar] with a ha
    refine ⟨fun s hs => (hΓ _ ha s hs).1,fun s hs => ?_,fun s hs => ?_⟩
    · simpa [q,u] using (((hasDerivAt_id s).smul_const (v + a • w)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1))
    · change HasDerivWithinAt (fun _ => v + a • w) (-(m.Γ (s • (v + a • w)) _ _)) _ _
      rw [(hΓ _ ha s hs).2,neg_zero]
      exact hasDerivWithinAt_const _ _ _
  have hder (s : ℝ) : HasDerivAt (fun a : ℝ => v + a • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add v
  have hg := gauss_pairing (m := m) (q := q) (u := u) (Y := Y) (W := W) (p := 0) (v := v) (w := w)
    (Filter.Eventually.of_forall fun a => by simp [q])
    (Filter.Eventually.of_forall fun _ => rfl) hgeo
    (fun s _ => (hder 0).const_smul s) (fun _ _ => hder 0)
    (fun s _ => by simpa [Y,W] using ((hasDerivAt_id s).smul_const w).hasDerivWithinAt (s := Icc (0 : ℝ) 1))
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  simpa [q,u,Y,hzero] using hg

#print axioms gauss_of_radial
end KKM.GaussLemma.MetricConnection
