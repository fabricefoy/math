import SprayScaledEndpoints

open Set Filter
open scoped Topology

namespace KKM.SprayScaledEndpoints

open ShortGeodesicChart

private theorem velocity_derivative_of_eq_on_plane {A : Coord3 × Coord3 → Coord3}
    {x w d : Coord3} (hw : w 2 = 0) (hd : d 2 = 0)
    (h : ∀ v : Coord3, v 2 = 0 → A (x,v) = A (0,v))
    (hx : DifferentiableAt ℝ A (x,w)) (h₀ : DifferentiableAt ℝ A (0,w)) :
    fderiv ℝ A (x,w) (0,d) = fderiv ℝ A (0,w) (0,d) := by
  have hvel : HasDerivAt (fun t : ℝ => w + t • d) d 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
  have hpath (p : Coord3) : HasDerivAt (fun t : ℝ => (p, w + t • d)) (0,d) 0 :=
    (hasDerivAt_const (0 : ℝ) p).prodMk hvel
  have he : (fun t : ℝ => A (x,w + t • d)) = fun t : ℝ => A (0,w + t • d) := by
    funext t
    exact h _ (by simp [Pi.add_apply, Pi.smul_apply, hw, hd])
  have h₁ := hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hpath x) (by simp)
  have h₂ := h₀.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hpath 0) (by simp)
  change HasDerivAt (fun t : ℝ => A (x,w + t • d)) _ 0 at h₁
  rw [he] at h₁
  exact h₁.unique h₂

/-- A fixed foot remains an exact root when both selected phase directions
are the flat directions and the horizontal restriction of the spray is unchanged. -/
theorem apexFootEquation_eq_zeroScale_of_straight {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0) (a b c : Coord3) (σ r t : ℝ)
    (ha : a 2 = 0) (hb : b 2 = 0) (hc : c 2 = 0)
    (hbase : scaledBase g a b (r,t) = (a + t • (b-a), b-a))
    (hlog : scaledLog g (r,a + t • (b-a),c) = c - (a + t • (b-a)))
    (h : ∀ w : Coord3, w 2 = 0 → A (r • (a + t • (b-a)), w) = A (0,w))
    (hD : ∀ w : Coord3, w ≠ 0 → DifferentiableAt ℝ A (r • (a + t • (b-a)), w) ∧
      DifferentiableAt ℝ A (0,w))
    (h₁ : b ≠ a) (h₂ : c ≠ a + t • (b-a)) :
    apexFootEquation g a b c σ (r,t) = apexFootEquation g a b c σ (0,t) := by
  let u := c - (a + t • (b-a))
  let v := b-a
  have hu : u 2 = 0 := by simp [u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ha, hb, hc]
  have hv : v 2 = 0 := by simp [v, Pi.sub_apply, ha, hb]
  have huD := hD u (sub_ne_zero.mpr h₂)
  have hvD := hD v (sub_ne_zero.mpr h₁)
  simp only [apexFootEquation, hbase, hlog, scaledBase_zero, scaledLog_zero, zero_smul]
  rw [velocity_derivative_of_eq_on_plane hu hv h huD.1 huD.2,
    velocity_derivative_of_eq_on_plane hv hu h hvD.1 hvD.2]

/-- A continuous selected root coincides with the fixed root when the latter
solves the same equation for all sufficiently small positive scales. -/
theorem eventually_selected_feet_eq_fixed {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) {a b c : Coord3} (hab : b ≠ a)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (0 : ℝ) 1) (ht : t₁ ≠ t₂)
    (hc₁ : c ≠ a+t₁ • (b-a)) (hc₂ : c ≠ a+t₂ • (b-a))
    (h₁ : SimpleFlatFoot (flatProfile A a b c 1) (c-(a+t₁ • (b-a))) (b-a))
    (h₂ : SimpleFlatFoot (flatProfile A a b c (-1)) (c-(a+t₂ • (b-a))) (b-a))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Tendsto f₁ (𝓝[>] 0) (𝓝 t₁))
    (hf₂ : Tendsto f₂ (𝓝[>] 0) (𝓝 t₂))
    (hf : ∀ᶠ r in 𝓝[>] (0 : ℝ), apexFootEquation g a b c 1 (r,f₁ r) = 0 ∧
      apexFootEquation g a b c (-1) (r,f₂ r) = 0)
    (hfixed : ∀ᶠ r in 𝓝[>] (0 : ℝ), apexFootEquation g a b c 1 (r,t₁) = 0 ∧
      apexFootEquation g a b c (-1) (r,t₂) = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f₁ r = t₁ ∧ f₂ r = t₂ := by
  obtain ⟨l₁,u₁,l₂,u₂,hl₁,hu₁,hl₂,hu₂,_,_,_,hroot⟩ :=
    two_actual_apex_feet g hhom hsmooth hab ht₁ ht₂ ht hc₁ hc₂ h₁ h₂
  filter_upwards [hf, hfixed, hroot, hf₁.eventually (isOpen_Ioo.mem_nhds ⟨hl₁,hu₁⟩),
    hf₂.eventually (isOpen_Ioo.mem_nhds ⟨hl₂,hu₂⟩)] with r hfr hfix huni hmem₁ hmem₂
  exact ⟨huni.1.unique ⟨hmem₁,hfr.1⟩ ⟨⟨hl₁,hu₁⟩,hfix.1⟩,
    huni.2.unique ⟨hmem₂,hfr.2⟩ ⟨⟨hl₂,hu₂⟩,hfix.2⟩⟩

#print axioms apexFootEquation_eq_zeroScale_of_straight
#print axioms eventually_selected_feet_eq_fixed

end KKM.SprayScaledEndpoints
