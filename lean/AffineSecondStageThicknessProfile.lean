import AffineSecondStageThicknessPlane

/-! Move the differing median limits to interior edge-join parameters. -/

noncomputable section
open Filter Set
open scoped Topology

namespace KKM.AffineSecondStageThickness

open ShortGeodesicChart CubicHullHeightLimit CoordinateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Two interior times with different values, even if the extrema occur at the ends. -/
theorem exists_interior_distinct_values {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hne : f a ≠ f b) :
    ∃ s ∈ Ioo a b, ∃ t ∈ Ioo a b, f s ≠ f t := by
  have aux {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hlt : f a < f b) :
      ∃ s ∈ Ioo a b, ∃ t ∈ Ioo a b, f s ≠ f t := by
    have h₁ : (2 * f a + f b) / 3 ∈ Icc (f a) (f b) := by constructor <;> linarith
    have h₂ : (f a + 2 * f b) / 3 ∈ Icc (f a) (f b) := by constructor <;> linarith
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hab.le hf h₁
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hab.le hf h₂
    have hs0 : a < s := lt_of_le_of_ne hs.1 (by intro h; subst s; linarith)
    have hs1 : s < b := lt_of_le_of_ne hs.2 (by intro h; subst s; linarith)
    have ht0 : a < t := lt_of_le_of_ne ht.1 (by intro h; subst t; linarith)
    have ht1 : t < b := lt_of_le_of_ne ht.2 (by intro h; subst t; linarith)
    exact ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, by intro h; linarith⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux hf h
  · obtain ⟨s, hs, t, ht, hst⟩ := aux hf.neg (neg_lt_neg h)
    exact ⟨s, hs, t, ht, fun h' => hst (congrArg Neg.neg h')⟩

/-- Fractions on the two edges from the common vertex that give the same
flat projected centroid for every time in the indicated interval. -/
def edgeFractionX (t : ℝ) : ℝ := 1 / (3 * (1-t))
def edgeFractionY (t : ℝ) : ℝ := 1 / (3 * t)

theorem edgeFractions_mem {t : ℝ} (ht : t ∈ Icc (1/3 : ℝ) (2/3)) :
    edgeFractionX t ∈ Icc 0 1 ∧ edgeFractionY t ∈ Icc 0 1 := by
  have h0 : 0 < t := by linarith [ht.1]
  have h1 : 0 < 1-t := by linarith [ht.2]
  unfold edgeFractionX edgeFractionY
  refine ⟨⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩,
    ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩⟩ <;> linarith [ht.1, ht.2]

/-- The corrected cubic height limit of the actual two-edge join. -/
def edgeProfile (c : Coordinates E) (J : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (U V : ℝ) (x y z : E) (t : ℝ) : ℝ :=
  let s := edgeFractionX t
  let u := edgeFractionY t
  let P := z + s • (x-z)
  let Q := z + u • (y-z)
  let W := P + t • (Q-P)
  (1-t) * (s*(1-s)*c.height (J z (x-z) (x-z)) / 2) +
    t * (u*(1-u)*c.height (J z (y-z) (y-z)) / 2) +
    t*(1-t)*c.height (J P (Q-P) (Q-P)) / 2 - (V-U)*c.x W*c.y W

omit [CompleteSpace E] in
theorem edgeProfile_continuousOn (c : Coordinates E)
    (J : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (U V : ℝ) (x y z : E) :
    ContinuousOn (edgeProfile c J U V x y z) (Icc (1/3 : ℝ) (2/3)) := by
  intro t ht
  have h0 : t ≠ 0 := by linarith [ht.1]
  have h1 : 1 - t ≠ 0 := by linarith [ht.2]
  have hs : ContinuousAt edgeFractionX t := by
    unfold edgeFractionX
    fun_prop (disch := positivity)
  have hu : ContinuousAt edgeFractionY t := by
    unfold edgeFractionY
    fun_prop (disch := positivity)
  let P : ℝ → E := fun t => z + edgeFractionX t • (x-z)
  let Q : ℝ → E := fun t => z + edgeFractionY t • (y-z)
  let W : ℝ → E := fun t => P t + t • (Q t - P t)
  have hP : ContinuousAt P t := continuousAt_const.add (hs.smul continuousAt_const)
  have hQ : ContinuousAt Q t := continuousAt_const.add (hu.smul continuousAt_const)
  have hW : ContinuousAt W t := hP.add (continuousAt_id.smul (hQ.sub hP))
  have hJ {a b d : ℝ → E} (ha : ContinuousAt a t) (hb : ContinuousAt b t)
      (hd : ContinuousAt d t) : ContinuousAt (fun t => J (a t) (b t) (d t)) t := by
    have h : Continuous (fun w : (E × E) × E => J w.1.1 w.1.2 w.2) :=
      ((J.continuous.comp (continuous_fst.comp continuous_fst)).clm_apply
        (continuous_snd.comp continuous_fst)).clm_apply continuous_snd
    exact h.continuousAt.comp ((ha.prodMk hb).prodMk hd)
  have hH {a : ℝ → E} (ha : ContinuousAt a t) : ContinuousAt (fun t => c.height (a t)) t :=
    c.height.continuous.continuousAt.comp ha
  have hX : ContinuousAt (fun t => c.x (W t)) t := c.x.continuous.continuousAt.comp hW
  have hY : ContinuousAt (fun t => c.y (W t)) t := c.y.continuous.continuousAt.comp hW
  have h₁ : ContinuousAt (fun t => c.height (J (P t) (Q t-P t) (Q t-P t))) t :=
    hH (hJ hP (hQ.sub hP) (hQ.sub hP))
  have hc : ContinuousAt (edgeProfile c J U V x y z) t := by
    change ContinuousAt (fun t => (1-t) * (edgeFractionX t * (1-edgeFractionX t) *
      c.height (J z (x-z) (x-z)) / 2) + t * (edgeFractionY t * (1-edgeFractionY t) *
      c.height (J z (y-z) (y-z)) / 2) + t*(1-t)*c.height (J (P t) (Q t-P t) (Q t-P t))/2 -
      (V-U)*c.x (W t)*c.y (W t)) t
    exact ((((continuousAt_const.sub continuousAt_id).mul
      (((hs.mul (continuousAt_const.sub hs)).mul continuousAt_const).div_const _)).add
      (continuousAt_id.mul (((hu.mul (continuousAt_const.sub hu)).mul continuousAt_const).div_const _))).add
      (((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).mul h₁).div_const _)).sub
      ((continuousAt_const.mul hX).mul hY)
  exact hc.continuousWithinAt

theorem edgeProfile_limits {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0)
    (c : Coordinates E) (U V : ℝ) (x y z : E)
    (hx : c.height x = 0) (hy : c.height y = 0) (hz : c.height z = 0)
    {t : ℝ} (ht : t ∈ Icc (1/3 : ℝ) (2/3)) :
    Tendsto (fun r : ℝ => c.correctedHeight r U V (r⁻¹ • edgeJoin g
      (r • x) (r • y) (r • z) (edgeFractionX t) (edgeFractionY t) t))
      (𝓝[>] 0) (𝓝 (edgeProfile c (fderiv ℝ Γ 0) U V x y z t)) := by
  obtain ⟨hs, hu⟩ := edgeFractions_mem ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
  exact edgeJoin_corrected_limits g hΓ hzero hRad c U V x y z hx hy hz hs hu ht'

theorem exists_edge_height_gap_of_profile {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hRad : ∀ Y, fderiv ℝ Γ 0 Y Y Y = 0)
    (c : Coordinates E) (U V : ℝ) (x y z : E)
    (hx : c.height x = 0) (hy : c.height y = 0) (hz : c.height z = 0)
    (hne : edgeProfile c (fderiv ℝ Γ 0) U V x y z (1/3) ≠
      edgeProfile c (fderiv ℝ Γ 0) U V x y z (2/3)) :
    ∃ s ∈ Ioo (1/3 : ℝ) (2/3), ∃ t ∈ Ioo (1/3 : ℝ) (2/3), ∃ δ > 0,
      ∀ᶠ r : ℝ in 𝓝[>] 0, δ ≤ |c.correctedHeight r U V (r⁻¹ • edgeJoin g
        (r • x) (r • y) (r • z) (edgeFractionX s) (edgeFractionY s) s) -
        c.correctedHeight r U V (r⁻¹ • edgeJoin g (r • x) (r • y) (r • z)
          (edgeFractionX t) (edgeFractionY t) t)| := by
  obtain ⟨s, hs, t, ht, hst⟩ := exists_interior_distinct_values
    (by norm_num : (1/3 : ℝ) < 2/3) (edgeProfile_continuousOn c _ U V x y z) hne
  obtain ⟨δ, hδ, hd⟩ := eventually_gap
    (edgeProfile_limits g hΓ hzero hRad c U V x y z hx hy hz (Ioo_subset_Icc_self hs))
    (edgeProfile_limits g hΓ hzero hRad c U V x y z hx hy hz (Ioo_subset_Icc_self ht)) hst
  exact ⟨s, hs, t, ht, δ, hδ, hd⟩

/-- Transverse curvature separates two actual edge families at interior
times, with fractions strictly between the vertices. -/
theorem exists_interior_edge_height_gap {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (g : ShortExponential (christoffelAcceleration Γ) (0 : E))
    (c : Coordinates E) (hΓ : ContDiffAt ℝ 2 Γ 0) (hzero : Γ 0 = 0)
    (hSym : ∀ᶠ X in 𝓝 (0 : E), ∀ V W, Γ X V W = Γ X W V)
    (hRad : ∀ᶠ X in 𝓝 (0 : E), Γ X X X = 0)
    (a b : E) (hxa : c.x a = 1) (hya : c.y a = 0)
    (hxb : c.x b = 0) (hyb : c.y b = 1)
    (hna : c.normal a = 0) (hnb : c.normal b = 0)
    (hha : c.height a = 0) (hhb : c.height b = 0)
    (hplane : ∀ X : E, X - c.normal X = c.x X • a + c.y X • b)
    (hcurv : c.height (riemann Γ 0 a b a) ≠ 0 ∨ c.height (riemann Γ 0 a b b) ≠ 0) :
    let U := c.height (riemann Γ 0 a b a) / 3
    let V := c.height (riemann Γ 0 a b b) / 3
    ∃ x y z : E, ({x, y, z} : Set E) = {0, a, b} ∧
    ∃ s ∈ Ioo (1/3 : ℝ) (2/3), ∃ t ∈ Ioo (1/3 : ℝ) (2/3), ∃ δ > 0,
      ∀ᶠ r : ℝ in 𝓝[>] 0, δ ≤ |c.correctedHeight r U V (r⁻¹ • edgeJoin g
        (r • x) (r • y) (r • z) (edgeFractionX s) (edgeFractionY s) s) -
        c.correctedHeight r U V (r⁻¹ • edgeJoin g (r • x) (r • y) (r • z)
          (edgeFractionX t) (edgeFractionY t) t)| := by
  dsimp only
  let U := c.height (riemann Γ 0 a b a) / 3
  let V := c.height (riemann Γ 0 a b b) / 3
  have hR := differentiated_radial_identity (hΓ.differentiableAt (by norm_num)) hzero hRad
  obtain ⟨h₁, h₂, h₃, h₄⟩ := centroid_edge_limits g c hΓ hzero hSym hRad a b
    hxa hya hxb hyb hna hnb hha hhb hplane
  have he (x y z : E) (hx : c.height x = 0) (hy : c.height y = 0) (hz : c.height z = 0)
      {t : ℝ} (ht : t ∈ Icc (1/3 : ℝ) (2/3)) :=
    edgeProfile_limits g hΓ hzero hR c U V x y z hx hy hz ht
  have he₁ := he a b 0 hha hhb (map_zero _) (t := 1/3) (by norm_num)
  have he₂ := he a b 0 hha hhb (map_zero _) (t := 2/3) (by norm_num)
  have he₃ := he 0 b a (map_zero _) hhb hha (t := 1/3) (by norm_num)
  have he₄ := he 0 b a (map_zero _) hhb hha (t := 2/3) (by norm_num)
  norm_num [edgeFractionX, edgeFractionY] at he₁ he₂ he₃ he₄
  have h₁' : edgeProfile c (fderiv ℝ Γ 0) U V a b 0 (1/3) = U/18 :=
    tendsto_nhds_unique he₁ (by simpa only [U, V, smul_zero] using h₁)
  have h₂' : edgeProfile c (fderiv ℝ Γ 0) U V a b 0 (2/3) = -V/18 :=
    tendsto_nhds_unique he₂ (by simpa only [U, V, smul_zero] using h₂)
  have h₃' : edgeProfile c (fderiv ℝ Γ 0) U V 0 b a (1/3) = U/18 :=
    tendsto_nhds_unique he₃ (by simpa only [U, V, smul_zero] using h₃)
  have h₄' : edgeProfile c (fderiv ℝ Γ 0) U V 0 b a (2/3) = (V-U)/18 :=
    tendsto_nhds_unique he₄ (by simpa only [U, V, smul_zero] using h₄)
  have hu : U ≠ 0 ∨ V ≠ 0 := hcurv.imp (fun h => div_ne_zero h (by norm_num))
    (fun h => div_ne_zero h (by norm_num))
  have hsep : U/18 ≠ -V/18 ∨ U/18 ≠ (V-U)/18 := by
    by_contra! hh
    rcases hu with hu | hv
    · exact hu (by linarith only [hh.1, hh.2])
    · exact hv (by linarith only [hh.1, hh.2])
  rcases hsep with h | h
  · have hn : edgeProfile c (fderiv ℝ Γ 0) U V a b 0 (1/3) ≠
        edgeProfile c (fderiv ℝ Γ 0) U V a b 0 (2/3) := by
      rw [h₁', h₂']
      exact h
    obtain ⟨s, hs, t, ht, δ, hd, hh⟩ := exists_edge_height_gap_of_profile g hΓ hzero hR
      c U V a b 0 hha hhb (map_zero _) hn
    exact ⟨a, b, 0, by rw [Set.pair_comm b (0 : E), Set.insert_comm],
      s, hs, t, ht, δ, hd, hh⟩
  · have hn : edgeProfile c (fderiv ℝ Γ 0) U V 0 b a (1/3) ≠
        edgeProfile c (fderiv ℝ Γ 0) U V 0 b a (2/3) := by
      rw [h₃', h₄']
      exact h
    obtain ⟨s, hs, t, ht, δ, hd, hh⟩ := exists_edge_height_gap_of_profile g hΓ hzero hR
      c U V 0 b a (map_zero _) hhb hha hn
    exact ⟨0, b, a, by rw [Set.pair_comm b a],
      s, hs, t, ht, δ, hd, hh⟩

end KKM.AffineSecondStageThickness
