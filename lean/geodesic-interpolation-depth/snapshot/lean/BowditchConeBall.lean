import BowditchVisual

/-! The cone topology realized in the closed unit ball of the normal chart. -/

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff unitInterval ENNReal

namespace KKM.BowditchConeBall

open BowditchVisual InterpolationTreeClipping HullStageDescent

noncomputable section

section NormalChart

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed unit ball in the tangent model. -/
abbrev ConeBall (E : Type*) [Norm E] := {w : E // ‖w‖ ≤ 1}

def compress (v : E) : E := (1 + ‖v‖)⁻¹ • v

def expand (w : E) : E := (1 - ‖w‖)⁻¹ • w

theorem norm_compress (v : E) : ‖compress v‖ = ‖v‖ / (1 + ‖v‖) := by
  rw [compress, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]

private theorem norm_compress_lt (v : E) : ‖compress v‖ < 1 := by
  rw [norm_compress, div_lt_one (by positivity)]
  linarith

private theorem one_sub_norm_compress (v : E) :
    1 - ‖compress v‖ = (1 + ‖v‖)⁻¹ := by
  rw [norm_compress]
  have h : (1 + ‖v‖) ≠ 0 := by positivity
  field_simp

theorem expand_compress (v : E) : expand (compress v) = v := by
  rw [expand, one_sub_norm_compress, inv_inv, compress, smul_smul, mul_inv_cancel₀
    (by positivity : (1 + ‖v‖) ≠ 0), one_smul]

theorem compress_expand (w : E) (hw : ‖w‖ < 1) : compress (expand w) = w := by
  have hp : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  have hn : ‖expand w‖ = ‖w‖ / (1 - ‖w‖) := by
    rw [expand, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), div_eq_inv_mul]
  have he : 1 + ‖w‖ / (1 - ‖w‖) = (1 - ‖w‖)⁻¹ := by
    field_simp
  rw [compress, hn, he, inv_inv, expand, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private def compressHomeomorph : E ≃ₜ {w : E // ‖w‖ < 1} where
  toFun v := ⟨compress v, norm_compress_lt v⟩
  invFun w := expand w.val
  left_inv := expand_compress
  right_inv w := Subtype.ext (compress_expand w.val w.property)
  continuous_toFun := by
    have h : Continuous (fun v : E => 1 + ‖v‖) := continuous_const.add continuous_norm
    exact ((h.inv₀ (by intro v; positivity)).smul continuous_id).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun w : {w : E // ‖w‖ < 1} => 1 - ‖w.val‖) :=
      continuous_const.sub continuous_subtype_val.norm
    exact (h.inv₀ (fun w => (sub_pos.mpr w.property).ne')).smul continuous_subtype_val

def compressed (v : E) : ConeBall E := ⟨compress v, (norm_compress_lt v).le⟩

theorem compressed_embedding : Topology.IsEmbedding (compressed : E → ConeBall E) := by
  have h := (Topology.IsEmbedding.subtypeVal.comp compressHomeomorph.isEmbedding :
    Topology.IsEmbedding (fun v : E => (compressHomeomorph v).val))
  exact (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp h

/-- The positive denominator for radial truncation, including on the sphere. -/
def truncDenom (R : ℝ) (w : E) : ℝ := max (1 - ‖w‖) (‖w‖ / R)

omit [NormedSpace ℝ E] in
theorem truncDenom_pos {R : ℝ} (hR : 0 < R) (w : E) : 0 < truncDenom R w := by
  by_cases hz : ‖w‖ = 0
  · simp [truncDenom, hz]
  · exact (div_pos (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hz)) hR).trans_le (le_max_right _ _)

private theorem truncDenom_compress (R : ℝ) (v : E) :
    truncDenom R (compress v) = (1 + ‖v‖)⁻¹ * max 1 (‖v‖ / R) := by
  rw [truncDenom, one_sub_norm_compress, norm_compress]
  rw [mul_max_of_nonneg _ _ (by positivity), mul_one]
  congr 1
  simp only [div_eq_inv_mul]
  ring

variable (c : X ≃ₜ E) (o : X)

/-- Radial truncation is constant at radius zero and uses one formula at
positive radii on the entire closed ball. -/
def truncate (R : ℝ) (w : ConeBall E) : X :=
  if 0 < R then c.symm ((truncDenom R w.val)⁻¹ • w.val) else o

theorem continuous_truncate (R : ℝ) : Continuous (truncate c o R) := by
  by_cases hR : 0 < R
  · have h : Continuous (fun w : ConeBall E => truncDenom R w.val) :=
      (continuous_const.sub continuous_subtype_val.norm).max
        (continuous_subtype_val.norm.div_const R)
    unfold truncate
    simp only [if_pos hR]
    exact c.symm.continuous.comp
      ((h.inv₀ (fun w => (truncDenom_pos hR w.val).ne')).smul continuous_subtype_val)
  · unfold truncate
    simp only [if_neg hR]
    exact continuous_const

theorem truncate_compressed {R : ℝ} (hR : 0 < R) (v : E) :
    truncate c o R (compressed v) = c.symm ((max 1 (‖v‖ / R))⁻¹ • v) := by
  rw [truncate, if_pos hR]
  change c.symm ((truncDenom R (compress v))⁻¹ • compress v) = _
  rw [truncDenom_compress, compress, smul_smul, mul_inv, inv_inv]
  congr 2
  have h : 1 + ‖v‖ ≠ 0 := by positivity
  field_simp
  ring

theorem truncate_sphere {R : ℝ} (hR : 0 < R) (w : ConeBall E) (hw : ‖w.val‖ = 1) :
    truncate c o R w = c.symm (R • w.val) := by
  rw [truncate, if_pos hR, truncDenom, hw, sub_self, one_div,
    max_eq_right (inv_nonneg.mpr hR.le), inv_inv]

/-- Truncating an interior point keeps its direction and cuts its radius at R. -/
theorem truncate_finite_radius
    (hrad : ∀ x, ‖c x‖ = dist x o) {R : ℝ} (hR : 0 ≤ R) (x : X) :
    dist (truncate c o R (compressed (c x))) o = min R (dist x o) := by
  rcases hR.eq_or_lt with hR | hR
  · subst R
    simp [truncate, min_eq_left dist_nonneg]
  rw [truncate_compressed c o hR (c x), ← hrad, c.apply_symm_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _))),
    ← hrad x]
  by_cases h : ‖c x‖ ≤ R
  · rw [max_eq_left ((div_le_one hR).mpr h), inv_one, one_mul, min_eq_right h]
  · have hh := lt_of_not_ge h
    have hx : 0 < ‖c x‖ := hR.trans hh
    rw [max_eq_right ((le_div_iff₀ hR).mpr (by simpa using hh.le)), inv_div,
      div_mul_cancel₀ _ hx.ne', min_eq_left hh.le]

variable (g : Interpolation X)

private theorem ray_normal_form (hc : LowerSquareComparison g)
    (hpoint : ∀ x (a : I), g.interp o x a = c.symm ((a : ℝ) • c x))
    (ξ : BasedRay o) {t : ℝ} (ht : 0 ≤ t) :
    ξ.val t = c.symm (t • c (ξ.val 1)) := by
  let B := max 1 t
  have h1 : 1 ≤ B := le_max_left _ _
  have htB : t ≤ B := le_max_right _ _
  have hB : 0 < B := zero_lt_one.trans_le h1
  have hd : dist o (ξ.val B) = B := by
    calc
      dist o (ξ.val B) = dist (ξ.val 0) (ξ.val B) := congrArg (dist · (ξ.val B)) ξ.property.1.symm
      _ = B := by rw [ξ.property.2 0 B le_rfl hB.le, zero_sub, abs_neg, abs_of_pos hB]
  have he (s : ℝ) (hs : 0 ≤ s) (hsB : s ≤ B) : c (ξ.val s) = (s / B) • c (ξ.val B) := by
    let a : I := ⟨s / B, div_nonneg hs hB.le, (div_le_one hB).mpr hsB⟩
    have hz : g.interp o (ξ.val B) a = ξ.val s := by
      apply interp_eq_of_distances hc
      · have hsd : dist (ξ.val s) o = s := by
          calc
            dist (ξ.val s) o = dist (ξ.val s) (ξ.val 0) :=
              congrArg (dist (ξ.val s)) ξ.property.1.symm
            _ = s := by rw [ξ.property.2 s 0 hs le_rfl, sub_zero, abs_of_nonneg hs]
        change dist (ξ.val s) o = s / B * dist o (ξ.val B)
        rw [hsd, hd, div_mul_cancel₀ _ hB.ne']
      · rw [ξ.property.2 s B hs hB.le, abs_of_nonpos (sub_nonpos.mpr hsB), hd]
        change -(s - B) = (1 - s / B) * B
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hB.ne']
        ring
    rw [hpoint] at hz
    simpa [a] using (congrArg c hz).symm
  apply c.injective
  rw [c.apply_symm_apply, he t ht htB, he 1 zero_le_one h1, smul_smul]
  congr 1
  ring

/-- A global orthonormal normal chart gives the cone structure directly. -/
def coneBoundary (hc : LowerSquareComparison g)
    (hcenter : c.symm 0 = o)
    (hrad : ∀ x, ‖c x‖ = dist x o)
    (hpoint : ∀ x (a : I), g.interp o x a = c.symm ((a : ℝ) • c x))
    (hray : ∀ (w : E) {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      dist (c.symm (s • w)) (c.symm (t • w)) = |s - t| * ‖w‖) :
    ConeBoundary g o (ConeBall E) := by
  have hn (ξ : BasedRay o) : ‖c (ξ.val 1)‖ = 1 := by
    calc
      ‖c (ξ.val 1)‖ = dist (ξ.val 1) o := hrad _
      _ = dist (ξ.val 1) (ξ.val 0) := congrArg (dist (ξ.val 1)) ξ.property.1.symm
      _ = 1 := by rw [ξ.property.2 1 0 zero_le_one le_rfl, sub_zero, abs_one]
  let ideal (ξ : BasedRay o) : ConeBall E := ⟨c (ξ.val 1), (hn ξ).le⟩
  refine ⟨compressed ∘ c, ideal, compressed_embedding.comp c.isEmbedding, ?_,
    truncate c o, fun t _ => continuous_truncate c o t, ?_, ?_, ?_⟩
  · intro w
    rcases lt_or_eq_of_le w.property with hw | hw
    · left
      exact ⟨c.symm (expand w.val), Subtype.ext (by simp [compressed, compress_expand _ hw])⟩
    · right
      let ξ : BasedRay o := ⟨fun t => c.symm (t • w.val), by simpa using hcenter,
        fun s t hs ht => by rw [hray w.val hs ht, hw, mul_one]⟩
      exact ⟨ξ, Subtype.ext (by change c (c.symm (1 • w.val)) = w.val; simp)⟩
  · intro R _ x
    by_cases hR : 0 < R
    · let a : ℝ := (max 1 (‖c x‖ / R))⁻¹
      have hm : 0 < max 1 (‖c x‖ / R) := zero_lt_one.trans_le (le_max_left _ _)
      exact ⟨⟨a, inv_nonneg.mpr hm.le, (inv_le_one₀ hm).mpr (le_max_left _ _)⟩,
        (hpoint _ _).trans (truncate_compressed c o hR (c x)).symm⟩
    · exact ⟨0, by simpa only [Function.comp_apply, truncate, if_neg hR,
        Interpolation.interp] using g.left o x⟩
  · intro R hR ξ
    rcases hR.eq_or_lt with hR | hR
    · subst R
      simpa [truncate] using ξ.property.1.symm
    · exact (truncate_sphere c o hR (ideal ξ) (hn ξ)).trans
        (ray_normal_form c o g hc hpoint ξ hR.le).symm
  · intro ξ
    apply tendsto_subtype_rng.mpr
    have hn' (n : ℕ) : c (ξ.val n) = (n : ℝ) • c (ξ.val 1) := by
      rw [ray_normal_form c o g hc hpoint ξ (Nat.cast_nonneg n), c.apply_symm_apply]
    have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (1 + n)) atTop (𝓝 1) := by
      have htop : Tendsto (fun n : ℕ => (1 : ℝ) + n) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      have hh := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_inv_atTop_zero.comp htop)
      rw [sub_zero] at hh
      convert hh using 1
      ext n
      change (n : ℝ) / (1 + n) = 1 - (1 + (n : ℝ))⁻¹
      have h : 1 + (n : ℝ) ≠ 0 := by positivity
      field_simp
    convert hratio.smul (tendsto_const_nhds (x := c (ξ.val 1))) using 1
    · ext n
      change compress (c (ξ.val n)) = ((n : ℝ) / (1 + n)) • c (ξ.val 1)
      rw [hn', compress, norm_smul, hn, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg n), smul_smul, div_eq_inv_mul]
    · change 𝓝 (c (ξ.val 1)) = 𝓝 (1 • c (ξ.val 1))
      rw [one_smul]


end NormalChart

section CompleteAtlas

open ManifoldLength CartanHadamardNormalAtlas KKM.InterpolationRauch

variable {X E ι : Type*} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (A : MetricAtlas ι E X) (hsm : SmoothTransitions A)
  (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
  (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
  (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y)
  (o : X)

local notation "G₀" => (constructedExponentialChart A hsm hΓ hn hd)
local notation "B₀" => (extend hsm (fun p => ExponentialChart.chart (G₀ p)))
local notation "g₀" => (constructedInterpolation A hsm hg hΓ hn hd)

include hg in
private theorem normalData : NormalAtlasData B₀ (Sum.inr o) :=
  normalAtlasData hsm G₀ hg
    (fun i x hx => (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hd o

/-- The concrete cone boundary at an arbitrary finite center of the complete
simply connected atlas. -/
def constructedConeBoundary : ConeBoundary g₀ o (ConeBall E) := by
  let H := normalData A hsm hg hΓ hn hd o
  let c := ((B₀).chart (Sum.inr o)).toHomeomorphOfSourceEqUnivTargetEqUniv H.source H.target
  refine coneBoundary c o g₀ (constructed_visual_geometry A hsm hg hΓ hn hd).2
    (G₀ o).center ?_ (fun _ _ => rfl) ?_
  · intro x
    have hx := H.radialDistance x
    change ‖c x‖ = dist (c.symm 0) x at hx
    rw [(show c.symm 0 = o from (G₀ o).center), dist_comm] at hx
    exact hx
  · intro w s t hs ht
    exact normal_ray_dist B₀ H w hs ht

/-- Transfer the centered finite hull bound to the mixed hull in the
concrete cone ball. Thinness and the geometric segment identification
(including uniqueness of the ideal joining line) remain explicit. -/
theorem volume_le_of_complete_atlas [MeasurableSpace X] [BorelSpace X]
    {seg : ConeBall E → ConeBall E → Set (ConeBall E)}
    (hseg : VisualSegments (constructedConeBoundary A hsm hg hΓ hn hd o) seg)
    {δ : ℝ} (hthin : ThinTriangles g₀ δ)
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    {j : Type*} (J : Finset j) (F : j → X ⊕ BasedRay o) (K : ℝ≥0∞)
    (hfinite : ∀ P : Finset X,
      μ (BowditchLimit.closedHull (segment g₀) (insert o (P : Set X))) ≤
        K * (P.card : ℝ≥0∞)) :
    let V := constructedConeBoundary A hsm hg hΓ hn hd o
    μ (V.incl ⁻¹' BowditchLimit.closedHull seg
      ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set j))) ≤ K * (J.card : ℝ≥0∞) := by
  letI := BowditchNormalAtlas.properSpace_of_complete_atlas A hsm hg hΓ hn hd
  have hgeo := constructed_visual_geometry A hsm hg hΓ hn hd
  exact volume_le_of_finite_bound hgeo.1 hgeo.2 _ hseg hthin
    (BowditchNormalAtlas.extendsSegments_of_complete_atlas A hsm hg hΓ hn hd) μ J F K hfinite

end CompleteAtlas
end
end KKM.BowditchConeBall
