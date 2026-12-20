import WeylFlatJoin
import CoordinateWeylJoin
import HullStageDescent

/-! A supported terminal chord and the integrated coordinate small-Weyl join. -/

open Filter Set Metric
open scoped Topology unitInterval

namespace KKM.SmallWeylJoin

open ShortGeodesicChart CovariantJacobi ParallelJacobi AffineSubchord
open GaussLemma VariationalFlow TangentChord WeylFlatJoin WeylJacobiCompression CoordinateWeylJoin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Terminal chord data for a supported arrival, in the local chart.
The stored covector is evaluated at the terminal point. -/
structure SupportedChord {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) (V : Set (E × E)) (Q : Set E) where
  phase : E × E
  near : phase ∈ V
  inside : ∀ t ∈ Icc 0 (1 : ℝ), (g.path phase t).1 ∈ Q
  moving : (g.path phase 1).2 ≠ 0
  frame : ParallelFrame (fun t => Γ (g.path phase t).1 (g.path phase t).2)
  terminalSupport : E →L[ℝ] ℝ
  inward : ∀ t ∈ Ioo 0 (1 : ℝ), ∀ v ∈ tangentCone Q (g.path phase t).1,
    0 ≤ terminalSupport (frame.P 1 (frame.Q t v))

variable {Γ : Symbols E} {p : E} {g : ShortExponential (christoffelAcceleration Γ) p}
    {V : Set (E × E)} {Q : Set E}

def SupportedChord.tip (z : SupportedChord g V Q) : E := (g.path z.phase 1).1

/-- An oriented advance begins at the previous tip, has the same forward
tangent up to positive time scaling, and starts with its terminal support. -/
def SupportedChord.Continues (z w : SupportedChord g V Q) : Prop :=
  (g.path w.phase 0).1 = z.tip ∧
    (∃ l : ℝ, 0 < l ∧ (g.path w.phase 0).2 = l • (g.path z.phase 1).2) ∧
    ∀ v, w.terminalSupport (w.frame.P 1 v) = z.terminalSupport v

omit [CompleteSpace E] in
private theorem affine_starts_near (g : ShortExponential (christoffelAcceleration Γ) p)
    {V : Set (E × E)} (hV : V ∈ 𝓝 (p, (0 : E))) :
    ∀ᶠ w in 𝓝 (p, (0 : E)), ∀ a ∈ Icc 0 (1 : ℝ), ∀ b ∈ Icc 0 (1 : ℝ),
      affinePhase (g.path w) a b 0 ∈ V := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [shortExponential_phase_stays_near g (ball_mem_nhds _ hρ)] with w hw
  intro a ha b hb
  have hball := hw a ha
  change dist (g.path w a) (p, (0 : E)) < ρ at hball
  rw [Prod.dist_eq, max_lt_iff, dist_zero_right] at hball
  apply hsub
  change dist (affinePhase (g.path w) a b 0) (p, (0 : E)) < ρ
  simp only [affinePhase, mul_zero, add_zero, Prod.dist_eq, max_lt_iff, dist_zero_right,
    norm_smul, Real.norm_eq_abs]
  have hle : |b - a| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  exact ⟨hball.1, (mul_le_of_le_one_left (norm_nonneg _) hle).trans_lt hball.2⟩

omit [CompleteSpace E] in
private theorem velocity_nonzero {w : E × E}
    (hsrc : ∀ a ∈ Icc 0 (1 : ℝ), ∀ b ∈ Icc 0 (1 : ℝ),
      affinePhase (g.path w) a b 0 ∈ g.source)
    (haff : ∀ a ∈ Icc 0 (1 : ℝ), ∀ b ∈ Icc 0 (1 : ℝ),
      EqOn (g.path (affinePhase (g.path w) a b 0)) (affinePhase (g.path w) a b) (Icc 0 1))
    (hneq : (g.path w 0).1 ≠ (g.path w 1).1)
    {a : ℝ} (ha : a ∈ Icc 0 1) : (g.path w a).2 ≠ 0 := by
  intro hz
  have h (b : ℝ) (hb : b ∈ Icc 0 1) : (g.path w a).1 = (g.path w b).1 := by
    have he : affinePhase (g.path w) a b 0 = ((g.path w a).1, 0) := by simp [affinePhase, hz]
    have hm := hsrc a ha b hb
    rw [he] at hm
    have hh := congrArg Prod.fst (haff a ha b hb (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩))
    rw [he, g.stationary _ hm 1 ⟨zero_le_one, le_rfl⟩] at hh
    simpa only [affinePhase, mul_one, add_sub_cancel] using hh
  exact hneq ((h 0 ⟨le_rfl, zero_le_one⟩).symm.trans (h 1 ⟨zero_le_one, le_rfl⟩))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Coord (ι : Type*) := ι → ℝ

/-- The margin at a tip, stated with metric unit data. The stored
covector may be any positive multiple of the unit inward support. -/
def StrictMargin (G : Coord ι → Matrix ι ι ℝ) (x v : Coord ι) (L : Coord ι →L[ℝ] ℝ) : Prop :=
  let B := metricPairing G x
  let Γ₀ := metricChristoffel G
  ∃ (ν U : Coord ι) (s c M : ℝ) (e : ι → Coord ι),
    MetricFrame B e ∧ 0 < s ∧ 0 < c ∧ B U U = 1 ∧ B ν ν = 1 ∧
    v = s • U ∧ L = c • B ν ∧
    (∀ a b d f, B a a = 1 → B b b = 1 → B d d = 1 → B f f = 1 →
      |B f (weyl B Γ₀ x e a b d)| ≤ M) ∧
    M < B ν (ricci Γ₀ x e U) / ((Fintype.card ι : ℝ) - 2)

omit [DecidableEq ι] in
private theorem unit_direction {G : Coord ι → Matrix ι ι ℝ} {x v : Coord ι}
    (hp : (G x).PosDef) (hv : v ≠ 0) :
    ∃ (r : ℝ) (T : Coord ι), 0 < r ∧ metricPairing G x T T = 1 ∧ v = r • T := by
  let B := metricPairing G x
  let r := Real.sqrt (B v v)
  have hpos : 0 < B v v := metricPairing_positive hp hv
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr₂ : r ^ 2 = B v v := Real.sq_sqrt hpos.le
  refine ⟨r, r⁻¹ • v, hr, ?_, ?_⟩
  · change B (r⁻¹ • v) (r⁻¹ • v) = 1
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, ← hr₂]
    field_simp [hr.ne']
    ring
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

private theorem affine_mapsTo_Icc {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    MapsTo (fun t : ℝ => a + (b - a) * t) (Icc 0 1) (Icc 0 1) := by
  intro t ht
  have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 ha hb (sub_nonneg.mpr ht.2) ht.1
    (show 1 - t + t = 1 by ring)
  have heq : (1 - t) • a + t • b = a + (b - a) * t := by simp only [smul_eq_mul]; ring
  rwa [heq] at h

omit [DecidableEq ι] in
private theorem overlap_support_eq {Γ₀ : Symbols (Coord ι)} {p₀ : Coord ι}
    {g₀ : ShortExponential (christoffelAcceleration Γ₀) p₀} {V₀ Q₀}
    (z : SupportedChord g₀ V₀ Q₀) {w : Coord ι × Coord ι}
    (R : ParallelFrame (fun t => Γ₀ (g₀.path w t).1 (g₀.path w t).2))
    {a u v : ℝ} (ha : a ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    (hback : EqOn (affinePhase (g₀.path z.phase) 1 u) (affinePhase (g₀.path w) a v) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) (d : Coord ι) :
    z.terminalSupport (z.frame.P 1 (z.frame.Q (1 + (u - 1) * t) d)) =
      z.terminalSupport (R.P a (R.Q (a + (v - a) * t) d)) := by
  let phase := affinePhase (g₀.path z.phase) 1 u
  let C (t : ℝ) := Γ₀ (phase t).1 (phase t).2
  let P₁ : ParallelFrame C := z.frame.reanchor (affine_mapsTo_Icc ⟨zero_le_one, le_rfl⟩ hu)
    (fun t _ => by dsimp [C, phase, affinePhase]; rw [map_smul])
  let P₂ : ParallelFrame C := R.reanchor (affine_mapsTo_Icc ha hv)
    (fun t ht => by
      change Γ₀ ((affinePhase (g₀.path z.phase) 1 u) t).1
          ((affinePhase (g₀.path z.phase) 1 u) t).2 = _
      rw [hback ht]
      dsimp [affinePhase]
      rw [map_smul])
  exact congrArg (fun L : End (Coord ι) => z.terminalSupport (L d)) (P₁.eq_at P₂ ht).2

/-- Data from the older chord that certify genuine overlap and continuation
to an endpoint. Orientation is encoded by the chosen endpoint. -/
def OlderChordAdvance {Γ₀ : Symbols (Coord ι)} {p₀ : Coord ι}
    {g₀ : ShortExponential (christoffelAcceleration Γ₀) p₀} {V₀ Q₀}
    (z : SupportedChord g₀ V₀ Q₀) (w : Coord ι × Coord ι) (a : ℝ) : Prop :=
  ∃ (next : SupportedChord g₀ V₀ Q₀) (b : ℝ),
    (b = 0 ∨ b = 1) ∧ next.tip = (g₀.path w b).1 ∧ z.Continues next ∧
    next.phase = affinePhase (g₀.path w) a b 0 ∧
    EqOn (g₀.path next.phase) (affinePhase (g₀.path w) a b) (Icc 0 1) ∧
    ∃ u ∈ Ioo 0 (1 : ℝ), ∃ v ∈ Ioo 0 (1 : ℝ),
      (a < b ∧ v < a ∨ b < a ∧ a < v) ∧
      EqOn (affinePhase (g₀.path z.phase) 1 u) (affinePhase (g₀.path w) a v) (Icc 0 1) ∧
      ∃ R : ParallelFrame (fun t => Γ₀ (g₀.path w t).1 (g₀.path w t).2),
        (∀ t ∈ Ioo 0 (1 : ℝ), ∀ d ∈ tangentCone Q₀ (g₀.path w t).1,
          0 ≤ z.terminalSupport (R.P a (R.Q t d))) ∧
        ∀ t ∈ Icc 0 (1 : ℝ), ∀ d,
          z.terminalSupport (z.frame.P 1 (z.frame.Q (1 + (u - 1) * t) d)) =
            z.terminalSupport (R.P a (R.Q (a + (v - a) * t) d))

omit [DecidableEq ι] in
private theorem advance_of_overlap {Γ₀ : Symbols (Coord ι)} {p₀ : Coord ι}
    {g₀ : ShortExponential (christoffelAcceleration Γ₀) p₀}
    {V₀ Q₀} (z : SupportedChord g₀ V₀ Q₀) {w : Coord ι × Coord ι} {a : ℝ}
    (ha : a ∈ Ioo 0 1)
    (hwQ : ∀ t ∈ Icc 0 (1 : ℝ), (g₀.path w t).1 ∈ Q₀)
    (hmatch : (g₀.path w a).1 = z.tip)
    (hnear : ∀ b ∈ Icc 0 (1 : ℝ), affinePhase (g₀.path w) a b 0 ∈ V₀)
    (haff : ∀ b ∈ Icc 0 (1 : ℝ),
      EqOn (g₀.path (affinePhase (g₀.path w) a b 0)) (affinePhase (g₀.path w) a b) (Icc 0 1))
    (hmoving : ∀ b ∈ Icc 0 (1 : ℝ), (g₀.path w b).2 ≠ 0)
    (R : ParallelFrame (fun t => Γ₀ (g₀.path w t).1 (g₀.path w t).2))
    (hR : ∀ t ∈ Ioo 0 (1 : ℝ), ∀ v ∈ tangentCone Q₀ (g₀.path w t).1,
      0 ≤ z.terminalSupport (R.P a (R.Q t v)))
    {U T : Coord ι} {s r δ e : ℝ} (hs : 0 < s) (hr : 0 < r) (hδ : 0 < δ)
    (hzv : (g₀.path z.phase 1).2 = s • U) (hwv : (g₀.path w a).2 = r • T)
    (he : e = 1 ∨ e = -1) (heT : e • T = U)
    (hu : 1 - r * δ ∈ Ioo 0 1) (hv : a - e * s * δ ∈ Ioo 0 1)
    (hback : EqOn (affinePhase (g₀.path z.phase) 1 (1 - r * δ))
      (affinePhase (g₀.path w) a (a - e * s * δ)) (Icc 0 1)) :
    OlderChordAdvance z w a := by
  let b := if e = 1 then (1 : ℝ) else 0
  let l := b - a
  let τ (t : ℝ) := a + l * t
  let f := g₀.path w
  let w' := affinePhase f a b 0
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hb : b = 0 ∨ b = 1 := by by_cases heq : e = 1 <;> simp [b, heq]
  have hb' : b ∈ Icc 0 1 := hb.elim (fun h => h ▸ h0) (fun h => h ▸ h1)
  have ha' := Ioo_subset_Icc_self ha
  have hp : 0 < l * e := by
    rcases he with h | h
    · have ha₁ := ha.2
      norm_num [l, b, h]
      linarith
    · have ha₀ := ha.1
      norm_num [l, b, h]
      exact ha₀
  have hτo : MapsTo τ (Ioo 0 1) (Ioo 0 1) := by
    intro t ht
    have h₁ := mul_pos (sub_pos.mpr ht.2) ha.1
    have h₂ := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ha.2)
    have h₃ := mul_nonneg ht.1.le hb'.1
    have h₄ := mul_nonneg ht.1.le (sub_nonneg.mpr hb'.2)
    have heq : τ t = (1 - t) * a + t * b := by dsimp [τ, l]; ring
    rw [heq]
    exact ⟨by linarith, by nlinarith⟩
  have hτ : MapsTo τ (Icc 0 1) (Icc 0 1) := affine_mapsTo_Icc ha' hb'
  have hτ0 : τ 0 = a := by simp [τ]
  have hτ1 : τ 1 = b := by dsimp [τ, l]; ring
  have hphase := haff b hb'
  have hf1 (t : ℝ) (ht : t ∈ Icc 0 1) : (g₀.path w' t).1 = (f (τ t)).1 := by
    change (g₀.path w' t).1 = (affinePhase f a b t).1
    rw [hphase ht]
  have hf2 (t : ℝ) (ht : t ∈ Icc 0 1) : (g₀.path w' t).2 = l • (f (τ t)).2 := by
    change (g₀.path w' t).2 = (affinePhase f a b t).2
    rw [hphase ht]
  let R' : ParallelFrame (fun t => Γ₀ (g₀.path w' t).1 (g₀.path w' t).2) :=
    R.reanchor hτ (fun t ht => by rw [hf1 t ht, hf2 t ht, map_smul])
  let L' := z.terminalSupport.comp (R'.Q 1)
  have hAgree (v : Coord ι) : L' (R'.P 1 v) = z.terminalSupport v := by
    simp only [L', ContinuousLinearMap.comp_apply, R'.QP _ h1]
  have hnextQ (t : ℝ) (ht : t ∈ Icc 0 1) : (g₀.path w' t).1 ∈ Q₀ := by
    rw [hf1 t ht]
    exact hwQ _ (hτ ht)
  have hnextMoving : (g₀.path w' 1).2 ≠ 0 := by
    rw [hf2 _ h1, hτ1]
    exact smul_ne_zero (left_ne_zero_of_mul (ne_of_gt hp)) (hmoving b hb')
  let next : SupportedChord g₀ V₀ Q₀ :=
    ⟨w', hnear _ hb', hnextQ, hnextMoving, R', L', fun t ht v hvt => by
      rw [hAgree]
      change 0 ≤ z.terminalSupport (R.P a (R.Q (τ t) v))
      apply hR _ (hτo ht)
      rwa [hf1 t (Ioo_subset_Icc_self ht)] at hvt⟩
  have hOrient : T = e • U := by
    rcases he with h | h
    · simpa only [h, one_smul] using heT
    · rw [h, neg_one_smul] at heT ⊢
      rw [← heT, neg_neg]
  have hcont : z.Continues next := by
    refine ⟨by change (g₀.path w' 0).1 = z.tip; rw [hf1 _ h0, hτ0]; exact hmatch,
      ⟨l * e * r / s, div_pos (mul_pos hp hr) hs, ?_⟩, hAgree⟩
    change (g₀.path w' 0).2 = _
    rw [hf2 _ h0, hτ0, hwv, hzv, hOrient, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hs.ne']
    ring
  refine ⟨next, b, hb, ?_, hcont, rfl, hphase,
    1 - r * δ, hu, a - e * s * δ, hv, ?_, hback, R, hR,
    fun t ht d => overlap_support_eq z R ha' (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)
      hback ht d⟩
  · change (g₀.path w' 1).1 = _
    rw [hf1 _ h1, hτ1]
  · have hpos := mul_pos hs hδ
    rcases he with h | h
    · left
      have ha₁ := ha.2
      simp only [b, h, if_pos rfl, one_mul]
      exact ⟨ha₁, sub_lt_self _ hpos⟩
    · right
      have ha₀ := ha.1
      have hneg : (-1 : ℝ) * s * δ < 0 := by nlinarith only [hpos]
      exact ⟨by norm_num [b, h]; exact ha₀, by rw [h]; linarith only [hneg]⟩

/-- On sufficiently short actual coordinate chords, the strict
small-Weyl margin gives a supported continuation to one of the older
chord's endpoints, with a common backward phase path. -/
theorem short_small_weyl_join
    {G : Coord ι → Matrix ι ι ℝ} {p₀ : Coord ι}
    (g₀ : ShortExponential (christoffelAcceleration (metricChristoffel G)) p₀)
    (hΓ : ContDiffAt ℝ 2 (metricChristoffel G) p₀)
    (hsym : ∀ᶠ x in 𝓝 p₀, ∀ u v, metricChristoffel G x u v = metricChristoffel G x v u) :
    ∃ V ∈ 𝓝 (p₀, (0 : Coord ι)), ∃ W ∈ 𝓝 (p₀, (0 : Coord ι)),
      ∀ Q : Set (Coord ι),
        (∀ ab ∈ g₀.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g₀.segment ab t ∈ Q) →
        ∀ z : SupportedChord g₀ V Q,
          (G z.tip).PosDef →
          StrictMargin G z.tip (g₀.path z.phase 1).2 z.terminalSupport →
          ∀ w ∈ W, ∀ a ∈ Ioo 0 (1 : ℝ),
            (∀ t ∈ Icc 0 (1 : ℝ), (g₀.path w t).1 ∈ Q) →
            (g₀.path w a).1 = z.tip →
            (g₀.path w 0).1 ≠ (g₀.path w 1).1 →
            OlderChordAdvance z w a := by
  obtain ⟨V₀, hV₀, hjoin⟩ := short_chord_join_data g₀ hΓ hsym
  let V := V₀ ∩ g₀.source
  have hV : V ∈ 𝓝 (p₀, (0 : Coord ι)) := inter_mem hV₀ (g₀.source_open.mem_nhds g₀.rest_mem)
  have hquad (x v : Coord ι) (a : ℝ) :
      christoffelAcceleration (metricChristoffel G) (x, a • v) =
        a ^ 2 • christoffelAcceleration (metricChristoffel G) (x, v) := by
    simp only [christoffelAcceleration, map_smul, ContinuousLinearMap.smul_apply,
      smul_smul, ← smul_neg, pow_two]
  have haff := short_geodesic_affine_data g₀ hquad
    ((christoffel_spray_contDiffAt hΓ).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  obtain ⟨W, hW, hwData⟩ := Filter.eventually_iff_exists_mem.mp
    (haff.and ((affine_starts_near g₀ hV).and (show ∀ᶠ w in 𝓝 _ , w ∈ V₀ from hV₀)))
  refine ⟨V, hV, W, hW, ?_⟩
  intro Q hQ z hp hMargin w hw a ha hwQ hmatch hneq
  obtain ⟨⟨_, haffw⟩, hnearw, hwV⟩ := hwData w hw
  have hstarts (i : ℝ) (hi : i ∈ Icc 0 1) (j : ℝ) (hj : j ∈ Icc 0 1) :
      affinePhase (g₀.path w) i j 0 ∈ g₀.source := (hnearw i hi j hj).2
  have heq (i : ℝ) (hi : i ∈ Icc 0 1) (j : ℝ) (hj : j ∈ Icc 0 1) :
      EqOn (g₀.path (affinePhase (g₀.path w) i j 0)) (affinePhase (g₀.path w) i j) (Icc 0 1) :=
    (haffw i hi j hj).2.2
  have hmoving (t : ℝ) (ht : t ∈ Icc 0 1) : (g₀.path w t).2 ≠ 0 :=
    velocity_nonzero hstarts heq hneq ht
  obtain ⟨P, hP⟩ := hjoin z.phase z.near.1 Q hQ z.inside
  obtain ⟨ν, U, s, c, M, e, _, hs, hc, hU, hν, hzv, hL, hWB, hgap⟩ := hMargin
  obtain ⟨r, T, hr, hT, hwv⟩ := unit_direction hp (hmoving a (Ioo_subset_Icc_self ha))
  let L := metricPairing G z.tip ν
  have h0 : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hsupp (v : Coord ι) (hv : v ∈ tangentCone Q (g₀.path z.phase (1 / 2)).1) :
      0 ≤ L (P.P 1 (P.Q (1 / 2) v)) := by
    have hh := z.inward _ h0 _ hv
    rw [← (P.eq_at z.frame h1).1, ← (P.eq_at z.frame (Ioo_subset_Icc_self h0)).2,
      hL, ContinuousLinearMap.smul_apply, smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right hh hc
  obtain ⟨hνU, hνT, hzero, hsign, ⟨R, hR⟩, hOverlap⟩ :=
    hP w hwV a ha hwQ hmatch L U T s r hs hr hzv hwv hsupp
  have hSigned : 0 ≤ L (curvatureOperator (metricChristoffel G) z.tip T (-U)) := by
    simpa only [hmatch] using hsign
  have hcol := collinear_of_coordinate_small_weyl hp e hU hT hν hνU hνT hWB hgap hzero hSigned
  obtain ⟨δ, hδ, o, ho, hoT, hu, hv, _, hback⟩ := hOverlap hcol
  apply advance_of_overlap z ha hwQ hmatch (hnearw a (Ioo_subset_Icc_self ha))
    (heq a (Ioo_subset_Icc_self ha)) hmoving R _ hs hr hδ hzv hwv ho hoT hu hv hback
  intro t ht v hvt
  rw [hL, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg hc.le (hR t ht v hvt)

/-- The interpolation API for finite-stage descent on a small
coordinate set. The caller supplies the family of eligible arrivals,
its margin, and preservation of eligibility on a supported advance. -/
theorem small_weyl_canContinue
    {G : Coord ι → Matrix ι ι ℝ} {p₀ : Coord ι}
    (g₀ : ShortExponential (christoffelAcceleration (metricChristoffel G)) p₀)
    (hΓ : ContDiffAt ℝ 2 (metricChristoffel G) p₀)
    (hsym : ∀ᶠ x in 𝓝 p₀, ∀ u v, metricChristoffel G x u v = metricChristoffel G x v u) :
    ∃ V ∈ 𝓝 (p₀, (0 : Coord ι)), ∃ O ∈ 𝓝 p₀, ∀ Q ⊆ O,
      (∀ x ∈ Q, (G x).PosDef) →
      (∀ ab ∈ g₀.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
        ∀ t ∈ Icc 0 (1 : ℝ), g₀.segment ab t ∈ Q) →
      ∃ interp : Q → Q → I → Q,
        (∀ a b t, (interp a b t : Coord ι) = g₀.segment (a, b) t) ∧
        (∀ a b, interp a b 0 = a) ∧ (∀ a b, interp a b 1 = b) ∧
        let tip := fun z : SupportedChord g₀ V Q => (⟨z.tip, z.inside 1 ⟨zero_le_one, le_rfl⟩⟩ : Q)
        ∀ (generators : Set Q) (eligible : SupportedChord g₀ V Q → Prop),
          (∀ z, eligible z → tip z ∈ HullStageDescent.hull interp generators →
            StrictMargin G z.tip (g₀.path z.phase 1).2 z.terminalSupport) →
          (∀ z next, eligible z → z.Continues next →
            tip next ∈ HullStageDescent.hull interp generators → eligible next) →
          HullStageDescent.CanContinue interp generators tip
            (fun z => eligible z ∧ tip z ∈ HullStageDescent.hull interp generators)
            (fun z next => z = next ∨ z.Continues next) := by
  obtain ⟨V, hV, W, hW, hjoin⟩ := short_small_weyl_join g₀ hΓ hsym
  have hrest : g₀.endpointChart.symm (p₀, p₀) = (p₀, 0) := by
    have h := g₀.endpointChart.left_inv g₀.endpointChart_rest_mem
    rwa [g₀.endpointChart_apply, g₀.endpoint_at_rest] at h
  have hc := (g₀.endpointChart.continuousAt_symm g₀.endpointChart_base_mem).tendsto
  rw [hrest] at hc
  have hab : ∀ᶠ ab : Coord ι × Coord ι in 𝓝 (p₀, p₀),
      ab ∈ g₀.segmentDomain ∧ g₀.endpointChart.symm ab ∈ W :=
    (show ∀ᶠ ab in 𝓝 (p₀, p₀), ab ∈ g₀.segmentDomain from
      g₀.segmentDomain_open.mem_nhds g₀.segmentDomain_base).and (hc.eventually hW)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hab
  refine ⟨V, hV, ball p₀ ρ, ball_mem_nhds _ hρ, ?_⟩
  intro Q hQO hpos hQseg
  have hnear (a b : Q) : (a.1, b.1) ∈ g₀.segmentDomain ∧ g₀.endpointChart.symm (a, b) ∈ W := by
    apply hball
    change dist (a.1, b.1) (p₀, p₀) < ρ
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hQO a.2, hQO b.2⟩
  let interp (a b : Q) (t : I) : Q :=
    ⟨g₀.segment (a,b) t, hQseg _ (hnear a b).1 a.2 b.2 t t.2⟩
  have hzero (a b : Q) : interp a b 0 = a := Subtype.ext (g₀.segment_zero (hnear a b).1)
  have hone (a b : Q) : interp a b 1 = b := Subtype.ext (g₀.segment_one (hnear a b).1)
  refine ⟨interp, fun _ _ _ => rfl, hzero, hone, ?_⟩
  dsimp only
  intro generators eligible hmargin hpreserve z hz a ha b hb t ht₀ ht₁ htip
  by_cases he : a = b
  · have hh : interp a b t = a := by
      subst b
      exact Subtype.ext (g₀.segment_constant (hnear a a).1 t.2)
    exact ⟨z, Or.inl rfl, hz, Or.inl (htip.symm.trans hh)⟩
  · let w := g₀.endpointChart.symm (a, b)
    have hwQ (u : ℝ) (hu : u ∈ Icc 0 1) : (g₀.path w u).1 ∈ Q :=
      hQseg _ (hnear a b).1 a.2 b.2 u hu
    have hw0 : (g₀.path w 0).1 = a.1 := g₀.segment_zero (hnear a b).1
    have hw1 : (g₀.path w 1).1 = b.1 := g₀.segment_one (hnear a b).1
    have hneq : (g₀.path w 0).1 ≠ (g₀.path w 1).1 := by
      rw [hw0, hw1]
      exact fun h => he (Subtype.ext h)
    have hmatch : (g₀.path w t).1 = z.tip := congrArg Subtype.val htip
    obtain ⟨next, u, hu, hnext, hcont, _, _, _⟩ := hjoin Q hQseg z
      (hpos _ (z.inside _ ⟨zero_le_one, le_rfl⟩)) (hmargin z hz.1 hz.2)
      w (hnear a b).2 t ⟨ht₀, ht₁⟩ hwQ hmatch hneq
    have hend : (⟨next.tip, next.inside 1 ⟨zero_le_one, le_rfl⟩⟩ : Q) = a ∨
        (⟨next.tip, next.inside 1 ⟨zero_le_one, le_rfl⟩⟩ : Q) = b := by
      rcases hu with h | h
      · exact Or.inl (Subtype.ext (hnext.trans (h.symm ▸ hw0)))
      · exact Or.inr (Subtype.ext (hnext.trans (h.symm ▸ hw1)))
    have hmem : (⟨next.tip, next.inside 1 ⟨zero_le_one, le_rfl⟩⟩ : Q) ∈
        HullStageDescent.hull interp generators :=
      hend.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
    exact ⟨next, Or.inr hcont, ⟨hpreserve z next hz.1 hcont hmem, hmem⟩, hend⟩

end KKM.SmallWeylJoin

#print axioms KKM.SmallWeylJoin.short_small_weyl_join

#print axioms KKM.SmallWeylJoin.small_weyl_canContinue
