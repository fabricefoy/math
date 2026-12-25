import NoConjugatePoints
import CubicHullCurvatureOverlap

/-! Compatibility of endpoint variations in overlapping Riemannian charts. -/

open Filter Set
open scoped Topology ContDiff

namespace KKM.JacobiChartChange

open ContinuousLinearMap CovariantJacobi GaussLemma ManifoldLength

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M]

/-- The change of coordinates for a position and its ordinary velocity. -/
noncomputable def phaseChange (q : E → E) (z : E × E) : E × E :=
  (q z.1, fderiv ℝ q z.1 z.2)

/-- The mixed term in the variation of the velocity is the Hessian of the
coordinate change. -/
theorem phaseChange_derivative {q : E → E} {z w : E × E} (hq : ContDiffAt ℝ 2 q z.1) :
    fderiv ℝ (phaseChange q) z w =
      (fderiv ℝ q z.1 w.1,
        fderiv ℝ (fderiv ℝ q) z.1 w.1 z.2 + fderiv ℝ q z.1 w.2) := by
  have hq' := (hq.differentiableAt (by norm_num)).hasFDerivAt
  have hJ := ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have h1 := hq'.comp z (fst ℝ E E).hasFDerivAt
  have h2 := (hJ.comp z (fst ℝ E E).hasFDerivAt).clm_apply
    (snd ℝ E E).hasFDerivAt
  have h := congrArg (fun L : (E × E) →L[ℝ] E × E => L w) (h1.prodMk h2).fderiv
  simpa [phaseChange, add_comm] using h

theorem phaseChange_differentiableAt {q : E → E} {z : E × E} (hq : ContDiffAt ℝ 2 q z.1) :
    DifferentiableAt ℝ (phaseChange q) z := by
  have hq' := (hq.differentiableAt (by norm_num)).hasFDerivAt
  have hJ := ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  exact (((hq'.comp z (fst ℝ E E).hasFDerivAt).prodMk
    ((hJ.comp z (fst ℝ E E).hasFDerivAt).clm_apply
      (snd ℝ E E).hasFDerivAt))).differentiableAt

/-- Differentiating the actual phase transition carries the position variation
and its covariant velocity by the same tangent map. -/
theorem covariant_phase_overlap (A : MetricAtlas ι E M) {i j : ι} {z : E × E}
    (hx : z.1 ∈ (A.chart i).target) (hy : (A.chart i).symm z.1 ∈ (A.chart j).source)
    (w : E × E) :
    let q : E → E := A.chart j ∘ (A.chart i).symm
    let J := fderiv ℝ q z.1
    let w' := fderiv ℝ (phaseChange q) z w
    (w'.1, w'.2 + (A.metric j).Γ (phaseChange q z).1 (phaseChange q z).2 w'.1) =
      (J w.1, J (w.2 + (A.metric i).Γ z.1 z.2 w.1)) := by
  dsimp only
  let q : E → E := A.chart j ∘ (A.chart i).symm
  let J := fderiv ℝ q z.1
  have hq : ContDiffAt ℝ 2 q z.1 := A.smooth i j z.1 hx hy
  have hx' : z.1 ∈ (A.metric i).domain := A.domain i ▸ hx
  rw [phaseChange_derivative hq]
  change (J w.1, (fderiv ℝ (fderiv ℝ q) z.1 w.1 z.2 + J w.2) +
      (A.metric j).Γ (q z.1) (J z.2) (J w.1)) =
        (J w.1, J (w.2 + (A.metric i).Γ z.1 z.2 w.1))
  have hh := connection_overlap (A := A) hx hy z.2 w.1
  change fderiv ℝ (fderiv ℝ q) z.1 z.2 w.1 +
    (A.metric j).Γ (q z.1) (J z.2) (J w.1) =
      J ((A.metric i).Γ z.1 z.2 w.1) at hh
  rw [← (hq.isSymmSndFDerivAt (by simp)).eq w.1 z.2] at hh
  rw [map_add, add_comm (fderiv ℝ (fderiv ℝ q) z.1 w.1 z.2), add_assoc, hh]

/-- The matching equation applies to derivatives of families of phases, by
the chain rule, including when the families only agree near the parameter. -/
theorem covariant_variation_overlap (A : MetricAtlas ι E M) {i j : ι}
    {a b : E → E × E} {v : E} {Da Db : E →L[ℝ] E × E}
    (hx : (a v).1 ∈ (A.chart i).target)
    (hy : (A.chart i).symm (a v).1 ∈ (A.chart j).source)
    (ha : HasFDerivAt a Da v) (hb : HasFDerivAt b Db v)
    (he : b =ᶠ[𝓝 v] phaseChange (A.chart j ∘ (A.chart i).symm) ∘ a) (w : E) :
    let J := fderiv ℝ (A.chart j ∘ (A.chart i).symm) (a v).1
    ((Db w).1, (Db w).2 + (A.metric j).Γ (b v).1 (b v).2 (Db w).1) =
      (J (Da w).1, J ((Da w).2 + (A.metric i).Γ (a v).1 (a v).2 (Da w).1)) := by
  let q : E → E := A.chart j ∘ (A.chart i).symm
  have hq : ContDiffAt ℝ 2 q (a v).1 := A.smooth i j (a v).1 hx hy
  have hD := ((phaseChange_differentiableAt hq).hasFDerivAt.comp v ha)
  have hDb := hb.unique (hD.congr_of_eventuallyEq he)
  rw [he.self_of_nhds, hDb]
  exact covariant_phase_overlap A hx hy (Da w)

/- The three scalar quantities used in the energy proof. The last is
the squared norm of the covariant velocity minus the curvature pairing. -/
structure Energy where
  squared : ℝ → ℝ
  mixed : ℝ → ℝ
  second : ℝ → ℝ

structure Energy.ValidOn (e : Energy) (S : Set ℝ) : Prop where
  squared_deriv : ∀ t ∈ S, HasDerivWithinAt e.squared (2 * e.mixed t) S t
  mixed_deriv : ∀ t ∈ S, HasDerivWithinAt e.mixed (e.second t) S t
  squared_nonneg : ∀ t ∈ S, 0 ≤ e.squared t
  second_nonneg : ∀ t ∈ S, 0 ≤ e.second t
  cauchy : ∀ t ∈ S, e.mixed t ^ 2 ≤ e.squared t * e.second t

open NoConjugatePoints

theorem Energy.ValidOn.convex_norm {e : Energy} {S : Set ℝ}
    (h : e.ValidOn S) (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun t => Real.sqrt (e.squared t)) :=
  norm_convex_of_energy hS h.squared_deriv h.mixed_deriv h.squared_nonneg h.second_nonneg h.cauchy

noncomputable def chartEnergy (m : MetricConnection E) (γ Y : ℝ → E × E) : Energy where
  squared t := m.g (γ t).1 (Y t).1 (Y t).1
  mixed t := m.g (γ t).1 (Y t).1 (Y t).2
  second t := m.g (γ t).1 (Y t).2 (Y t).2 -
      m.g (γ t).1 (curvature m.Γ (γ t).1 (γ t).2 (Y t).1) (Y t).1

open ShortGeodesicChart

theorem chartEnergy_valid {m : MetricConnection E} {S : Set ℝ} {γ Y : ℝ → E × E}
    (hγ : ∀ t ∈ S, HasDerivWithinAt γ (spray (christoffelAcceleration m.Γ) (γ t)) S t)
    (hdom : ∀ t ∈ S, (γ t).1 ∈ m.domain)
    (hpositive : ∀ t ∈ S, ∀ w : E, 0 ≤ m.g (γ t).1 w w)
    (hsec : ∀ t ∈ S, ∀ w : E, m.g (γ t).1 (curvature m.Γ (γ t).1 (γ t).2 w) w ≤ 0)
    (hY : IsCovariantJacobiOn S m.Γ γ Y) : (chartEnergy m γ Y).ValidOn S := by
  refine ⟨fun t ht => (energy_derivatives m hγ hdom hY t ht).1, ?_,
    fun t ht => hpositive t ht _, ?_, ?_⟩
  · intro t ht
    convert (energy_derivatives m hγ hdom hY t ht).2.div_const 2 using 1
    · funext s
      change _ = 2 * (chartEnergy m γ Y).mixed s / 2
      ring
    · simp only [chartEnergy]
      ring
  · intro t ht
    exact sub_nonneg.mpr ((hsec t ht _).trans (hpositive t ht _))
  · intro t ht
    refine (pairing_sq_le _ (m.symmetric _ (hdom t ht)) (hpositive t ht) _ _).trans ?_
    exact mul_le_mul_of_nonneg_left ((le_sub_self_iff _).mpr (hsec t ht _)) (hpositive t ht _)

/-- The energy, mixed pairing and derivative of the mixed pairing are
intrinsic at a chart switch, including when the Jacobi field vanishes. -/
theorem chartEnergy_overlap (A : MetricAtlas ι E M) {i j : ι}
    {γ γ' Y Y' : ℝ → E × E} {t : ℝ}
    (hx : (γ t).1 ∈ (A.chart i).target)
    (hy : (A.chart i).symm (γ t).1 ∈ (A.chart j).source)
    (hq : ContDiffAt ℝ 3 (A.chart j ∘ (A.chart i).symm) (γ t).1)
    (hΓ : DifferentiableAt ℝ (A.metric i).Γ (γ t).1)
    (hΛ : DifferentiableAt ℝ (A.metric j).Γ (γ' t).1)
    (hγ : γ' t = phaseChange (A.chart j ∘ (A.chart i).symm) (γ t))
    (hY : let J := fderiv ℝ (A.chart j ∘ (A.chart i).symm) (γ t).1
      Y' t = (J (Y t).1, J (Y t).2)) :
    let e := chartEnergy (A.metric i) γ Y
    let e' := chartEnergy (A.metric j) γ' Y'
    e.squared t = e'.squared t ∧ e.mixed t = e'.mixed t ∧ e.second t = e'.second t := by
  let q : E → E := A.chart j ∘ (A.chart i).symm
  let J := fderiv ℝ q (γ t).1
  change Y' t = (J (Y t).1, J (Y t).2) at hY
  have hΛ' : DifferentiableAt ℝ (A.metric j).Γ (q (γ t).1) := by
    rw [hγ] at hΛ
    exact hΛ
  have hR := CubicHullCurvatureOverlap.riemann_overlap A hx hy hq hΓ hΛ'
    (Y t).1 (γ t).2 (γ t).2
  change curvature (A.metric j).Γ (q (γ t).1) (J (γ t).2) (J (Y t).1) =
    J (curvature (A.metric i).Γ (γ t).1 (γ t).2 (Y t).1) at hR
  constructor
  · simpa only [chartEnergy, hγ, hY] using
      (A.overlap i j _ hx hy (Y t).1 (Y t).1).symm
  constructor
  · simpa only [chartEnergy, hγ, hY] using
      (A.overlap i j _ hx hy (Y t).1 (Y t).2).symm
  · simp only [chartEnergy, hγ, hY]
    change _ = (A.metric j).g (q (γ t).1) (J (Y t).2) (J (Y t).2) -
      (A.metric j).g (q (γ t).1)
        (curvature (A.metric j).Γ (q (γ t).1) (J (γ t).2) (J (Y t).1)) (J (Y t).1)
    rw [hR]
    exact congrArg₂ (· - ·) (A.overlap i j _ hx hy (Y t).2 (Y t).2).symm
      (A.overlap i j _ hx hy (curvature (A.metric i).Γ (γ t).1 (γ t).2 (Y t).1) (Y t).1).symm

/-- Join two scalar energies with their values matched at the common time. -/
noncomputable def Energy.append (e e' : Energy) (c : ℝ) : Energy where
  squared t := if t ≤ c then e.squared t else e'.squared t
  mixed t := if t ≤ c then e.mixed t else e'.mixed t
  second t := if t ≤ c then e.second t else e'.second t

private theorem append_derivative {f g : ℝ → ℝ} {a c b t df : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (ht : t ∈ Icc a b)
    (he : f c = g c)
    (hl : t ≤ c → HasDerivWithinAt f df (Icc a c) t)
    (hr : c ≤ t → HasDerivWithinAt g df (Icc c b) t) :
    HasDerivWithinAt (fun x => if x ≤ c then f x else g x) df (Icc a b) t := by
  have hleft (h : t ∈ Icc a c) : HasDerivWithinAt
      (fun x => if x ≤ c then f x else g x) df (Icc a c) t :=
    (hl h.2).congr (fun x hx => if_pos hx.2) (if_pos h.2)
  have hright (h : t ∈ Icc c b) : HasDerivWithinAt
      (fun x => if x ≤ c then f x else g x) df (Icc c b) t := by
    have hh (x : ℝ) (hx : x ∈ Icc c b) : (if x ≤ c then f x else g x) = g x := by
      rcases hx.1.eq_or_lt with h | h
      · simpa only [← h, le_rfl, if_true] using he
      · exact if_neg (not_le_of_gt h)
    exact (hr h.1).congr hh (hh _ h)
  rcases lt_trichotomy t c with h | rfl | h
  · apply (hleft ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h)] with x hx hc'
    exact ⟨hx.1, hc'.le⟩
  · simpa only [Icc_union_Icc_eq_Icc hac hcb] using
      (hleft ⟨hac, le_rfl⟩).union (hright ⟨le_rfl, hcb⟩)
  · apply (hright ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h)] with x hx hc'
    exact ⟨hc'.le, hx.2⟩

theorem Energy.ValidOn.append {e e' : Energy} {a c b : ℝ}
    (h : e.ValidOn (Icc a c)) (h' : e'.ValidOn (Icc c b))
    (hac : a ≤ c) (hcb : c ≤ b)
    (hf : e.squared c = e'.squared c) (hg : e.mixed c = e'.mixed c)
    (hd : e.second c = e'.second c) : (e.append e' c).ValidOn (Icc a b) := by
  constructor
  · intro t ht
    apply append_derivative hac hcb ht hf
    · intro ht'
      simpa [Energy.append, ht'] using h.squared_deriv t ⟨ht.1, ht'⟩
    · intro ht'
      rcases ht'.eq_or_lt with he | he
      · subst t
        simpa [Energy.append, hg] using h'.squared_deriv c ⟨le_rfl, hcb⟩
      · simpa [Energy.append, not_le_of_gt he] using h'.squared_deriv t ⟨ht', ht.2⟩
  · intro t ht
    apply append_derivative hac hcb ht hg
    · intro ht'
      simpa [Energy.append, ht'] using h.mixed_deriv t ⟨ht.1, ht'⟩
    · intro ht'
      rcases ht'.eq_or_lt with he | he
      · subst t
        simpa [Energy.append, hd] using h'.mixed_deriv c ⟨le_rfl, hcb⟩
      · simpa [Energy.append, not_le_of_gt he] using h'.mixed_deriv t ⟨ht', ht.2⟩
  · intro t ht
    by_cases htc : t ≤ c
    · simpa [Energy.append, htc] using h.squared_nonneg t ⟨ht.1, htc⟩
    · simpa [Energy.append, htc] using h'.squared_nonneg t ⟨(lt_of_not_ge htc).le, ht.2⟩
  · intro t ht
    by_cases htc : t ≤ c
    · simpa [Energy.append, htc] using h.second_nonneg t ⟨ht.1, htc⟩
    · simpa [Energy.append, htc] using h'.second_nonneg t ⟨(lt_of_not_ge htc).le, ht.2⟩
  · intro t ht
    by_cases htc : t ≤ c
    · simpa [Energy.append, htc] using h.cauchy t ⟨ht.1, htc⟩
    · simpa [Energy.append, htc] using h'.cauchy t ⟨(lt_of_not_ge htc).le, ht.2⟩

/-- Near the initial zero the slope of the norm is the initial covariant
speed, even if the norm itself is not differentiable from the left. -/
theorem chartEnergy_initialSlope {m : MetricConnection E} {γ Y : ℝ → E × E}
    {b : ℝ} (hb : 0 < b) (hdom : (γ 0).1 ∈ m.domain)
    (hγ : ContinuousWithinAt γ (Icc 0 b) 0)
    (hY : IsCovariantJacobiOn (Icc 0 b) m.Γ γ Y) (h0 : (Y 0).1 = 0)
    (hpositive : ∀ t ∈ Icc 0 b, ∀ w : E, 0 ≤ m.g (γ t).1 w w) :
    Tendsto (fun t => Real.sqrt ((chartEnergy m γ Y).squared t) / t) (𝓝[>] 0)
      (𝓝 (Real.sqrt (m.g (γ 0).1 (Y 0).2 (Y 0).2))) := by
  have hd : HasDerivWithinAt (fun t => (Y t).1) (Y 0).2 (Icc 0 b) 0 := by
    simpa only [h0, map_zero, sub_zero] using (hY 0 ⟨le_rfl, hb.le⟩).1
  have hset : Icc (0 : ℝ) b \ {0} = Ioc 0 b := by
    ext t
    simp only [mem_diff, mem_Icc, mem_singleton_iff, mem_Ioc]
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2⟩,
      fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩
  have hfilter : 𝓝[Icc (0 : ℝ) b \ {0}] 0 = 𝓝[>] 0 := by
    rw [hset, nhdsWithin_Ioc_eq_nhdsGT hb]
  let W (t : ℝ) := t⁻¹ • (Y t).1
  have hW : Tendsto W (𝓝[>] 0) (𝓝 (Y 0).2) := by
    rw [← hfilter]
    have he : W = slope (fun t => (Y t).1) 0 := funext fun t => by
      simp only [W, slope_def_module, h0, sub_zero]
    rw [he]
    exact hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hg : Tendsto (fun t => m.g (γ t).1) (𝓝[>] 0) (𝓝 (m.g (γ 0).1)) := by
    rw [← hfilter]
    have hc : ContinuousAt m.g (γ 0).1 :=
      HasFDerivAt.continuousAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
        (m.deriv _ hdom)
    exact hc.tendsto.comp (hγ.fst.tendsto.mono_left (nhdsWithin_mono 0 diff_subset))
  let F : (E →L[ℝ] E →L[ℝ] ℝ) × E → ℝ := fun a => Real.sqrt (a.1 a.2 a.2)
  have hF : Continuous F := Real.continuous_sqrt.comp
    ((continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd)
  apply (hF.tendsto _ |>.comp (hg.prodMk_nhds hW)).congr'
  rw [← hfilter]
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ∈ Ioc 0 b := hset ▸ ht
  have hn := hpositive t ⟨ht'.1.le, ht'.2⟩ (Y t).1
  change Real.sqrt (m.g (γ t).1 (W t) (W t)) = _
  simp only [W, map_smul, smul_apply, smul_eq_mul, chartEnergy]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr ht'.1.le), div_eq_inv_mul]

/-- A convex norm with a right slope at zero grows at least linearly
at that slope throughout the interval. -/
theorem Energy.ValidOn.lower {e : Energy} {b c : ℝ} (hb : 0 < b)
    (h : e.ValidOn (Icc 0 b)) (h0 : e.squared 0 = 0)
    (hlim : Tendsto (fun t => Real.sqrt (e.squared t) / t) (𝓝[>] 0) (𝓝 c))
    {t : ℝ} (ht : t ∈ Icc 0 b) : t * c ≤ Real.sqrt (e.squared t) := by
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    simp [h0]
  have hconv := h.convex_norm (convex_Icc ..)
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 t := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hp]
    exact self_mem_nhdsWithin
  have hh : c ≤ Real.sqrt (e.squared t) / t := by
    apply le_of_tendsto hlim
    filter_upwards [he] with s hs
    have hst : (1 - s / t) • (0 : ℝ) + (s / t) • t = s := by
      simp [div_mul_cancel₀ _ hp.ne']
    have hval := hconv.2 (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩) ht
      (sub_nonneg.mpr ((div_le_one hp).2 hs.2)) (div_nonneg hs.1.le hp.le)
      (sub_add_cancel 1 (s / t))
    rw [hst] at hval
    simp only [h0, Real.sqrt_zero, smul_eq_mul, mul_zero, zero_add] at hval
    apply (div_le_iff₀ hs.1).2
    simpa only [div_mul_eq_mul_div, mul_comm, mul_div_assoc] using hval
  simpa only [mul_comm] using (le_div_iff₀ hp).1 hh

/-- One chart piece of a differentiated geodesic family. All pieces use the
same affine time and the same parameter in the initial tangent space. -/
structure ChartVariation (A : MetricAtlas ι E M) (v : E) (a b : ℝ) where
  index : ι
  path : E → ℝ → E × E
  derivative : ℝ → (E →L[ℝ] E × E)
  in_chart : ∀ t ∈ Icc a b, (path v t).1 ∈ (A.chart index).target
  connection_diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (A.metric index).Γ (path v t).1
  follows : ∀ t ∈ Icc a b, HasDerivWithinAt (path v)
    (spray (christoffelAcceleration (A.metric index).Γ) (path v t)) (Icc a b) t
  derivative_at : ∀ t ∈ Icc a b, HasFDerivAt (fun u => path u t) (derivative t) v
  variational : ∀ t ∈ Icc a b, HasDerivWithinAt derivative
    ((fderiv ℝ (spray (christoffelAcceleration (A.metric index).Γ)) (path v t)).comp
      (derivative t)) (Icc a b) t
  nonpositive : ∀ t ∈ Icc a b, ∀ w : E,
    (A.metric index).g (path v t).1
      (curvature (A.metric index).Γ (path v t).1 (path v t).2 w) w ≤ 0

namespace ChartVariation

variable {A : MetricAtlas ι E M} {v : E} {a b c : ℝ}

def jacobi (P : ChartVariation A v a b) (w : E) : ℝ → E × E :=
  toCovariant (A.metric P.index).Γ (P.path v) (fun t => P.derivative t w)

noncomputable def energy (P : ChartVariation A v a b) (w : E) : Energy :=
  chartEnergy (A.metric P.index) (P.path v) (P.jacobi w)

theorem jacobi_on (P : ChartVariation A v a b) (w : E) :
    IsCovariantJacobiOn (Icc a b) (A.metric P.index).Γ (P.path v) (P.jacobi w) := by
  let m := A.metric P.index
  have hsym (t : ℝ) (ht : t ∈ Icc a b) :
      ∀ᶠ x in 𝓝 (P.path v t).1, ∀ u z, m.Γ x u z = m.Γ x z u := by
    filter_upwards [(A.chart P.index).open_target.mem_nhds (P.in_chart t ht)] with x hx
    exact m.torsion_free x (A.domain P.index ▸ hx)
  apply (phaseJacobi_iff_covariant_on P.follows P.connection_diff hsym _).mp
  intro t ht
  exact (ContinuousLinearMap.apply ℝ (E × E) w).hasFDerivAt.comp_hasDerivWithinAt t
    (P.variational t ht)

private theorem metric_nonneg (P : ChartVariation A v a b) (t : ℝ) (ht : t ∈ Icc a b) (w : E) :
    0 ≤ (A.metric P.index).g (P.path v t).1 w w := by
  by_cases h : w = 0
  · simp [h]
  · exact (A.positive P.index _ (P.in_chart t ht) _ h).le

theorem energy_valid (P : ChartVariation A v a b) (w : E) :
    (P.energy w).ValidOn (Icc a b) :=
  chartEnergy_valid P.follows (fun t ht => A.domain P.index ▸ P.in_chart t ht)
    P.metric_nonneg P.nonpositive (P.jacobi_on w)

/-- At the joining time the two phase families describe the same initial-data
variation in their respective charts. -/
structure Matches (P : ChartVariation A v a b) (Q : ChartVariation A v b c) : Prop where
  in_overlap : (A.chart P.index).symm (P.path v b).1 ∈ (A.chart Q.index).source
  smooth_overlap : ContDiffAt ℝ 3 (A.chart Q.index ∘ (A.chart P.index).symm) (P.path v b).1
  phases : (fun u => Q.path u b) =ᶠ[𝓝 v]
    phaseChange (A.chart Q.index ∘ (A.chart P.index).symm) ∘ (fun u => P.path u b)

theorem energy_matches (P : ChartVariation A v a b) (Q : ChartVariation A v b c)
    (hab : a ≤ b) (hbc : b ≤ c) (h : Matches P Q) (w : E) :
    (P.energy w).squared b = (Q.energy w).squared b ∧
    (P.energy w).mixed b = (Q.energy w).mixed b ∧
    (P.energy w).second b = (Q.energy w).second b := by
  have hP := P.in_chart b ⟨hab, le_rfl⟩
  have hQ := covariant_variation_overlap A hP h.in_overlap
    (P.derivative_at b ⟨hab, le_rfl⟩) (Q.derivative_at b ⟨le_rfl, hbc⟩) h.phases w
  exact chartEnergy_overlap A hP h.in_overlap h.smooth_overlap
    (P.connection_diff b ⟨hab, le_rfl⟩) (Q.connection_diff b ⟨le_rfl, hbc⟩)
    h.phases.self_of_nhds hQ

private theorem initial_jacobi {b : ℝ} (P : ChartVariation A v 0 b) (hb : 0 < b)
    {p : E} (hinit : (fun u => P.path u 0) =ᶠ[𝓝 v] (fun u => (p, u))) (w : E) :
    P.jacobi w 0 = (0, w) := by
  have hd : HasFDerivAt (fun u : E => (p, u)) (inr ℝ E E) v := by
    simpa only [inr] using (hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)
  have he := (P.derivative_at 0 ⟨le_rfl, hb.le⟩).unique (hd.congr_of_eventuallyEq hinit)
  simp [jacobi, toCovariant, he]

theorem initial_energy (P : ChartVariation A v a b) (ha : a = 0) (hb : 0 < b)
    {p : E} (hinit : (fun u => P.path u a) =ᶠ[𝓝 v] (fun u => (p, u))) (w : E) :
    (P.energy w).squared 0 = 0 ∧
    Tendsto (fun t => Real.sqrt ((P.energy w).squared t) / t) (𝓝[>] 0)
      (𝓝 (Real.sqrt ((A.metric P.index).g p w w))) := by
  subst a
  have h := initial_jacobi P hb hinit w
  have hp : (P.path v 0).1 = p := congrArg Prod.fst hinit.self_of_nhds
  constructor
  · simp [energy, chartEnergy, h]
  · have h0 : 0 ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
    have hd := chartEnergy_initialSlope hb (A.domain P.index ▸ P.in_chart 0 h0)
      (P.follows 0 h0).continuousWithinAt (P.jacobi_on w) (congrArg Prod.fst h)
      P.metric_nonneg
    simpa only [h, hp, energy] using hd

/-- The endpoint of two matching chart flows has the lower Jacobi bound in
the terminal metric. The join may be at any positive time before the end. -/
theorem two_chart_endpoint_lower {b c : ℝ}
    (P : ChartVariation A v 0 b) (Q : ChartVariation A v b c)
    (hb : 0 < b) (hc : b < c) (h : Matches P Q) {p : E}
    (hinit : (fun u => P.path u 0) =ᶠ[𝓝 v] (fun u => (p, u))) :
    let L := (fst ℝ E E).comp (Q.derivative c)
    HasFDerivAt (fun u => (Q.path u c).1) L v ∧
    ∀ w, c * Real.sqrt ((A.metric P.index).g p w w) ≤
      Real.sqrt ((A.metric Q.index).g (Q.path v c).1 (L w) (L w)) := by
  dsimp only
  refine ⟨(fst ℝ E E).hasFDerivAt.comp v (Q.derivative_at c ⟨hc.le, le_rfl⟩), ?_⟩
  intro w
  obtain ⟨hf, hg, hd⟩ := P.energy_matches Q hb.le hc.le h w
  have happ := (P.energy_valid w).append (Q.energy_valid w) hb.le hc.le hf hg hd
  obtain ⟨hzero, hslope⟩ := P.initial_energy rfl hb hinit w
  have hlim : Tendsto (fun t => Real.sqrt (((P.energy w).append (Q.energy w) b).squared t) / t)
      (𝓝[>] 0) (𝓝 (Real.sqrt ((A.metric P.index).g p w w))) := by
    apply hslope.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb)] with t ht
    simp [Energy.append, (mem_Iio.mp ht).le]
  have hbound := happ.lower (hb.trans hc) (by simpa [Energy.append, hb.le] using hzero)
    hlim (t := c) ⟨(hb.trans hc).le, le_rfl⟩
  simpa [Energy.append, not_le_of_gt hc, energy, chartEnergy, jacobi, toCovariant] using hbound

private theorem chain_energy {time : ℕ → ℝ} (hmesh : StrictMono time) (n : ℕ)
    (P : ∀ k : Fin (n + 1), ChartVariation A v (time k.val) (time (k.val + 1)))
    (hjoin : ∀ k : Fin n, (P k.castSucc).Matches (P k.succ)) (w : E) :
    ∃ e : Energy, e.ValidOn (Icc (time 0) (time (n + 1))) ∧
      EqOn e.squared ((P 0).energy w).squared (Icc (time 0) (time 1)) ∧
      e.squared (time (n + 1)) = ((P (Fin.last n)).energy w).squared (time (n + 1)) ∧
      e.mixed (time (n + 1)) = ((P (Fin.last n)).energy w).mixed (time (n + 1)) ∧
      e.second (time (n + 1)) = ((P (Fin.last n)).energy w).second (time (n + 1)) := by
  induction n with
  | zero =>
    exact ⟨(P 0).energy w, (P 0).energy_valid w, fun _ _ => rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let P' (k : Fin (n + 1)) := P k.castSucc
    have hjoin' (k : Fin n) : (P' k.castSucc).Matches (P' k.succ) :=
      hjoin k.castSucc
    obtain ⟨e, hvalid, hfirst, hf, hg, hd⟩ := ih P' hjoin'
    let Q := P (Fin.last (n + 1))
    have hab : time n ≤ time (n + 1) := hmesh.monotone (Nat.le_succ _)
    have hbc : time (n + 1) < time (n + 1 + 1) := hmesh (Nat.lt_succ_self _)
    have h0b : time 0 ≤ time (n + 1) := hmesh.monotone (Nat.zero_le _)
    obtain ⟨hf', hg', hd'⟩ :=
      (P' (Fin.last n)).energy_matches Q hab hbc.le (hjoin (Fin.last n)) w
    refine ⟨e.append (Q.energy w) (time (n + 1)),
      hvalid.append (Q.energy_valid w) h0b hbc.le
        (hf.trans hf') (hg.trans hg') (hd.trans hd'), ?_, ?_, ?_, ?_⟩
    · intro t ht
      have ht' := ht.2.trans (hmesh.monotone (Nat.succ_le_succ (Nat.zero_le n)))
      simpa only [Energy.append, if_pos ht'] using hfirst ht
    all_goals simp [Energy.append, not_le_of_gt hbc, Q]

/-- The lower bound on the actual endpoint derivative of a finite
chain of matching chart families, with each time interval of positive length. -/
theorem chart_chain_endpoint_lower {time : ℕ → ℝ} (hmesh : StrictMono time)
    (hstart : time 0 = 0) (n : ℕ)
    (P : ∀ k : Fin (n + 1), ChartVariation A v (time k.val) (time (k.val + 1)))
    (hjoin : ∀ k : Fin n, (P k.castSucc).Matches (P k.succ)) {p : E}
    (hinit : (fun u => (P 0).path u (time 0)) =ᶠ[𝓝 v] (fun u => (p, u))) :
    let Q := P (Fin.last n)
    let T := time (n + 1)
    let L := (fst ℝ E E).comp (Q.derivative T)
    HasFDerivAt (fun u => (Q.path u T).1) L v ∧
    ∀ w, T * Real.sqrt ((A.metric (P 0).index).g p w w) ≤
      Real.sqrt ((A.metric Q.index).g (Q.path v T).1 (L w) (L w)) := by
  dsimp only
  have hT : 0 < time (n + 1) := hstart ▸ hmesh (Nat.succ_pos _)
  have h1 : 0 < time 1 := hstart ▸ hmesh Nat.zero_lt_one
  have hend : time (n + 1) ∈ Icc (time n) (time (n + 1)) :=
    ⟨hmesh.monotone (Nat.le_succ _), le_rfl⟩
  refine ⟨(fst ℝ E E).hasFDerivAt.comp v ((P (Fin.last n)).derivative_at _ hend), ?_⟩
  intro w
  obtain ⟨e, he, hfirst, hlast, _, _⟩ := chain_energy hmesh n P hjoin w
  obtain ⟨hzero0, hslope⟩ := (P 0).initial_energy hstart h1 hinit w
  have hzero : e.squared 0 = 0 := by
    rw [hfirst (show 0 ∈ Icc (time 0) (time 1) from ⟨hstart.le, h1.le⟩)]
    exact hzero0
  have hlim : Tendsto (fun t => Real.sqrt (e.squared t) / t) (𝓝[>] 0)
      (𝓝 (Real.sqrt ((A.metric (P 0).index).g p w w))) := by
    apply hslope.congr'
    rw [← nhdsWithin_Ioc_eq_nhdsGT h1]
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hfirst (show t ∈ Icc (time 0) (time 1) from ⟨hstart.trans_le ht.1.le, ht.2⟩)]
  have he' : e.ValidOn (Icc 0 (time (n + 1))) := by simpa only [hstart] using he
  have hbound := he'.lower hT hzero hlim
    (t := time (n + 1)) ⟨hT.le, le_rfl⟩
  rw [hlast] at hbound
  exact hbound

/-- Precompose a chart flow with differentiable initial phase data.
The variational equation is preserved by the same composition. -/
def of_flow (i : ι) (flow : (E × E) → ℝ → E × E) (start : E → E × E)
    (J : ℝ → (E × E) →L[ℝ] (E × E)) {B : E →L[ℝ] E × E}
    (hB : HasFDerivAt start B v) (hm : ∀ t ∈ Icc a b, (flow (start v) t).1 ∈ (A.chart i).target)
    (hΓ : ∀ t ∈ Icc a b, DifferentiableAt ℝ (A.metric i).Γ (flow (start v) t).1)
    (hflow : ∀ t ∈ Icc a b, HasDerivWithinAt (flow (start v))
      (spray (christoffelAcceleration (A.metric i).Γ) (flow (start v) t)) (Icc a b) t)
    (hD : ∀ t ∈ Icc a b, HasFDerivAt (fun z => flow z t) (J t) (start v))
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J
      ((fderiv ℝ (spray (christoffelAcceleration (A.metric i).Γ)) (flow (start v) t)).comp
        (J t)) (Icc a b) t)
    (hn : ∀ t ∈ Icc a b, ∀ w : E, (A.metric i).g (flow (start v) t).1
      (curvature (A.metric i).Γ (flow (start v) t).1 (flow (start v) t).2 w) w ≤ 0) :
    ChartVariation A v a b where
  index := i
  path u := flow (start u)
  derivative t := (J t).comp B
  in_chart := hm
  connection_diff := hΓ
  follows := hflow
  derivative_at t ht := (hD t ht).comp v hB
  variational t ht := by
    have h := ((compL ℝ E (E × E) (E × E)).flip B).hasFDerivAt.comp_hasDerivWithinAt t (hJ t ht)
    simpa only [ContinuousLinearMap.flip_apply, compL_apply, comp_assoc, Function.comp_apply]
      using h
  nonpositive := hn

/-- Compose two actual local flow maps through the nonlinear chart
transition. The terminal position is differentiated in the first initial
velocity and its lower bound uses the terminal metric. -/
theorem composed_flow_endpoint_lower {b c : ℝ} (P : ChartVariation A v 0 b)
    (hb : 0 < b) (hc : b < c) (j : ι)
    (hoverlap : (A.chart P.index).symm (P.path v b).1 ∈ (A.chart j).source)
    (hsmooth : ContDiffAt ℝ 3 (A.chart j ∘ (A.chart P.index).symm) (P.path v b).1)
    (flow : (E × E) → ℝ → E × E) (J : ℝ → (E × E) →L[ℝ] (E × E))
    {p : E} (hinit : (fun u => P.path u 0) =ᶠ[𝓝 v] (fun u => (p, u)))
    (h : let start := phaseChange (A.chart j ∘ (A.chart P.index).symm) ∘
          (fun u => P.path u b)
      (∀ᶠ z in 𝓝 (start v), flow z b = z) ∧
      (∀ t ∈ Icc b c, (flow (start v) t).1 ∈ (A.chart j).target) ∧
      (∀ t ∈ Icc b c, DifferentiableAt ℝ (A.metric j).Γ (flow (start v) t).1) ∧
      (∀ t ∈ Icc b c, HasDerivWithinAt (flow (start v))
        (spray (christoffelAcceleration (A.metric j).Γ) (flow (start v) t)) (Icc b c) t) ∧
      (∀ t ∈ Icc b c, HasFDerivAt (fun z => flow z t) (J t) (start v)) ∧
      (∀ t ∈ Icc b c, HasDerivWithinAt J
        ((fderiv ℝ (spray (christoffelAcceleration (A.metric j).Γ)) (flow (start v) t)).comp
          (J t)) (Icc b c) t) ∧
      (∀ t ∈ Icc b c, ∀ w : E, (A.metric j).g (flow (start v) t).1
        (curvature (A.metric j).Γ (flow (start v) t).1 (flow (start v) t).2 w) w ≤ 0)) :
    let start := phaseChange (A.chart j ∘ (A.chart P.index).symm) ∘ (fun u => P.path u b)
    ∃ L : E →L[ℝ] E, HasFDerivAt (fun u => (flow (start u) c).1) L v ∧
      ∀ w, c * Real.sqrt ((A.metric P.index).g p w w) ≤
        Real.sqrt ((A.metric j).g (flow (start v) c).1 (L w) (L w)) := by
  let q : E → E := A.chart j ∘ (A.chart P.index).symm
  let start := phaseChange q ∘ fun u => P.path u b
  have hq := A.smooth P.index j _ (P.in_chart b ⟨hb.le, le_rfl⟩) hoverlap
  have hB := (phaseChange_differentiableAt hq).hasFDerivAt.comp v
    (P.derivative_at b ⟨hb.le, le_rfl⟩)
  obtain ⟨hini, hm, hΓ, hp, hD, hJ, hn⟩ := h
  let Q : ChartVariation A v b c := of_flow j flow start J hB hm hΓ hp hD hJ hn
  have hmatch : P.Matches Q :=
    ⟨hoverlap, hsmooth, hB.continuousAt.tendsto.eventually hini⟩
  have hout := P.two_chart_endpoint_lower Q hb hc hmatch hinit
  exact ⟨_, hout⟩

end ChartVariation

#print axioms covariant_variation_overlap
#print axioms ChartVariation.two_chart_endpoint_lower
#print axioms ChartVariation.chart_chain_endpoint_lower
#print axioms ChartVariation.composed_flow_endpoint_lower

end KKM.JacobiChartChange
