import LocalizedEinsteinRegularity
import PeriodicDisplacementJacobian
import AffineScalarRescaling
import NestedCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter Set Metric
open scoped ContDiff Topology KKM.RealFourier.Wiener
open KKM.PeriodicDecay KKM.CoordinateMetricJet KKM.CoordinateRicci KKM.HarmonicRicci
open KKM.ScalarComposition KKM.NonlinearRicciPullback KKM.AffineScalarRescaling
open KKM.ShortGeodesicChart

noncomputable section
namespace KKM.WienerPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => (ι → ℝ)
local notation "T" => UnitAddTorus ι

private theorem contractedChristoffel_congr {g h : X → Matrix ι ι ℝ} {x : X}
    (he : g =ᶠ[𝓝 x] h) (i : ι) :
    (fun z => contractedChristoffel g z i) =ᶠ[𝓝 x] (fun z => contractedChristoffel h z i) := by
  filter_upwards [he, he.eventually_nhds] with y hy hy'
  have hp (i j k : ι) : metricPartial g i j k y = metricPartial h i j k y :=
    (D_congr i (hy'.mono fun z hz => congrFun (congrFun hz j) k)).self_of_nhds
  simp only [contractedChristoffel, christoffelEntry, hy, hp]

set_option maxHeartbeats 1500000 in
/-- Geometric cutoff conditions suffice for the full periodic inverse argument.
The translated support lies in the region where the metric cutoff is one and
the lifted torus coordinates are an integer translation. -/
theorem analytic_of_harmonic_Einstein_cutoffs
    (g : X → Matrix ι ι ℝ) (h0 : g 0 = 1)
    (hg : ∀ i j, ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) (fun x => g x i j))
    (lam : ℝ)
    (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (he : ∀ᶠ x in 𝓝 0, ricciTensor g x = lam • g x)
    (hh : ∀ᶠ x in 𝓝 0, ∀ k, contractedChristoffel g x k = 0)
    (η : C(T,ℝ)) (τ : C(T,X)) (χ : C(T,ℝ))
    (hη : ContDiff ℝ ∞ (η ∘ projection)) (hτ : ContDiff ℝ ∞ (τ ∘ projection))
    (hχ : ContDiff ℝ ∞ (χ ∘ projection))
    (hη₁ : η ∘ projection =ᶠ[𝓝 0] fun _ => 1)
    (hτ₁ : τ ∘ projection =ᶠ[𝓝 0] id)
    (hχ₁ : χ (projection (0 : X)) = 1)
    (a : X) (ha : χ (projection a) = 0)
    (hcover : ∀ᶠ t : X in 𝓝 0, ∀ x ∈ tsupport (χ ∘ projection),
      let y := displacement (χ ∘ projection) t x
      (η ∘ projection =ᶠ[𝓝 y] fun _ => 1) ∧
      ∃ v : X, τ ∘ projection =ᶠ[𝓝 y] fun z => z - v) :
    ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0 := by
  apply analytic_of_periodic_localization g h0 hg η τ χ hη hτ hχ hη₁ hτ₁ hχ₁ a ha lam
  let K : Set X := {x | (g x).PosDef ∧
    ricciTensor g x = lam • g x ∧ ∀ k, contractedChristoffel g x k = 0}
  have hK : K ∈ 𝓝 (0 : X) := hp.and (he.and hh)
  obtain ⟨U,hUK,hU,horig⟩ := _root_.mem_nhds_iff.mp hK
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds horig)
  let M := ‖τ‖
  have hM : 0 ≤ M := norm_nonneg _
  have hδ : 0 < R / (M+1) := div_pos hR (by linarith)
  have heven : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r < R / (M+1) :=
    Iio_mem_nhds hδ
  have hpos : ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hpos, heven.filter_mono nhdsWithin_le_nhds] with r hr hr'
  filter_upwards [hcover, jac_displacement_eventually_ne_zero χ hχ] with t ht hdet
  intro x hx
  let y := displacement (χ ∘ projection) t x
  let h : X → Matrix ι ι ℝ := fun z => periodicMetric g η τ r (projection z)
  obtain ⟨hηy,v,hτy⟩ := ht x hx
  have hyl : τ (projection y) = y - v := hτy.self_of_nhds
  have hrel : h =ᶠ[𝓝 y] g ∘ dilation r v := by
    filter_upwards [hηy,hτy] with z hηz hτz
    ext i j
    change η (projection z) = 1 at hηz
    change τ (projection z) = z - v at hτz
    simp [h, periodicMetric, dilation, hηz, hτz]
  have hball : dilation r v y ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right, dilation, ← hyl, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hm := τ.norm_coe_le_norm (projection y)
    have hb := (lt_div_iff₀ (show 0 < M+1 by linarith)).mp hr'
    exact (mul_le_mul_of_nonneg_left hm hr.le).trans_lt (by linarith)
  have hraw : ∀ᶠ z in 𝓝 (dilation r v y), z ∈ K :=
    Filter.mem_of_superset (hU.mem_nhds (hRU hball)) hUK
  have hcv : ContinuousAt (dilation r v) y :=
    (continuous_const.smul (continuous_id.sub continuous_const)).continuousAt
  have hPD : ∀ᶠ z in 𝓝 y, (h z).PosDef := by
    filter_upwards [hrel, hcv.tendsto.eventually hraw] with z hz hk
    rw [hz]
    exact hk.1
  have hₙ : (2 : WithTop ℕ∞) ≤ ↑(2 * Fintype.card ι + 2) := by
    apply WithTop.coe_le_coe.mpr
    exact_mod_cast Nat.le_add_left 2 (2 * Fintype.card ι)
  have heh := einstein_harmonic_dilation g r hr.ne' v y lam
    (fun i j => ((hg i j).of_le hₙ).contDiffAt)
    (hraw.mono fun _ z => z.1)
    (hraw.mono fun _ z => z.2.1)
    (hraw.mono fun _ z => z.2.2)
  have hGauge : ∀ᶠ z in 𝓝 y, ∀ k, harmonicGauge h z k = 0 := by
    have hΓ := Filter.eventually_all.mpr (fun k => contractedChristoffel_congr hrel k)
    filter_upwards [hΓ,heh,hPD] with z hz he' hp'
    apply (harmonicGauge_zero_iff hp').mpr
    intro k
    rw [hz k, he'.2 k]
  have hdef := (einsteinDefect_congr (r^2 * lam) hrel).self_of_nhds
  have he0 : einsteinDefect (g ∘ dilation r v) (r^2 * lam) y = 0 :=
    sub_eq_zero.mpr heh.self_of_nhds.1
  rw [he0] at hdef
  have hric (i j : ι) : ricci h y (axis i) (axis j) = (r^2 * lam) * h y i j := by
    apply sub_eq_zero.mp
    exact congrFun (congrFun hdef i) j
  exact ⟨hdet x, hPD, hGauge, hric⟩

open KKM.PeriodicCoordinates KKM.NestedCutoff in
/-- A positive normalized Einstein metric in harmonic coordinates is real
analytic near the center. Only finitely many derivatives enter the proof. -/
theorem analyticAt_of_harmonic_Einstein [Nonempty ι]
    (g : X → Matrix ι ι ℝ) (h0 : g 0 = 1)
    (hg : ∀ i j, ContDiff ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) (fun x => g x i j))
    (lam : ℝ)
    (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (he : ∀ᶠ x in 𝓝 0, ricciTensor g x = lam • g x)
    (hh : ∀ᶠ x in 𝓝 0, ∀ k, contractedChristoffel g x k = 0) :
    ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0 := by
  let η : C(T, ℝ) := ⟨torusCutoff, torusCutoff_continuous⟩
  let τ : C(T, X) := ⟨torusCoordinates, torusCoordinates_continuous⟩
  let χ : C(T, ℝ) := ⟨nested, nested_continuous⟩
  obtain ⟨a, ha⟩ := exists_anchor (ι := ι)
  apply analytic_of_harmonic_Einstein_cutoffs g h0 hg lam hp he hh η τ χ
    torusCutoff_smooth_lift torusCoordinates_smooth_lift nested_smooth_lift
    torusCutoff_eventually_one torusCoordinates_eventually_id
    (nested_eventually_one (ι := ι)).self_of_nhds a ha
  have hnear : ∀ᶠ t : X in 𝓝 0, ‖t‖ ≤ 1/1000 := by
    have hball : ∀ᶠ t : X in 𝓝 0, t ∈ ball 0 (1/1000) := ball_mem_nhds _ (by norm_num)
    exact hball.mono (fun t ht => (by simpa only [mem_ball, dist_zero_right] using ht :
      ‖t‖ < 1/1000).le)
  filter_upwards [hnear] with t ht
  intro x hx
  obtain ⟨_, _, n, _, hn⟩ := uniform_nested_translation x t hx ht
  have hs (i : ι) : |(nested (projection x) • t) i| ≤ 1/1000 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (nested_bounds (projection x)).1]
    calc
      _ ≤ 1 * ‖t‖ := mul_le_mul (nested_bounds (projection x)).2
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm t i)
        (abs_nonneg _) (by norm_num)
      _ ≤ _ := by simpa using ht
  have hc (i : ι) : 3/4 < Real.cos (angle ((x + nested (projection x) • t) i)) :=
    cos_shift (support_cos x hx i) (hs i)
  exact ⟨torusCutoff_eventually_one_of_cos _ hc, fun i => (n i : ℝ), hn⟩

/-- The harmonic Einstein regularity theorem needs only local finite
differentiability, positivity, and the two equations near the center. -/
theorem analyticAt_of_local_harmonic_Einstein [Nonempty ι]
    (g : X → Matrix ι ι ℝ) (h0 : g 0 = 1)
    (hg : ∀ i j, ContDiffAt ℝ (↑(2 * Fintype.card ι + 2) : WithTop ℕ∞) (fun x => g x i j) 0)
    (lam : ℝ)
    (hp : ∀ᶠ x in 𝓝 0, (g x).PosDef)
    (he : ∀ᶠ x in 𝓝 0, einsteinDefect g lam x = 0)
    (hh : ∀ᶠ x in 𝓝 0, ∀ k, contractedChristoffel g x k = 0) :
    ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0 := by
  let n : WithTop ℕ∞ := ↑(2 * Fintype.card ι + 2)
  have hn : n ≠ ∞ := fun he => ENat.coe_ne_top _ (WithTop.coe_injective he)
  let U : Set X := {x | ∀ i j, ContDiffAt ℝ n (fun y => g y i j) x}
  have hU : U ∈ 𝓝 (0 : X) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hg i j).eventually hn
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  let χ : ContDiffBump (0 : X) := ⟨r/4, r/2, by positivity, by linarith⟩
  let g' (x : X) := χ x • g x
  have hsupport : tsupport (χ : X → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    apply Set.Subset.trans _ hrU
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by change r/2 < r; linarith))
  have hglobal (i j : ι) : ContDiff ℝ n (fun x => g' x i j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact χ.contDiff.contDiffAt.mul (hx i j)
    · have hz : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        apply Filter.mem_of_superset ((isClosed_tsupport (χ : X → ℝ)).isOpen_compl.mem_nhds
          (show x ∉ tsupport (χ : X → ℝ) from fun h => hx (hsupport h)))
        intro y hy
        by_contra hnz
        exact hy (subset_tsupport _ hnz)
      have heq : (fun y => g' y i j) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hz] with y hy
        simp [g', hy]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hge : g' =ᶠ[𝓝 0] g := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    simp [g', hx]
  have h0' : g' 0 = 1 := hge.self_of_nhds.trans h0
  have hp' : ∀ᶠ x in 𝓝 0, (g' x).PosDef := by
    filter_upwards [hge,hp] with x hx hpos
    rwa [hx]
  have he' : ∀ᶠ x in 𝓝 0, ricciTensor g' x = lam • g' x := by
    filter_upwards [einsteinDefect_congr lam hge,he] with x hx hzero
    rw [hzero] at hx
    exact sub_eq_zero.mp hx
  have hh' : ∀ᶠ x in 𝓝 0, ∀ k, contractedChristoffel g' x k = 0 := by
    apply Filter.eventually_all.mpr
    intro k
    filter_upwards [contractedChristoffel_congr hge k,hh] with x hx hzero
    rw [hx, hzero k]
  intro i j
  exact (analyticAt_of_harmonic_Einstein g' h0' hglobal lam hp' he' hh' i j).congr
    (hge.mono fun x hx => congrFun (congrFun hx i) j)

end KKM.WienerPolynomial
