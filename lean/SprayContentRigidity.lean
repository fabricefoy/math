import SprayAffineThickness
import SprayContentDouglas
import SprayContentEuclidean
import FinslerMinimizingRigidity

open Filter Set Metric
open scoped Topology ContDiff

namespace KKM.SprayContent3

open ShortGeodesicChart SprayDouglasSmooth SprayContentDouglas
open SprayContentEuclidean SprayProjectiveReparametrization
open AffineProjectiveRigidity ProjectiveTractor

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin (n+3))

structure StraightContentChart {n : ℕ} {A : Space n × Space n → Space n} {p : Space n}
    (g : ShortExponential A p) where
  chart : PartialHomeomorph (Space n) (Euclidean n)
  center_mem : p ∈ chart.source
  center_zero : chart p = 0
  smooth_chart : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ chart x
  smooth_inverse : ∀ᶠ y in 𝓝 (0 : Euclidean n), ContDiffAt ℝ ∞ chart.symm y
  segment_images : ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
    (∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ chart.source) ∧
    (fun t => chart (g.segment ab t)) '' Icc (0 : ℝ) 1 = segment ℝ (chart ab.1) (chart ab.2)

variable {n : ℕ} {G : Space n × Space n → Space n} {U : Set (Space n)}

set_option maxHeartbeats 1200000 in
/-- Zero three-content of the second stage of all small anchored triples
characterizes local straight-path charts, given the affine thickness test. -/
theorem anchored_zero_iff_straight_charts_of_detection
    (hdetect : AffineThicknessDetectsCurvature (Euclidean n))
    (hU : IsOpen U)
    (hh : ∀ x ∈ U, ∀ (r : ℝ) v, G (x,r • v) = r^2 • G (x,v))
    (hs : ∀ x ∈ U, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v)) :
    (∀ p ∈ U, ∃ g : ShortExponential (acceleration G) p,
      ∀ᶠ ab : Space n × Space n in 𝓝 (p,p), content (shortStage g {p,ab.1,ab.2} 2) = 0) ↔
    (∀ p ∈ U, ∃ g : ShortExponential (acceleration G) p, Nonempty (StraightContentChart g)) := by
  constructor
  · intro hz
    obtain ⟨R,hR⟩ := affine_zero_of_spray_zero hU hh hs hz
    let eₙ := e n
    let Γ := euclideanSymbols R.symbols
    let W : Set (Euclidean n) := eₙ.symm ⁻¹' U
    have hW : IsOpen W := hU.preimage eₙ.symm.continuous
    have hΓ (x : Euclidean n) (hx : x ∈ W) : ContDiffAt ℝ ∞ Γ x := by
      have H := euclideanSymbols_smooth (R.smooth_symbols (x := eₙ.symm x) hx)
      simpa only [eₙ.apply_symm_apply] using H
    have hSym (x : Euclidean n) (hx : x ∈ W) (u v : Euclidean n) : Γ x u v = Γ x v u := by
      exact congrArg eₙ (R.torsion_free hx (eₙ.symm u) (eₙ.symm v))
    have hd : 2 < Module.finrank ℝ (Euclidean n) := by
      rw [finrank_euclideanSpace_fin]
      omega
    have hWeyl (x : Euclidean n) (hx : x ∈ W) : weyl (curvature Γ x) = 0 := by
      let y := eₙ.symm x
      have hy : y ∈ U := hx
      have hC := (R.smooth_symbols hy).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      obtain ⟨gA⟩ := exists_christoffel_shortExponential hC
      obtain ⟨gE,hE⟩ := affine_transport gA
      have hZ := affine_zero_in_euclidean_coordinates gA gE hC hE (hR y hy gA)
      have hxe : eₙ y = x := eₙ.apply_symm_apply x
      rw [← hxe]
      have hNear : ∀ᶠ u in 𝓝 (eₙ y), u ∈ W := hW.mem_nhds (by simpa only [hxe] using hx)
      exact weyl_zero_of_locally_zero_stage_two hdetect gE hd (hNear.mono hΓ)
        (hNear.mono hSym) hZ
    intro p hp
    obtain ⟨g,_⟩ := hz p hp
    have hpW : eₙ p ∈ W := by simpa [W] using hp
    obtain ⟨gA⟩ := exists_christoffel_shortExponential
      ((R.smooth_symbols hp).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
    obtain ⟨gE,hE⟩ := affine_transport gA
    obtain ⟨q,hqP,hq0,hSmooth,hInv,hLines⟩ :=
      exists_smooth_straight_chart_of_weyl_zero gE hW hpW hd hΓ hSym hWeyl
    let Q := eₙ.toHomeomorph.toPartialHomeomorph.trans q
    have hQ (y : Space n) : Q y = q (eₙ y) := rfl
    have hQS (y : Space n) : y ∈ Q.source ↔ eₙ y ∈ q.source := by
      simp [Q,PartialHomeomorph.trans_source]
    refine ⟨g,⟨Q,(hQS p).mpr hqP,hq0,?_,?_,?_⟩⟩
    · filter_upwards [eₙ.continuous.continuousAt.tendsto.eventually hSmooth] with x hx
      exact hx.comp x eₙ.contDiff.contDiffAt
    · filter_upwards [hInv] with y hy
      exact eₙ.symm.contDiff.contDiffAt.comp y hy
    have hImg := R.segment_images hU hp g gA
    have hP : Tendsto (eₙ.prod eₙ) (𝓝 (p,p)) (𝓝 (eₙ p,eₙ p)) :=
      (eₙ.prod eₙ).continuous.continuousAt.tendsto
    filter_upwards [hE,hImg,hP.eventually hLines] with ab he hi hq
    have hAeq : (fun t => Q (gA.segment ab t)) '' Icc (0 : ℝ) 1 =
        (fun t => q (gE.segment (eₙ.prod eₙ ab) t)) '' Icc (0 : ℝ) 1 := by
      apply image_congr
      intro t _
      rw [hQ,he.2.2 t]
    refine ⟨hi.1,?_,?_⟩
    · intro t ht
      have H := mem_image_of_mem (g.segment ab) ht
      rw [hi.2.2] at H
      obtain ⟨s,hs,hPos⟩ := H
      rw [← hPos,hQS,← he.2.2 s]
      exact hq.2.1 s hs
    · have H : Q '' (g.segment ab '' Icc (0 : ℝ) 1) =
          Q '' (gA.segment ab '' Icc (0 : ℝ) 1) := congrArg (fun S => Q '' S) hi.2.2
      simpa only [image_image,hAeq,hQ] using H.trans (by
        rw [image_image,hAeq]
        exact hq.2.2)
  · intro hf p hp
    obtain ⟨g,⟨Q⟩⟩ := hf p hp
    refine ⟨g,?_⟩
    have h := eventually_zero_of_straight_chart g Q.chart Q.center_mem Q.center_zero
      (Q.smooth_inverse.self_of_nhds.of_le (by simp)) Q.segment_images
    exact h.mono (fun ab hab => hab 2)

#print axioms anchored_zero_iff_straight_charts_of_detection

open FinslerEnergyComparison FinslerShortMinimization FinslerMinimizingRigidity in
/-- The content criterion for the canonical reversible Finsler spray uses
the ordinary minimizing stages against all absolutely continuous competitors. -/
theorem minimizing_zero_iff_straight_charts_of_detection
    (hdetect : AffineThicknessDetectsCurvature (Euclidean n))
    (hU : IsOpen U) {L : Energy (Space n)} (F : FinslerEnergy L U) :
    (∀ p ∈ U, ∀ᶠ ab : Space n × Space n in 𝓝 (p,p),
      content (minimizingStage L U {p,ab.1,ab.2} 2) = 0) ↔
    (∀ p ∈ U, ∃ g : ShortExponential (FinslerMinimizingRigidity.acceleration L U) p,
      Nonempty (StraightContentChart g)) := by
  let A := FinslerMinimizingRigidity.acceleration L U
  let G (z : Space n × Space n) := (-1/2 : ℝ) • A z
  have he : SprayDouglasSmooth.acceleration G = A := by
    ext z i
    simp [SprayDouglasSmooth.acceleration,G,smul_smul]
    ring
  have S := canonical_energySpray F hU
  have hG (x : Space n) (_ : x ∈ U) (r : ℝ) (v : Space n) :
      G (x,r • v) = r^2 • G (x,v) := by
    simp only [G,A,S.homogeneous,smul_comm (-1/2 : ℝ) (r^2)]
  have hs (x : Space n) (hx : x ∈ U) (v : Space n) (hv : v ≠ 0) :
      ContDiffAt ℝ ∞ G (x,v) := contDiffAt_const.smul (S.smooth x hx v hv)
  have hcrit := anchored_zero_iff_straight_charts_of_detection hdetect hU hG hs
  rw [he] at hcrit
  rw [← hcrit]
  have hstage (p : Space n) (hp : p ∈ U) (g : ShortExponential A p) :
      ∀ᶠ ab : Space n × Space n in 𝓝 (p,p),
        minimizingStage L U {p,ab.1,ab.2} 2 = shortStage g {p,ab.1,ab.2} 2 := by
    obtain ⟨N,hN,h⟩ := all_minimizing_stages_eq_in_neighborhood (e n) F S hU hp g
    filter_upwards [prod_mem_nhds hN hN] with ab hab
    refine (h _ ?_ 2).1
    rintro x (rfl | rfl | hx)
    · exact mem_of_mem_nhds hN
    · exact hab.1
    · obtain rfl : x = ab.2 := hx
      exact hab.2
  constructor
  · intro hz p hp
    obtain ⟨g⟩ := (S.short_chart_and_lipschitz hp).1
    refine ⟨g,?_⟩
    filter_upwards [hz p hp,hstage p hp g] with ab ha hb
    simpa only [hb] using ha
  · intro hz p hp
    obtain ⟨g,hz⟩ := hz p hp
    filter_upwards [hz,hstage p hp g] with ab ha hb
    simpa only [hb] using ha

#print axioms minimizing_zero_iff_straight_charts_of_detection

open FinslerEnergyComparison FinslerShortMinimization FinslerMinimizingRigidity in
/-- The minimizing-stage criterion on a smaller ball for a smooth reversible
Finsler energy originally given only on an open chart. -/
theorem local_minimizing_content_rigidity
    (hU : IsOpen U) {L : Energy (Space n)}
    (hcont : ContinuousOn (onPhase L) (U ×ˢ (univ : Set (Space n))))
    (hHom : ∀ x ∈ U, ∀ v (s : ℝ), L x (s • v) = s^2 * L x v)
    (hS : ∀ x ∈ U, ∀ v ≠ (0 : Space n), ContDiffAt ℝ ∞ (onPhase L) (x,v))
    (hP : ∀ x ∈ U, ∀ v ≠ (0 : Space n), ∀ w ≠ (0 : Space n), 0 < H L x v (0,w) (0,w))
    {p : Space n} (hp : p ∈ U) :
    ∃ r > (0 : ℝ), ball p r ⊆ U ∧ ∃ K : Energy (Space n),
      (∀ x ∈ ball p r, ∀ v, K x v = L x v) ∧
      ((∀ x ∈ ball p r, ∀ᶠ ab : Space n × Space n in 𝓝 (x,x),
        content (minimizingStage L (ball p r) {x,ab.1,ab.2} 2) = 0) ↔
        (∀ x ∈ ball p r, ∃ g : ShortExponential (FinslerMinimizingRigidity.acceleration K (ball p r)) x,
          Nonempty (StraightContentChart g))) := by
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  have hsub : closedBall p (R/2) ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hRU
  obtain ⟨K,F,he⟩ := localize_energy (half_pos hR) hsub hcont hHom hS hP
  refine ⟨R/2,half_pos hR,ball_subset_closedBall.trans hsub,K,he,?_⟩
  simpa only [minimizingStage_congr he] using minimizing_zero_iff_straight_charts_of_detection
    affine_thickness_detects_curvature isOpen_ball F

#print axioms local_minimizing_content_rigidity

/-- Corollary 10 for reversible sprays in every finite dimension at least three. -/
theorem anchored_zero_iff_straight_charts (hU : IsOpen U)
    (hh : ∀ x ∈ U, ∀ (r : ℝ) v, G (x,r • v) = r^2 • G (x,v))
    (hs : ∀ x ∈ U, ∀ v ≠ 0, ContDiffAt ℝ ∞ G (x,v)) :
    (∀ p ∈ U, ∃ g : ShortExponential (acceleration G) p,
      ∀ᶠ ab : Space n × Space n in 𝓝 (p,p), content (shortStage g {p,ab.1,ab.2} 2) = 0) ↔
    (∀ p ∈ U, ∃ g : ShortExponential (acceleration G) p, Nonempty (StraightContentChart g)) :=
  anchored_zero_iff_straight_charts_of_detection affine_thickness_detects_curvature hU hh hs

open FinslerEnergyComparison FinslerShortMinimization FinslerMinimizingRigidity in
/-- Corollary 10 for ordinary minimizing stages in a reversible Finsler chart. -/
theorem minimizing_zero_iff_straight_charts (hU : IsOpen U)
    {L : Energy (Space n)} (F : FinslerEnergy L U) :
    (∀ p ∈ U, ∀ᶠ ab : Space n × Space n in 𝓝 (p,p),
      content (minimizingStage L U {p,ab.1,ab.2} 2) = 0) ↔
    (∀ p ∈ U, ∃ g : ShortExponential (FinslerMinimizingRigidity.acceleration L U) p,
      Nonempty (StraightContentChart g)) :=
  minimizing_zero_iff_straight_charts_of_detection affine_thickness_detects_curvature hU F

#print axioms anchored_zero_iff_straight_charts
#print axioms minimizing_zero_iff_straight_charts

end KKM.SprayContent3
