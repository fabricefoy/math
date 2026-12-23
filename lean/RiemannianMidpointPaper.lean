import AffineMidpointPaper
import FrameRefinement
import AmbientChartTransfer
import CubicHullConjectures

/-! The Levi-Civita specialization and identification of the affine
midpoints with the original ambient minimizing geodesics. -/

open Filter Set
open scoped Topology ContDiff InnerProductSpace Classical

namespace KKM.RiemannianMidpointPaper

open ManifoldLength GaussLemma FrameRefinement ShortGeodesicChart
open AffineCoordinateChange AffineHullTrapping AffineMidpointMaximum AffineMidpointPaper CubicHullAffinePaper
open AffineProjectiveRigidity CoordinateCurvature PseudoRiemannianHullRigidity

noncomputable section

variable {ι E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E] [TopologicalSpace M]

/-- Regard the smooth metric's derived Levi-Civita symbols as a smooth
torsion-free affine atlas. -/
def affineAtlas (G : SmoothRiemannianAtlas ι E M) : SmoothAffineAtlas ι E M where
  chart := G.chart
  covers := G.covers
  symbols i := (G.toMetricAtlas.metric i).Γ
  regular i x hx :=
    (G.toMetricAtlas.metric i).christoffel_smooth (G.chart i).open_target
      (G.g_smooth i) (G.g_pos i) x hx
  torsion_free i x hx := (G.toMetricAtlas.metric i).torsion_free x hx
  smooth := G.transition
  overlap _ _ _ hx hy := fun a b => connection_overlap (A := G.toMetricAtlas) hx hy a b

private def pseudoAtlas (G : SmoothRiemannianAtlas ι E M) : PseudoMetricAtlas ι E M where
  chart := G.chart
  covers := G.covers
  metric := G.toMetricAtlas.metric
  domain := G.toMetricAtlas.domain
  nondegenerate i x hx := by
    intro u v he
    by_contra hn
    change G.g i x u = G.g i x v at he
    have hz : G.g i x (u-v) (u-v) = 0 := by simp [map_sub,he]
    exact (G.g_pos i x hx (u-v) (sub_ne_zero.mpr hn)).ne' hz
  smooth i j x hx hy := (G.transition i j x hx hy).of_le (by decide)
  overlap := G.overlap

/-- A connected Riemannian manifold has the local anchored maximum bound
exactly when its Levi-Civita curvature has one space-form constant. -/
theorem localMaximum_iff_space_form [PreconnectedSpace M]
    (G : SmoothRiemannianAtlas ι E M) (hd : 2 < Module.finrank ℝ E) :
    (∀ p : M, ∃ i, p ∈ (G.chart i).source ∧
      ∃ g : ShortExponential (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p),
        LocalMaximum g) ↔
    ∃ k : ℝ, ∀ i x, x ∈ (G.chart i).target → SpaceFormAt (G.toMetricAtlas.metric i) x k := by
  let A := affineAtlas G
  constructor
  · intro h
    have hw := atlas_maximum_implies_weyl_zero A hd h
    refine constant_curvature_of_weyl_zero (pseudoAtlas G) hd A.regular
      (fun i x hx => (G.g_smooth i x hx).of_le (by decide)) (fun p => ?_)
    obtain ⟨i,hi⟩ := G.covers p
    exact ⟨i,hi,hw i _ ((G.chart i).map_source hi)⟩
  · rintro ⟨k,hk⟩
    have hw (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
        weyl (curvature (A.symbols i) x) = 0 := by
      apply (weyl_zero_iff_preserves_planes hd ((A.regular i x hx).differentiableAt (by simp))
        (eventually_of_mem ((A.chart i).open_target.mem_nhds hx) (A.torsion_free i))).2
      intro a b
      let m := G.toMetricAtlas.metric i
      refine Submodule.mem_span_pair.mpr ⟨k*m.g x b b,-(k*m.g x a b),?_⟩
      change _ = riemann m.Γ x a b b
      rw [hk i x hx a b b]
      module
    apply (atlas_localMaximum_iff_projectively_flat A hd).2
    intro p
    obtain ⟨i,hi⟩ := A.covers p
    have hx := (A.chart i).map_source hi
    obtain ⟨g⟩ := exists_christoffel_shortExponential ((A.regular i _ hx).of_le (by decide))
    exact ⟨i,hi,g,ProjectiveTractor.exists_smooth_straight_chart_of_weyl_zero
      g (A.chart i).open_target hx hd (A.regular i) (A.torsion_free i) (hw i)⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E] in
/-- The sectional quotient on every nondegenerate two-plane determines
its Jacobi image. Positivity handles the degenerate pairs separately. -/
private theorem jacobi_of_sectional (m : MetricConnection E) {x : E}
    (hdom : m.domain ∈ 𝓝 x) (hg : ContDiffAt ℝ 2 m.g x)
    (hΓ : DifferentiableAt ℝ m.Γ x)
    (hpos : ∀ v ≠ 0, 0 < m.g x v v) (k : ℝ)
    (hk : ∀ a b : E, m.g x a a * m.g x b b - (m.g x a b)^2 ≠ 0 →
      m.g x (riemann m.Γ x a b b) a / (m.g x a a * m.g x b b - (m.g x a b)^2) = k)
    (a b : E) :
    riemann m.Γ x a b b = k • (m.g x b b • a - m.g x a b • b) := by
  let g := m.g x
  have hs := m.symmetric x (mem_of_mem_nhds hdom)
  have hquad (u : E) : g (riemann m.Γ x u b b) u =
      k * (g u u * g b b - (g u b)^2) := by
    by_cases hD : g u u * g b b - (g u b)^2 = 0
    · rw [hD,mul_zero]
      by_cases hb : b = 0
      · simp [hb,riemann]
      · let t := g u b / g b b
        have hbb : 0 < g b b := hpos b hb
        have hnorm : g (u-t • b) (u-t • b) = 0 := by
          simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
            smul_eq_mul,hs b u]
          dsimp [t]
          field_simp [hbb.ne']
          rw [show g b u = g u b from hs b u]
          linear_combination hD
        have hu : u-t • b = 0 := not_ne_iff.mp (fun h => (hpos _ h).ne' hnorm)
        rw [sub_eq_zero.mp hu,riemann_smul_first,riemann_same,smul_zero,map_zero,
          ContinuousLinearMap.zero_apply]
    · exact (div_eq_iff hD).mp (hk u b hD)
  have hadd (v w : E) : riemann m.Γ x (v+w) b b =
      riemann m.Γ x v b b + riemann m.Γ x w b b := by
    rw [riemann_swap m.Γ x (v+w) b b,riemann_add_middle,neg_add,
      ← riemann_swap m.Γ x v b b,← riemann_swap m.Γ x w b b]
  let d := riemann m.Γ x a b b - k • (g b b • a-g a b • b)
  have hform (v : E) : g d v = 0 := by
    have hh := hquad (a+v)
    simp only [hadd,map_add,ContinuousLinearMap.add_apply,hs v a] at hh
    have hv : g (riemann m.Γ x v b b) a = g (riemann m.Γ x a b b) v :=
      (riemann_jacobi_self_adjoint m hdom hg hΓ b v a).trans
        (hs v (riemann m.Γ x a b b))
    rw [hv,show g v a = g a v from hs v a] at hh
    dsimp [d]
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hs b v]
    rw [show g b v = g v b from hs b v]
    linear_combination (1/2) * (hh - hquad a - hquad v)
  exact sub_eq_zero.mp (not_ne_iff.mp (fun hn => (hpos d hn).ne' (hform d)))

/-- The printed sectional-curvature form of the Riemannian equivalence. -/
theorem localMaximum_iff_constant_sectional [PreconnectedSpace M]
    (G : SmoothRiemannianAtlas ι E M) (hd : 2 < Module.finrank ℝ E) :
    (∀ p : M, ∃ i, p ∈ (G.chart i).source ∧
      ∃ g : ShortExponential (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p),
        LocalMaximum g) ↔
    ∃ k : ℝ, ∀ i x, x ∈ (G.chart i).target →
      let m := G.toMetricAtlas.metric i
      ∀ a b : E, m.g x a a * m.g x b b - (m.g x a b)^2 ≠ 0 →
        m.g x (riemann m.Γ x a b b) a / (m.g x a a * m.g x b b - (m.g x a b)^2) = k := by
  let A := affineAtlas G
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (localMaximum_iff_space_form G hd).1 h
    refine ⟨k,fun i x hx a b hD => ?_⟩
    exact sectional_curvature_eq_of_space_form (hk i x hx a b b) (G.g_symm i x hx b a) hD
  · rintro ⟨k,hk⟩
    have hw (i : ι) (x : E) (hx : x ∈ (A.chart i).target) :
        weyl (curvature (A.symbols i) x) = 0 := by
      have hn := (A.chart i).open_target.mem_nhds hx
      have hΓ := (A.regular i x hx).differentiableAt (by simp)
      apply (weyl_zero_iff_preserves_planes hd hΓ
        (eventually_of_mem hn (A.torsion_free i))).2
      intro a b
      let m := G.toMetricAtlas.metric i
      refine Submodule.mem_span_pair.mpr ⟨k*m.g x b b,-(k*m.g x a b),?_⟩
      change _ = riemann m.Γ x a b b
      rw [jacobi_of_sectional m hn ((G.g_smooth i x hx).of_le (by decide)) hΓ
        (G.g_pos i x hx) k (hk i x hx) a b]
      module
    apply (atlas_localMaximum_iff_projectively_flat A hd).2
    intro p
    obtain ⟨i,hi⟩ := A.covers p
    have hx := (A.chart i).map_source hi
    obtain ⟨g⟩ := exists_christoffel_shortExponential ((A.regular i _ hx).of_le (by decide))
    exact ⟨i,hi,g,ProjectiveTractor.exists_smooth_straight_chart_of_weyl_zero
      g (A.chart i).open_target hx hd (A.regular i) (A.torsion_free i) (hw i)⟩

/-- The original chart's short chords are the ambient minimizing affine
chords near an arbitrary marked point, without normalizing the original chart. -/
theorem eventually_ambient_chords_original {ι' E' M' : Type}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [FiniteDimensional ℝ E'] [TopologicalSpace M'] [T2Space M']
    (G : SmoothRiemannianAtlas ι' E' M') {i : ι'} {p : M'} (hp : p ∈ (G.chart i).source)
    (g : ShortExponential (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p)) :
    let A := G.toMetricAtlas
    let c := A.chart i
    ∀ᶠ ab : E' × E' in 𝓝 (c p,c p),
      ab.1 ∈ c.target ∧ ab.2 ∈ c.target ∧
      ∃ C : AffineChord A (c.symm ab.1) (c.symm ab.2),
        C.Minimizing ∧ EqOn C.pos (c.symm ∘ g.segment ab) times ∧
        ∀ D : AffineChord A (c.symm ab.1) (c.symm ab.2),
          D.Minimizing → EqOn D.pos C.pos times := by
  let A := G.toMetricAtlas
  let c := A.chart i
  let z := c p
  have hΓ (x : E') (hx : x ∈ (A.metric i).domain) : ContDiffAt ℝ ∞ (A.metric i).Γ x :=
    (affineAtlas G).regular i x hx
  obtain ⟨B,R,hpB,h0,hn,hsm⟩ := exists_normalized_refinement A
    (fun i j x hx hy => (G.transition i j x hx hy).of_le (by decide)) i p hp hΓ
  let j : ι' ⊕ M' := Sum.inr p
  let b := B.chart j
  let Λ := (B.metric j).Γ
  have hb0 : (0 : E') ∈ b.target := h0 ▸ b.map_source hpB
  have hbz : b.symm 0 = p := by rw [← h0,b.left_inv hpB]
  have hΛ : ContDiffAt ℝ 2 Λ 0 := (hsm _ (B.domain j ▸ hb0)).of_le (by decide)
  obtain ⟨g₀⟩ := exists_christoffel_shortExponential (hΛ.of_le (by decide))
  let q := b.symm.trans c
  have hq0 : 0 ∈ q.source := by
    refine ⟨hb0,?_⟩
    change b.symm 0 ∈ c.source
    rw [hbz]
    exact hp
  have hqz : q 0 = z := congrArg c hbz
  have hz : z ∈ c.target := c.map_source hp
  have hq : ContDiffAt ℝ 2 q 0 := by
    have h := B.smooth j (R.oldIndex i) 0 hb0 (by rw [R.chart_eq]; exact hq0.2)
    simpa only [R.chart_eq] using h
  have hlaw : ∀ᶠ x in 𝓝 (0 : E'), ConnectionLaw (A.metric i).Γ Λ q x := by
    filter_upwards [q.open_source.mem_nhds hq0] with x hx
    intro u v
    have hs := connection_overlap (A := B) (i := j) (j := R.oldIndex i) hx.1
      (by rw [R.chart_eq]; exact hx.2) u v
    simpa only [R.chart_eq,R.metric_eq] using hs
  have hnear := eventually_segment_coordinate_change g₀ g hqz hq
    (hqz.symm ▸ (hΓ z hz).of_le (by decide)) hlaw
  have hstay : ∀ᶠ ab : E' × E' in 𝓝 (0,0),
      ∀ t ∈ Icc (0 : ℝ) 1, g₀.segment ab t ∈ q.source :=
    (inverse_tendsto_rest g₀).eventually (g₀.stays_near q.source (q.open_source.mem_nhds hq0))
  have hmin := eventually_ambient_chords (A := B) g₀ hΛ hb0
    (fun v => by rw [hn v v,real_inner_self_eq_norm_sq])
  have hqt : z ∈ q.target := hqz ▸ q.map_source hq0
  have hqin : q.symm z = 0 := hqz ▸ q.left_inv hq0
  have hqi : ContinuousAt (q.symm : E' → E') z := q.continuousAt_symm hqt
  have ht : Tendsto (fun ab : E' × E' => (q.symm ab.1,q.symm ab.2)) (𝓝 (z,z))
      (𝓝 ((0 : E'),0)) := by
    have hf : ContinuousAt (fun ab : E' × E' => q.symm ab.1) (z,z) :=
      hqi.comp (f := Prod.fst) continuous_fst.continuousAt
    have hg' : ContinuousAt (fun ab : E' × E' => q.symm ab.2) (z,z) :=
      hqi.comp (f := Prod.snd) continuous_snd.continuousAt
    simpa [hqin] using (hf.prodMk hg').tendsto
  filter_upwards [ht.eventually hnear, ht.eventually hstay, ht.eventually hmin,
    prod_mem_nhds (q.open_target.mem_nhds hqt) (q.open_target.mem_nhds hqt)]
    with ab hseg hstay hmin hab
  have hF (x : E') (hx : x ∈ q.source) : c.symm (q x) = b.symm x := c.left_inv hx.2
  have ha : c.symm ab.1 = b.symm (q.symm ab.1) := by
    rw [← hF _ (q.map_target hab.1),q.right_inv hab.1]
  have hb : c.symm ab.2 = b.symm (q.symm ab.2) := by
    rw [← hF _ (q.map_target hab.2),q.right_inv hab.2]
  obtain ⟨_,_,C,hC,hCpos,_,_,huniq⟩ := hmin
  have hc : C.Minimizing ∧ EqOn C.pos (c.symm ∘ g.segment ab) times := by
    refine ⟨hC,fun t htt => ?_⟩
    have he := hseg.2.2 htt
    change q (g₀.segment (q.symm ab.1,q.symm ab.2) t) =
      g.segment (q (q.symm ab.1),q (q.symm ab.2)) t at he
    rw [q.right_inv hab.1,q.right_inv hab.2] at he
    rw [hCpos htt,Function.comp_apply,Function.comp_apply,← he,hF _ (hstay t htt)]
  have hta : ab.1 ∈ c.target := hab.1.1
  have htb : ab.2 ∈ c.target := hab.2.1
  refine ⟨hta,htb,?_⟩
  rw [ha,hb]
  obtain ⟨D,hD,hpos,_⟩ := (R.minimizing_iff C.pos C.length).mpr ⟨C,hC,rfl,rfl⟩
  refine ⟨D,hD, hpos ▸ hc.2, fun W hW => ?_⟩
  obtain ⟨W',hW',hwp,_⟩ := (R.minimizing_iff W.pos W.length).mp ⟨W,hW,rfl,rfl⟩
  exact hwp ▸ hpos ▸ huniq W' hW'

/-- One neighborhood of the original marked chart works for all anchored
triples. Each minimizing stage and the hull closure are the chart images
of the affine stages. Every minimizing chord uses the same affine time. -/
theorem eventually_ambient_anchored_model {ι' E' M' : Type}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [FiniteDimensional ℝ E'] [ProperSpace E'] [TopologicalSpace M'] [T2Space M']
    (G : SmoothRiemannianAtlas ι' E' M') {i : ι'} {p : M'} (hp : p ∈ (G.chart i).source)
    (g : ShortExponential (christoffelAcceleration (G.toMetricAtlas.metric i).Γ) (G.chart i p)) :
    let A := G.toMetricAtlas
    let c := A.chart i
    ∀ᶠ ab : E' × E' in 𝓝 (c p,c p),
      let S : Set E' := {c p,ab.1,ab.2}
      let Q := closure (HullInterpolation.shortHull g S)
      Q ⊆ c.target ∧ ChordClosed g Q ∧
      (∀ k, EinsteinRepeatedAmbientHull.stage A (c.symm '' S) k =
        c.symm '' HullStageDescent.stage (fun a b t => if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) S k) ∧
      closure (EinsteinRepeatedAmbientHull.hull A (c.symm '' S)) = c.symm '' Q ∧
      ∀ x ∈ Q, ∀ y ∈ Q,
        ∃ C : AffineChord A (c.symm x) (c.symm y), C.Minimizing ∧
          EqOn C.pos (c.symm ∘ g.segment (x,y)) times ∧
          ∀ D : AffineChord A (c.symm x) (c.symm y), D.Minimizing →
            EqOn D.pos C.pos times := by
  let A := G.toMetricAtlas
  let c := A.chart i
  let z := c p
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (eventually_ambient_chords_original G hp g)
  let N := (U ∩ V) ∩ c.target
  have hz : z ∈ c.target := c.map_source hp
  have hN : N ∈ 𝓝 z := inter_mem (inter_mem hU hV) (c.open_target.mem_nhds hz)
  let e := ContinuousLinearEquiv.refl ℝ E'
  obtain ⟨r,hr,htrap⟩ := exists_common_trapping_balls e g g
    (((affineAtlas G).regular i z hz).of_le (by decide)) hN
  let B := ShortHullTrapping.coordinateBall e z r
  obtain ⟨hB,hBN,_,hT,_⟩ := htrap r hr le_rfl
  filter_upwards [prod_mem_nhds hB hB] with ab hab
  let S : Set E' := {z,ab.1,ab.2}
  let H := HullInterpolation.shortHull g S
  let Q := closure H
  have hS : S ⊆ B := insert_subset_iff.mpr
    ⟨mem_of_mem_nhds hB,insert_subset_iff.mpr ⟨hab.1,singleton_subset_iff.mpr hab.2⟩⟩
  have hclosed := ShortHullTrapping.compact_closed_shortHull e g hS
    (fun ab ha hb => ⟨(hT ab ha hb).1,fun t ht => ((hT ab ha hb).2.2 t ht).1⟩)
  have hQN : Q ⊆ N := hclosed.1.trans hBN
  have hQ : ChordClosed g Q := fun x hx y hy => hclosed.2.2 (x,y) hx hy
  have hC (x : E') (hx : x ∈ Q) (y : E') (hy : y ∈ Q) :=
    (hUV (show (x,y) ∈ U ×ˢ V from ⟨(hQN hx).1.1,(hQN hy).1.2⟩)).2.2
  have hstage (n : ℕ) := ChenTeoAmbient.ambient_stages_eq_for_chart A c g S
    hclosed.2.2 (fun ab ha hb => hC ab.1 ha ab.2 hb) n
  have hH : EinsteinRepeatedAmbientHull.hull A (c.symm '' S) = c.symm '' H := by
    change (⋃ n, EinsteinRepeatedAmbientHull.stage A (c.symm '' S) n) =
      c.symm '' (⋃ n, HullStageDescent.stage (fun a b t => if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a) S n)
    rw [image_iUnion]
    exact iUnion_congr hstage
  have hdom : Q ⊆ c.target := fun _ hx => (hQN hx).2
  have hcl : closure (EinsteinRepeatedAmbientHull.hull A (c.symm '' S)) = c.symm '' Q := by
    rw [hH]
    exact (image_closure_of_isCompact hclosed.2.1 (c.continuousOn_symm.mono hdom)).symm
  exact ⟨hdom,hQ,hstage,hcl,hC⟩

/-- The Riemannian maximum bound is evaluated in the original coordinates
of the actual ambient minimizing hull. The model identifies its closure
and the affine midpoint of every minimizing chord in that closure. -/
def AmbientLocalMaximum {ι' E' M' : Type}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [FiniteDimensional ℝ E'] [TopologicalSpace M']
    (G : SmoothRiemannianAtlas ι' E' M') (p : M') : Prop :=
  let A := G.toMetricAtlas
  ∃ i, p ∈ (A.chart i).source ∧
    let c := A.chart i
    ∃ g : ShortExponential (christoffelAcceleration (A.metric i).Γ) (c p),
      ∀ᶠ ab : E' × E' in 𝓝 (c p,c p),
        let S : Set E' := {c p,ab.1,ab.2}
        let Q := closure (HullInterpolation.shortHull g S)
        Q ⊆ c.target ∧
        closure (EinsteinRepeatedAmbientHull.hull A (c.symm '' S)) = c.symm '' Q ∧
        (∀ x ∈ Q, ∀ y ∈ Q,
          ∃ C : AffineChord A (c.symm x) (c.symm y), C.Minimizing ∧
            EqOn C.pos (c.symm ∘ g.segment (x,y)) times ∧
            ∀ D : AffineChord A (c.symm x) (c.symm y), D.Minimizing →
              EqOn D.pos C.pos times) ∧
        ∃ hQ : ChordClosed g Q, HasLinearMaximum g hQ S

/-- The ambient minimizing-hull formulation of the Riemannian corollary. -/
theorem ambientLocalMaximum_iff_constant_sectional {ι' E' M' : Type}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [FiniteDimensional ℝ E'] [ProperSpace E'] [TopologicalSpace M'] [T2Space M']
    [PreconnectedSpace M'] (G : SmoothRiemannianAtlas ι' E' M')
    (hd : 2 < Module.finrank ℝ E') :
    (∀ p : M', AmbientLocalMaximum G p) ↔
    ∃ k : ℝ, ∀ i x, x ∈ (G.chart i).target →
      let m := G.toMetricAtlas.metric i
      ∀ a b : E', m.g x a a * m.g x b b - (m.g x a b)^2 ≠ 0 →
        m.g x (riemann m.Γ x a b b) a / (m.g x a a * m.g x b b - (m.g x a b)^2) = k := by
  rw [← localMaximum_iff_constant_sectional G hd]
  constructor
  · intro h p
    obtain ⟨i,hi,g,hg⟩ := h p
    refine ⟨i,hi,g,?_⟩
    filter_upwards [hg] with ab hab
    exact hab.2.2.2
  · intro h p
    obtain ⟨i,hi,g,hg⟩ := h p
    refine ⟨i,hi,g,?_⟩
    filter_upwards [hg,eventually_ambient_anchored_model G hi g] with ab hmax hmodel
    exact ⟨hmodel.1,hmodel.2.2.2.1,hmodel.2.2.2.2,hmax⟩

end

end KKM.RiemannianMidpointPaper

#print axioms KKM.RiemannianMidpointPaper.localMaximum_iff_space_form
#print axioms KKM.RiemannianMidpointPaper.eventually_ambient_chords_original

#print axioms KKM.RiemannianMidpointPaper.localMaximum_iff_constant_sectional

#print axioms KKM.RiemannianMidpointPaper.eventually_ambient_anchored_model

#print axioms KKM.RiemannianMidpointPaper.ambientLocalMaximum_iff_constant_sectional
