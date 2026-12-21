import CoordinateRicci
import EinsteinRepeatedMinimizingHull

open Filter Set
open scoped Topology ContDiff InnerProductSpace

namespace KKM.ShortChordOrdinaryTransfer

open GaussLemma CurvedNormalChart ShortGeodesicChart CoordinateMetricJet
  CoordinateRicci NormalChartLength AmbientChartDistance EinsteinRepeatedMinimizingHull
  HullInterpolation

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "X" => Coords J
local notation "Y" => EuclideanSpace ℝ J

/-- A length-minimizing curve with the position of a selected short
geodesic supplies a minimizing affine chord with that position. -/
theorem minimizing_short_curve
    (G : X → Matrix J J ℝ) {V : Set X} (hV : IsOpen V)
    (hp : ∀ x ∈ V, (G x).PosDef)
    (hd : ∀ x ∈ V, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (e : Y ≃L[ℝ] X) {p : X}
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) p)
    (ab : X × X) (hab : ab ∈ g.segmentDomain) :
    let m := euclideanCoordinateConnectionIn G V hV hp hd e
    ∀ C : ChartCurve m.domain (e.symm ab.1) (e.symm ab.2),
      EqOn (fun t => e (C.pos t)) (g.segment ab) (Icc 0 1) →
      C.length m.g = piecewiseLengthDistance m.g m.domain (e.symm ab.1) (e.symm ab.2) →
      ∃ D : ChartCurve m.domain (e.symm ab.1) (e.symm ab.2),
        Minimizing m D ∧ EqOn (fun t => e (D.pos t)) (g.segment ab) (Icc 0 1) := by
  let m := euclideanCoordinateConnectionIn G V hV hp hd e
  let z := g.endpointChart.symm ab
  dsimp only
  intro C hpos hlen
  let path := g.path z
  have hpath : ContinuousOn path (Icc (0 : ℝ) 1) :=
    g.continuous_path.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hab.1.2,ht⟩)
  let D : ChartCurve m.domain (e.symm ab.1) (e.symm ab.2) :=
    ⟨fun t => e.symm (g.segment ab t),fun t => e.symm (path t).2,
      congrArg e.symm (g.segment_zero hab),congrArg e.symm (g.segment_one hab),by
        intro t ht
        change e.symm (g.segment ab t) ∈ m.domain
        rw [← hpos ht,e.symm_apply_apply]
        exact C.mem ht,by
        intro t ht
        have h := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t
          (g.follows z hab.1.2 t ht)
        exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h,
      e.symm.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hpath)⟩
  have hEq : EqOn D.pos C.pos (Icc (0:ℝ) 1) := by
    intro t ht
    change e.symm (g.segment ab t) = C.pos t
    rw [← hpos ht,e.symm_apply_apply]
  have hDlen : D.length m.g = C.length m.g := by
    unfold ChartCurve.length
    apply intervalIntegral.integral_congr
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hdiff := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) t htI
    have hvel : D.vel t = C.vel t :=
      ((D.deriv t htI).derivWithin hdiff).symm.trans
        ((derivWithin_congr hEq (hEq htI)).trans ((C.deriv t htI).derivWithin hdiff))
    change Real.sqrt (m.g (D.pos t) (D.vel t) (D.vel t)) =
      Real.sqrt (m.g (C.pos t) (C.vel t) (C.vel t))
    rw [hEq htI,hvel]
  have hDaff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D.vel
      (-(m.Γ (D.pos t) (D.vel t) (D.vel t))) (Icc 0 1) t := by
    intro t ht
    have h := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t
      (g.follows z hab.1.2 t ht)
    have hv := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h
    change HasDerivWithinAt D.vel (e.symm (-(metricChristoffel G (path t).1
      (path t).2 (path t).2))) (Icc 0 1) t at hv
    convert hv using 1
    change -(e.symm (metricChristoffel G (e (e.symm (path t).1))
      (e (e.symm (path t).2)) (e (e.symm (path t).2)))) = _
    simp
  refine ⟨D,⟨hDlen.trans hlen,hDaff⟩,?_⟩
  intro t _
  exact e.apply_symm_apply _

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

noncomputable def shortInterp {A : F × F → F} {p : F}
    (g : ShortExponential A p) (a b : F) (t : Icc (0:ℝ) 1) : F := by
  classical
  exact if (a,b) ∈ g.segmentDomain then g.segment (a,b) t else a

/-- Agreement on closure endpoints identifies every ordinary minimizing
stage with the associated short stage under the coordinate equivalence. -/
theorem minimizing_stages_eq_short_stages
    (m : MetricConnection E) (e : E ≃ₜ F)
    {A : F × F → F} {p : F} (g : ShortExponential A p) (S : Set F)
    (h : ∀ a ∈ closure (shortHull g S), ∀ b ∈ closure (shortHull g S),
      (a,b) ∈ g.segmentDomain ∧
      (∃ C : ChartCurve m.domain (e.symm a) (e.symm b),
        Minimizing m C ∧ EqOn (fun t => e (C.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
      ∀ C : ChartCurve m.domain (e.symm a) (e.symm b), Minimizing m C →
        EqOn (fun t => e (C.pos t)) (g.segment (a,b)) (Icc 0 1)) (n : ℕ) :
    stage m (e.symm '' S) n = e.symm '' HullStageDescent.stage (shortInterp g) S n := by
  classical
  let J := HullStageDescent.stage (shortInterp g) S
  change stage m (e.symm '' S) n = e.symm '' J n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hQ (z : F) (hz : z ∈ J n) : z ∈ closure (shortHull g S) :=
      subset_closure (mem_iUnion.mpr ⟨n,hz⟩)
    ext y
    constructor
    · rintro (hy | ⟨a,ha,b,hb,C,hC,t,ht,rfl⟩)
      · obtain ⟨x,hx,rfl⟩ := ih ▸ hy
        exact ⟨x,Or.inl hx,rfl⟩
      · obtain ⟨a',ha',rfl⟩ := ih ▸ ha
        obtain ⟨b',hb',rfl⟩ := ih ▸ hb
        obtain ⟨hab,_,heq⟩ := h a' (hQ a' ha') b' (hQ b' hb')
        refine ⟨g.segment (a',b') t,Or.inr ⟨a',ha',b',hb',⟨t,ht⟩,?_⟩,?_⟩
        · simp [shortInterp,hab]
        · rw [← heq C hC ht,e.symm_apply_apply]
    · rintro ⟨x,hx,rfl⟩
      rcases hx with hx | ⟨a,ha,b,hb,t,he⟩
      · exact Or.inl (ih.symm ▸ mem_image_of_mem _ hx)
      · obtain ⟨hab,⟨C,hC,hpos⟩,_⟩ := h a (hQ a ha) b (hQ b hb)
        refine Or.inr ⟨e.symm a,ih.symm ▸ mem_image_of_mem _ ha,
          e.symm b,ih.symm ▸ mem_image_of_mem _ hb,C,hC,t,t.property,?_⟩
        have he' : g.segment (a,b) t = x := by simpa [shortInterp,hab] using he
        rw [← he',← hpos t.property,e.symm_apply_apply]

end KKM.ShortChordOrdinaryTransfer
