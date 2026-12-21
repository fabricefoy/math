import ChenTeoHull
import ShortChordOrdinaryTransfer

open Filter Set
open scoped Topology ContDiff InnerProductSpace

namespace ChenTeo

open KKM.Kerr (I X)
open KKM.ShortChordOrdinaryTransfer KKM.ShortGeodesicChart KKM.HullInterpolation
  KKM.NormalChartLength KKM.EinsteinRepeatedMinimizingHull KKM.CoordinateRicci
  KKM.CurvedNormalChart

local notation "e" => normalCoordinates.toHomeomorph

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The printed normalized Chen–Teo generators give the stated ordinary
minimizing hull in the positive metric domain. -/
theorem chen_teo_ordinary_hull :
    metricPairing metric point (direction 2) (direction 2) = 1 ∧
    metricPairing metric point (direction 3) (direction 3) = 1 ∧
    metricPairing metric point (direction 2) (direction 3) = 0 ∧
    ∃ g : ShortExponential (christoffelAcceleration (metricChristoffel metric)) point,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G := triangle g r
        let A := minimizingHull lengthConnection ((e).symm '' G)
        let Q := closure A
        (∀ n, stage lengthConnection ((e).symm '' G) n =
          (e).symm '' KKM.HullStageDescent.stage (shortInterp g) G n) ∧
        A = (e).symm '' shortHull g G ∧
        ¬ IsClosed A ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
        ∃ q ∈ Q, q ∉ A ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
          ∀ C : ChartCurve lengthConnection.domain a b, Minimizing lengthConnection C →
            ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ q := by
  classical
  have h₂ := direction_pair 2 2
  have h₃ := direction_pair 3 3
  have h₂₃ := direction_pair 2 3
  refine ⟨by simpa using h₂,by simpa using h₃,by simpa using h₂₃,?_⟩
  obtain ⟨g⟩ := exists_metric_shortExponential (metric_posDef point_domain)
    (fun i j => metric_smooth point_domain i j 2)
  refine ⟨g,?_⟩
  filter_upwards [eventually_chenTeo_hull_missing_contact g] with r hr
  let G := triangle g r
  let H := shortHull g G
  let A := minimizingHull lengthConnection ((e).symm '' G)
  let Q₀ := closure H
  let Q := closure A
  obtain ⟨hnc,hc,hi,_,_,hmin,q,hq,_,_,_,hno⟩ := hr
  have hbridge (a : X) (ha : a ∈ Q₀) (b : X) (hb : b ∈ Q₀) :
      (a,b) ∈ g.segmentDomain ∧
      (∃ C : ChartCurve lengthConnection.domain ((e).symm a) ((e).symm b),
        Minimizing lengthConnection C ∧ EqOn (fun t => e (C.pos t)) (g.segment (a,b)) (Icc 0 1)) ∧
      ∀ C : ChartCurve lengthConnection.domain ((e).symm a) ((e).symm b),
        Minimizing lengthConnection C → EqOn (fun t => e (C.pos t)) (g.segment (a,b)) (Icc 0 1) := by
    obtain ⟨C,hab,hpos,hlen,huniq⟩ := hmin a ha b hb
    refine ⟨hab,?_ ,fun D hD => huniq D hD.2 hD.1⟩
    exact minimizing_short_curve metric domainOpen (fun _ hx => metric_posDef hx)
      (fun _ hx i j => (metric_smooth hx i j 1).differentiableAt (by norm_num))
      normalCoordinates g (a,b) hab C hpos hlen
  have hstage := minimizing_stages_eq_short_stages lengthConnection e g G hbridge
  have hA : A = (e).symm '' H := by
    change (⋃ n, stage lengthConnection ((e).symm '' G) n) =
      (e).symm '' (⋃ n, KKM.HullStageDescent.stage (shortInterp g) G n)
    simp only [hstage,image_iUnion]
  have hQ : Q = (e).symm '' Q₀ := by
    change closure A = (e).symm '' closure H
    rw [hA]
    exact ((e).symm.image_closure H).symm
  change (∀ n, stage lengthConnection ((e).symm '' G) n =
      (e).symm '' KKM.HullStageDescent.stage (shortInterp g) G n) ∧
      A = (e).symm '' H ∧ ¬ IsClosed A ∧ IsCompact Q ∧ (interior Q).Nonempty ∧
      ∃ q ∈ Q, q ∉ A ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        ∀ C : ChartCurve lengthConnection.domain a b, Minimizing lengthConnection C →
          ∀ t ∈ Ioo (0 : ℝ) 1, C.pos t ≠ q
  refine ⟨hstage,hA,?_,?_,?_,(e).symm q,?_,?_,?_⟩
  · intro ha
    rw [hA] at ha
    exact hnc ((e).symm.isClosed_image.mp ha)
  · rw [hQ]
    exact hc.image (e).symm.continuous
  · rw [hQ,← (e).symm.image_interior]
    exact hi.image _
  · rw [hQ]
    exact mem_image_of_mem _ hq.1
  · rw [hA]
    rintro ⟨x,hx,he⟩
    exact hq.2 (((e).symm.injective he) ▸ hx)
  · rw [hQ]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab C hC t ht hhit
    have he := (hbridge a ha b hb).2.2 C hC (Ioo_subset_Icc_self ht)
    have hz : e (C.pos t) = q := by rw [hhit,(e).apply_symm_apply]
    exact hno a ha b hb (fun he' => hab (congrArg (fun x => (e).symm x) he')) t ht
      (he.symm.trans hz)

end ChenTeo

#print axioms ChenTeo.chen_teo_ordinary_hull
