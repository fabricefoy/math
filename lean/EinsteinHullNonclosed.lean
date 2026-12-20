import EinsteinHullInterior
import ThreePointHullDimension

/-! Nonclosedness for every finite noncollinear configuration in the
trapping neighborhood of a good four-dimensional Einstein jet. -/

open Filter Set Module
open scoped Topology

namespace KKM.EinsteinHullNonclosed

open ShortGeodesicChart ShortHullContact ShortSegmentMinimization ShortHullTrapping
  HullInterpolation CovariantJacobi AffineSubchord TangentChord ShortChordCones
  EinsteinFourJetChord EinsteinRankOneDescent EinsteinHullInterior VariationalFlow WeylFlatJoin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open private KKM.EinsteinRankOneDescent.PairAffine KKM.EinsteinRankOneDescent.EndpointCones
  KKM.EinsteinRankOneDescent.RadialData KKM.EinsteinRankOneDescent.LocalRankExclusion
  KKM.EinsteinRankOneDescent.collinear_at_join KKM.EinsteinRankOneDescent.frontier_lineality_ne_top
  KKM.EinsteinRankOneDescent.nonzero_velocity KKM.EinsteinRankOneDescent.affine_between
  KKM.EinsteinRankOneDescent.eventually_pair_affine KKM.EinsteinRankOneDescent.pairs_near_of_coordinateBall
  KKM.EinsteinRankOneDescent.brackets_reverse from EinsteinRankOneDescent
open private KKM.EinsteinHullInterior.opposite_log_segment from EinsteinHullInterior

local notation "PairAffine" => KKM.EinsteinRankOneDescent.PairAffine
local notation "EndpointCones" => KKM.EinsteinRankOneDescent.EndpointCones
local notation "RadialData" => KKM.EinsteinRankOneDescent.RadialData
local notation "LocalRankExclusion" => KKM.EinsteinRankOneDescent.LocalRankExclusion

private theorem zero_time : (0 : ℝ) ∈ Icc 0 1 := by simp
private theorem one_time : (1 : ℝ) ∈ Icc 0 1 := by simp
private theorem half_time : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num

/-- The local finite-set condition uses the minimizing segments in the
same endpoint chart as the hull. An empty set is excluded. -/
def Noncollinear {A : E × E → E} {p : E} (g : ShortExponential A p) (S : Set E) : Prop :=
  S.Nonempty ∧ ¬ ∃ a ∈ S, ∃ b ∈ S, S ⊆ g.segment (a,b) '' Icc 0 (1 : ℝ)

private theorem log_of_subsegment {A : E × E → E} {p : E}
    (g : ShortExponential A p) {a b x y : E} (hab : PairAffine g a b)
    (hxy : (x,y) ∈ g.segmentDomain) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hx : g.segment (a,b) s = x) (hy : g.segment (a,b) t = y) :
    pairLog g x y = (t-s) • (g.path (g.endpointChart.symm (a,b)) s).2 := by
  have he := KKM.EinsteinRankOneDescent.affine_between g hab.2.1 hs ht hx hy zero_time
  simpa only [AffineSubchord.affinePhase,mul_zero,add_zero,g.initial _ hxy.1.2,pairLog] using
    congrArg Prod.snd he

private theorem chord_velocity_ne_zero {A : E × E → E} {p a b : E} (g : ShortExponential A p)
    (hab : PairAffine g a b) (hne : a ≠ b) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (g.path (g.endpointChart.symm (a,b)) t).2 ≠ 0 := by
  apply KKM.EinsteinRankOneDescent.nonzero_velocity g hab.2.1 _ ht
  change g.segment (a,b) 0 ≠ g.segment (a,b) 1
  rwa [g.segment_zero hab.1,g.segment_one hab.1]

private theorem bracket_of_opposite_logs {A : E × E → E} {p x a b : E}
    (g : ShortExponential A p) (hax : PairAffine g a x) (hxa : PairAffine g x a)
    (hbx : PairAffine g b x) (hxb : PairAffine g x b) (hba : PairAffine g b a)
    {c : ℝ} (hc : 0 < c) (he : pairLog g x b = (-c) • pairLog g x a) :
    ∃ t ∈ Ioo (0 : ℝ) 1, g.segment (a,b) t = x := by
  by_cases hle : c ≤ 1
  · exact KKM.EinsteinHullInterior.opposite_log_segment g hax hxa hxb.1 hc hle he
  have he' : pairLog g x a = (-c⁻¹) • pairLog g x b := by
    rw [he,smul_smul,neg_mul_neg,inv_mul_cancel₀ hc.ne',one_smul]
  have hh := KKM.EinsteinHullInterior.opposite_log_segment g hbx hxb hxa.1 (inv_pos.mpr hc)
    ((inv_le_one₀ hc).2 (le_of_not_ge hle)) he'
  exact KKM.EinsteinRankOneDescent.brackets_reverse g hba hh

section Rank

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem rank_one_of_open_chord {Γ : Symbols E} {p : E}
    (e : E ≃L[ℝ] F) (hE : finrank ℝ E = 4)
    (g : ShortExponential (christoffelAcceleration Γ) p) {Q : Set E}
    (hcompact : IsCompact Q) (hrad : RadialData g Q)
    (hseg : ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ Q)
    (hInt : interior Q = ∅) {a b : E} (ha : a ∈ Q) (hb : b ∈ Q)
    (hab : PairAffine g a b) (hR : LocalRankExclusion g (g.endpointChart.symm (a,b)))
    (hne : a ≠ b) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    finrank ℝ (chordLineality Q (g.segment (a,b) t)) = 1 := by
  let z := g.endpointChart.symm (a,b)
  let q := g.segment (a,b) t
  let L := chordLineality Q q
  have hpath : ∀ s ∈ Icc 0 (1 : ℝ), (g.path z s).1 ∈ Q := hseg a ha b hb
  have hvel := chord_velocity_ne_zero g hab hne (Ioo_subset_Icc_self ht)
  have h12 : (g.path z t).2 ∈ L :=
    Submodule.subset_span (interior_velocity_lineality g hab.1.1.2 hpath ht)
  have hpos : 0 < finrank ℝ L := by
    letI : Nontrivial L := ⟨⟨⟨_,h12⟩,0,fun h => hvel (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hf : q ∈ frontier Q := ⟨subset_closure (hpath t (Ioo_subset_Icc_self ht)),by simp [hInt]⟩
  have hlt : finrank ℝ L < 4 := by
    have hle := Submodule.finrank_le L
    rw [hE] at hle
    by_contra! h
    exact KKM.EinsteinRankOneDescent.frontier_lineality_ne_top e g hcompact hrad hseg hf
      (Submodule.eq_top_of_finrank_eq (by rw [hE]; exact le_antisymm hle h))
  have hn : finrank ℝ L ≠ 2 ∧ finrank ℝ L ≠ 3 :=
    hR Q (fun ab _ h₁ h₂ => hseg ab.1 h₁ ab.2 h₂) hpath t ht hvel
  obtain ⟨h₂,h₃⟩ := hn
  change finrank ℝ L = 1
  omega

set_option maxHeartbeats 1250000 in
/-- If every open chord has lineality rank one, the logarithms of the
generators at the midpoint of one edge lie on a common line. Extremal
generators on this line bracket the whole finite set. -/
private theorem generator_segment_of_empty_interior
    (e : E ≃L[ℝ] F) (hE : finrank ℝ E = 4) {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    {Q S : Set E} (hcompact : IsCompact Q) (hrad : RadialData g Q)
    (hseg : ∀ a ∈ Q, ∀ b ∈ Q, ∀ t ∈ Icc 0 (1 : ℝ), g.segment (a,b) t ∈ Q)
    (hAff : ∀ a ∈ Q, ∀ b ∈ Q, PairAffine g a b)
    (hCone : ∀ a ∈ Q, ∀ b ∈ Q, EndpointCones g Q (g.endpointChart.symm (a,b)))
    (hRank : ∀ a ∈ Q, ∀ b ∈ Q, LocalRankExclusion g (g.endpointChart.symm (a,b)))
    (hInt : interior Q = ∅) (hS : S ⊆ Q) (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, S ⊆ g.segment (a,b) '' Icc 0 (1 : ℝ) := by
  classical
  obtain ⟨b,hb⟩ := hne
  by_cases hs : ∀ c ∈ S, c = b
  · refine ⟨b,hb,b,hb,fun a ha => ⟨0,zero_time,?_⟩⟩
    exact (g.segment_zero (hAff b (hS hb) b (hS hb)).1).trans (hs a ha).symm
  push_neg at hs
  obtain ⟨c,hc,hcb⟩ := hs
  let s : ℝ := 1 / 2
  let x := g.segment (b,c) s
  let w := g.endpointChart.symm (b,c)
  let T := (g.path w s).2
  have hs' := Ioo_subset_Icc_self half_time
  have hxQ : x ∈ Q := hseg b (hS hb) c (hS hc) s hs'
  have hbc := hAff b (hS hb) c (hS hc)
  have hT : T ≠ 0 := chord_velocity_ne_zero g hbc (Ne.symm hcb) hs'
  have hbLog : pairLog g x b = (0-s) • T :=
    log_of_subsegment g hbc (hAff x hxQ b (hS hb)).1 hs' zero_time rfl (g.segment_zero hbc.1)
  have hcLog : pairLog g x c = (1-s) • T :=
    log_of_subsegment g hbc (hAff x hxQ c (hS hc)).1 hs' one_time rfl (g.segment_one hbc.1)
  have all_logs (a : S) : ∃ k : ℝ, pairLog g x a = k • T := by
    have haQ := hS a.property
    have hax := hAff a haQ x hxQ
    have hxa := hAff x hxQ a haQ
    by_cases ha : (a : E) = x
    · exact ⟨0,by rw [ha,pairLog_diagonal g (hAff x hxQ x hxQ).1,zero_smul]⟩
    let z := g.endpointChart.symm (a,x)
    have hr := rank_one_of_open_chord e hE g hcompact hrad hseg hInt haQ hxQ hax
      (hRank a haQ x hxQ) ha half_time
    have hv := chord_velocity_ne_zero g hax ha one_time
    have hh : (g.path w s).1 = (g.path z 1).1 := (g.segment_one hax.1).symm
    obtain ⟨k,hk⟩ := KKM.EinsteinRankOneDescent.collinear_at_join g hax.1.1.2 hbc.1.1.2
      (hseg a haQ x hxQ) (hseg b (hS hb) c (hS hc))
      (hCone a haQ x hxQ) half_time half_time hh hr hv
    have hk0 : k ≠ 0 := by
      intro h
      exact hT (by simpa only [T,h,zero_smul] using hk.symm)
    have hrev := log_of_subsegment g hax hxa.1 one_time zero_time
      (g.segment_one hax.1) (g.segment_zero hax.1)
    refine ⟨-k⁻¹,?_⟩
    rw [hrev,← show k • (g.path z 1).2 = T from hk,smul_smul,neg_mul,inv_mul_cancel₀ hk0,zero_sub]
  choose f hf using all_logs
  letI := hfin.fintype
  letI : Nonempty S := ⟨⟨b,hb⟩⟩
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image (Finset.univ : Finset S) f Finset.univ_nonempty
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image (Finset.univ : Finset S) f Finset.univ_nonempty
  have hmin (a : S) := hu a (Finset.mem_univ a)
  have hmax (a : S) := hv a (Finset.mem_univ a)
  have heq {k l : ℝ} (he : k • T = l • T) : k = l := by
    have hz : (k-l) • T = 0 := by rw [sub_smul,he,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hT)
  have fb : f ⟨b,hb⟩ = 0 - s := heq ((hf ⟨b,hb⟩).symm.trans hbLog)
  have fc : f ⟨c,hc⟩ = 1 - s := heq ((hf ⟨c,hc⟩).symm.trans hcLog)
  have hn : f u < 0 := (hmin ⟨b,hb⟩).trans_lt (by rw [fb]; norm_num [s])
  have hp : 0 < f v := (show 0 < f ⟨c,hc⟩ by rw [fc]; norm_num [s]).trans_le (hmax ⟨c,hc⟩)
  have huQ := hS u.property
  have hvQ := hS v.property
  let k := f v / (-f u)
  have hk : 0 < k := div_pos hp (neg_pos.mpr hn)
  have hop : pairLog g x v = (-k) • pairLog g x u := by
    have hh : (-k) * f u = f v := by dsimp [k]; field_simp [hn.ne]
    rw [hf u,hf v,smul_smul,hh]
  obtain ⟨t,ht,hxt⟩ := bracket_of_opposite_logs g (hAff u huQ x hxQ) (hAff x hxQ u huQ)
    (hAff v hvQ x hxQ) (hAff x hxQ v hvQ) (hAff v hvQ u huQ) hk hop
  have himage (d : E) (hd : d ∈ Q) (a : E) (haQ : a ∈ Q)
      {l : ℝ} (hl : l ∈ Icc 0 1) (he : pairLog g x a = l • pairLog g x d) :
      g.segment (x,d) l = a := by
    rw [← (hrad.2 x hxQ d hd).2 l hl,← he,endpoint_log g (hAff x hxQ a haQ).1.1.1]
  have hsub (d : E) {r : ℝ} (hr : r ∈ Icc 0 1)
      (he : g.segment (u,v) r = d) :
      (g.segment (x,d) '' Icc 0 (1 : ℝ)) ⊆ g.segment (u,v) '' Icc 0 (1 : ℝ) := by
    rintro a ⟨l,hl,rfl⟩
    have hh := KKM.EinsteinRankOneDescent.affine_between g (hAff u huQ v hvQ).2.1
      (Ioo_subset_Icc_self ht) hr hxt he hl
    have hm : t + (r-t)*l ∈ Icc (0 : ℝ) 1 := by
      have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 (Ioo_subset_Icc_self ht) hr
        (sub_nonneg.mpr hl.2) hl.1 (show 1-l+l=1 by ring)
      convert h using 1
      simp only [smul_eq_mul]
      ring
    exact ⟨_,hm,(congrArg Prod.fst hh).symm⟩
  refine ⟨u,u.property,v,v.property,?_⟩
  intro a ha
  let A : S := ⟨a,ha⟩
  by_cases hs : f A ≤ 0
  · have hl : f A / f u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg_iff.mpr (Or.inr ⟨hs,hn.le⟩),(div_le_iff_of_neg hn).2 (by simpa using hmin A)⟩
    have hh : pairLog g x a = (f A / f u) • pairLog g x u := by
      rw [hf u,show pairLog g x a = f A • T from hf A,smul_smul,div_mul_cancel₀ _ hn.ne]
    exact hsub u zero_time (g.segment_zero (hAff u huQ v hvQ).1)
      ⟨_,hl,himage u huQ a (hS ha) hl hh⟩
  · have hl : f A / f v ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (le_of_not_ge hs) hp.le,(div_le_iff₀ hp).2 (by simpa using hmax A)⟩
    have hh : pairLog g x a = (f A / f v) • pairLog g x v := by
      rw [hf v,show pairLog g x a = f A • T from hf A,smul_smul,div_mul_cancel₀ _ hp.ne']
    exact hsub v one_time (g.segment_one (hAff u huQ v hvQ).1)
      ⟨_,hl,himage v hvQ a (hS ha) hl hh⟩

end Rank

open ENNReal

private theorem dimH_segment_le_one {A : E × E → E} {p : E}
    (g : ShortExponential A p) {a b : E} (hdom : (a,b) ∈ g.segmentDomain) :
    dimH (g.segment (a,b) '' Icc (0 : ℝ) 1) ≤ 1 := by
  let z := g.endpointChart.symm (a,b)
  have hw (t : ℝ) (ht : t ∈ Icc 0 1) := g.follows z hdom.1.2 t ht
  have hcont : ContinuousOn (fun t => (g.path z t).2) (Icc 0 1) :=
    continuous_snd.comp_continuousOn fun t ht => (hw t ht).continuousWithinAt
  obtain ⟨t,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0,zero_time⟩) hcont.nnnorm
  have hL : LipschitzOnWith ‖(g.path z t).2‖₊ (g.segment (a,b)) (Icc 0 1) :=
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hw t ht).fst) fun t ht => hmax ht
  exact hL.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)

/-- A finite union of generator segments has Hausdorff dimension at most one. -/
theorem dimH_generatorSegments_le_one {A : E × E → E} {p : E}
    (g : ShortExponential A p) {S : Set E} (hS : S.Finite)
    (hdom : ∀ a ∈ S, ∀ b ∈ S, (a,b) ∈ g.segmentDomain) :
    dimH (generatorSegments g S) ≤ 1 := by
  letI := hS.fintype
  let D (ab : S × S) : Set E := g.segment (ab.1,ab.2) '' Icc (0 : ℝ) 1
  have hsub : generatorSegments g S ⊆ ⋃ ab : S × S, D ab := by
    rintro x ⟨a,ha,b,hb,t,ht,he⟩
    exact mem_iUnion.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩),t,ht,he⟩
  apply (dimH_mono hsub).trans
  rw [dimH_iUnion]
  exact iSup_le fun ab => dimH_segment_le_one g (hdom ab.1 ab.1.property ab.2 ab.2.property)

/-- A compact set with interior in four dimensions has a boundary
point outside all the finitely many generator segments. -/
theorem exists_boundary_off_generatorSegments [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = 4) {A : E × E → E} {p : E}
    (g : ShortExponential A p) {S Q : Set E}
    (hQ : IsCompact Q) (hi : (interior Q).Nonempty) (hS : S.Finite)
    (hdom : ∀ a ∈ S, ∀ b ∈ S, (a,b) ∈ g.segmentDomain) :
    ∃ x ∈ frontier Q, x ∉ generatorSegments g S := by
  by_contra! h
  have h₁ := ComplexHullBoundary.three_le_dimH_frontier hE hQ hi
  exact (by norm_num : ¬ ((3 : ℝ≥0∞) ≤ 1))
    (h₁.trans ((dimH_mono h).trans (dimH_generatorSegments_le_one g hS hdom)))

open EinsteinFourJetIncidence (Good)
open EinsteinFourJetSection (Parameters parametrization)
open CoordinateMetricJet EinsteinRadialHull
open EinsteinCubicVariation (metricThirdPart)

local notation "ι4" => EinsteinStationarySecondJet.I
local notation "V4" => EinsteinFourJetIncidence.V

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Every finite noncollinear generator set in one good Einstein trapping
neighborhood has a nonclosed ordinary hull with compact four-dimensional
closure. A point of its boundary lies outside every original segment. -/
theorem exists_trap_nonclosed_hulls_of_noncollinear
    (κ : ℝ) (j : Parameters) (hGood : Good (parametrization κ j))
    (G : V4 → Matrix ι4 ι4 ℝ) {O : Set V4} (hO : IsOpen O) (h₀ : (0 : V4) ∈ O)
    (hp : ∀ x ∈ O, (G x).PosDef)
    (hg : ∀ x ∈ O, ∀ i k, ContDiffAt ℝ 4 (fun y => G y i k) x)
    (hI : G 0 = 1) (hD : ∀ i k l, D i (fun y => G y k l) 0 = 0)
    (hA : (parametrization κ j).1 = metricSecondPart G 0)
    (hC : (parametrization κ j).2.1 = metricThirdPart G)
    (hB : (parametrization κ j).2.2.val = metricFourthPart G 0)
    (g : ShortExponential (christoffelAcceleration (metricChristoffel G)) 0) :
    let hreg := fun x hx i k => (hg x hx i k).differentiableAt (by decide)
    ∃ R > (0 : ℝ), ∀ r ≤ R, ∀ S ⊆ coordinateBall ec (0 : V4) r,
      S.Finite → Noncollinear g S →
      let H := shortHull g S
      let Q := closure H
      IsCompact Q ∧ (interior Q).Nonempty ∧ dimH Q = 4 ∧
      H = interior Q ∪ generatorSegments g S ∧ ¬ IsClosed H ∧
      (∃ x ∈ frontier Q, x ∉ generatorSegments g S ∧ x ∉ H) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, AmbientMinimizer hO hp hreg g a b := by
  dsimp only
  let Γ := metricChristoffel G
  let hreg (x : V4) (hx : x ∈ O) (i k : ι4) := (hg x hx i k).differentiableAt (by decide)
  let m := coordinateMetricConnection G O hO hp hreg
  have hΓ : ContDiffAt ℝ 2 Γ (0 : V4) :=
    metricChristoffel_contDiffAt_succ (n := 2) (hp _ h₀)
      (fun i k => (hg _ h₀ i k).of_le (by decide))
  have hsym : ∀ᶠ x in 𝓝 (0 : V4), ∀ u v, Γ x u v = Γ x v u :=
    (show ∀ᶠ x in 𝓝 (0 : V4), x ∈ O from hO.mem_nhds h₀).mono fun x hx =>
      m.torsion_free x hx
  have hquad (x v : V4) (k : ℝ) :
      christoffelAcceleration Γ (x,k • v) = k ^ 2 • christoffelAcceleration Γ (x,v) := by
    simp [christoffelAcceleration,map_smul,smul_smul,← smul_neg,pow_two]
  have hphase (P : V4 × V4 → Prop) (hP : ∀ᶠ z in 𝓝 ((0 : V4),(0 : V4)), P z) :
      ∀ᶠ ab in 𝓝 ((0 : V4),(0 : V4)), P (g.endpointChart.symm ab) := by
    have he := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at he
    have h := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    exact h.tendsto.eventually (he.symm ▸ hP)
  have hRank := hphase (LocalRankExclusion g)
    (eventually_no_intermediate_chord_rank κ j hGood G hO h₀ hp hg hI hD hA hC hB g)
  have hCone := hphase _ (short_chord_cone_geometry g hΓ hsym)
  obtain ⟨U,hU,hU0,hdiag,hpair⟩ := exists_contact_neighborhood g (christoffel_spray_contDiffAt hΓ) hquad
  have hN : ∀ᶠ x : V4 in 𝓝 0, x ∈ U := hU.mem_nhds hU0
  have hNear : ∀ᶠ ab : V4 × V4 in 𝓝 (0,0), ab.1 ∈ U ∧ ab.2 ∈ U :=
    (continuous_fst.continuousAt (x := ((0 : V4),(0 : V4))).eventually hN).and
      (continuous_snd.continuousAt (x := ((0 : V4),(0 : V4))).eventually hN)
  obtain ⟨δ,hδ,hlocal⟩ := KKM.EinsteinRankOneDescent.pairs_near_of_coordinateBall (ec (ι := ι4))
    ((KKM.EinsteinRankOneDescent.eventually_pair_affine g hΓ).and (hNear.and (hRank.and hCone)))
  obtain ⟨ρ,hρ,htrap⟩ := exists_coordinateBalls_trapping (ec (ι := ι4)) g hΓ.continuousAt
  obtain ⟨σ,hσ,hFormula⟩ :=
    exists_trap_hull_eq_interior_union_generator_segments κ j hGood G hO h₀ hp hg hI hD hA hC hB g
  refine ⟨min (min δ ρ) σ,lt_min (lt_min hδ hρ) hσ,?_⟩
  intro r hr S hS hfin hnon
  let H := shortHull g S
  let Q := closure H
  have hr₁ := hr.trans (min_le_left _ _)
  obtain ⟨hbound,hcompact,hseg⟩ := compact_closed_shortHull (ec (ι := ι4)) g hS
    (htrap r (hr₁.trans (min_le_right _ _)))
  obtain ⟨_,hEq,hMin⟩ := hFormula r (hr.trans (min_le_right _ _)) S hS
  have hS' : S ⊆ Q := (subset_shortHull g S).trans subset_closure
  have hsmall : Q ⊆ coordinateBall (ec (ι := ι4)) (0 : V4) δ :=
    fun q hq => (hbound hq).trans (hr₁.trans (min_le_left _ _))
  have loc (a : V4) (ha : a ∈ Q) (b : V4) (hb : b ∈ Q) :=
    hlocal a (hsmall ha) b (hsmall hb)
  have hconv (a : V4 × V4) (_ : a ∈ g.segmentDomain) (ha : a.1 ∈ Q) (hb : a.2 ∈ Q) :=
    (hseg a ha hb).2
  have hC' (a : V4) (ha : a ∈ Q) (b : V4) (hb : b ∈ Q) :
      EndpointCones g Q (g.endpointChart.symm (a,b)) := by
    obtain ⟨P,htr,_,hend,_,_⟩ := (loc a ha b hb).2.2.2.2 Q hconv (hseg (a,b) ha hb).2
    exact ⟨P,htr,hend⟩
  have hrad : RadialData g Q := by
    refine ⟨fun a ha => hdiag a (loc a ha a ha).2.1.1,?_⟩
    intro a ha b hb
    obtain ⟨hd,hh⟩ := hpair a (loc a ha b hb).2.1.1 b (loc a ha b hb).2.1.2
    exact ⟨hd,fun s hs => (hh s hs).2⟩
  have hdim : finrank ℝ V4 = 4 := by
    change finrank ℝ (Fin 4 → ℝ) = 4
    simp [Module.finrank_pi]
  have hi : (interior Q).Nonempty := by
    by_contra! he
    exact hnon.2 (generator_segment_of_empty_interior (ec (ι := ι4)) hdim g hcompact hrad
      (fun a ha b hb => (hseg (a,b) ha hb).2) (fun a ha b hb => (loc a ha b hb).1)
      hC' (fun a ha b hb => (loc a ha b hb).2.2.1) he hS' hfin hnon.1)
  have hd : dimH Q = 4 := by rw [Real.dimH_of_nonempty_interior hi,hdim]; norm_num
  obtain ⟨x,hx,hxedge⟩ := exists_boundary_off_generatorSegments hdim g hcompact hi hfin
    (fun a ha b hb => (hseg (a,b) (hS' ha) (hS' hb)).1)
  have hxH : x ∉ H := by
    change x ∉ shortHull g S
    rw [hEq]
    exact fun h => h.elim hx.2 hxedge
  have hn : ¬ IsClosed H := fun h => hxH (by
    have hh : x ∈ closure (closure H) := hx.1
    have hxQ : x ∈ closure H := by simpa only [closure_closure] using hh
    rwa [h.closure_eq] at hxQ)
  exact ⟨hcompact,hi,hd,hEq,hn,⟨x,hx,hxedge,hxH⟩,hMin⟩

end KKM.EinsteinHullNonclosed

#print axioms KKM.EinsteinHullNonclosed.exists_boundary_off_generatorSegments
#print axioms KKM.EinsteinHullNonclosed.exists_trap_nonclosed_hulls_of_noncollinear
