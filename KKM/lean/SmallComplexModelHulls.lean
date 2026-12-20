import ComplexTangentIdentification
import ConstantGapRayHull
import ComplexHyperbolicPlaneTransfer
import FubiniStudyFace

/-! Nonclosed model triples in arbitrarily small trapping balls. -/

open Complex Filter Set Metric
open scoped ComplexConjugate InnerProductSpace Topology LinearAlgebra.Projectivization

namespace KKM.ComplexSpaceFormJacobi

open ComplexHullBoundary HullStageDescent EinsteinConstantGap
open ComplexHyperbolic in
private theorem ch_closedBall_convex {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {r : ℝ} (hr : 0 ≤ r) :
    ChordConvex {q : Point W | chDist (point chOrigin) q ≤ r} := by
  have hmem (X : NegativeUnit W) :
      chDist (point chOrigin) (point X) ≤ r ↔ ‖X.1.1‖ ≤ Real.cosh r := by
    letI : MetricSpace (Point W) := metricSpace
    have he : Real.cosh (chDist (point chOrigin) (point X)) = ‖X.1.1‖ := by
      rw [cosh_chDist_point]
      simp [chOrigin,pair]
    have hn : 0 ≤ chDist (point chOrigin) (point X) :=
      show 0 ≤ dist (point chOrigin) (point X) from dist_nonneg
    rw [← he,Real.cosh_le_cosh,abs_of_nonneg hn,abs_of_nonneg hr]
  intro X U hu ho L hX hY t ht
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · simpa only [← ht₀,lineLift_zero] using hX
  have hL := ht₀.trans_le ht.2
  let Y := lineLift X U hu ho L
  let a := Real.sinh (L-t) / Real.sinh L
  let b := Real.sinh t / Real.sinh L
  have hs := Real.sinh_pos_iff.mpr hL
  have hs₀ := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.2)
  have hs₁ := Real.sinh_nonneg_iff.mpr ht.1
  have ha : 0 ≤ a := div_nonneg hs₀ hs.le
  have hb : 0 ≤ b := div_nonneg hs₁ hs.le
  have hab : a+b ≤ 1 := by
    dsimp [a,b]
    rw [← add_div,div_le_one hs]
    have he := Real.sinh_add (L-t) t
    rw [sub_add_cancel] at he
    rw [he]
    nlinarith only [mul_nonneg hs₀ (sub_nonneg.mpr (Real.one_le_cosh t)),
      mul_nonneg hs₁ (sub_nonneg.mpr (Real.one_le_cosh (L-t)))]
  apply (hmem _).mpr
  change ‖(line X.1 U t).1‖ ≤ Real.cosh r
  rw [line_eq_positive_mix X.1 U hL t]
  change ‖(a : ℂ)*X.1.1 + (b : ℂ)*Y.1.1‖ ≤ _
  calc
    _ ≤ ‖(a : ℂ)*X.1.1‖ + ‖(b : ℂ)*Y.1.1‖ := norm_add_le _ _
    _ = a*‖X.1.1‖ + b*‖Y.1.1‖ := by
      rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    _ ≤ (a+b)*Real.cosh r := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ((hmem X).mp hX) ha)
        (mul_le_mul_of_nonneg_left ((hmem Y).mp hY) hb)
    _ ≤ Real.cosh r := mul_le_of_le_one_left (Real.cosh_pos r).le hab

private noncomputable def cpBasis : OrthonormalBasis (Fin 3) ℂ (CPLift ModelTangent) :=
  (((Basis.singleton (Fin 1) ℂ).toOrthonormalBasis (by
    constructor
    · intro i
      rw [Basis.singleton_apply,norm_one]
    · intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim)).prod
      (EuclideanSpace.basisFun (Fin 2) ℂ)).reindex finSumFinEquiv

noncomputable local instance : MetricSpace (ℙ ℂ (CPLift ModelTangent)) :=
  FubiniStudy.metricSpace
noncomputable local instance : MetricSpace (ComplexHyperbolic.Point ModelTangent) :=
  ComplexHyperbolic.metricSpace

private theorem cpBasis_zero : FubiniStudy.frameUnit cpBasis 0 = cpOrigin := by
  apply Subtype.ext
  change cpBasis 0 = (WithLp.equiv 2 (ℂ × ModelTangent)).symm (1,0)
  have h : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := by
    apply (finSumFinEquiv (m := 1) (n := 2)).injective
    rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_left]
    rfl
  rw [cpBasis,OrthonormalBasis.reindex_apply,h,OrthonormalBasis.prod_apply]
  simp [OrthonormalBasis.coe_mk,Basis.singleton_apply]
  rfl


private theorem cpChart_zero : cpChart (0 : ModelTangent) = FubiniStudy.ray cpOrigin := by
  have hmem : FubiniStudy.ray cpOrigin ∈ (cpChart (V := ModelTangent)).target :=
    FubiniStudy.chartBase_mem _
  have h := (cpChart (V := ModelTangent)).right_inv hmem
  have h₀ := cpChart_inv_ray (cpOrigin (V := ModelTangent))
  change (cpChart (V := ModelTangent)).symm (FubiniStudy.ray cpOrigin) =
    affinePosition ((1,0) : ℂ × ModelTangent) at h₀
  simp [affinePosition] at h₀
  rwa [h₀] at h

/-- Reflected CP² triples can be placed inside any prescribed open
neighborhood of the model center, together with their hull closures. -/
theorem exists_small_cp_hull {U : Set (ℙ ℂ (CPLift ModelTangent))}
    (hU : U ∈ 𝓝 (cpChart (0 : ModelTangent))) :
    ∃ x y z : ℙ ℂ (CPLift ModelTangent),
      let Q := closure (hull FubiniStudy.chordInterp {x,y,z})
      Q ⊆ U ∧ IsCompact Q ∧ ¬ IsClosed (hull FubiniStudy.chordInterp {x,y,z}) := by
  let O := FubiniStudy.ray (cpOrigin (V := ModelTangent))
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp (show U ∈ 𝓝 O by change U ∈ 𝓝 (FubiniStudy.ray cpOrigin); rwa [← cpChart_zero])
  let ρ := min (δ/2) (Real.pi/16)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hρπ : ρ < Real.pi/8 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  let B : Set (ℙ ℂ (CPLift ModelTangent)) := closedBall O ρ
  have hB : IsClosed B := isClosed_closedBall
  let r := Real.tan ρ / (2*Real.sqrt 3)
  have hρhalf : ρ < Real.pi/2 := by linarith [Real.pi_pos]
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two hρ hρhalf
  have hsqrt : 0 < Real.sqrt 3 := by positivity
  have hr : 0 < r := div_pos htan (by positivity)
  have htanle := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hρ.le
    (by linarith [Real.pi_pos] : Real.pi/8 < Real.pi/2) hρπ
  have hr' : r < Real.tan (Real.pi/8)/Real.sqrt 3 := by
    have he : r = (Real.tan ρ / Real.sqrt 3)/2 := by dsimp [r]; rw [div_div,mul_comm 2]
    rw [he]
    exact (half_lt_self (div_pos htan hsqrt)).trans (div_lt_div_of_pos_right htanle hsqrt)
  have hrρ : Real.arctan (Real.sqrt 3 * r) ≤ ρ := by
    have he : Real.sqrt 3 * r = Real.tan ρ/2 := by dsimp [r]; field_simp; ring
    rw [he]
    have hm := Real.arctan_le_arctan (half_le_self htan.le)
    rwa [Real.arctan_tan (by linarith [Real.pi_pos]) hρhalf] at hm
  have hO : FubiniStudy.framePoint cpBasis 0 0 = O := by
    rw [FubiniStudy.framePoint_origin,cpBasis_zero]
  have hG : FubiniStudy.reflectedGenerators cpBasis r ⊆ B := by
    intro p hp
    change FubiniStudy.fsDist p O ≤ ρ
    rw [FubiniStudy.fsDist_comm p O]
    simp only [FubiniStudy.reflectedGenerators,mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hO,FubiniStudy.fsDist_self]; exact hρ.le
    · rw [← hO,FubiniStudy.reflected_generator_dist cpBasis r hr.le]; exact hrρ
    · have h₀ : FubiniStudy.frameConjRay cpBasis O = O := by
        rw [← hO]; simp [FubiniStudy.frameConjRay_framePoint]
      have h₁ : FubiniStudy.frameConjRay cpBasis (FubiniStudy.framePoint cpBasis
          (FubiniStudy.reflectedFirst r) (r : ℂ)) =
            FubiniStudy.framePoint cpBasis (star (FubiniStudy.reflectedFirst r)) (r : ℂ) := by
        simp [FubiniStudy.frameConjRay_framePoint,Complex.star_def,Complex.conj_ofReal]
      rw [← h₁,← h₀]
      rw [FubiniStudy.fsDist_frameConjRay,← hO,FubiniStudy.reflected_generator_dist cpBasis r hr.le]
      exact hrρ
  have hsubset := FubiniStudy.chordHull_subset (G := FubiniStudy.reflectedGenerators cpBasis r)
    (o := O) (FubiniStudy.shortConvex_small_ball cpOrigin hρπ)
    (by linarith : 2*ρ < Real.pi/2) (fun _ h => h) (by
      intro p hp
      have hh := hG hp
      change FubiniStudy.fsDist p O ≤ ρ at hh
      simpa only [FubiniStudy.fsDist_comm p O] using hh)
  have hc : closure (FubiniStudy.reflectedHull cpBasis r) ⊆ B := by
    apply closure_minimal _ hB
    intro p hp
    change FubiniStudy.fsDist p O ≤ ρ
    rw [FubiniStudy.fsDist_comm]
    exact hsubset hp
  obtain ⟨hn,hcpt⟩ := FubiniStudy.reflected_hull_nonclosed_compact cpBasis hr hr'
  exact ⟨_,_,_,hc.trans ((closedBall_subset_ball hρδ).trans hδU),hcpt,hn⟩

section Hyperbolic

open ComplexHyperbolic

private noncomputable def standardFrame := EuclideanSpace.basisFun (Fin 2) ℂ

private noncomputable def chZ (r : ℝ) := (r : ℂ) • standardFrame 0

private noncomputable def chW (r : ℝ) := (r : ℂ) • (Complex.I • standardFrame 0 + standardFrame 1)

private theorem raw_span (r : ℝ) (hr : r ≠ 0) :
    Submodule.span ℂ ({(1,0),(1,chZ r),(1,chW r)} : Set (Lift ModelTangent)) = ⊤ := by
  let P := Submodule.span ℂ ({(1,0),(1,chZ r),(1,chW r)} : Set (Lift ModelTangent))
  have ha : ((1,0) : Lift ModelTangent) ∈ P := Submodule.subset_span (by simp)
  have hb : ((1,chZ r) : Lift ModelTangent) ∈ P := Submodule.subset_span (by simp)
  have hc : ((1,chW r) : Lift ModelTangent) ∈ P := Submodule.subset_span (by simp)
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hScale (k : ℂ) (v : ModelTangent) (h : ((0,k • v) : Lift ModelTangent) ∈ P)
      (hk : k ≠ 0) : ((0,v) : Lift ModelTangent) ∈ P := by
    simpa [Prod.smul_mk,smul_smul,hk] using P.smul_mem k⁻¹ h
  have h0 : ((0,standardFrame 0) : Lift ModelTangent) ∈ P := by
    apply hScale (r : ℂ) _ _ hr'
    simpa only [chZ,Prod.mk_sub_mk,sub_self,sub_zero] using P.sub_mem hb ha
  have h1 : ((0,standardFrame 1) : Lift ModelTangent) ∈ P := by
    have hsum : ((0,Complex.I • standardFrame 0 + standardFrame 1) : Lift ModelTangent) ∈ P := by
      apply hScale (r : ℂ) _ _ hr'
      simpa only [chW,Prod.mk_sub_mk,sub_self,sub_zero] using P.sub_mem hc ha
    simpa only [Prod.mk_sub_mk,Prod.smul_mk,smul_zero,sub_zero,add_sub_cancel_left] using
      P.sub_mem hsum (P.smul_mem Complex.I h0)
  apply top_unique
  rintro ⟨a,v⟩ _
  have hv : standardFrame.repr v 0 • standardFrame 0 + standardFrame.repr v 1 • standardFrame 1 = v := by
    simpa only [Fin.sum_univ_two] using standardFrame.sum_repr v
  have hsum := P.add_mem (P.smul_mem a ha)
    (P.add_mem (P.smul_mem (standardFrame.repr v 0) h0)
      (P.smul_mem (standardFrame.repr v 1) h1))
  simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,smul_eq_mul,mul_one,mul_zero,
    add_zero,zero_add,hv] using hsum

private theorem raw_cycle (r : ℝ) :
    (gramCycle form (1,0) (1,chZ r) (1,chW r)).im = -r^2 := by
  have he0 : ⟪standardFrame 0,standardFrame 0⟫_ℂ = 1 := by
    exact orthonormal_iff_ite.mp standardFrame.orthonormal 0 0 |>.trans (if_pos rfl)
  have he01 : ⟪standardFrame 1,standardFrame 0⟫_ℂ = 0 := by
    exact orthonormal_iff_ite.mp standardFrame.orthonormal 1 0 |>.trans (if_neg (by decide))
  simp only [gramCycle,form_apply,pair,chZ,chW,inner_zero_left,inner_zero_right,map_one,
    mul_one,zero_sub,inner_smul_left,inner_smul_right,inner_add_left,he0,he01,conj_ofReal,
    mul_zero,add_zero,Complex.conj_I,neg_mul,neg_neg]
  calc
    _ = (-1 - (r : ℂ)^2 * I).im := congrArg Complex.im (by ring)
    _ = -r^2 := by
      simp [Complex.mul_im]
      exact congrArg Complex.re (Complex.ofReal_pow r 2).symm

private theorem chChart_zero : chChart (0 : ModelTangent) = point chOrigin := by
  have h := (chChart (V := ModelTangent)).right_inv (show point chOrigin ∈ chChart.target from mem_univ _)
  have h0 : (chChart (V := ModelTangent)).symm (point chOrigin) = 0 := by
    rw [chChart_inv_point]
    simp [affinePosition,chOrigin]
  rwa [h0] at h

private noncomputable def chartNegative (v : ModelTangent) (hv : v ∈ ball 0 1) : NegativeUnit ModelTangent :=
  normalizeNegative (1,v) (by
    have h : ‖v‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hv
    rw [pair_self,ofReal_re]
    change ‖v‖^2 - ‖(1 : ℂ)‖^2 < 0
    rw [norm_one,one_pow]
    nlinarith [norm_nonneg v])

private theorem point_chartNegative (v : ModelTangent) (hv : v ∈ ball 0 1) :
    point (chartNegative v hv) = chChart v := by
  have h := (chChart (V := ModelTangent)).right_inv
    (show point (chartNegative v hv) ∈ chChart.target from mem_univ _)
  rw [chChart_inv_point] at h
  have he : affinePosition (chartNegative v hv).1 = v := by
    unfold chartNegative
    rw [normalizeNegative_val]
    let k : ℂ := ((Real.sqrt (-(pair (1,v) (1,v)).re) : ℂ)⁻¹)
    change (k * 1)⁻¹ • (k • v) = v
    have hk : k ≠ 0 := by
      apply inv_ne_zero
      apply ofReal_ne_zero.mpr
      apply (Real.sqrt_pos.2 _).ne'
      rw [pair_self,ofReal_re,norm_one,one_pow]
      have hh : ‖v‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hv
      nlinarith [norm_nonneg v]
    rw [mul_one,smul_smul,inv_mul_cancel₀ hk,one_smul]
  rw [he] at h
  exact h.symm

theorem exists_small_ch_hull {U : Set (Point ModelTangent)}
    (hU : U ∈ 𝓝 (chChart (0 : ModelTangent))) :
    ∃ x y z : Point ModelTangent,
      let Q := closure (ordinaryGeodesicHull {x,y,z})
      Q ⊆ U ∧ IsCompact Q ∧ ¬ IsClosed (ordinaryGeodesicHull {x,y,z}) := by
  let O := point (chOrigin (V := ModelTangent))
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp
    (show U ∈ 𝓝 O by change U ∈ 𝓝 (point chOrigin); rwa [← chChart_zero])
  let ρ := δ/2
  have hρ : 0 < ρ := half_pos hδ
  let B : Set (Point ModelTangent) := closedBall O ρ
  have hbase : (0 : ModelTangent) ∈ (chChart (V := ModelTangent)).source :=
    Metric.mem_ball_self zero_lt_one
  have hC := ((chChart (V := ModelTangent)).continuousOn _ hbase).continuousAt
    ((chChart (V := ModelTangent)).open_source.mem_nhds hbase)
  have hC₀ := hC.tendsto
  rw [chChart_zero] at hC₀
  change Tendsto (chChart (V := ModelTangent)) (𝓝 0) (𝓝 O) at hC₀
  have hz : Tendsto chZ (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.smul
      (continuous_const : Continuous (fun _ : ℝ => standardFrame 0))).continuousAt (x := (0 : ℝ))
    simpa [chZ] using h.tendsto
  have hw : Tendsto chW (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.smul
      (continuous_const : Continuous (fun _ : ℝ => Complex.I • standardFrame 0 + standardFrame 1))).continuousAt
        (x := (0 : ℝ))
    change Tendsto (fun r : ℝ => (r : ℂ) • (Complex.I • standardFrame 0 + standardFrame 1))
      (𝓝 0) (𝓝 0)
    simpa only [ofReal_zero,zero_smul] using h.tendsto
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r > 0 ∧ chZ r ∈ ball 0 1 ∧ chW r ∈ ball 0 1 ∧
      chChart (chZ r) ∈ ball O ρ ∧ chChart (chW r) ∈ ball O ρ := by
    filter_upwards [self_mem_nhdsWithin, (hz.eventually (ball_mem_nhds 0 zero_lt_one)).filter_mono nhdsWithin_le_nhds,
      (hw.eventually (ball_mem_nhds 0 zero_lt_one)).filter_mono nhdsWithin_le_nhds,
      ((hC₀.comp hz).eventually (ball_mem_nhds O hρ)).filter_mono nhdsWithin_le_nhds,
      ((hC₀.comp hw).eventually (ball_mem_nhds O hρ)).filter_mono nhdsWithin_le_nhds] with r h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨r,hr,hz,hw,hzb,hwb⟩ := hsmall.exists
  let Y := chartNegative (chZ r) hz
  let Z := chartNegative (chW r) hw
  let G : Set (Point ModelTangent) := {O,point Y,point Z}
  have hdim : Module.finrank ℂ ModelTangent = 2 := by simp [ModelTangent]
  have hn : ¬ IsClosed (ordinaryGeodesicHull G) := by
    intro hc
    have h := (three_point_hull_isClosed_iff_planeCriterion (by rw [hdim]) O (point Y) (point Z)).mp hc
    have h' := (planeCriterion_of_point_eq (point_unitRep O) (point_unitRep (point Y))
      (point_unitRep (point Z))).mp h
    let a : ℂ := ((Real.sqrt (-(pair (1,chZ r) (1,chZ r)).re) : ℂ)⁻¹)
    let b : ℂ := ((Real.sqrt (-(pair (1,chW r) (1,chW r)).re) : ℂ)⁻¹)
    have hY : Y.1 = a • (1,chZ r) := normalizeNegative_val _ _
    have hZ : Z.1 = b • (1,chW r) := normalizeNegative_val _ _
    have ha : a ≠ 0 := fun e => lift_ne_zero Y (by rw [hY,e,zero_smul])
    have hb : b ≠ 0 := fun e => lift_ne_zero Z (by rw [hZ,e,zero_smul])
    unfold PlaneCriterion at h'
    change Module.finrank ℂ (Submodule.span ℂ ({(1,0),Y.1,Z.1} : Set (Lift ModelTangent))) ≤ 2 ∨
      (gramCycle form (1,0) Y.1 Z.1).im = 0 at h'
    rw [hY,hZ] at h'
    rcases h' with h' | h'
    · have hs := span_three_scale ((1,0) : Lift ModelTangent) (1,chZ r) (1,chW r) one_ne_zero ha hb
      simp only [one_smul] at hs
      rw [hs,raw_span r hr.ne',finrank_top,Module.finrank_prod,Module.finrank_self,hdim] at h'
      norm_num at h' 
    · rw [← one_smul ℂ ((1,0) : Lift ModelTangent),scale_gram _ _ _ one_ne_zero ha hb,
        raw_cycle] at h'
      nlinarith only [sq_pos_of_pos hr,h']
  have hG : G ⊆ B := by
    intro q hq
    simp only [G,mem_insert_iff,mem_singleton_iff] at hq
    rcases hq with rfl|rfl|rfl
    · exact mem_closedBall_self hρ.le
    · rw [show point Y = chChart (chZ r) from point_chartNegative _ hz]
      exact ball_subset_closedBall hzb
    · rw [show point Z = chChart (chW r) from point_chartNegative _ hw]
      exact ball_subset_closedBall hwb
  have hconv : ChordConvex B := by
    have hB : B = {q : Point ModelTangent | chDist O q ≤ ρ} := by
      ext x
      change dist x O ≤ ρ ↔ dist O x ≤ ρ
      rw [dist_comm]
    rw [hB]
    exact ch_closedBall_convex hρ.le
  refine ⟨O,point Y,point Z, ?_,ordinaryHull_closure_isCompact (by simp [G]), hn⟩
  have hsub : ordinaryGeodesicHull G ⊆ B := fun _ hx => hx B hG hconv
  exact (closure_minimal hsub isClosed_closedBall).trans
    ((closedBall_subset_ball (half_lt_self hδ)).trans hδU)

end Hyperbolic

end KKM.ComplexSpaceFormJacobi
