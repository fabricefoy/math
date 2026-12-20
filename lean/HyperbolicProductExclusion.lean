import HyperbolicProductTopology
import HyperbolicProductAxis
import MatrixPowerMeanDescent

open Set KKM.MatrixPowerMean2 KKM.MatrixPowerMeanChord KKM.MatrixPowerMeanLocalChord
open KKM.MatrixPowerMeanDescent KKM.TangentChord KKM.MatrixPowerMeanCurvature
open KKM.MatrixPowerMeanLowerGraph
open scoped Topology unitInterval

namespace KKM.HyperbolicProduct
noncomputable section

/-- At a supported contact with a rising axial tangent, every geodesic of the
closed hull through the contact has velocity parallel to that tangent. -/
theorem supported_chord_collinear {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {q : ℝ → Coord × Coord} (hq : Solves 0 q)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, (q t).1 ∈ upperHull 0 G)
    {x : ℝ} (hx : x ∈ Ioo 0 1) {U : Coord}
    (hU : U.1^2+U.2.1^2 ≠ 0) (hpos : 0 < U.2.2)
    (hIn : ∀ w ∈ tangentCone (upperHull 0 G) (q x).1, 0 ≤ characteristic U w)
    (hBack : -U ∈ tangentCone (upperHull 0 G) (q x).1) :
    ∃ k : ℝ, (q x).2 = k • U := by
  have hUp := forward_velocity_mem hq hpath ⟨hx.1.le,hx.2⟩
  have hDown := backward_velocity_mem hq hpath ⟨hx.1,hx.2.le⟩
  have hT : characteristic U (q x).2 = 0 := by
    have ha : 0 ≤ characteristicCLM U (q x).2 := by simpa using hIn _ hUp
    have hb : 0 ≤ characteristicCLM U (-(q x).2) := by simpa using hIn _ hDown
    rw [map_neg] at hb
    simpa only [characteristicCLM_apply] using le_antisymm (neg_nonneg.mp hb) ha
  have hJ := signed_at_interior hG hne (s := 0) (by norm_num) hq hpath hx
    (characteristicCLM U) (by simpa using hIn) hBack
    (by rw [map_neg, characteristicCLM_apply, characteristic_self hU, neg_zero] :
      characteristicCLM U (-U) = 0)
  apply signed_join_collinear (c := 0) (by norm_num) (hpath x (Ioo_subset_Icc_self hx)).1.ne'
    hU hpos hT
  simpa using hJ

/-- In upper-half-plane coordinates the axial direction at (0,y) is (0,y). -/
theorem supported_chord_axial {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {q : ℝ → Coord × Coord} (hq : Solves 0 q)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, (q t).1 ∈ upperHull 0 G)
    {x m : ℝ} (hx : x ∈ Ioo 0 1) (hm : 0 < m)
    (hIn : ∀ w ∈ tangentCone (upperHull 0 G) (q x).1,
      0 ≤ characteristic (0,(q x).1.2.1,m) w)
    (hBack : -(0,(q x).1.2.1,m) ∈ tangentCone (upperHull 0 G) (q x).1) :
    ∃ k : ℝ, (q x).2 = k • ((0,(q x).1.2.1,m) : Coord) := by
  apply supported_chord_collinear hG hne hq hpath hx
    (U := (0,(q x).1.2.1,m)) _ hm hIn hBack
  have hp := (hpath x (Ioo_subset_Icc_self hx)).1
  simpa using (pow_ne_zero 2 hp.ne')

open KKM.ShortGeodesicChart

/-- Affinely parametrized geodesic on a vertical hyperbolic axis, with
linear height. The first coordinate of the half-plane is constant. -/
def axialPhase (p : Coord) (x k m t : ℝ) : Coord × Coord :=
  let y := p.2.1 * Real.exp ((t-x)*k)
  ((p.1,y,p.2.2+(t-x)*(k*m)),(0,k*y,k*m))

theorem solves_axialPhase {p : Coord} (hp : 0 < p.2.1) (x k m : ℝ) :
    Solves 0 (axialPhase p x k m) := by
  intro t
  let y := fun t : ℝ => p.2.1 * Real.exp ((t-x)*k)
  have hy : HasDerivAt y (k*y t) t := by
    have h := ((Real.hasDerivAt_exp ((t-x)*k)).comp t
      (((hasDerivAt_id t).sub_const x).mul_const k)).const_mul p.2.1
    convert h using 1
    simp [y, Function.comp_def]
    ring
  have hh : HasDerivAt (fun t : ℝ => p.2.2+(t-x)*(k*m)) (k*m) t := by
    simpa using ((((hasDerivAt_id t).sub_const x).mul_const (k*m)).const_add p.2.2)
  have hd := ((hasDerivAt_const t p.1).prodMk (hy.prodMk hh)).prodMk
    ((hasDerivAt_const t (0:ℝ)).prodMk
      ((hy.const_mul k).prodMk (hasDerivAt_const t (k*m))))
  have hn : y t ≠ 0 := (mul_pos hp (Real.exp_pos _)).ne'
  have he : spray (christoffelAcceleration (symbols ((0:ℝ)^2)))
      (axialPhase p x k m t) =
      ((0,k*y t,k*m),(0,k*(k*y t),0)) := by
    rw [spray]
    change ((0,k*y t,k*m), christoffelAcceleration (symbols (0^2))
      ((p.1,y t,p.2.2+(t-x)*(k*m)),(0,k*y t,k*m))) = _
    rw [acceleration_components]
    simp only [zero_mul, mul_zero, zero_div, zero_pow (by norm_num : 2 ≠ 0),
      Prod.mk.injEq, true_and]
    constructor
    · field_simp
      ring
    · ring
  rw [he]
  exact hd

/-- A solution with axial velocity at one time follows the same axial
geodesic at all times, by uniqueness of the phase equation. -/
theorem eq_axialPhase_of_velocity {q : ℝ → Coord × Coord} (hq : Solves 0 q)
    (hy : ∀ t, 0 < (q t).1.2.1) {x k m : ℝ}
    (hv : (q x).2 = k • ((0,(q x).1.2.1,m) : Coord)) :
    q = axialPhase (q x).1 x k m := by
  apply phase_unique hq (solves_axialPhase (hy x) x k m) hy (c := x)
  apply Prod.ext
  · simp [axialPhase]
  · simpa [axialPhase, Prod.smul_mk, smul_eq_mul] using hv

/-- The horizontal axis is preserved and height is affine in signed
hyperbolic arclength (logarithmic height in the half-plane). -/
theorem axial_height_affine {q : ℝ → Coord × Coord} (hq : Solves 0 q)
    (hy : ∀ t, 0 < (q t).1.2.1) {x k m : ℝ}
    (hv : (q x).2 = k • ((0,(q x).1.2.1,m) : Coord)) (t : ℝ) :
    (q t).1.1 = (q x).1.1 ∧
      (q t).1.2.2 = (q x).1.2.2 + m *
        (Real.log (q t).1.2.1 - Real.log (q x).1.2.1) := by
  have he := congrFun (eq_axialPhase_of_velocity hq hy hv) t
  have he0 := congrArg (fun z : Coord × Coord => z.1.1) he
  have he1 := congrArg (fun z : Coord × Coord => z.1.2.1) he
  have he2 := congrArg (fun z : Coord × Coord => z.1.2.2) he
  change (q t).1.1 = (q x).1.1 at he0
  change (q t).1.2.1 = (q x).1.2.1 * Real.exp ((t-x)*k) at he1
  change (q t).1.2.2 = (q x).1.2.2+(t-x)*(k*m) at he2
  refine ⟨he0,?_⟩
  rw [he1, Real.log_mul (hy x).ne' (Real.exp_ne_zero _), Real.log_exp, he2]
  ring

open Matrix KKM.MatrixPowerMean2 KKM.MatrixPowerMeanLowerGraph
open scoped Matrix

private theorem scaled_posDef {P : Mat₂} (hP : P.PosDef) {r : ℝ} (hr : 0 < r) :
    (r • P).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, hP.isHermitian.eq]
  · intro v hv
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_pos hr (hP.2 v hv)

/-- A positive representative of a determinant-one point and its height. -/
def realizePoint (P : Point) (hP : P.1.PosDef) : PositiveMatrix :=
  ⟨Real.exp P.2 • P.1, scaled_posDef hP (Real.exp_pos _)⟩

theorem chart_zero_realize {P : Point} (hP : P.1.PosDef) (hd : P.1.det = 1) :
    chart 0 (realizePoint P hP) = P := by
  have hr : radius (Real.exp P.2 • P.1) = Real.exp P.2 := by
    rw [radius, Matrix.det_smul, Fintype.card_fin, hd, mul_one,
      Real.sqrt_sq (Real.exp_nonneg _)]
  apply Prod.ext
  · change normalize (Real.exp P.2 • P.1) = P.1
    rw [MatrixPowerMean2.normalize, hr, smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul]
  · change heightValue 0 (radius (Real.exp P.2 • P.1)) = P.2
    simp [hr, heightValue]

/-- An axial geodesic crossing an interior floor contact with nonzero speed
forces the floor to be affine near the contact. The parameter in the floor
is signed hyperbolic arclength, not the half-plane ordinate. -/
theorem axial_profile_local_affine {Q : Set Point} {f : ℝ → ℝ} {L s m : ℝ}
    (hs : s ∈ Ioo 0 L)
    (hMin : ∀ z ∈ Icc 0 L, ∀ h, (axialBase z,h) ∈ Q → f z ≤ h)
    (hSup : ∀ z ∈ Icc 0 L, f s + m*(z-s) ≤ f z)
    {q : ℝ → Coord × Coord} (hq : Solves 0 q) (hy : ∀ t, 0 < (q t).1.2.1)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, toPoint (q t).1 ∈ Q)
    {x k : ℝ} (hx : x ∈ Ioo 0 1) (hk : k ≠ 0)
    (hp : (q x).1 = ((0,Real.exp s,f s) : Coord))
    (hv : (q x).2 = k • ((0,(q x).1.2.1,m) : Coord)) :
    ∃ l u a b : ℝ, s ∈ Ioo l u ∧ EqOn f (fun z => a*z+b) (Ioo l u) := by
  let t := fun z : ℝ => x+(z-s)/k
  have ht0 : t s = x := by simp [t]
  have ht : ∀ᶠ z in 𝓝 s, t z ∈ Ioo 0 1 :=
    (show ContinuousAt t s by dsimp [t]; fun_prop)
      (isOpen_Ioo.mem_nhds (ht0.symm ▸ hx))
  have he := eq_axialPhase_of_velocity hq hy hv
  have hnear : ∀ᶠ z in 𝓝 s, f z = m*z+(f s-m*s) := by
    filter_upwards [ht, isOpen_Ioo.mem_nhds hs] with z hz hz'
    have hztime : (t z-x)*k = z-s := by dsimp [t]; field_simp; ring
    have hpoint := congrArg Prod.fst (congrFun he (t z))
    change (q (t z)).1 =
      ((q x).1.1, (q x).1.2.1 * Real.exp ((t z-x)*k),
       (q x).1.2.2 + (t z-x)*(k*m)) at hpoint
    rw [hp, hztime, ← Real.exp_add, show s+(z-s)=z by ring] at hpoint
    have hheight : (t z-x)*(k*m) = m*(z-s) := by rw [← mul_assoc, hztime]; ring
    rw [hheight] at hpoint
    have hmem := hpath (t z) (Ioo_subset_Icc_self hz)
    rw [hpoint] at hmem
    change (halfPlaneMatrix 0 (Real.exp z), f s + m*(z-s)) ∈ Q at hmem
    rw [← axialBase_eq_halfPlane] at hmem
    have hle := hMin z (Ioo_subset_Icc_self hz') _ hmem
    have hge := hSup z (Ioo_subset_Icc_self hz')
    linarith
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨s-ε,s+ε,m,f s-m*s,⟨by linarith,by linarith⟩,?_⟩
  intro z hz
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩

/-- A chord of the closed hull cannot contain a nonlinear axial floor
contact in its interior, unless its endpoints agree. -/
theorem closedHull_chord_contact_eq {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {f : ℝ → ℝ} {L s m : ℝ}
    (hs : s ∈ Ioo 0 L) (hm : 0 < m)
    (hMin : ∀ z ∈ Icc 0 L, ∀ h, (axialBase z,h) ∈ closedChartHull 0 G → f z ≤ h)
    (hSup : ∀ z ∈ Icc 0 L, f s + m*(z-s) ≤ f z)
    (hn : ¬ ∃ l u a b : ℝ, s ∈ Ioo l u ∧ EqOn f (fun z => a*z+b) (Ioo l u))
    (hIn : ∀ w ∈ tangentCone (upperHull 0 G) (0,Real.exp s,f s),
      0 ≤ characteristic (0,Real.exp s,m) w)
    (hBack : -((0,Real.exp s,m) : Coord) ∈
      tangentCone (upperHull 0 G) (0,Real.exp s,f s))
    {P R : Point} (hP : P ∈ closedChartHull 0 G) (hR : R ∈ closedChartHull 0 G)
    (τ : I) (hτ : (τ : ℝ) ∈ Ioo 0 1)
    (he : chord 0 P R τ = (axialBase s,f s)) : P = R := by
  obtain ⟨_,_,_,_,hseg,hbound,_⟩ := closedChartHull_lower_graph hG hne (s := 0) (by norm_num)
  have hp := (hbound P hP).1
  have hr := (hbound R hR).1
  let A := realizePoint P (positive_baseTrap hp)
  let B := realizePoint R (positive_baseTrap hr)
  have hA : chart 0 A = P := chart_zero_realize _ (det_baseTrap hp)
  have hB : chart 0 B = R := chart_zero_realize _ (det_baseTrap hr)
  obtain ⟨q,hq,hy,hch⟩ := exists_matrixChord_phase 0 A B
  have hq0 : toPoint (q 0).1 = P := by
    have hh := hch (0 : I)
    rw [hA,hB] at hh
    exact hh.trans (KKM.MatrixPowerMeanDescent.chord_left 0 P R)
  have hq1 : toPoint (q 1).1 = R := by
    have hh := hch (1 : I)
    rw [hA,hB] at hh
    exact hh.trans (KKM.MatrixPowerMeanDescent.chord_right 0 P R)
  have hqτ : (q (τ:ℝ)).1 = ((0,Real.exp s,f s) : Coord) := by
    have hh := hch τ
    rw [hA,hB,he,axialBase_eq_halfPlane] at hh
    change toPoint (q (τ:ℝ)).1 = toPoint ((0,Real.exp s,f s) : Coord) at hh
    have hh' := congrArg fromPoint hh
    simpa only [fromPoint_toPoint (hy τ).ne',
      fromPoint_toPoint (show (0,Real.exp s,f s).2.1 ≠ 0 from Real.exp_ne_zero _)] using hh'
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, (q t).1 ∈ upperHull 0 G := by
    intro t ht
    refine ⟨hy t,?_⟩
    rw [hch ⟨t,ht⟩,hA,hB]
    exact hseg P hP R hR ⟨t,ht⟩
  have hIn' : ∀ w ∈ tangentCone (upperHull 0 G) (q (τ:ℝ)).1,
      0 ≤ characteristic (0,(q (τ:ℝ)).1.2.1,m) w := by
    simpa only [hqτ] using hIn
  have hBack' : -((0,(q (τ:ℝ)).1.2.1,m) : Coord) ∈
      tangentCone (upperHull 0 G) (q (τ:ℝ)).1 := by
    simpa only [hqτ] using hBack
  obtain ⟨k,hk⟩ := supported_chord_axial hG hne hq hpath hτ hm hIn' hBack'
  by_contra hPR
  have hne' : (q 0).1 ≠ (q 1).1 := by
    intro h
    exact hPR (hq0.symm.trans ((congrArg toPoint h).trans hq1))
  have hk' : k ≠ 0 := by
    intro h
    apply velocity_ne_zero_of_pos_ne hq hy hne' (τ:ℝ)
    simp only [hk,h,zero_smul]
  exact hn (axial_profile_local_affine hs hMin hSup hq hy
    (fun t ht => (hpath t ht).2) hτ hk' hqτ hk)

#print axioms closedHull_chord_contact_eq

#print axioms axial_profile_local_affine

#print axioms solves_axialPhase
#print axioms eq_axialPhase_of_velocity
#print axioms axial_height_affine
#print axioms supported_chord_collinear
#print axioms supported_chord_axial

end
end KKM.HyperbolicProduct
