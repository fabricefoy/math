import LorentzianTenEventMetric
import LorentzianElevenEvents

/-! Curvature calibration for the variable-curvature interval experiment. -/

open Filter Matrix
open scoped Topology ContDiff BigOperators

namespace KKM.LorentzianWarpedRegression

open CoordinateMetricJet ShortGeodesicChart
open private component_eq upperComponent from CoordinateMetricJet
open private symbols_contDiff_nondeg from LorentzianTenEventMetric

noncomputable section

abbrev Point := Coords (Fin 4)

def weight (x : Point) : ℝ := 1 + 2 * (x 2)^2 + 2 * (x 2)^3

def slope (x : Point) : ℝ := 2 * x 2 + 3 * (x 2)^2

def diag (x : Point) (i : Fin 4) : ℝ :=
  if i = 3 then weight x else if i = 0 then -1 else 1

def metric (x : Point) : Matrix (Fin 4) (Fin 4) ℝ := diagonal (diag x)

private theorem weight_diff (x : Point) :
    HasFDerivAt weight ((2 * slope x) •
      (ContinuousLinearMap.proj 2 : Point →L[ℝ] ℝ)) x := by
  let L : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have h := hasDerivAt_id (x 2)
  have hh := (((h.pow 2).const_mul 2).const_add 1).add ((h.pow 3).const_mul 2)
  have hs : HasDerivAt (fun t : ℝ => 1 + 2*t^2 + 2*t^3) (2 * slope x) (x 2) := by
    convert hh using 1
    simp [slope]
    ring
  exact hs.comp_hasFDerivAt x L.hasFDerivAt


private theorem metric_smooth (x : Point) (i j : Fin 4) :
    ContDiffAt ℝ 2 (fun y => metric y i j) x := by
  have h : ContDiffAt ℝ 2 (fun y : Point => y 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).contDiff.contDiffAt
  unfold metric diag
  simp only [diagonal_apply]
  split_ifs
  · exact (contDiffAt_const.add (contDiffAt_const.mul (h.pow 2))).add (contDiffAt_const.mul (h.pow 3))
  all_goals exact contDiffAt_const

private theorem partial_formula (x : Point) (i j k : Fin 4) :
    metricPartial metric i j k x =
      if i = 2 ∧ j = 3 ∧ k = 3 then 2 * slope x else 0 := by
  change D i (fun y => metric y j k) x = _
  by_cases hj : j = 3 <;> by_cases hk : k = 3
  · subst j; subst k
    change D i weight x = _
    rw [D,(weight_diff x).fderiv]
    by_cases hi : i = 2
    · subst i; simp [axis,Pi.single_apply]
    · simp [axis,Pi.single_apply,hi,Ne.symm hi]
  · have hjk : j ≠ k := fun h => hk (h ▸ hj)
    simp [metric,diagonal_apply,hjk,hk,D_const]
  · have hjk : j ≠ k := fun h => hj (h.symm ▸ hk)
    simp [metric,diagonal_apply,hjk,hj,D_const]
  · by_cases hjk : j = k
    · subst k; simp [metric,diag,diagonal_apply,hj,D_const]
    · simp [metric,diagonal_apply,hjk,hj,D_const]

private theorem gamma_formula (x : Point) (hx : weight x ≠ 0) (k i j : Fin 4) :
    christoffelEntry metric k i j x =
      if k = 2 ∧ i = 3 ∧ j = 3 then -slope x
      else if k = 3 ∧ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) then slope x / weight x
      else 0 := by
  have hn (i : Fin 4) : diag x i ≠ 0 := by
    unfold diag
    split_ifs <;> first | exact hx | norm_num
  let U : (Fin 4 → ℝ)ˣ := ⟨diag x, fun i => (diag x i)⁻¹,
    funext fun i => mul_inv_cancel₀ (hn i),funext fun i => inv_mul_cancel₀ (hn i)⟩
  have hU : Ring.inverse (diag x) = fun i => (diag x i)⁻¹ := Ring.inverse_unit U
  unfold christoffelEntry
  simp only [partial_formula,metric,inv_diagonal,hU,diagonal_apply,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h2 : k = 2
  · subst k
    by_cases hi : i = 3 <;> by_cases hj : j = 3 <;>
      simp [hi,hj,diag]; ring
  · by_cases h3 : k = 3
    · subst k
      by_cases hi : i = 2 <;> by_cases hj : j = 2 <;>
        by_cases hi' : i = 3 <;> by_cases hj' : j = 3 <;>
        simp [hi,hj,hi',hj',diag] <;> ring
    · simp [h2,h3]

private theorem slope_deriv (x : Point) :
    D 2 slope x = 2 + 6 * x 2 := by
  let L : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have h : HasFDerivAt (fun p : Point => p 2) L x := L.hasFDerivAt
  rw [D]
  have hId := hasDerivAt_id (x 2)
  have hh := ((hId.const_mul 2).add ((hId.pow 2).const_mul 3)).comp_hasFDerivAt x h
  change HasFDerivAt slope _ x at hh
  rw [hh.fderiv]
  simp [L,axis,Pi.single_apply]
  ring

private theorem metric_det (x : Point) : (metric x).det = -weight x := by
  rw [metric,det_diagonal,Fin.prod_univ_four]
  norm_num [diag,show (2 : Fin 4) ≠ 3 by decide,show (2 : Fin 4) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 3 by decide,show (0 : Fin 4) ≠ 3 by decide]

/-- The lowered surface component for the actual metric wherever the
warping coefficient is nonzero. -/
theorem curvature_component (x : Point) (hx : weight x ≠ 0) :
    component metric 2 3 2 3 x = -(2 + 6 * x 2) + (slope x)^2 / weight x := by
  have hdet : (metric x).det ≠ 0 := by simpa [metric_det] using hx
  have hΓ := (symbols_contDiff_nondeg hdet (metric_smooth x)).2.differentiableAt le_rfl
  rw [component_eq hΓ, Finset.sum_eq_single 2]
  · rw [show metric x 2 2 = 1 by simp [metric,diag],one_mul,upperComponent]
    have hn : ∀ᶠ y in 𝓝 x, weight y ≠ 0 := (weight_diff x).continuousAt.eventually_ne hx
    have h₁ : christoffelEntry metric 2 3 3 =ᶠ[𝓝 x] fun y => -slope y :=
      hn.mono fun y hy => by simp [gamma_formula y hy]
    have h₂ : christoffelEntry metric 2 2 3 =ᶠ[𝓝 x] (0 : Point → ℝ) :=
      hn.mono fun y hy => by simp [gamma_formula y hy]
    have hs : DifferentiableAt ℝ slope x := by unfold slope; fun_prop
    rw [(D_congr 2 h₁).self_of_nhds,(D_congr 3 h₂).self_of_nhds]
    have hd₁ : D 2 (fun y => -slope y) x = -D 2 slope x := by
      simpa only [neg_one_mul] using D_scale (ι := Fin 4) 2 (-1) hs
    rw [hd₁,slope_deriv,show D 3 (0 : Point → ℝ) x = 0 from congrFun (D_const 3 0) x]
    simp only [Fin.sum_univ_four,gamma_formula x hx]
    norm_num [show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide]
    ring
  · intro j _ hj
    simp [metric,diagonal_apply,Ne.symm hj]
  · simp

/-- The sign and derivative used to calibrate the numerical reconstruction. -/
theorem curvature_jet :
    component metric 2 3 2 3 0 = -2 ∧
      derivativeComponent metric 2 2 3 2 3 0 = -6 := by
  have hx : weight 0 ≠ 0 := by simp [weight]
  constructor
  · rw [curvature_component 0 hx]
    norm_num [slope,weight]
  · unfold derivativeComponent
    have hz (k i j : Fin 4) : christoffelEntry metric k i j 0 = 0 := by
      simp only [gamma_formula 0 hx, slope, Pi.zero_apply, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        add_zero,neg_zero,zero_div,ite_self]
    simp only [hz,zero_mul,add_zero,Finset.sum_const_zero,sub_zero]
    have hw : ContinuousAt weight (0 : Point) := (weight_diff 0).continuousAt
    have he : component metric 2 3 2 3 =ᶠ[𝓝 (0 : Point)]
        fun x => -(2 + 6 * x 2) + (slope x)^2 / weight x :=
      (hw.eventually_ne hx).mono fun x h => curvature_component x h
    rw [(D_congr 2 he).self_of_nhds]
    let L : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 2
    have hId := hasDerivAt_id (0 : ℝ)
    have hf := (((hId.pow 2).const_mul 2).const_add 1).add ((hId.pow 3).const_mul 2)
    have hs := (hId.const_mul 2).add ((hId.pow 2).const_mul 3)
    have hh := ((hId.const_mul 6).const_add 2).neg
    have h0 : (1 + 2 * (id (0 : ℝ))^2 + 2 * (id (0 : ℝ))^3) ≠ 0 := by norm_num
    have hd := hh.add ((hs.pow 2).div hf h0)
    have h : HasFDerivAt (fun p : Point => p 2) L 0 := L.hasFDerivAt
    have hc := hd.comp_hasFDerivAt_of_eq (0 : Point) h (by rfl)
    change HasFDerivAt (fun x => -(2 + 6 * x 2) + (slope x)^2 / weight x) _ 0 at hc
    rw [D, hc.fderiv]
    simp [axis,Pi.single_apply,L]

/-- The cubic endpoint corrections and the integral of the cubic metric
term combine into the fifth-order signed interval coefficient. -/
theorem fifth_interval_algebra (y z Y Z : ℝ) :
    2 * ((Y-y) * (Y^2*Z^2/4-y^2*z^2/4) +
      (Z-z) * (-Y^3*Z/2+y^3*z/2)) +
      (Z-z)^2 * (y^3+y^2*Y+y*Y^2+Y^3)/2 =
      (y+Y)/2 * (y*Z-z*Y)^2 := by
  ring

def fifth (y z Y Z : ℝ) : ℝ := (y+Y)/2 * (y*Z-z*Y)^2

open LorentzianElevenEvents
open private referenceOutput from LorentzianElevenEvents

/-- In the (23,23) entry, the fifth-order Schur reading yields the
coefficient 3 after inversion at the reference shape. -/
theorem fifth_reference_last (c : LorentzianSixPlane.Coefficients)
    (h : readings reference c 19 = fifth 1 0 1 1 + fifth 0 1 1 1 - fifth 1 0 0 1) :
    c 19 = 3 := by
  have he := reference_readings c (19 : Fin 20)
  rw [h] at he
  norm_num [fifth,referenceOutput,Matrix.cons_val_succ] at he
  exact he.symm

end
end KKM.LorentzianWarpedRegression
