import MatrixPowerMeanChord

open Matrix KKM.MatrixPowerMean2 KKM.MatrixPowerMeanChord
open scoped unitInterval

namespace KKM.HyperbolicProduct

noncomputable section

/-- The determinant-one hyperboloid arclength between any two points of a
unit line. -/
theorem chordLength_unitLine_pair (G : Mat₂) (hG : G.det ≠ 0) (u v : ℝ) :
    chordLength (unitLine G u) (unitLine G v) = |u-v| := by
  have hp := unitLine_hyperbolic_pairing G hG u v
  rw [(unitLine_posDef_det G hG u).2, (unitLine_posDef_det G hG v).2] at hp
  have hc := Real.cosh_two_mul (|u-v|/2)
  rw [show 2*(|u-v|/2)=|u-v| by ring, Real.cosh_abs, Real.cosh_sq] at hc
  rw [Real.cosh_eq] at hc
  rw [show v-u = -(u-v) by ring] at hp
  have he : (((unitLine G u + unitLine G v).det-4)/4) =
      Real.sinh (|u-v|/2)^2 := by
    linarith
  rw [chordLength, he,
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by positivity)), Real.arsinh_sinh]
  ring

/-- Every pair on the positive unit sheet lies on a common unit line,
with the first point at parameter zero. -/
theorem unit_sheet_line {P Q : Mat₂} (hP : P.PosDef) (hQ : Q.PosDef)
    (hp : P.det = 1) (hq : Q.det = 1) :
    ∃ (G : Mat₂) (_ : G.det ≠ 0) (l : ℝ), P = unitLine G 0 ∧ Q = unitLine G l := by
  obtain ⟨F,hF⟩ := frame_coordinates hP hQ
  have h0 := (hF 1 0).1
  have h1 := (hF 1 1).1
  rw [powerMean_one hP hQ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)] at h0
  rw [powerMean_one hP hQ (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)] at h1
  refine ⟨F.G, F.det_ne, (Real.log (F.eigenvalues 0)-Real.log (F.eigenvalues 1))/2, ?_, ?_⟩
  · simpa [MatrixPowerMean2.normalize, radius, hp, longitude] using h0
  · simpa [MatrixPowerMean2.normalize, radius, hq, longitude] using h1

/-- The base chord has constant speed in determinant-sheet distance,
including for coincident endpoints. -/
theorem baseChord_distance_fraction {P Q : Mat₂} (hP : P.PosDef) (hQ : Q.PosDef)
    (hp : P.det = 1) (hq : Q.det = 1) (t u : ℝ) :
    chordLength (baseChord P Q t) (baseChord P Q u) = |t-u| * chordLength P Q := by
  obtain ⟨G,hG,l,rfl,rfl⟩ := unit_sheet_line hP hQ hp hq
  rw [baseChord_unitLine G hG, baseChord_unitLine G hG,
    chordLength_unitLine_pair G hG, chordLength_unitLine_pair G hG]
  rw [show l*t-l*u = l*(t-u) by ring, abs_mul, zero_sub, abs_neg]
  ring

/-- Product arclength distance on the determinant sheet and the real line. -/
def productDistance (x y : Point) : ℝ :=
  Real.sqrt ((chordLength x.1 y.1)^2 + (x.2-y.2)^2)

theorem heightChord_zero (d a b t : ℝ) :
    heightChord 0 d a b t = (1-t)*a+t*b := by
  simp [heightChord, MatrixPowerMeanWeights.weight]

/-- Synchronizing the linear height with the sheet geodesic gives the
same fraction of product distance, not independent factor parameters. -/
theorem productChord_distance_fraction {x y : Point}
    (hx : x.1.PosDef) (hy : y.1.PosDef) (hx' : x.1.det = 1) (hy' : y.1.det = 1)
    (t u : Set.Icc (0 : ℝ) 1) :
    productDistance (chord 0 x y t) (chord 0 x y u) =
      |(t : ℝ)-(u : ℝ)| * productDistance x y := by
  unfold productDistance
  change Real.sqrt ((chordLength (baseChord x.1 y.1 t) (baseChord x.1 y.1 u))^2 +
      (heightChord 0 _ _ _ t - heightChord 0 _ _ _ u)^2) = _
  rw [baseChord_distance_fraction hx hy hx' hy', heightChord_zero, heightChord_zero]
  have he : ((1-(t:ℝ))*x.2+(t:ℝ)*y.2) - ((1-(u:ℝ))*x.2+(u:ℝ)*y.2) =
      ((t:ℝ)-(u:ℝ))*(y.2-x.2) := by ring
  rw [he]
  rw [show (|((t:ℝ)-(u:ℝ))| * chordLength x.1 y.1)^2 +
      (((t:ℝ)-(u:ℝ))*(y.2-x.2))^2 =
      (((t:ℝ)-(u:ℝ))^2) * ((chordLength x.1 y.1)^2 + (x.2-y.2)^2) by
        rw [mul_pow, sq_abs]; ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

#print axioms productChord_distance_fraction
#print axioms chordLength_unitLine_pair
#print axioms unit_sheet_line
#print axioms baseChord_distance_fraction

end
end KKM.HyperbolicProduct
