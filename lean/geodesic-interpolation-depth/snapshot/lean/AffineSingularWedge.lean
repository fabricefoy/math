import CoordinateCurvature
import TangentChord

/-! An exact signed Jacobi test at the corner of a convex affine wedge. -/

open Set
open scoped Topology

namespace KKM.AffineSingularWedge

noncomputable section

open ContinuousLinearMap
open KKM.CovariantJacobi KKM.JacobiMidpoint KKM.TangentChord

abbrev Point := ℝ × ℝ × ℝ

private def X : Point →L[ℝ] ℝ := fst ℝ ℝ (ℝ × ℝ)
private def Y : Point →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
private def Z : Point →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))

@[simp] private theorem X_apply (p : Point) : X p = p.1 := rfl
@[simp] private theorem Y_apply (p : Point) : Y p = p.2.1 := rfl
@[simp] private theorem Z_apply (p : Point) : Z p = p.2.2 := rfl

def axis (s : ℝ) : Point := (s, 0, 0)
def eY : Point := (0, 1, 0)
def eZ : Point := (0, 0, 1)

/-- The only nonzero Christoffel symbol is Γ^z_xx = y. -/
def symbols : Symbols Point :=
  fun p => Y p • (X.smulRight (X.smulRight eZ))

@[simp] theorem symbols_apply (p u v : Point) :
    symbols p u v = (0, 0, p.2.1 * u.1 * v.1) := by
  simp [symbols, eZ, smul_eq_mul, mul_assoc, mul_left_comm]

@[simp] theorem symbols_axis (s : ℝ) (u v : Point) : symbols (axis s) u v = 0 := by
  simp [axis]

theorem torsion_free (p u v : Point) : symbols p u v = symbols p v u := by
  rw [symbols_apply, symbols_apply, mul_right_comm p.2.1 u.1 v.1]

theorem smooth_symbols : ContDiff ℝ ⊤ symbols :=
  Y.contDiff.smul contDiff_const

private def blend (a b t : ℝ) : ℝ := (1 - t) * a + t * b

private theorem blend_deriv (a b t : ℝ) :
    HasDerivAt (blend a b) (b - a) t := by
  convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const a).add
    ((hasDerivAt_id t).mul_const b) using 1
  ring

private def bend (a b t : ℝ) : ℝ :=
  a / 2 * (t * (1 - t)) + (b - a) / 6 * (t * (1 - t ^ 2))

private def bendVel (a b t : ℝ) : ℝ :=
  a / 2 * (1 - 2 * t) + (b - a) / 6 * (1 - 3 * t ^ 2)

private theorem bend_deriv (a b t : ℝ) : HasDerivAt (bend a b) (bendVel a b t) t := by
  have ht := hasDerivAt_id t
  have h₁ := ht.mul ((hasDerivAt_const t (1 : ℝ)).sub ht)
  have h₂ := ht.mul ((hasDerivAt_const t (1 : ℝ)).sub (ht.pow 2))
  convert (h₁.const_mul (a / 2)).add (h₂.const_mul ((b - a) / 6)) using 1
  simp [bend, bendVel, id_eq]
  ring

private theorem bendVel_deriv (a b t : ℝ) : HasDerivAt (bendVel a b) (-blend a b t) t := by
  have ht := hasDerivAt_id t
  have h₁ := (hasDerivAt_const t (1 : ℝ)).sub (ht.const_mul 2)
  have h₂ := (hasDerivAt_const t (1 : ℝ)).sub ((ht.pow 2).const_mul 3)
  convert (h₁.const_mul (a / 2)).add (h₂.const_mul ((b - a) / 6)) using 1
  simp [bendVel, blend, id_eq]
  ring

/-- Candidate chord with its affine time parameter, extended polynomially to ℝ. -/
def chord (p q : Point) (t : ℝ) : Point :=
  (blend p.1 q.1 t, blend p.2.1 q.2.1 t,
    blend p.2.2 q.2.2 t + (q.1 - p.1) ^ 2 * bend p.2.1 q.2.1 t)

def velocity (p q : Point) (t : ℝ) : Point :=
  (q.1 - p.1, q.2.1 - p.2.1,
    q.2.2 - p.2.2 + (q.1 - p.1) ^ 2 * bendVel p.2.1 q.2.1 t)

/-- The endpoint and affine geodesic equations on the closed unit interval. -/
def IsAffineChord (p q : Point) (c v : ℝ → Point) : Prop :=
  c 0 = p ∧ c 1 = q ∧
    ∀ t ∈ Icc 0 1, HasDerivWithinAt c (v t) (Icc 0 1) t ∧
      HasDerivWithinAt v (-(symbols (c t) (v t) (v t))) (Icc 0 1) t

theorem chord_isAffine (p q : Point) : IsAffineChord p q (chord p q) (velocity p q) := by
  refine ⟨by simp [chord, blend, bend], by simp [chord, blend, bend], ?_⟩
  intro t _
  constructor
  · exact ((blend_deriv p.1 q.1 t).prodMk <|
      (blend_deriv p.2.1 q.2.1 t).prodMk <|
        (blend_deriv p.2.2 q.2.2 t).add <|
          (bend_deriv p.2.1 q.2.1 t).const_mul _).hasDerivWithinAt
  · have h := (hasDerivAt_const t (q.1 - p.1)).prodMk <|
        (hasDerivAt_const t (q.2.1 - p.2.1)).prodMk <|
          ((bendVel_deriv p.2.1 q.2.1 t).const_mul ((q.1 - p.1) ^ 2)).const_add
            (q.2.2 - p.2.2)
    convert h.hasDerivWithinAt using 1
    simp [chord, velocity, pow_two, mul_assoc, mul_left_comm, mul_comm]

private theorem straight_data {f v : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 1, HasDerivWithinAt f (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc 0 1, HasDerivWithinAt v 0 (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    f t = blend (f 0) (f 1) t ∧ v t = f 1 - f 0 := by
  have he : EqOn f (blend (f 0) (f 1)) (Icc 0 1) := by
    intro r hr
    simpa [blend, smul_eq_mul] using affine_of_zero_accel hf hv hr
  have hd := ((blend_deriv (f 0) (f 1) t).hasDerivWithinAt.congr he (he ht))
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  exact ⟨he ht, ((hf t ht).derivWithin hu).symm.trans (hd.derivWithin hu)⟩

/-- Every affine solution with these endpoints agrees with the displayed chord. -/
theorem chord_unique {p q : Point} {c v : ℝ → Point} (hc : IsAffineChord p q c v) :
    EqOn c (chord p q) (Icc 0 1) := by
  rcases hc with ⟨h0, h1, h⟩
  have hx (t : ℝ) (ht : t ∈ Icc 0 1) :
      (c t).1 = blend p.1 q.1 t ∧ (v t).1 = q.1 - p.1 := by
    simpa [h0, h1] using straight_data
      (fun r hr => X.hasFDerivAt.comp_hasDerivWithinAt r (h r hr).1)
      (fun r hr => by simpa using X.hasFDerivAt.comp_hasDerivWithinAt r (h r hr).2) ht
  have hy (t : ℝ) (ht : t ∈ Icc 0 1) :
      (c t).2.1 = blend p.2.1 q.2.1 t ∧ (v t).2.1 = q.2.1 - p.2.1 := by
    simpa [h0, h1] using straight_data
      (fun r hr => Y.hasFDerivAt.comp_hasDerivWithinAt r (h r hr).1)
      (fun r hr => by simpa using Y.hasFDerivAt.comp_hasDerivWithinAt r (h r hr).2) ht
  let f (t : ℝ) := (c t).2.2 - (chord p q t).2.2
  let df (t : ℝ) := (v t).2.2 - (velocity p q t).2.2
  have hp := (chord_isAffine p q).2.2
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt f (df t) (Icc 0 1) t :=
    (Z.hasFDerivAt.comp_hasDerivWithinAt t (h t ht).1).sub
      (Z.hasFDerivAt.comp_hasDerivWithinAt t (hp t ht).1)
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt df 0 (Icc 0 1) t := by
    have hh := (Z.hasFDerivAt.comp_hasDerivWithinAt t (h t ht).2).sub
      (Z.hasFDerivAt.comp_hasDerivWithinAt t (hp t ht).2)
    simpa [df, chord, velocity, (hy t ht).1, (hx t ht).2] using hh
  have hf0 : f 0 = 0 := by simp [f, h0, (chord_isAffine p q).1]
  have hf1 : f 1 = 0 := by simp [f, h1, (chord_isAffine p q).2.1]
  intro t ht
  have hz : f t = 0 := by simpa [hf0, hf1] using affine_of_zero_accel hf hd ht
  exact Prod.ext (hx t ht).1 (Prod.ext (hy t ht).1 (sub_eq_zero.mp hz))

def wedge : Set Point := {p | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}

theorem chord_mem_wedge {p q : Point} (hp : p ∈ wedge) (hq : q ∈ wedge)
    {t : ℝ} (ht : t ∈ Icc 0 1) : chord p q t ∈ wedge := by
  have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hb (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ blend a b t :=
    add_nonneg (mul_nonneg ht₁ ha) (mul_nonneg ht.1 hb)
  have h₂ : 0 ≤ 2 - t := by linarith [ht.2]
  have h₃ := add_nonneg zero_le_one ht.1
  have hbend : 0 ≤ bend p.2.1 q.2.1 t := by
    rw [show bend p.2.1 q.2.1 t =
      t * (1 - t) * ((2 - t) * p.2.1 + (1 + t) * q.2.1) / 6 by unfold bend; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg ht.1 ht₁)
      (add_nonneg (mul_nonneg h₂ hp.1) (mul_nonneg h₃ hq.1))) (by norm_num)
  exact ⟨hb _ _ hp.1 hq.1, add_nonneg (hb _ _ hp.2 hq.2) (mul_nonneg (sq_nonneg _) hbend)⟩

/-- The actual affine midpoint, by the existence and uniqueness of the chord. -/
def midpoint (p q : Point) : Point := chord p q (1 / 2)

theorem midpoint_formula (p q : Point) :
    midpoint p q = ((p.1 + q.1) / 2, (p.2.1 + q.2.1) / 2,
      (p.2.2 + q.2.2) / 2 + (q.1 - p.1) ^ 2 * ((p.2.1 + q.2.1) / 16)) := by
  apply Prod.ext
  · simp [midpoint, chord, blend]
    ring
  · apply Prod.ext
    · simp [midpoint, chord, blend]
      ring
    · simp [midpoint, chord, blend, bend]
      ring

theorem chord_axis (a b t : ℝ) :
    chord (axis a) (axis b) t = axis ((1 - t) * a + t * b) := by
  simp [chord, axis, blend, bend]

@[simp] theorem midpoint_axis (a b : ℝ) :
    midpoint (axis a) (axis b) = axis ((a + b) / 2) := by
  simp [midpoint_formula, axis]

/-- The coordinate Jacobi operator along the x-axis. -/
def J : Point →L[ℝ] Point := Y.smulRight eZ

@[simp] theorem J_apply (w : Point) : J w = (0, 0, w.2.1) := by simp [J, eZ]

theorem curvature_axis (s : ℝ) (w : Point) :
    curvature symbols (axis s) (axis 1) w = J w := by
  have hy : HasFDerivAt (⇑Y) Y (axis s) := Y.hasFDerivAt
  have hd := hy.smul_const (X.smulRight (X.smulRight eZ))
  change HasFDerivAt symbols _ _ at hd
  rw [curvature, hd.fderiv]
  simp [axis, eZ]

private def midpointDerivative (a b : ℝ) : Point →L[ℝ] Point :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Point + ((b - a) ^ 2 / 16) • J

/-- The endpoint derivative of one midpoint, in the constant coordinate frame. -/
private theorem hasFDerivAt_midpoint_right (a b : ℝ) :
    HasFDerivAt (midpoint (axis a)) (midpointDerivative a b) (axis b) := by
  have hx : HasFDerivAt X X (axis b) := X.hasFDerivAt
  have hy : HasFDerivAt Y Y (axis b) := Y.hasFDerivAt
  have hz : HasFDerivAt Z Z (axis b) := Z.hasFDerivAt
  have hfst := (hx.const_add a).const_mul (1 / 2)
  have hsnd := hy.const_mul (1 / 2)
  have hsub := hx.sub_const a
  have hpow := hsub.mul hsub
  have hlast := (hz.const_mul (1 / 2)).add ((hpow.mul hy).const_mul (1 / 16))
  convert hfst.prodMk (hsnd.prodMk hlast) using 1
  · funext q
    simp [midpoint_formula, axis]
    constructor
    · ring
    · constructor <;> ring
  · apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext
    · simp [midpointDerivative, smul_eq_mul]
    · apply Prod.ext
      · simp [midpointDerivative, smul_eq_mul]
      · simp [midpointDerivative, axis, smul_eq_mul]
        ring

/-- Move the variable endpoint by two successive actual affine midpoints. -/
def twoMidpoint (ε : ℝ) (q : Point) : Point :=
  midpoint (axis (-ε)) (midpoint (axis (2 * ε)) q)

@[simp] theorem twoMidpoint_zero (ε : ℝ) : twoMidpoint ε 0 = 0 := by
  change midpoint (axis (-ε)) (midpoint (axis (2 * ε)) (axis 0)) = 0
  rw [midpoint_axis, midpoint_axis]
  simp [axis]

/-- Exact operator identity, with no asymptotic remainder in this example. -/
theorem two_midpoint_identity (ε : ℝ) :
    (4 : ℝ) • fderiv ℝ (twoMidpoint ε) 0 =
      ContinuousLinearMap.id ℝ Point + ε ^ 2 • J := by
  have hi := hasFDerivAt_midpoint_right (2 * ε) 0
  have hcenter : midpoint (axis (2 * ε)) 0 = axis ε := by
    change midpoint (axis (2 * ε)) (axis 0) = axis ε
    simp
  have ho : HasFDerivAt (midpoint (axis (-ε))) (midpointDerivative (-ε) ε)
      (midpoint (axis (2 * ε)) 0) := by
    rw [hcenter]
    exact hasFDerivAt_midpoint_right (-ε) ε
  have hd : HasFDerivAt (twoMidpoint ε)
      ((midpointDerivative (-ε) ε).comp (midpointDerivative (2 * ε) 0)) 0 := ho.comp 0 hi
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro q
  apply Prod.ext
  · simp [midpointDerivative, smul_eq_mul]
    ring
  · apply Prod.ext
    · simp [midpointDerivative, smul_eq_mul]
      ring
    · simp [midpointDerivative, smul_eq_mul]
      ring

theorem two_midpoint_eY (ε : ℝ) :
    (4 : ℝ) • fderiv ℝ (twoMidpoint ε) 0 eY = eY + ε ^ 2 • eZ := by
  have h := congrArg (fun L : Point →L[ℝ] Point => L eY) (two_midpoint_identity ε)
  simpa [eY, eZ] using h

/-- The cone of actual one-sided velocities at the corner is the wedge. -/
theorem tangentCone_wedge : tangentCone wedge 0 = wedge := by
  have hrad (q : Point) (hq : q ∈ wedge) (s : ℝ) (hs : 0 ≤ s) :
      s • q ∈ wedge :=
    ⟨mul_nonneg hs hq.1, mul_nonneg hs hq.2⟩
  have he : tangentCone wedge (0 : Point) = KKM.PositiveTangentCone.positiveLogCone id wedge :=
    tangentCone_eq_positiveLogCone (exp := id) (log := id) rfl rfl
      (hasFDerivAt_id 0) (hasFDerivAt_id 0) (fun q hq s hs _ => hrad q hq s hs)
  rw [he]
  have hclosed : IsClosed wedge :=
    (isClosed_le continuous_const Y.continuous).inter
      (isClosed_le continuous_const Z.continuous)
  unfold KKM.PositiveTangentCone.positiveLogCone
  rw [show {v : Point | ∃ q ∈ wedge, ∃ s : ℝ, 0 ≤ s ∧ s • id q = v} = wedge by
    ext v
    constructor
    · rintro ⟨q, hq, s, hs, rfl⟩
      exact hrad q hq s hs
    · intro hv
      exact ⟨v, hv, 1, zero_le_one, one_smul _ _⟩, hclosed.closure_eq]

def support : Point →L[ℝ] ℝ := -Z

/-- A supported open chord with a strict signed Jacobi value at its corner. -/
theorem signed_corner :
    (∀ t : ℝ, axis t ∈ wedge) ∧ eY ∈ tangentCone wedge 0 ∧
      (∀ w ∈ tangentCone wedge 0, support w ≤ 0) ∧
      support eY = 0 ∧ support (curvature symbols 0 (axis 1) eY) = -1 := by
  rw [tangentCone_wedge]
  refine ⟨fun _ => ⟨le_rfl, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ?_, by simp [support, eY], ?_⟩
  · intro w hw
    exact neg_nonpos.mpr hw.2
  · rw [show (0 : Point) = axis 0 from rfl, curvature_axis]
    simp [support, eY]

#print axioms KKM.AffineSingularWedge.chord_isAffine
#print axioms KKM.AffineSingularWedge.chord_unique
#print axioms KKM.AffineSingularWedge.chord_mem_wedge
#print axioms KKM.AffineSingularWedge.two_midpoint_identity
#print axioms KKM.AffineSingularWedge.signed_corner

end
end KKM.AffineSingularWedge
