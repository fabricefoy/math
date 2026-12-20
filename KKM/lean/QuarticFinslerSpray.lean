import CoordinateMetricJet
import CubicHullChordAsymptotic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Derivatives of the quartic Finsler energy and a uniform short-chord
estimate for curves solving its scaled spray equation. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open private mean_value_error height_interpolation_error from CubicHullChordAsymptotic

namespace KKM.QuarticFinslerThickness

open CoordinateMetricJet
abbrev Point := Fin 3 → ℝ

def sqSpeed (v : Point) : ℝ := ∑ i, v i ^ 2

def quarticRatio (v : Point) : ℝ :=
  (v 0 ^ 4 - 6 * v 0 ^ 2 * v 1 ^ 2 + v 1 ^ 4) / sqSpeed v

def energy (a : ℝ) (x v : Point) : ℝ := sqSpeed v / 2 - 2 * a * x 2 * quarticRatio v

def fundamental (a : ℝ) (x v : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => D j (D i (energy a x)) v

def force (a : ℝ) (x v : Point) : Point :=
  fun i => (∑ k, v k * D k (fun y => D i (energy a y) v) x) -
    D i (fun y => energy a y v) x

/-- Convention `γ'' = -2 G(γ, γ')`. -/
def quarticSpray (a : ℝ) (x v : Point) : Point :=
  (1/2 : ℝ) • (fundamental a x v)⁻¹.mulVec (force a x v)

theorem sqSpeed_pos {v : Point} (hv : v ≠ 0) : 0 < sqSpeed v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem quarticRatio_smooth {n : WithTop ℕ∞} {v : Point} (hv : v ≠ 0) :
    ContDiffAt ℝ n quarticRatio v := by
  unfold quarticRatio
  apply ContDiffAt.div
  · have h (i : Fin 3) : ContDiffAt ℝ n (fun v : Point => v i) v :=
      (contDiff_apply ℝ ℝ i).contDiffAt
    exact (((h 0).pow 4).sub ((contDiffAt_const.mul ((h 0).pow 2)).mul ((h 1).pow 2))).add
      ((h 1).pow 4)
  · unfold sqSpeed
    exact ContDiffAt.sum fun i _ => ((contDiff_apply ℝ ℝ i).contDiffAt).pow 2
  · exact (sqSpeed_pos hv).ne'

private theorem D_coordinate (i j : Fin 3) (v : Point) :
    D i (fun w : Point => w j) v = if i = j then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) v
    (axis i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [axis, Pi.single_apply, eq_comm]

private theorem coordinate_diff (j : Fin 3) (v : Point) :
    DifferentiableAt ℝ (fun w : Point => w j) v := by fun_prop

private theorem base_energy_D (i : Fin 3) (v : Point) :
    D i (fun w : Point => sqSpeed w / 2) v = v i := by
  simp only [sqSpeed, div_eq_mul_inv]
  have hd : DifferentiableAt ℝ (fun w : Point => ∑ j : Fin 3, w j ^ 2) v := by fun_prop
  have hscale := D_scale i ((2 : ℝ)⁻¹) hd
  rw [show (fun w : Point => (∑ j : Fin 3, w j ^ 2) * 2⁻¹) =
      (fun w : Point => 2⁻¹ * ∑ j : Fin 3, w j ^ 2) by ext; ring, hscale]
  rw [D_sum i (f := fun j (w : Point) => w j ^ 2) (fun _ => by fun_prop)]
  have hj (j : Fin 3) : D i (fun w : Point => w j ^ 2) v =
      if i = j then 2 * v j else 0 := by
    rw [show (fun w : Point => w j ^ 2) = (fun w : Point => w j * w j) by ext; ring]
    rw [D_mul i (coordinate_diff j v) (coordinate_diff j v), D_coordinate]
    split <;> ring
  simp only [hj, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq Finset.univ i (fun j : Fin 3 => 2 * v j)]
  simp

theorem fundamental_zero (a : ℝ) (v : Point) : fundamental a 0 v = 1 := by
  ext i j
  change D j (D i (energy a 0)) v = _
  have h : energy a 0 = fun w => sqSpeed w / 2 := by ext; simp [energy]
  rw [h, show D i (fun w => sqSpeed w / 2) = fun v => v i from funext (base_energy_D i)]
  rw [D_coordinate]; simp [Matrix.one_apply, eq_comm]

private theorem velocity_energy_D (a : ℝ) (x v : Point) (hv : v ≠ 0) (i : Fin 3) :
    D i (energy a x) v = v i - (2 * a * x 2) * D i quarticRatio v := by
  have hb : DifferentiableAt ℝ (fun w : Point => sqSpeed w / 2) v := by unfold sqSpeed; fun_prop
  have hq := (quarticRatio_smooth (n := 1) hv).differentiableAt (by norm_num)
  have hmul := hq.const_mul (2 * a * x 2)
  unfold energy
  rw [D_sub i hb hmul, D_scale i _ hq, base_energy_D]

private theorem affine_D (i : Fin 3) (c b : ℝ) (x : Point) :
    D i (fun y : Point => c - b * y 2) x = -(b * (if i = 2 then 1 else 0)) := by
  rw [D_sub i (differentiableAt_const c) ((coordinate_diff 2 x).const_mul b),
    D_const, Pi.zero_apply, D_scale i _ (coordinate_diff 2 x), D_coordinate, zero_sub]

theorem force_eq (a : ℝ) (x v : Point) (hv : v ≠ 0) (i : Fin 3) :
    force a x v i = 2*a*((if i = 2 then quarticRatio v else 0) - v 2 * D i quarticRatio v) := by
  have h : (fun y => D i (energy a y) v) =
      fun y : Point => v i - (2*a*D i quarticRatio v)*y 2 := by
    funext y; rw [velocity_energy_D a y v hv i]; ring
  have h' : (fun y => energy a y v) = fun y : Point => sqSpeed v/2 - (2*a*quarticRatio v)*y 2 := by
    funext y; unfold energy; ring
  have hs : (∑ k : Fin 3, v k * (-(2*a*D i quarticRatio v * (if k = 2 then 1 else 0)))) =
      v 2 * (-(2*a*D i quarticRatio v)) := by
    rw [Finset.sum_eq_single (2 : Fin 3)]
    · simp
    · intro k _ hne; simp [hne]
    · simp
  unfold force
  rw [h,h']; simp only [affine_D]; rw [hs]
  split <;> ring

theorem quarticSpray_origin_horizontal (a : ℝ) {v : Point} (hv : v ≠ 0)
    (hh : v 2 = 0) (i : Fin 3) :
    quarticSpray a 0 v i = if i = 2 then a * quarticRatio v else 0 := by
  simp only [quarticSpray, fundamental_zero, inv_one, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul, force_eq a 0 v hv, hh, zero_mul, sub_zero]
  split <;> ring

theorem fundamental_eq (a : ℝ) (x v : Point) (hv : v ≠ 0) (i j : Fin 3) :
    fundamental a x v i j = (if j = i then 1 else 0) - 2*a*x 2*D j (D i quarticRatio) v := by
  have h : D i (energy a x) =ᶠ[𝓝 v]
      fun w : Point => w i - (2*a*x 2)*D i quarticRatio w := by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact velocity_energy_D a x w hw i
  have hd := (D_smooth (n := 1) i (quarticRatio_smooth (by exact hv))).differentiableAt
    (by norm_num)
  change D j (D i (energy a x)) v = _
  rw [((D_congr j h).eq_of_nhds), D_sub j (coordinate_diff i v) (hd.const_mul _),
    D_coordinate, D_scale j _ hd]

private theorem D_apply_sum (f : Point → ℝ) (v w : Point) :
    fderiv ℝ f v w = ∑ j, w j * D j f v := by
  have hw : ∑ j, w j • axis j = w := by
    simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← hw]
  simp [D]

/-- The actual quartic-energy momentum satisfies the Euler–Lagrange equation
on any nonzero-velocity solution of the spray, in the nonsingular region. -/
theorem eulerLagrange_of_quarticSpray (a : ℝ) {X V : ℝ → Point} {t : ℝ}
    (hv : V t ≠ 0) (hdet : (fundamental a (X t) (V t)).det ≠ 0)
    (hX : HasDerivAt X (V t) t)
    (hV : HasDerivAt V ((-2 : ℝ) • quarticSpray a (X t) (V t)) t)
    (i : Fin 3) : HasDerivAt (fun s => D i (energy a (X s)) (V s))
      (D i (fun x => energy a x (V t)) (X t)) t := by
  let w := (-2 : ℝ) • quarticSpray a (X t) (V t)
  let q := D i quarticRatio
  let p := (2*a*(X t 2))
  have heq : (fun s => D i (energy a (X s)) (V s)) =ᶠ[𝓝 t]
      fun s => V s i - 2*a*(X s 2)*q (V s) := by
    filter_upwards [hV.continuousAt.eventually (isOpen_ne.mem_nhds hv)] with s hs
    exact velocity_energy_D a (X s) (V s) hs i
  have hq := (D_smooth (n := 1) i (quarticRatio_smooth hv)).differentiableAt
    (by norm_num)
  let proj (j : Fin 3) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hXi : HasDerivAt (fun s => X s 2) (V t 2) t :=
    (proj 2).hasFDerivAt.comp_hasDerivAt t hX
  have hVi : HasDerivAt (fun s => V s i) (w i) t :=
    (proj i).hasFDerivAt.comp_hasDerivAt t hV
  have hQ : HasDerivAt (fun s => q (V s)) (fderiv ℝ q (V t) w) t :=
    hq.hasFDerivAt.comp_hasDerivAt t hV
  have hE := (hVi.sub ((hXi.const_mul (2*a)).mul hQ)).congr_of_eventuallyEq heq
  have hw : fundamental a (X t) (V t) *ᵥ w = -force a (X t) (V t) := by
    change fundamental a (X t) (V t) *ᵥ
      ((-2 : ℝ) • ((1/2 : ℝ) • (fundamental a (X t) (V t))⁻¹.mulVec (force a (X t) (V t)))) = _
    rw [smul_smul, show (-2 : ℝ)*(1/2) = -1 by norm_num, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, neg_one_smul]
  have hW : (fundamental a (X t) (V t) *ᵥ w) i = w i - p*(fderiv ℝ q (V t) w) := by
    rw [D_apply_sum]
    simp only [Matrix.mulVec, dotProduct, fundamental_eq a _ _ hv, sub_mul, Finset.sum_sub_distrib]
    change (∑ j, (if j = i then 1 else 0)*w j) -
      (∑ j, (2*a*X t 2*D j q (V t))*w j) = _
    have he (j : Fin 3) : (if j = i then (1 : ℝ) else 0)*w j =
        if j = i then w j else 0 := by split <;> simp
    simp_rw [he]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [p]; ring
  have hW' := congrFun hw i
  rw [hW, Pi.neg_apply, force_eq a _ _ hv] at hW'
  rw [show D i quarticRatio = q from rfl] at hW'
  have hDx : D i (fun x => energy a x (V t)) (X t) =
      -(2*a*quarticRatio (V t)*(if i = 2 then 1 else 0)) := by
    rw [show (fun x => energy a x (V t)) =
      fun x : Point => sqSpeed (V t)/2-(2*a*quarticRatio (V t))*x 2 by
        funext x; unfold energy; ring, affine_D]
  convert hE using 1
  rw [hDx]
  change _ = w i - (2*a*V t 2*q (V t) + 2*a*X t 2*fderiv ℝ q (V t) w)
  change w i - 2*a*X t 2*fderiv ℝ q (V t) w = -_ at hW'
  by_cases hi : i = 2 <;> simp only [hi,if_true,if_false] at hW' ⊢ <;> linarith

theorem quarticSpray_smooth {n : WithTop ℕ∞} (a : ℝ) {z : Point × Point}
    (hv : z.2 ≠ 0) (hdet : (fundamental a z.1 z.2).det ≠ 0) :
    ContDiffAt ℝ n (fun p : Point × Point => quarticSpray a p.1 p.2) z := by
  classical
  have hnear : ∀ᶠ p : Point × Point in 𝓝 z, p.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually (isOpen_ne.mem_nhds hv)
  let A (p : Point × Point) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    (if j = i then 1 else 0) - 2*a*p.1 2*D j (D i quarticRatio) p.2
  let B (p : Point × Point) (i : Fin 3) :=
    2*a*((if i = 2 then quarticRatio p.2 else 0) - p.2 2 * D i quarticRatio p.2)
  have heq : (fun p : Point × Point => quarticSpray a p.1 p.2) =ᶠ[𝓝 z]
      fun p => (1/2 : ℝ) • (A p : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.mulVec (B p) := by
    filter_upwards [hnear] with p hp
    have hA : fundamental a p.1 p.2 = A p := Matrix.ext (fundamental_eq a p.1 p.2 hp)
    have hB : force a p.1 p.2 = B p := funext (force_eq a p.1 p.2 hp)
    simp [quarticSpray,hA,hB]
  have hA (i j : Fin 3) : ContDiffAt ℝ n (fun p => A p i j) z := by
    have hD := D_smooth (n := n) j (D_smooth (n := n+1) i (quarticRatio_smooth hv))
    have hx : ContDiffAt ℝ n (fun p : Point × Point => p.1 2) z :=
      (contDiff_apply ℝ ℝ 2).contDiffAt.comp z contDiffAt_fst
    exact contDiffAt_const.sub ((contDiffAt_const.mul hx).mul (hD.comp z contDiffAt_snd))
  have hB (i : Fin 3) : ContDiffAt ℝ n (fun p => B p i) z := by
    have hq := (quarticRatio_smooth (n := n) hv).comp z contDiffAt_snd
    have hD := (D_smooth (n := n) i (quarticRatio_smooth hv)).comp z contDiffAt_snd
    have hx : ContDiffAt ℝ n (fun p : Point × Point => p.2 2) z :=
      (contDiff_apply ℝ ℝ 2).contDiffAt.comp z contDiffAt_snd
    have hi : ContDiffAt ℝ n (fun p : Point × Point => if i = 2 then quarticRatio p.2 else 0) z := by
      by_cases h : i = 2
      · simpa only [h, if_true] using hq
      · simpa only [h, if_false] using (contDiffAt_const (c := (0 : ℝ)))
    exact contDiffAt_const.mul (hi.sub (hx.mul hD))
  have hAeq : (A z : Matrix (Fin 3) (Fin 3) ℝ) = fundamental a z.1 z.2 :=
    (Matrix.ext (fundamental_eq a z.1 z.2 hv)).symm
  have hdetA : (A z : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 := by rwa [hAeq]
  have determinant (M : Point × Point → Matrix (Fin 3) (Fin 3) ℝ)
      (hm : ∀ i j, ContDiffAt ℝ n (fun p => M p i j) z) :
      ContDiffAt ℝ n (fun p => (M p).det) z := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hm (σ i) i)
  have hInv (i j : Fin 3) : ContDiffAt ℝ n
      (fun p => (A p : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ i j) z := by
    have hadj : ContDiffAt ℝ n (fun p => (A p : Matrix (Fin 3) (Fin 3) ℝ).adjugate i j) z := by
      simp only [Matrix.adjugate_apply]
      apply determinant
      intro k l
      simp only [Matrix.updateRow_apply]
      split
      · exact contDiffAt_const
      · exact hA k l
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact ((determinant A hA).inv hdetA).mul hadj
  apply ContDiffAt.congr_of_eventuallyEq _ heq
  rw [contDiffAt_pi]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact contDiffAt_const.mul (ContDiffAt.sum fun j _ => (hInv i j).mul (hB j))

theorem quarticSpray_smooth_origin {n : WithTop ℕ∞} (a : ℝ) {v : Point} (hv : v ≠ 0) :
    ContDiffAt ℝ n (fun p : Point × Point => quarticSpray a p.1 p.2) (0,v) :=
  quarticSpray_smooth a hv (by simp [fundamental_zero])

/-- For a solution of the rescaled spray equation with a bounded acceleration
and a Lipschitz comparison to the initial frozen spray, this estimates the
physical height after division by `r²`. Both bounds are uniform in time. -/
theorem scaled_chord_height {G : Point → Point → Point} {X V : ℝ → Point}
    {r R M L : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (V t) (Icc 0 1) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt V ((-2*r) • G (r • X t) (V t)) (Icc 0 1) t)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ‖X t‖ ≤ R)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖G (r • X t) (V t)‖ ≤ M)
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1,
      |G (r • X t) (V t) 2 - G 0 (X 1-X 0) 2| ≤ L*(‖r • X t‖ + ‖V t-(X 1-X 0)‖))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖X t-(X 0+t • (X 1-X 0))‖ ≤ 4*r*M ∧
    |X t 2/r - ((1-t)*(X 0 2/r) + t*(X 1 2/r) + t*(1-t)*G 0 (X 1-X 0) 2)|
      ≤ 4*L*(R+4*M)*r := by
  have hnorm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(-2*r) • G (r • X s) (V s)‖ ≤ 2*r*M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), show -(-2*r) = 2*r by ring]
    gcongr; exact hbound s hs
  have hm := mean_value_error (by positivity : 0 ≤ 2*r*M) hX hV hnorm
  refine ⟨(hm t ht).1.trans_eq (by ring),?_⟩
  let proj : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hscalarX (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => X s 2) (V s 2) (Icc 0 1) s := proj.hasFDerivAt.comp_hasDerivWithinAt s (hX s hs)
  have hscalarV (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => V s 2) ((-2*r)* G (r • X s) (V s) 2) (Icc 0 1) s :=
    proj.hasFDerivAt.comp_hasDerivWithinAt s (hV s hs)
  have hErr (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |(-2*r)*G (r • X s) (V s) 2 + 2*r*G 0 (X 1-X 0) 2| ≤ 2*L*(R+4*M)*r^2 := by
    have hb : ‖r • X s‖ + ‖V s-(X 1-X 0)‖ ≤ r*(R+4*M) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have H := mul_le_mul_of_nonneg_left (hpos s hs) hr.le
      linarith only [H,(hm s hs).2]
    rw [show (-2*r)*G (r • X s) (V s) 2 + 2*r*G 0 (X 1-X 0) 2 =
        -(2*r)*(G (r • X s) (V s) 2 - G 0 (X 1-X 0) 2) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2*r)]
    calc
      _ ≤ (2*r)*(L*(r*(R+4*M))) :=
        mul_le_mul_of_nonneg_left ((hLip s hs).trans (mul_le_mul_of_nonneg_left hb hL)) (by positivity)
      _ = _ := by ring
  have hh := height_interpolation_error (by positivity : 0 ≤ 2*L*(R+4*M)*r^2)
    hscalarX hscalarV hErr ht
  rw [show X t 2 / r - ((1-t)*(X 0 2/r) + t*(X 1 2/r) + t*(1-t)*G 0 (X 1-X 0) 2) =
      (X t 2 - ((1-t)*X 0 2 + t*X 1 2 + t*(1-t)*(2*r*G 0 (X 1-X 0) 2)/2))/r by
        field_simp [hr.ne']; ring, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  exact hh.trans_eq (by ring)

end KKM.QuarticFinslerThickness
