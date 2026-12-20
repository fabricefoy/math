import CoupledQuarticReflection
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Strong convexity of the actual ambient quartic energy. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff

namespace KKM.CoupledQuarticSpray

open private sq_norm_le_speed speedSq_smul energy_estimates from CoupledQuarticMinimization
open private extraSq extraSq_nonneg fst_mem_ball from CoupledQuarticReflection

noncomputable section

private theorem norm_sq_le_ambientSpeedSq {k : ℕ} (v : Ambient k) :
    ‖v‖^2 ≤ ambientSpeedSq v := by
  have hT : ‖v.2‖ ≤ Real.sqrt (extraSq v.2) := by
    apply (pi_norm_le_iff_of_nonneg (x := v.2) (Real.sqrt_nonneg _)).2
    intro i
    have hi : v.2 i ^ 2 ≤ extraSq v.2 := Finset.single_le_sum
      (f := fun j => v.2 j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    change |v.2 i| ≤ Real.sqrt (extraSq v.2)
    by_contra! h
    have H := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs,Real.sq_sqrt (extraSq_nonneg _)] at H
    exact (not_lt_of_ge hi) H
  have hw := (pow_le_pow_left₀ (norm_nonneg _) hT 2).trans_eq
    (Real.sq_sqrt (extraSq_nonneg v.2))
  rw [Prod.norm_def]
  rcases le_total ‖v.1‖ ‖v.2‖ with h | h
  · rw [max_eq_right h]
    exact hw.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · rw [max_eq_left h]
    exact (sq_norm_le_speed _).trans (le_add_of_nonneg_right (extraSq_nonneg _))

private theorem ambientSpeedSq_pos {k : ℕ} {v : Ambient k} (hv : v ≠ 0) :
    0 < ambientSpeedSq v :=
  (sq_pos_of_pos (norm_pos_iff.mpr hv)).trans_le (norm_sq_le_ambientSpeedSq v)

private theorem ambientSpeedSq_smul {k : ℕ} (c : ℝ) (v : Ambient k) :
    ambientSpeedSq (c • v) = c^2 * ambientSpeedSq v := by
  simp only [ambientSpeedSq,Prod.smul_fst,Prod.smul_snd,speedSq_smul,extraSq,Pi.smul_apply,
    smul_eq_mul,mul_pow,Finset.mul_sum,mul_add]

private def realPart {k : ℕ} (v : Ambient k) : ℝ :=
  (v.1 0^4-6*v.1 0^2*v.1 1^2+v.1 1^4) / ambientSpeedSq v

private def imagPart {k : ℕ} (v : Ambient k) : ℝ :=
  (4*v.1 0*v.1 1*(v.1 0^2-v.1 1^2)) / ambientSpeedSq v

private theorem ambientEnergy_decompose {k : ℕ} (a : ℝ) (x v : Ambient k) :
    ambientEnergy a x v =
      ambientSpeedSq v/2 + ((-2*a*x.1 2) • realPart v + (-2*a*x.1 3) • imagPart v) := by
  rw [ambientEnergy_formula]
  simp only [realPart,imagPart,smul_eq_mul,add_div,sub_div]
  ring

private def ambientCoord (k : ℕ) (i : Fin (4+k)) : Ambient k →L[ℝ] ℝ :=
  Fin.addCases
    (fun j => (ContinuousLinearMap.proj j).comp (fst ℝ Point (Extra k)))
    (fun j => (ContinuousLinearMap.proj j).comp (snd ℝ Point (Extra k))) i

private theorem ambientCoord_apply {k : ℕ} (i : Fin (4+k)) (v : Ambient k) :
    ambientCoord k i v = Fin.append v.1 v.2 i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [ambientCoord]

private theorem speed_eq_sum_coord {k : ℕ} (v : Ambient k) :
    ambientSpeedSq v = ∑ i, (ambientCoord k i v)^2 := by
  simp only [ambientSpeedSq_eq_sum,ambientCoord_apply]

private theorem speed_smooth {k : ℕ} {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun v : Ambient k => ambientSpeedSq v) := by
  simp only [speed_eq_sum_coord]
  exact ContDiff.sum fun i _ => (ambientCoord k i).contDiff.pow 2

private theorem base_smooth {k : ℕ} {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun v : Ambient k => ambientSpeedSq v/2) :=
  speed_smooth.div_const 2

private theorem realPart_smooth {k : ℕ} {m : WithTop ℕ∞} {v : Ambient k} (hv : v ≠ 0) :
    ContDiffAt ℝ m realPart v := by
  unfold realPart
  exact ContDiffAt.div (by fun_prop) speed_smooth.contDiffAt (ambientSpeedSq_pos hv).ne'

private theorem imagPart_smooth {k : ℕ} {m : WithTop ℕ∞} {v : Ambient k} (hv : v ≠ 0) :
    ContDiffAt ℝ m imagPart v := by
  unfold imagPart
  exact ContDiffAt.div (by fun_prop) speed_smooth.contDiffAt (ambientSpeedSq_pos hv).ne'

/-- The exact ambient formula is smooth at every nonzero velocity,
including velocities perpendicular to the slice. -/
theorem ambientEnergy_smooth_off_zero {k : ℕ} (a : ℝ) (x v : Ambient k) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : Ambient k × Ambient k => ambientEnergy a p.1 p.2) (x,v) := by
  simp only [ambientEnergy_decompose]
  have hR := (realPart_smooth (m := ∞) hv).comp (x,v) contDiffAt_snd
  have hI := (imagPart_smooth (m := ∞) hv).comp (x,v) contDiffAt_snd
  have hQ := (base_smooth (k := k) (m := ∞)).contDiffAt.comp (x,v) contDiffAt_snd
  exact hQ.add (((by fun_prop : ContDiffAt ℝ ∞ (fun p : Ambient k × Ambient k =>
    -2*a*p.1.1 2) (x,v)).smul hR).add
    ((by fun_prop : ContDiffAt ℝ ∞ (fun p : Ambient k × Ambient k =>
      -2*a*p.1.1 3) (x,v)).smul hI))

private theorem realPart_smul {k : ℕ} (v : Ambient k) {c : ℝ} (hc : c ≠ 0) :
    realPart (c • v) = c^2 • realPart v := by
  simp only [realPart,ambientSpeedSq_smul,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
  have h : (c*v.1 0)^4 - 6*(c*v.1 0)^2*(c*v.1 1)^2 + (c*v.1 1)^4 =
      c^2 * (c^2*(v.1 0^4-6*v.1 0^2*v.1 1^2+v.1 1^4)) := by ring
  rw [h,mul_div_mul_left _ _ (pow_ne_zero 2 hc),mul_div_assoc]

private theorem imagPart_smul {k : ℕ} (v : Ambient k) {c : ℝ} (hc : c ≠ 0) :
    imagPart (c • v) = c^2 • imagPart v := by
  simp only [imagPart,ambientSpeedSq_smul,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
  have h : 4*(c*v.1 0)*(c*v.1 1)*((c*v.1 0)^2-(c*v.1 1)^2) =
      c^2 * (c^2*(4*v.1 0*v.1 1*(v.1 0^2-v.1 1^2))) := by ring
  rw [h,mul_div_mul_left _ _ (pow_ne_zero 2 hc),mul_div_assoc]

private theorem hessian_homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hF : ∀ v ≠ 0, ContDiffAt ℝ 2 f v)
    (hHom : ∀ v (c : ℝ), c ≠ 0 → f (c • v) = c^2 • f v)
    {v : E} (hv : v ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    iteratedFDeriv ℝ 2 f (c • v) = iteratedFDeriv ℝ 2 f v := by
  let A : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  let U : Set E := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hAU : IsOpen (A ⁻¹' U) := A.continuous.isOpen_preimage _ hU
  have hvA : A v ∈ U := smul_ne_zero hc hv
  have hfU : ContDiffOn ℝ 2 f U := fun w hw => (hF w hw).contDiffWithinAt
  have hcomp := A.iteratedFDerivWithin_comp_right hfU hU.uniqueDiffOn hAU.uniqueDiffOn hvA
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hAU hvA,iteratedFDerivWithin_of_isOpen 2 hU hvA] at hcomp
  have hEq : f ∘ A = fun w => c^2 • f w := funext fun w => hHom w c hc
  rw [hEq,iteratedFDeriv_const_smul_apply' (hF v hv)] at hcomp
  ext w
  have H := congrArg (fun M : E [×2]→L[ℝ] ℝ => M w) hcomp
  change (c^2) • iteratedFDeriv ℝ 2 f v w =
    iteratedFDeriv ℝ 2 f (c • v) (fun i => c • w i) at H
  rw [ContinuousMultilinearMap.map_smul_univ] at H
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at H
  exact (mul_left_cancel₀ (pow_ne_zero 2 hc) H).symm

private theorem hessian_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → ℝ}
    (hF : ∀ v ≠ 0, ContDiffAt ℝ 2 f v)
    (hHom : ∀ v (c : ℝ), c ≠ 0 → f (c • v) = c^2 • f v) :
    ∃ C ≥ (1 : ℝ), ∀ v ≠ 0, ‖iteratedFDeriv ℝ 2 f v‖ ≤ C := by
  have hne (v : E) (hv : v ∈ sphere 0 1) : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hcont : ContinuousOn (iteratedFDeriv ℝ 2 f) (sphere (0 : E) 1) :=
    fun v hv => ((hF v (hne v hv)).iteratedFDeriv_right (m := 0)
      (i := 2) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hcont
  refine ⟨max 1 C,le_max_left _ _,fun v hv => ?_⟩
  let c := ‖v‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hs : c • v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  rw [← hessian_homogeneous hF hHom hv hc.ne']
  exact (hC _ hs).trans (le_max_right _ _)

private theorem hessian_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] ℝ) (v w : E) :
    iteratedFDeriv ℝ 2 (fun z => (A z)^2) v (fun _ => w) = 2*(A w)^2 := by
  have hf : ContDiff ℝ 2 (fun z : ℝ => z^2) := contDiff_id.pow 2
  have hD : iteratedDeriv 2 (fun z : ℝ => z^2) (A v) = 2 := by
    rw [show (2 : ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,deriv_pow']
    norm_num
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (A v)).const_mul (2 : ℝ)).deriv
  change iteratedFDeriv ℝ 2 ((fun z : ℝ => z^2) ∘ A) v (fun _ => w) = _
  rw [A.iteratedFDeriv_comp_right hf v le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,hD]
  simp [Fin.prod_univ_two,pow_two,mul_comm (A w * A w)]

private theorem base_hessian {k : ℕ} (v w : Ambient k) :
    iteratedFDeriv ℝ 2 (fun z : Ambient k => ambientSpeedSq z/2) v (fun _ => w) =
      ambientSpeedSq w := by
  have h₁ : (fun z : Ambient k => ambientSpeedSq z/2) =
      fun z => (1/2 : ℝ) • (∑ i, (ambientCoord k i z)^2) := by
    funext z
    rw [← speed_eq_sum_coord,smul_eq_mul]
    ring
  have hS (j : Fin (4+k)) (_ : j ∈ Finset.univ) :
      ContDiff ℝ 2 (fun z : Ambient k => (ambientCoord k j z)^2) :=
    (ambientCoord k j).contDiff.pow 2
  rw [h₁,iteratedFDeriv_const_smul_apply' ((ContDiff.sum hS).contDiffAt),iteratedFDeriv_sum hS]
  simp only [ContinuousMultilinearMap.smul_apply,Finset.sum_apply,
    ContinuousMultilinearMap.sum_apply,hessian_square,smul_eq_mul,← Finset.mul_sum]
  rw [← speed_eq_sum_coord]
  ring

private theorem hessian_le_of_bound {k : ℕ} {f : Ambient k → ℝ} {C : ℝ}
    (hC : 0 ≤ C) {v : Ambient k} (hv : ‖iteratedFDeriv ℝ 2 f v‖ ≤ C) (w : Ambient k) :
    |iteratedFDeriv ℝ 2 f v (fun _ => w)| ≤ C * ambientSpeedSq w := by
  have h := (iteratedFDeriv ℝ 2 f v).le_opNorm (fun _ => w)
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,← pow_two] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (norm_sq_le_ambientSpeedSq _) hC))

private theorem ambient_hessian_identity {k : ℕ} (a : ℝ) (x v w : Ambient k)
    (hv : v ≠ 0) :
    iteratedFDeriv ℝ 2 (ambientEnergy a x) v (fun _ => w) =
      ambientSpeedSq w +
        (-2*a*x.1 2) * iteratedFDeriv ℝ 2 realPart v (fun _ => w) +
        (-2*a*x.1 3) * iteratedFDeriv ℝ 2 imagPart v (fun _ => w) := by
  rw [show ambientEnergy a x = _ from funext (ambientEnergy_decompose a x)]
  have hR := realPart_smooth (m := 2) hv
  have hI := imagPart_smooth (m := 2) hv
  rw [iteratedFDeriv_add_apply' (base_smooth (m := 2)).contDiffAt
    ((hR.const_smul _).add (hI.const_smul _)),
    iteratedFDeriv_add_apply' (hR.const_smul _) (hI.const_smul _),
    iteratedFDeriv_const_smul_apply' hR,iteratedFDeriv_const_smul_apply' hI]
  simp only [ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.smul_apply,smul_eq_mul,
    base_hessian,add_assoc]

/-- At the origin the velocity Hessian is exactly the Euclidean quadratic
form in every nonzero direction. -/
theorem ambient_hessian_at_origin {k : ℕ} (a : ℝ) {v w : Ambient k} (hv : v ≠ 0) :
    iteratedFDeriv ℝ 2 (ambientEnergy a (0 : Ambient k)) v (fun _ => w) = ambientSpeedSq w := by
  rw [ambient_hessian_identity a _ _ _ hv]
  simp

/-- The squared speed is positive off the zero section and the velocity Hessian
dominates half the Euclidean form on a neighborhood of the origin. -/
theorem ambient_quartic_strong_convex (k : ℕ) (a : ℝ) :
    ∃ r > (0 : ℝ), ∀ x ∈ ball (0 : Ambient k) r,
      (∀ v, ambientSpeedSq v/4 ≤ ambientEnergy a x v) ∧
      ∀ v ≠ 0, ∀ w,
        ambientSpeedSq w/2 ≤ iteratedFDeriv ℝ 2 (ambientEnergy a x) v (fun _ => w) := by
  obtain ⟨C₁,hC₁,H₁⟩ := hessian_bounded
    (fun v hv => realPart_smooth (k := k) (v := v) hv)
    (fun v c hc => realPart_smul v hc)
  obtain ⟨C₂,hC₂,H₂⟩ := hessian_bounded
    (fun v hv => imagPart_smooth (k := k) (v := v) hv)
    (fun v c hc => imagPart_smul v hc)
  obtain ⟨d,hd,_,_,hE,_⟩ := energy_estimates a
  let δ := 1/(1+4 * |a| * (C₁+C₂))
  have hK : 0 < 1+4 * |a| * (C₁+C₂) := by positivity
  have hδ : 0 < δ := div_pos zero_lt_one hK
  let r := min d δ
  refine ⟨r,lt_min hd hδ,fun x hx => ⟨?_,?_⟩⟩
  · intro v
    have hp : ‖x.1‖ < d := (mem_ball_zero_iff.mp (fst_mem_ball hx)).trans_le (min_le_left _ _)
    have hn : ‖-x.1‖ < d := by simpa only [norm_neg] using hp
    have h := ambientEnergy_projection_gap (k := k) (x := x) (v := v) (hE _ _ hn)
    have he := hE x.1 v.1 hp
    unfold ambientSpeedSq
    linarith
  · intro v hv w
    rw [ambient_hessian_identity a x v w hv]
    have hnorm : ‖x‖ ≤ δ := (mem_ball_zero_iff.mp hx).le.trans (min_le_right _ _)
    have hcoord (j : Fin 4) : |x.1 j| ≤ δ :=
      ((norm_le_pi_norm (f := x.1) j).trans (by rw [Prod.norm_def]; exact le_max_left _ _)).trans hnorm
    have hcoef (j : Fin 4) (z C : ℝ) (hC : 0 ≤ C) (hz : |z| ≤ C * ambientSpeedSq w) :
        -((-2*a*x.1 j)*z) ≤ 2 * |a| * δ*(C*ambientSpeedSq w) := by
      refine (neg_le_abs _).trans ?_
      simp only [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      apply mul_le_mul (mul_le_mul_of_nonneg_left (hcoord j) (by positivity)) hz
        (abs_nonneg _) (by positivity)
    have H_R := hcoef 2 _ C₁ (by linarith) (hessian_le_of_bound (by linarith) (H₁ v hv) w)
    have H_I := hcoef 3 _ C₂ (by linarith) (hessian_le_of_bound (by linarith) (H₂ v hv) w)
    have hsmall : 2 * |a| * δ*(C₁+C₂) ≤ 1/2 := by
      dsimp [δ]
      rw [mul_one_div,div_mul_eq_mul_div,div_le_iff₀ hK]
      ring_nf
      linarith
    have HB := mul_le_mul_of_nonneg_right hsmall
      ((sq_nonneg ‖w‖).trans (norm_sq_le_ambientSpeedSq w))
    nlinarith only [H_R,H_I,HB]

/-- The associated Finsler speed is smooth wherever the nonzero velocity
satisfies the energy lower bound. -/
theorem ambient_quartic_speed_smooth {k : ℕ} (a : ℝ) (x v : Ambient k)
    (hv : v ≠ 0) (hE : ambientSpeedSq v/4 ≤ ambientEnergy a x v) :
    ContDiffAt ℝ ∞ (fun p : Ambient k × Ambient k => Real.sqrt (2*ambientEnergy a p.1 p.2))
      (x,v) := by
  have hpos : 0 < ambientEnergy a x v := (div_pos (ambientSpeedSq_pos hv) (by norm_num)).trans_le hE
  have hs : ContDiffAt ℝ ∞ Real.sqrt (2 * ambientEnergy a x v) :=
    Real.contDiffAt_sqrt (mul_pos (by norm_num : (0 : ℝ) < 2) hpos).ne'
  have h₂ : ContDiffAt ℝ ∞
      (fun p : Ambient k × Ambient k => 2 * ambientEnergy a p.1 p.2) (x,v) :=
    (ambientEnergy_smooth_off_zero a x v hv).const_smul (2 : ℝ)
  have H := hs.comp (x,v) h₂
  exact H

/-- For each ambient dimension the nonclosed hull occurs inside a comparison
ball on which the actual quartic metric is strongly convex. -/
theorem ambient_strong_convex_hull_nonclosed (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (B C : Point) (d : ℝ), 0 < d ∧ B 0*C 1-B 1*C 0 ≠ 0 ∧
      (∀ x ∈ ball (0 : Ambient k) d,
        (∀ v, ambientSpeedSq v/4 ≤ ambientEnergy a x v) ∧
        ∀ v ≠ 0, ∀ w,
          ambientSpeedSq w/2 ≤ iteratedFDeriv ℝ 2 (ambientEnergy a x) v (fun _ => w)) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := ambientMinimizingHull a d (slice k '' ({0,r • B,r • C} : Set Point))
        IsCompact (closure H) ∧ closure H ⊆ ball 0 d ∧ ¬ IsClosed H := by
  obtain ⟨D,hD,H⟩ := ambient_quartic_strong_convex k a
  obtain ⟨B,C,d,hd,hdD,hBC,h⟩ := coupled_quartic_ambient_hull_nonclosed ha hD
  refine ⟨B,C,d,hd,hBC,fun x hx => H x (ball_subset_ball hdD hx),?_⟩
  exact h.mono fun _ hr => hr k

end
end KKM.CoupledQuarticSpray
