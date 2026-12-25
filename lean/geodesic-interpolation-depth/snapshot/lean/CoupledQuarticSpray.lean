import QuarticFinslerSpray
import SprayMidpointSemigroup

/-! The metric-derived four-dimensional quartic spray and its coordinate
Jacobi operator. -/

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff Matrix

namespace KKM.CoupledQuarticSpray

open CoordinateMetricJet KKM.ParallelJacobi KKM.ShortGeodesicChart
noncomputable section

abbrev Point := Fin 4 → ℝ
abbrev Phase := Point × Point

def speedSq (v : Point) : ℝ := ∑ i, v i ^ 2

def reProfile (v : Point) : ℝ :=
  (v 0 ^ 4 - 6 * v 0 ^ 2 * v 1 ^ 2 + v 1 ^ 4) / speedSq v

def imProfile (v : Point) : ℝ :=
  4 * v 0 * v 1 * (v 0 ^ 2 - v 1 ^ 2) / speedSq v

/-- The kinetic energy is half the squared Finsler norm in the manuscript. -/
def energy (a : ℝ) (x v : Point) : ℝ :=
  speedSq v / 2 - 2*a*(x 2 * reProfile v + x 3 * imProfile v)

def fundamental (a : ℝ) (x v : Point) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (if j = i then 1 else 0) -
    2*a*(x 2 * D j (D i reProfile) v + x 3 * D j (D i imProfile) v)

def force (v : Point) : Point :=
  fun i => (if i = 2 then reProfile v else 0) + (if i = 3 then imProfile v else 0) -
    (v 2 * D i reProfile v + v 3 * D i imProfile v)

/-- The acceleration in `x''=-2G(x,x')` for the coupled quartic metric. -/
def acceleration (a : ℝ) (p : Phase) : Point :=
  (-2*a : ℝ) • (fundamental a p.1 p.2)⁻¹.mulVec (force p.2)

theorem speedSq_pos {v : Point} (hv : v ≠ 0) : 0 < speedSq v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem profiles_smooth {n : WithTop ℕ∞} {v : Point} (hv : v ≠ 0) :
    ContDiffAt ℝ n reProfile v ∧ ContDiffAt ℝ n imProfile v := by
  have hx (i : Fin 4) : ContDiffAt ℝ n (fun w : Point => w i) v :=
    (contDiff_apply ℝ ℝ i).contDiffAt
  have hd : ContDiffAt ℝ n speedSq v := by
    unfold speedSq
    exact ContDiffAt.sum fun i _ => (hx i).pow 2
  have hd₀ := (speedSq_pos hv).ne'
  constructor
  · exact ((((hx 0).pow 4).sub
      ((contDiffAt_const.mul ((hx 0).pow 2)).mul ((hx 1).pow 2))).add ((hx 1).pow 4)).div hd hd₀
  · exact (((contDiffAt_const.mul (hx 0)).mul (hx 1)).mul
      (((hx 0).pow 2).sub ((hx 1).pow 2))).div hd hd₀

theorem fundamental_zero (a : ℝ) (v : Point) : fundamental a 0 v = 1 := by
  ext i j
  by_cases h : i = j <;> simp [fundamental, Matrix.one_apply, h, eq_comm]

theorem acceleration_smooth {n : WithTop ℕ∞} (a : ℝ) {z : Phase}
    (hv : z.2 ≠ 0) (hdet : (fundamental a z.1 z.2).det ≠ 0) :
    ContDiffAt ℝ n (acceleration a) z := by
  classical
  let A (p : Phase) := fundamental a p.1 p.2
  have hA (i j : Fin 4) : ContDiffAt ℝ n (fun p => A p i j) z := by
    have hre := D_smooth (n := n) j (D_smooth (n := n+1) i (profiles_smooth hv).1)
    have him := D_smooth (n := n) j (D_smooth (n := n+1) i (profiles_smooth hv).2)
    have hx (i : Fin 4) : ContDiffAt ℝ n (fun p : Phase => p.1 i) z :=
      (contDiff_apply ℝ ℝ i).contDiffAt.comp z contDiffAt_fst
    exact contDiffAt_const.sub (contDiffAt_const.mul
      (((hx 2).mul (hre.comp z contDiffAt_snd)).add ((hx 3).mul (him.comp z contDiffAt_snd))))
  have hf (i : Fin 4) : ContDiffAt ℝ n (fun p : Phase => force p.2 i) z := by
    have H := profiles_smooth (n := n) hv
    have H' := profiles_smooth (n := n+1) hv
    have hx (i : Fin 4) : ContDiffAt ℝ n (fun p : Phase => p.2 i) z :=
      (contDiff_apply ℝ ℝ i).contDiffAt.comp z contDiffAt_snd
    have hre (h : Prop) [Decidable h] :
        ContDiffAt ℝ n (fun p : Phase => if h then reProfile p.2 else 0) z := by
      by_cases hh : h
      · simpa only [if_pos hh] using H.1.comp z contDiffAt_snd
      · simpa only [if_neg hh] using (contDiffAt_const (c := 0))
    have him (h : Prop) [Decidable h] :
        ContDiffAt ℝ n (fun p : Phase => if h then imProfile p.2 else 0) z := by
      by_cases hh : h
      · simpa only [if_pos hh] using H.2.comp z contDiffAt_snd
      · simpa only [if_neg hh] using (contDiffAt_const (c := 0))
    exact ((hre (i = 2)).add (him (i = 3))).sub
      (((hx 2).mul ((D_smooth i H'.1).comp z contDiffAt_snd)).add
        ((hx 3).mul ((D_smooth i H'.2).comp z contDiffAt_snd)))
  have determinant (M : Phase → Matrix (Fin 4) (Fin 4) ℝ)
      (hm : ∀ i j, ContDiffAt ℝ n (fun p => M p i j) z) :
      ContDiffAt ℝ n (fun p => (M p).det) z := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hm (σ i) i)
  have hinv (i j : Fin 4) : ContDiffAt ℝ n (fun p => (A p)⁻¹ i j) z := by
    have hadj : ContDiffAt ℝ n (fun p => (A p).adjugate i j) z := by
      simp only [Matrix.adjugate_apply]
      apply determinant
      intro k l
      simp only [Matrix.updateRow_apply]
      split
      · exact contDiffAt_const
      · exact hA k l
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact ((determinant A hA).inv hdet).mul hadj
  rw [contDiffAt_pi]
  intro i
  simp only [acceleration, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact contDiffAt_const.mul (ContDiffAt.sum fun j _ => (hinv i j).mul (hf j))

theorem acceleration_smooth_origin {n : WithTop ℕ∞} (a : ℝ) {v : Point} (hv : v ≠ 0) :
    ContDiffAt ℝ n (acceleration a) (0,v) :=
  acceleration_smooth a hv (by simp [fundamental_zero])

private theorem coordinate_diff (j : Fin 4) (v : Point) :
    DifferentiableAt ℝ (fun w : Point => w j) v :=
  (contDiff_apply ℝ ℝ j).contDiffAt.differentiableAt (n := 1) le_rfl

private theorem D_coordinate (i j : Fin 4) (v : Point) :
    D i (fun w : Point => w j) v = if i = j then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) v
    (axis i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [axis, Pi.single_apply, eq_comm]

private theorem kinetic_D (i : Fin 4) (v : Point) :
    D i (fun w : Point => speedSq w / 2) v = v i := by
  have hdiff : DifferentiableAt ℝ speedSq v := by
    unfold speedSq
    exact DifferentiableAt.sum fun j _ => (coordinate_diff j v).pow 2
  rw [show (fun w : Point => speedSq w / 2) = fun w => (2 : ℝ)⁻¹ * speedSq w by
      ext; ring, D_scale i _ hdiff]
  unfold speedSq
  rw [D_sum i (f := fun j (w : Point) => w j ^ 2) (fun j => (coordinate_diff j v).pow 2)]
  have hj (j : Fin 4) : D i (fun w : Point => w j ^ 2) v =
      if i = j then 2 * v j else 0 := by
    rw [show (fun w : Point => w j ^ 2) = (fun w : Point => w j * w j) by ext; ring]
    rw [D_mul i (coordinate_diff j v) (coordinate_diff j v), D_coordinate]
    split <;> ring
  simp only [hj]
  rw [Finset.sum_ite_eq Finset.univ i (fun j : Fin 4 => 2 * v j)]
  simp

private theorem D_linearInProfiles (k : Fin 4) (v : Point) {f g h : Point → ℝ}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v)
    (hh : DifferentiableAt ℝ h v) (b c : ℝ) :
    D k (fun y => f y - (b*g y+c*h y)) v =
      D k f v - (b*D k g v+c*D k h v) := by
  rw [D_sub k hf ((hg.const_mul b).add (hh.const_mul c)),
    D_add k (hg.const_mul b) (hh.const_mul c), D_scale k b hg, D_scale k c hh]

theorem energy_velocity_partial (a : ℝ) (x v : Point) (hv : v ≠ 0) (i : Fin 4) :
    D i (energy a x) v = v i - (2*a*x 2*D i reProfile v + 2*a*x 3*D i imProfile v) := by
  have hdiff : DifferentiableAt ℝ (fun w : Point => speedSq w / 2) v := by
    have hd : DifferentiableAt ℝ speedSq v := by
      unfold speedSq
      exact DifferentiableAt.sum fun j _ => (coordinate_diff j v).pow 2
    convert hd.const_mul (1/2 : ℝ) using 1
    ext w
    ring
  have h := profiles_smooth (n := 1) hv
  rw [show energy a x = (fun w => speedSq w / 2 -
      (2*a*x 2*reProfile w + 2*a*x 3*imProfile w)) by ext; unfold energy; ring,
    D_linearInProfiles i v hdiff (h.1.differentiableAt le_rfl) (h.2.differentiableAt le_rfl),
    kinetic_D]

/-- The displayed inverse tensor in the spray is the velocity Hessian of the
actual energy on nonzero speeds. -/
theorem fundamental_eq_energy_hessian (a : ℝ) (x v : Point) (hv : v ≠ 0) (i j : Fin 4) :
    fundamental a x v i j = D j (D i (energy a x)) v := by
  have he : D i (energy a x) =ᶠ[𝓝 v]
      fun w => w i - (2*a*x 2*D i reProfile w + 2*a*x 3*D i imProfile w) := by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact energy_velocity_partial a x w hw i
  have h : ContDiffAt ℝ 2 reProfile v ∧ ContDiffAt ℝ 2 imProfile v := profiles_smooth hv
  rw [(D_congr j he).eq_of_nhds, D_linearInProfiles j v (coordinate_diff i v)
    (D_diff i h.1) (D_diff i h.2), D_coordinate]
  unfold fundamental
  ring

private theorem D_affine_position (k : Fin 4) (x : Point) (b c d : ℝ) :
    D k (fun y : Point => d - (b*y 2+c*y 3)) x =
      -(b*(if k = 2 then 1 else 0)+c*(if k = 3 then 1 else 0)) := by
  rw [D_linearInProfiles k x (differentiableAt_const d) (coordinate_diff 2 x)
    (coordinate_diff 3 x), D_coordinate, D_coordinate, D_const, Pi.zero_apply, zero_sub]

/-- The force terms in the coordinate Euler–Lagrange equation of the
coupled energy add up to `2a` times the displayed force vector. -/
theorem force_eq_energy_partials (a : ℝ) (x v : Point) (hv : v ≠ 0) (i : Fin 4) :
    (∑ k, v k * D k (fun y => D i (energy a y) v) x) -
      D i (fun y => energy a y v) x = 2*a*force v i := by
  have hvel : (fun y => D i (energy a y) v) =
      fun y => v i - ((2*a*D i reProfile v)*y 2 + (2*a*D i imProfile v)*y 3) := by
    ext y
    rw [energy_velocity_partial a y v hv i]
    ring
  have hpos : (fun y => energy a y v) = fun y =>
      speedSq v/2 - ((2*a*reProfile v)*y 2+(2*a*imProfile v)*y 3) := by
    ext y
    unfold energy
    ring
  rw [hvel,hpos]
  simp only [D_affine_position, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, force]
  by_cases h₂ : i = 2 <;> by_cases h₃ : i = 3 <;> simp [h₂, h₃] <;> ring

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def phaseDilation (r : ℝ) : (E × E) →L[ℝ] (E × E) :=
  (r • fst ℝ E E).prod (snd ℝ E E)

def scaled (r : ℝ) (F : E × E → E) (p : E × E) : E := r • F (phaseDilation r p)

def velocityCoeff (F : E × E → E) (p : E × E) : End E :=
  (-1/2 : ℝ) • (fderiv ℝ F p).comp (inr ℝ E E)

def positionCoeff (F : E × E → E) (p : E × E) : End E :=
  -(fderiv ℝ F p).comp (inl ℝ E E)

def curvature (F : E × E → E) (p : E × E) : End E :=
  positionCoeff F p - fderiv ℝ (velocityCoeff F) p (spray F p) - (velocityCoeff F p)^2

private theorem fderiv_scaled {F : E × E → E} {z : E × E} {r : ℝ}
    (h : DifferentiableAt ℝ F (phaseDilation r z)) :
    fderiv ℝ (scaled r F) z = r • (fderiv ℝ F (phaseDilation r z)).comp (phaseDilation r) := by
  have hl : HasFDerivAt (⇑(phaseDilation r : End (E × E))) (phaseDilation r) z :=
    ContinuousLinearMap.hasFDerivAt _
  exact ((h.hasFDerivAt.comp z hl).const_smul r).fderiv

theorem velocityCoeff_scaled {F : E × E → E} {z : E × E} {r : ℝ}
    (h : DifferentiableAt ℝ F (phaseDilation r z)) :
    velocityCoeff (scaled r F) z = r • velocityCoeff F (phaseDilation r z) := by
  rw [velocityCoeff, fderiv_scaled h, velocityCoeff]
  ext w
  simp [phaseDilation, smul_smul, mul_comm]

private theorem positionCoeff_scaled {F : E × E → E} {z : E × E} {r : ℝ}
    (h : DifferentiableAt ℝ F (phaseDilation r z)) :
    positionCoeff (scaled r F) z = r^2 • positionCoeff F (phaseDilation r z) := by
  rw [positionCoeff, fderiv_scaled h, positionCoeff]
  ext w
  change -(r • fderiv ℝ F (phaseDilation r z) (r • w, 0)) =
    r^2 • -(fderiv ℝ F (phaseDilation r z) (w, 0))
  rw [show (r • w, (0 : E)) = r • (w, (0 : E)) by simp, map_smul, smul_smul,
    ← smul_neg, pow_two]


private theorem velocityCoeff_differentiable {F : E × E → E} {z : E × E}
    (h : ContDiffAt ℝ 2 F z) : DifferentiableAt ℝ (velocityCoeff F) z := by
  unfold velocityCoeff
  exact (((ContinuousLinearMap.compL ℝ E (E × E) E).flip (inr ℝ E E)).differentiableAt.comp _
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))).const_smul _

/-- The coordinate spray curvature scales by exactly `r²`. -/
theorem curvature_scaled {F : E × E → E} {z : E × E} {r : ℝ}
    (h : ContDiffAt ℝ 2 F (phaseDilation r z)) :
    curvature (scaled r F) z = r^2 • curvature F (phaseDilation r z) := by
  have hU : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ F (phaseDilation r y) :=
    ((phaseDilation r).continuous.tendsto z).eventually
      ((h.eventually (by norm_num)).mono fun q hq => hq.differentiableAt (by norm_num))
  have hc := velocityCoeff_differentiable h
  have hl : HasFDerivAt (⇑(phaseDilation r : End (E × E))) (phaseDilation r) z :=
    ContinuousLinearMap.hasFDerivAt _
  have hd := (hc.hasFDerivAt.comp z hl).const_smul r
  have he := hd.congr_of_eventuallyEq (hU.mono fun _ hy => velocityCoeff_scaled hy)
  have hz : phaseDilation r (spray (scaled r F) z) =
      r • spray F (phaseDilation r z) := rfl
  have hF := h.differentiableAt (by norm_num)
  rw [curvature, curvature, positionCoeff_scaled hF, velocityCoeff_scaled hF, he.fderiv]
  simp only [comp_apply, smul_apply, hz, map_smul, smul_smul]
  simp only [pow_two, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_sub]

/-- The linearization of the phase equation in the parallel frame is the
Jacobi equation for the coordinate spray curvature. It is local to the
chosen nonzero-velocity chord. -/
theorem phase_variation_in_parallel_frame {γ Y : ℝ → E × E} {F : E × E → E}
    (P : ParallelFrame (fun u => velocityCoeff F (γ u)))
    (hγ : ∀ u ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt γ (spray F (γ u)) (Icc 0 1) u)
    (hF : ∀ u ∈ Icc 0 (1 : ℝ), ContDiffAt ℝ 2 F (γ u))
    (hY : ∀ u ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt Y (fderiv ℝ (spray F) (γ u) (Y u)) (Icc 0 1) u) :
    let y := fun u => P.Q u (Y u).1
    let dy := fun u => P.Q u ((Y u).2 + velocityCoeff F (γ u) (Y u).1)
    ∀ u ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt y (dy u) (Icc 0 1) u ∧
      HasDerivWithinAt dy (-(P.Q u (curvature F (γ u) (P.P u (y u))))) (Icc 0 1) u := by
  let B := fun u => velocityCoeff F (γ u)
  let B' := fun u => fderiv ℝ (velocityCoeff F) (γ u) (spray F (γ u))
  have hB (u : ℝ) (hu : u ∈ Icc 0 1) : HasDerivWithinAt B (B' u) (Icc 0 1) u :=
    (velocityCoeff_differentiable (hF u hu)).hasFDerivAt.comp_hasDerivWithinAt u (hγ u hu)
  have hJ (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivWithinAt (fun s => (Y s).1) (Y u).2 (Icc 0 1) u ∧
      HasDerivWithinAt (fun s => (Y s).2)
        (-(positionCoeff F (γ u) (Y u).1) - (2 : ℝ) • B u (Y u).2) (Icc 0 1) u := by
    have hD := ((hF u hu).differentiableAt (by norm_num)).hasFDerivAt
    have hPh : fderiv ℝ (spray F) (γ u) = (snd ℝ E E).prod (fderiv ℝ F (γ u)) :=
      ((snd ℝ E E).hasFDerivAt.prodMk hD).fderiv
    have h := hY u hu
    rw [hPh] at h
    constructor
    · exact (fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u h
    · have hh := (snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt u h
      convert hh using 1
      simp only [positionCoeff, B, velocityCoeff, neg_apply, neg_neg, comp_apply,
        smul_apply, smul_smul, inl_apply, inr_apply, prod_apply]
      norm_num
      rw [← map_add]
      congr
      ext <;> simp
  exact KKM.SprayMidpointSemigroup.variation_in_parallel_frame P
    (fun u hu => (hJ u hu).1) (fun u hu => (hJ u hu).2) hB

end Scaling
open KKM.SprayMidpointSemigroup KKM.AffineMidpointExpansion KKM.TangentChord

def transportedCurvature (a r : ℝ) (γ : ℝ → Phase) (P Q : ℝ → End Point) (u : ℝ) :
    End Point :=
  (Q u).comp ((curvature (scaled r (acceleration a)) (γ u)).comp (P u))

/-- The concrete quartic semigroup at a nonzero phase. The remaining
geometric input is the transported endpoint-field identity for this chart.
The conclusion uses the unscaled curvature and arbitrary nonnegative time. -/
theorem quartic_support_semigroup_of_endpoint_fields
    {a r : ℝ} (hr : 0 < r) {p : Point} (g : ShortExponential (scaled r (acceleration a)) p)
    (γ : ℝ → Phase) (P Q : ℝ → End Point) {b : ℝ} {K : Set Point}
    (hnh : Icc 0 (1 : ℝ) ∈ 𝓝 b)
    (hv : (γ b).2 ≠ 0)
    (hdet : (fundamental a (r • (γ b).1) (γ b).2).det ≠ 0)
    (hPQ : ∀ u ∈ Icc 0 (1 : ℝ), ∀ w, P u (Q u w) = w)
    (hdom : ∀ s ∈ Icc 0 (1 : ℝ), ∀ t ∈ Icc 0 (1 : ℝ), ((γ s).1, (γ t).1) ∈ g.segmentDomain)
    (hγ : ∀ᶠ s in 𝓝 b, (γ s).1 ∈ K) (hq : (γ b).1 ∈ K)
    (hmid : ∀ ab ∈ g.segmentDomain, ab.1 ∈ K → ab.2 ∈ K → midpoint g ab.1 ab.2 ∈ K)
    (hfields : ContinuousAt (transportedCurvature a r γ P Q) b ∧
      MidpointFields g γ P Q (transportedCurvature a r γ P Q))
    {t : ℝ} (ht : 0 ≤ t) (m : Point →L[ℝ] ℝ)
    (hm : ∀ w ∈ tangentCone K (γ b).1, m w ≤ 0) :
    ∀ w ∈ tangentCone K (γ b).1,
      (m.comp (NormedSpace.exp ℝ (t • curvature (acceleration a) (phaseDilation r (γ b))))) w ≤ 0 := by
  let J := curvature (scaled r (acceleration a)) (γ b)
  have hscale : J = r^2 • curvature (acceleration a) (phaseDilation r (γ b)) :=
    curvature_scaled (acceleration_smooth a hv hdet)
  have h := support_semigroup_of_endpoint_fields g γ P Q _ hnh hfields.1
    (J := J) rfl hPQ hfields.2 hdom hγ hq hmid (t := t/r^2) (by positivity) m hm
  rw [hscale, unscaled_time hr.ne'] at h
  exact h


end
end KKM.CoupledQuarticSpray
