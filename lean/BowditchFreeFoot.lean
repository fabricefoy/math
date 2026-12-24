import BowditchTubeVolume
import InterpolationJacobiComparison

/-! The free-foot index comparison in a parallel frame. -/

open Filter Metric Set Real
open scoped Topology ContDiff InnerProductSpace unitInterval

namespace KKM.BowditchFreeFoot

open BowditchFinite BowditchTubeVolume BowditchVisual InterpolationTreeClipping

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev J := Icc (0:ℝ) 1
private theorem zeroJ : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
private theorem oneJ : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩

/-- The initial orthogonality is the free-foot boundary condition.
The same square completion gives the index bound and growth of the field. -/
theorem free_foot_index_and_growth {c : ℝ}
    {a : ℝ → E →L[ℝ] E} {j dj : ℝ → E}
    (hzero : ⟪dj 0,j 0⟫_ℝ = 0)
    (hj : ∀ t ∈ J, HasDerivWithinAt j (dj t) J t)
    (hdj : ∀ t ∈ J, HasDerivWithinAt dj (-(a t (j t))) J t)
    (ha : ∀ t ∈ J, ⟪a t (j t),j t⟫_ℝ ≤ -c^2*‖j t‖^2) :
    (c*sinh c/cosh c)*‖j 1‖^2 ≤ ⟪dj 1,j 1⟫_ℝ ∧
      cosh c * ‖j 0‖ ≤ ‖j 1‖ := by
  let C (t : ℝ) := cosh (c*t)
  let dC (t : ℝ) := c*sinh (c*t)
  let l (t : ℝ) := dC t/C t
  let W (t : ℝ) := ⟪dj t,j t⟫_ℝ-l t*‖j t‖^2
  have hC (t : ℝ) : 0 < C t := cosh_pos _
  have hC' (t : ℝ) : HasDerivAt C (dC t) t := by
    simpa [C,dC,mul_comm] using ((hasDerivAt_id t).const_mul c).cosh
  have hdC (t : ℝ) : HasDerivAt dC (c^2*C t) t := by
    convert (((hasDerivAt_id t).const_mul c).sinh.const_mul c) using 1
    simp [C,pow_two,mul_assoc,mul_comm,mul_left_comm]
  have hl (t : ℝ) : HasDerivAt l (c^2-(l t)^2) t := by
    convert (hdC t).div (hC' t) (hC t).ne' using 1
    dsimp only [l]
    field_simp
    ring
  have hW (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt W
      (‖dj t-l t • j t‖^2-(⟪a t (j t),j t⟫_ℝ+c^2*‖j t‖^2)) J t := by
    have H := ((hdj t ht).inner ℝ (hj t ht)).sub
      ((hl t).hasDerivWithinAt.mul (hj t ht).norm_sq)
    convert H using 1
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    simp only [inner_neg_left,real_inner_self_eq_norm_sq,real_inner_smul_right]
    rw [real_inner_comm (dj t) (j t)]
    ring
  have hmono : MonotoneOn W J := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hW t ht).continuousWithinAt)
      (fun t ht => (hW t (interior_subset ht)).mono interior_subset)
    intro t ht
    linarith only [sq_nonneg ‖dj t-l t • j t‖,ha t (interior_subset ht)]
  have hW0 : W 0 = 0 := by simp [W,l,dC,hzero]
  have hWpos (t : ℝ) (ht : t ∈ J) : 0 ≤ W t :=
    hW0 ▸ hmono zeroJ ht ht.1
  have hindex := hWpos 1 oneJ
  simp only [W,l,dC,C,mul_one,sub_nonneg] at hindex
  refine ⟨hindex,?_⟩
  let F (t : ℝ) := ‖j t‖^2/(C t)^2
  have hF (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt F (2*W t/(C t)^2) J t := by
    convert (hj t ht).norm_sq.div ((hC' t).hasDerivWithinAt.pow 2)
      (pow_ne_zero _ (hC t).ne') using 1
    dsimp only [W,l]
    field_simp
    rw [real_inner_comm (dj t) (j t)]
    ring
  have hincr : MonotoneOn F J := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hF t ht).continuousWithinAt)
      (fun t ht => (hF t (interior_subset ht)).mono interior_subset)
    exact fun t ht => div_nonneg (mul_nonneg zero_le_two (hWpos t (interior_subset ht)))
      (sq_nonneg _)
  have H := hincr zeroJ oneJ zero_le_one
  simp only [F,C,mul_zero,mul_one,cosh_zero,one_pow,div_one] at H
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos (cosh_pos c))).mp H

variable {X : Type*} [MetricSpace X]

/-- The chordwise form of the radial Hessian and the projection derivative.
The axis itself will lie strictly inside the tapered barriers. -/
def LineComparison (g : Interpolation X) (γ : ℝ → X) (hγ : Isometry γ) : Prop :=
  ∀ (a b : X) (t : ℝ), t ∈ Ioo (0:ℝ) 1 → 0 < lineRadius γ hγ (g.point a b t) →
    let r (s : ℝ) := lineRadius γ hγ (g.point a b s)
    (∃ dr : ℝ → ℝ, ∃ ddr : ℝ,
      (∀ᶠ s in 𝓝 t, HasDerivAt r (dr s) s) ∧ HasDerivAt dr ddr t ∧
      (sinh (r t)/cosh (r t))*(dist a b^2-(dr t)^2) ≤ ddr) ∧
    (∃ dpi : ℝ, HasDerivAt (fun s => projectionCoord γ hγ (g.point a b s)) dpi t ∧
      |dpi| ≤ dist a b/cosh (r t))

/-- Radius-one oscillation of the projection from its derivative estimate.
The additive loss in the radius comes from the distance Lipschitz bound. -/
theorem projection_oscillation_of_lineComparison {g : Interpolation X} (hs : ConstantSpeed g)
    (γ : ℝ → X) (hγ : Isometry γ) (hproj : Continuous (projectionCoord γ hγ))
    (hline : LineComparison g γ hγ) {p z : X}
    (hp : 2 ≤ lineRadius γ hγ p) (hz : dist p z ≤ 1) :
    |projectionCoord γ hγ z-projectionCoord γ hγ p| ≤ 1/cosh (lineRadius γ hγ p-1) := by
  let f (t : ℝ) := projectionCoord γ hγ (g.point p z t)
  have hcont : ContinuousOn f (Icc 0 1) := hproj.comp_continuousOn (g.continuousOn p z)
  have hder (s : ℝ) (hs' : s ∈ Ioo (0:ℝ) 1) :
      ∃ d : ℝ, HasDerivAt f d s ∧ |d| ≤ 1/cosh (lineRadius γ hγ p-1) := by
    have hd := hs p z (⟨s,hs'.1.le,hs'.2.le⟩ : I)
      (⟨0,zeroJ⟩ : I)
    change dist (g.point p z s) (g.point p z 0) = |s-0| *dist p z at hd
    rw [g.left,sub_zero,abs_of_pos hs'.1] at hd
    have hdist : dist (g.point p z s) p ≤ 1 := by
      rw [hd]
      exact (mul_le_mul_of_nonneg_right hs'.2.le dist_nonneg).trans (by simpa using hz)
    have H := (lineRadius_lipschitz γ hγ).dist_le_mul (g.point p z s) p
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at H
    have hrad : lineRadius γ hγ p-1 ≤ lineRadius γ hγ (g.point p z s) := by
      linarith only [(abs_le.mp (H.trans hdist)).1]
    have hpos : 0 < lineRadius γ hγ (g.point p z s) := by linarith only [hp,hrad]
    obtain ⟨d,hd,hdb⟩ := (hline p z s hs' hpos).2
    have hcosh : cosh (lineRadius γ hγ p-1) ≤ cosh (lineRadius γ hγ (g.point p z s)) :=
      cosh_le_cosh.mpr (by rw [abs_of_nonneg (by linarith only [hp]),abs_of_pos hpos]; exact hrad)
    exact ⟨d,hd,hdb.trans ((div_le_div_of_nonneg_right hz (cosh_pos _).le).trans
      (div_le_div_of_nonneg_left zero_le_one (cosh_pos _) hcosh))⟩
  have hfun (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt f (deriv f s) s := by
    obtain ⟨d,hd,_⟩ := hder s hs
    exact hd.deriv ▸ hd
  obtain ⟨s,hs',he⟩ := exists_hasDerivAt_eq_slope f (deriv f) zero_lt_one hcont hfun
  obtain ⟨d,hd,hb⟩ := hder s hs'
  rw [hd.deriv,sub_zero,div_one] at he
  rwa [he,show f 1 = projectionCoord γ hγ z by simp [f,g.right],
    show f 0 = projectionCoord γ hγ p by simp [f,g.left]] at hb

end
end KKM.BowditchFreeFoot
