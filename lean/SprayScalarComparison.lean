import SprayAuxiliaryIntervals
import SprayTreeCutoffError
import Mathlib.Tactic.Ring

/-! Boundary transport and the local obstruction to scalar comparison. -/

open scoped unitInterval

namespace KKM.SprayScalarComparison

noncomputable section

local notation "SplitTree" => KKM.InterpolationTreeClipping.Tree
open KKM.SprayAuxiliaryIntervals (chord Permits)

variable {X E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma edge_variance (H a b t : ℝ) :
    let s := (1-t)*a+t*b
    (1-t)*(a*(H-a))+t*(b*(H-b))+t*(1-t)*(b-a)^2 = s*(H-s) := by
  dsimp only
  ring

/-- The normal error relative to an edge quadratic is at most the
perpendicular variance times the profile error constant. -/
theorem tree_edge_error
    (T : SplitTree X) (j : X → X → I → X) (s : X → ℝ) (err : X → F) (C H : ℝ)
    (hLeaves : T.LeavesIn {p | err p = 0 ∧ (s p = 0 ∨ s p = H)})
    (hs : ∀ p q t, s (j p q t) = (1-(t:ℝ))*s p+(t:ℝ)*s q)
    (he : ∀ p q t, ‖err (j p q t)-((1-(t:ℝ)) • err p+(t:ℝ) • err q)‖ ≤
      C*((t:ℝ)*(1-(t:ℝ))*(s q-s p)^2)) :
    ‖err (T.evalJoin j)‖ ≤ C*(s (T.evalJoin j)*(H-s (T.evalJoin j))) := by
  induction T with
  | leaf p =>
    obtain ⟨hp,h⟩ := hLeaves
    change ‖err p‖ ≤ C*(s p*(H-s p))
    rcases h with h|h <;> simp [hp,h]
  | join t l r il ir =>
    let p := l.evalJoin j
    let q := r.evalJoin j
    let a := (1-(t:ℝ)) • err p+(t:ℝ) • err q
    let e := err (j p q t)-a
    have hl := mul_le_mul_of_nonneg_left (il hLeaves.1) (sub_nonneg.mpr t.2.2)
    have hr := mul_le_mul_of_nonneg_left (ir hLeaves.2) t.2.1
    have ha : ‖a‖ ≤ (1-(t:ℝ))*‖err p‖+(t:ℝ)*‖err q‖ := by
      dsimp [a]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1]
    change ‖err (j p q t)‖ ≤ C*(s (j p q t)*(H-s (j p q t)))
    have hv := congrArg (fun v : ℝ => C*v) (edge_variance H (s p) (s q) (t:ℝ))
    rw [show err (j p q t) = a+e by dsimp [e]; abel,hs]
    refine (norm_add_le _ _).trans ?_
    have hh := add_le_add ha (he p q t)
    change ‖a‖+‖e‖ ≤ _ at hh
    exact hh.trans (by dsimp [p,q] at *; linarith only [hl,hr,hv])

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Once edge error is expressed in terms of distance to the edge line,
any lift can join the edge point with a uniform ratio bound. -/
theorem edge_permits (u v : E) (z a g : F) {A B distance L : ℝ}
    (hA : 0 ≤ A) (hdistance : distance ≤ ‖v-u‖) (h : ‖z-g‖ ≤ A*distance)
    (ha : ‖g-a‖ ≤ B*‖v-u‖) (hL : A+B ≤ L) :
    Permits L (u,z) (v,a) := by
  right
  change ‖a-z‖ ≤ L*‖v-u‖
  rw [norm_sub_rev]
  calc
    _ = ‖(z-g)+(g-a)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖z-g‖+‖g-a‖ := norm_add_le _ _
    _ ≤ A*‖v-u‖+B*‖v-u‖ := add_le_add
      (h.trans (mul_le_mul_of_nonneg_left hdistance hA)) ha
    _ = (A+B)*‖v-u‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- The normal movement along the boundary join is controlled by the
horizontal movement, including as the endpoint fraction tends to zero. -/
theorem chord_normal_movement (P : E → F) (u v : E) (z a : F)
    {A C D t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hC : 0 ≤ C)
    (hd : ‖v-u‖ ≤ D) (ha : ‖a-z‖ ≤ A*‖v-u‖)
    (hP : ‖P (v-u)‖ ≤ C*‖v-u‖^2) :
    ‖(chord P (u,z) (v,a) t).2-z‖ ≤ (A+C*D)*‖(chord P (u,z) (v,a) t).1-u‖ := by
  have h₁ : (chord P (u,z) (v,a) t).1-u = t • (v-u) := by dsimp [chord]; module
  have h₂ : (chord P (u,z) (v,a) t).2-z =
      t • (a-z)+(t*(1-t)) • P (v-u) := by dsimp [chord]; module
  rw [h₁,h₂]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht₀,abs_of_nonneg (mul_nonneg ht₀ (sub_nonneg.mpr ht₁))]
  have hβ : t*(1-t) ≤ t := by nlinarith only [sq_nonneg t]
  have hq := mul_le_mul_of_nonneg_right hd (norm_nonneg (v-u))
  have hh : ‖P (v-u)‖ ≤ (C*D)*‖v-u‖ := hP.trans (by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    simpa only [pow_two] using hq)
  have hlim := (mul_le_mul_of_nonneg_right hβ (norm_nonneg (P (v-u)))).trans
    (mul_le_mul_of_nonneg_left hh ht₀)
  have hlin := mul_le_mul_of_nonneg_left ha ht₀
  linarith only [hlim,hlin]

/-- A lower quadratic contact of the corrected roof forces incompatible
near-roof lifts if an admissible midpoint cannot exceed that roof. -/
theorem incompatible_lifts
    {rplus rminus rcenter zplus zminus bend κ δ : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ)
    (hcontact : rcenter+κ*δ^2 ≤ (rplus+rminus)/2+bend)
    (hplus : rplus-κ*δ^2/2 ≤ zplus)
    (hminus : rminus-κ*δ^2/2 ≤ zminus) :
    rcenter < (zplus+zminus)/2+bend := by
  linarith only [hcontact,hplus,hminus,mul_pos hκ (sq_pos_of_pos hδ)]


/-- A continuous function below its endpoint chord has an interior lower
quadratic contact. The endpoint chord is subtracted in the hypotheses. -/
theorem interior_quadratic_contact (f : ℝ → ℝ) {a b x : ℝ}
    (hx : x ∈ Set.Ioo a b) (hf : ContinuousOn f (Set.Icc a b))
    (ha : f a = 0) (hb : f b = 0) (hneg : f x < 0) :
    ∃ q ∈ Set.Ioo a b, ∃ k > (0 : ℝ), ∀ d : ℝ, 0 < d →
      a ≤ q-d → q+d ≤ b → f q+k*d^2 ≤ (f (q-d)+f (q+d))/2 := by
  let k := -f x/(2*((x-a)*(b-x)))
  have hd : 0 < (x-a)*(b-x) := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hk : 0 < k := div_pos (neg_pos.mpr hneg) (mul_pos (by norm_num) hd)
  let g := fun y => f y-k*((y-a)*(y-b))
  have hg : ContinuousOn g (Set.Icc a b) := by
    dsimp [g]
    exact hf.sub (continuousOn_const.mul
      ((continuous_id.continuousOn.sub continuousOn_const).mul
        (continuous_id.continuousOn.sub continuousOn_const)))
  have hx' : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2.le⟩
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx'⟩ hg
  have hgx : g x = f x/2 := by
    dsimp [g,k]
    field_simp [hd.ne', (sub_pos.mpr hx.1).ne', (sub_pos.mpr hx.2).ne']; ring
  have hqneg : g q < 0 := by
    have hh : g q ≤ g x := hmin hx'
    rw [hgx] at hh
    exact hh.trans_lt (div_neg_of_neg_of_pos hneg (by norm_num))
  have hai : a < q := by
    refine lt_of_le_of_ne hq.1 ?_
    intro he
    subst q
    simp [g,ha] at hqneg
  have hbi : q < b := by
    refine lt_of_le_of_ne hq.2 ?_
    intro he
    subst q
    simp [g,hb] at hqneg
  refine ⟨q,⟨hai,hbi⟩,k,hk,?_⟩
  intro d hdp hl hr
  have hs₀ := hmin (show q-d ∈ Set.Icc a b from ⟨hl,by linarith⟩)
  have hs₁ := hmin (show q+d ∈ Set.Icc a b from ⟨by linarith,hr⟩)
  dsimp [g] at hs₀ hs₁
  linarith only [hs₀,hs₁]

end
end KKM.SprayScalarComparison

#print axioms KKM.SprayScalarComparison.tree_edge_error
#print axioms KKM.SprayScalarComparison.edge_permits
#print axioms KKM.SprayScalarComparison.chord_normal_movement
#print axioms KKM.SprayScalarComparison.incompatible_lifts
#print axioms KKM.SprayScalarComparison.interior_quadratic_contact
