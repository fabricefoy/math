import ShortGeodesicChart

open Set Metric
open scoped NNReal

namespace KKM.SprayChordDefect

open ShortGeodesicChart

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev I := Icc (0 : ℝ) 1

def affine (ab : E × E) (t : ℝ) : E := ab.1 + t • (ab.2 - ab.1)

def defect {A : E × E → E} {p : E} (g : ShortExponential A p)
    (ab : E × E) (t : ℝ) : E :=
  g.segment ab t - affine ab t

private def tangentError (q : ℝ → E × E) (t : ℝ) : E :=
  (q t).1 - (q 0).1 - t • (q 0).2

omit [CompleteSpace E] in
private theorem tangentError_bound {q : ℝ → E × E} {a : ℝ → E} {C : ℝ}
    (hC : 0 ≤ C)
    (hq : ∀ t ∈ I, HasDerivWithinAt q ((q t).2, a t) I t)
    (ha : ∀ t ∈ I, ‖a t‖ ≤ C) :
    ∀ t ∈ I, ‖tangentError q t‖ ≤ C ∧ ‖(q t).2 - (q 0).2‖ ≤ C := by
  have hv (t : ℝ) (ht : t ∈ I) : ‖(q t).2 - (q 0).2‖ ≤ C :=
    (norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hq s hs).snd) (fun s hs => ha s (Ico_subset_Icc_self hs)) t ht).trans
      (by rw [sub_zero]; exact mul_le_of_le_one_right hC ht.2)
  have hd (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (tangentError q) ((q t).2 - (q 0).2) I t := by
    have hx : HasDerivWithinAt (fun s => (q s).1) (q t).2 I t := (hq t ht).fst
    simpa only [tangentError, id_eq, one_smul, sub_zero] using
      ((hx.sub (hasDerivWithinAt_const t I (c := (q 0).1))).sub
        (((hasDerivAt_id t).smul_const (q 0).2).hasDerivWithinAt (s := I)))
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun s hs => hv s (Ico_subset_Icc_self hs)) t ht
  simp only [tangentError, zero_smul, sub_self, sub_zero] at h ⊢
  exact ⟨h.trans (mul_le_of_le_one_right hC ht.2), hv t ht⟩

omit [CompleteSpace E] in
private theorem normalized_error {q : ℝ → E × E} {ab : E × E}
    (h₀ : (q 0).1 = ab.1) (h₁ : (q 1).1 = ab.2) (t : ℝ) :
    (q t).1 - affine ab t = tangentError q t - t • tangentError q 1 := by
  simp only [tangentError, affine, h₀, h₁, one_smul, smul_sub]
  abel

private theorem chord_deriv {A : E × E → E} {p : E} (g : ShortExponential A p)
    {ab : E × E} (hab : ab ∈ g.segmentDomain) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (g.path (g.endpointChart.symm ab))
      ((g.path (g.endpointChart.symm ab) t).2, A (g.path (g.endpointChart.symm ab) t)) I t :=
  g.follows _ hab.1.2 t ht

/-- At fixed time, the difference between two chord defects is controlled by the
acceleration difference along the two chords. The endpoints may coincide. -/
theorem defect_sub_le {A : E × E → E} {p : E} (g : ShortExponential A p)
    {ab cd : E × E} (hab : ab ∈ g.segmentDomain) (hcd : cd ∈ g.segmentDomain)
    {C : ℝ} (hC : 0 ≤ C)
    (hacc : ∀ t ∈ I, ‖A (g.path (g.endpointChart.symm ab) t) -
      A (g.path (g.endpointChart.symm cd) t)‖ ≤ C)
    {t : ℝ} (ht : t ∈ I) :
    ‖defect g ab t - defect g cd t‖ ≤ 2 * C := by
  let q := fun s => g.path (g.endpointChart.symm ab) s - g.path (g.endpointChart.symm cd) s
  have hq (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt q
      ((q s).2, A (g.path (g.endpointChart.symm ab) s) -
        A (g.path (g.endpointChart.symm cd) s)) I s :=
    (chord_deriv g hab hs).sub (chord_deriv g hcd hs)
  have h₀ : (q 0).1 = (ab - cd).1 := by
    change g.segment ab 0 - g.segment cd 0 = ab.1 - cd.1
    rw [g.segment_zero hab, g.segment_zero hcd]
  have h₁ : (q 1).1 = (ab - cd).2 := by
    change g.segment ab 1 - g.segment cd 1 = ab.2 - cd.2
    rw [g.segment_one hab, g.segment_one hcd]
  have hB := tangentError_bound (q := q) hC hq hacc
  have hEq : defect g ab t - defect g cd t = (q t).1 - affine (ab - cd) t := by
    change (g.segment ab t - affine ab t) - (g.segment cd t - affine cd t) =
      (g.segment ab t - g.segment cd t) - affine (ab - cd) t
    simp only [affine, Prod.fst_sub, Prod.snd_sub, smul_sub]
    abel
  rw [hEq, normalized_error h₀ h₁]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, two_mul]
  exact add_le_add (hB t ht).1
    ((mul_le_mul_of_nonneg_left (hB 1 (by norm_num [I])).1 ht.1).trans
      (mul_le_of_le_one_left hC ht.2))

/-- The time derivative of a chord defect is small when the entire chord has
small acceleration. -/
theorem defect_time_lipschitz {A : E × E → E} {p : E} (g : ShortExponential A p)
    {ab : E × E} (hab : ab ∈ g.segmentDomain) (C : ℝ≥0)
    (hacc : ∀ t ∈ I, ‖A (g.path (g.endpointChart.symm ab) t)‖ ≤ C) :
    LipschitzOnWith (2 * C) (defect g ab) I := by
  let q := g.path (g.endpointChart.symm ab)
  have hq (t : ℝ) (ht : t ∈ I) := chord_deriv g hab ht
  have hB := tangentError_bound (q := q) C.coe_nonneg hq hacc
  have h₀ : (q 0).1 = ab.1 := g.segment_zero hab
  have h₁ : (q 1).1 = ab.2 := g.segment_one hab
  have he : defect g ab = fun t => tangentError q t - t • tangentError q 1 :=
    funext (normalized_error h₀ h₁)
  have hz (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (defect g ab) ((q t).2 - (q 0).2 - tangentError q 1) I t := by
    rw [he]
    have hx : HasDerivWithinAt (fun s => (q s).1) (q t).2 I t := (hq t ht).fst
    simpa only [tangentError, id_eq, one_smul, sub_zero] using
      (((hx.sub (hasDerivWithinAt_const t I (c := (q 0).1))).sub
        (((hasDerivAt_id t).smul_const (q 0).2).hasDerivWithinAt (s := I))).sub
        (((hasDerivAt_id t).smul_const (tangentError q 1)).hasDerivWithinAt (s := I)))
  apply (convex_Icc 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => hz t ht)
  intro t ht
  change ‖(q t).2 - (q 0).2 - tangentError q 1‖ ≤ (2 * C : ℝ≥0)
  exact (norm_sub_le _ _).trans (by
    push_cast
    rw [two_mul]
    exact add_le_add (hB t ht).2 (hB 1 (by norm_num [I])).1)

#print axioms defect_sub_le
#print axioms defect_time_lipschitz

end

end KKM.SprayChordDefect
