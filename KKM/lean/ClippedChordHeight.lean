import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Control of positive-part height from the signed chord equation. -/

open Filter Set
open scoped Topology

namespace KKM.ClippedChordHeight

private abbrev J := Icc (0 : ℝ) 1

/-- If (F''+Q'\) is bounded below on the positive set of (F), the
chord error of its positive part depends on the amplitude of (Q). -/
theorem positive_part_chord_defect_within {F dF ddF Q dQ : ℝ → ℝ} {M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hF : ∀ x ∈ J, HasDerivWithinAt F (dF x) J x)
    (hdF : ∀ x ∈ J, HasDerivWithinAt dF (ddF x) J x)
    (hQ : ∀ x ∈ J, HasDerivWithinAt Q (dQ x) J x)
    (hamp : ∀ x ∈ J, |Q x| ≤ M)
    (heq : ∀ x ∈ J, 0 < F x → -B ≤ ddF x+dQ x)
    {t : ℝ} (ht : t ∈ J) :
    max (F t) 0 ≤ (1-t)*max (F 0) 0+t*max (F 1) 0+(2*M+B/2)*t*(1-t) := by
  let A (x : ℝ) := (1-x)*max (F 0) 0+x*max (F 1) 0
  have hA (x) (hx : x ∈ J) : 0 ≤ A x := by
    apply add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (le_max_right _ _))
      (mul_nonneg hx.1 (le_max_right _ _))
  have herror : 0 ≤ (2*M+B/2)*t*(1-t) :=
    mul_nonneg (mul_nonneg (by positivity) ht.1) (sub_nonneg.mpr ht.2)
  change max (F t) 0 ≤ A t + _
  apply max_le _ (add_nonneg (hA t ht) herror)
  by_cases h : F t ≤ A t
  · exact h.trans (le_add_of_nonneg_right herror)
  have htpos : A t < F t := lt_of_not_ge h
  let S := {x ∈ J | F x ≤ A x}
  have hcF : ContinuousOn F J := fun x hx => (hF x hx).continuousWithinAt
  have hcA : Continuous A := by unfold A; fun_prop
  have hS : IsClosed S := isClosed_Icc.isClosed_le hcF hcA.continuousOn
  have hleft : IsCompact (S ∩ Icc 0 t) := isCompact_Icc.inter_left hS
  have hright : IsCompact (S ∩ Icc t 1) := isCompact_Icc.inter_left hS
  have hzero : (0 : ℝ) ∈ S ∩ Icc 0 t := by
    refine ⟨⟨⟨le_rfl,zero_le_one⟩,?_⟩,⟨le_rfl,ht.1⟩⟩
    simp [A]
  have hone : (1 : ℝ) ∈ S ∩ Icc t 1 := by
    refine ⟨⟨⟨zero_le_one,le_rfl⟩,?_⟩,⟨ht.2,le_rfl⟩⟩
    simp [A]
  obtain ⟨l,hl,hlmax⟩ := hleft.exists_isGreatest ⟨0,hzero⟩
  obtain ⟨r,hr,hrmin⟩ := hright.exists_isLeast ⟨1,hone⟩
  have hlt : l < t := lt_of_le_of_ne hl.2.2 (fun hl' => h (hl' ▸ hl.1.2))
  have htr : t < r := lt_of_le_of_ne hr.2.1 (fun hr' => h (hr' ▸ hr.1.2))
  have hl0 : 0 ≤ l := hl.2.1
  have hr1 : r ≤ 1 := hr.2.2
  have hsub : Icc l r ⊆ J := Icc_subset_Icc hl0 hr1
  have hpositive (x) (hx : x ∈ Ioo l r) : 0 < F x := by
    have hx' := hsub (Ioo_subset_Icc_self hx)
    suffices hs : A x < F x from (hA x hx').trans_lt hs
    apply lt_of_not_ge
    intro hs
    have hmem : x ∈ S := ⟨hx',hs⟩
    rcases le_total x t with hxt | htx
    · exact (not_le_of_gt hx.1) (hlmax (show x ∈ S ∩ Icc 0 t from ⟨hmem,hx'.1,hxt⟩))
    · exact (not_le_of_gt hx.2) (hrmin (show x ∈ S ∩ Icc t 1 from ⟨hmem,htx,hx'.2⟩))
  let G (x : ℝ) := F x-A x+B*x^2/2
  let dG (x : ℝ) := dF x-(max (F 1) 0-max (F 0) 0)+B*x
  have hG (x) (hx : x ∈ J) : HasDerivWithinAt G (dG x) J x := by
    have hd := hasDerivAt_id x
    have hA' := ((hd.const_sub 1).mul_const (max (F 0) 0)).add
      (hd.mul_const (max (F 1) 0))
    convert ((hF x hx).sub hA'.hasDerivWithinAt).add
      (((hd.pow 2).const_mul B).div_const 2).hasDerivWithinAt using 1
    simp only [dG,id_eq]
    ring
  have hDQ (x) (hx : x ∈ J) : HasDerivWithinAt (fun s => dG s+Q s) (ddF x+B+dQ x) J x := by
    have h' := (((hdF x hx).sub_const (max (F 1) 0-max (F 0) 0)).add
      ((hasDerivAt_id x).const_mul B).hasDerivWithinAt).add (hQ x hx)
    simpa only [dG,id_eq,mul_one] using h'
  have hmono : MonotoneOn (fun x => dG x+Q x) (Ioo l r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun x hx => ((hDQ x (hsub (Ioo_subset_Icc_self hx))).mono
        (Ioo_subset_Icc_self.trans hsub)).continuousWithinAt)
      (fun x hx => (hDQ x (hsub (Ioo_subset_Icc_self (interior_subset hx)))).mono
        (interior_subset.trans (Ioo_subset_Icc_self.trans hsub)))
      (fun x hx => by
        have hx' := interior_subset hx
        linarith only [heq x (hsub (Ioo_subset_Icc_self hx')) (hpositive x hx')])
  have hcont : ContinuousOn G J := fun x hx => (hG x hx).continuousWithinAt
  have hsubL : Icc l t ⊆ J := Icc_subset_Icc hl0 ht.2
  have hsubR : Icc t r ⊆ J := Icc_subset_Icc ht.1 hr1
  obtain ⟨i,hi,hdi⟩ := exists_hasDerivAt_eq_slope G dG hlt (hcont.mono hsubL)
    (fun x hx => (hG x (hsubL (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (hl0.trans_lt hx.1) (hx.2.trans_le ht.2)))
  obtain ⟨j,hj,hdj⟩ := exists_hasDerivAt_eq_slope G dG htr (hcont.mono hsubR)
    (fun x hx => (hG x (hsubR (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (ht.1.trans_lt hx.1) (hx.2.trans_le hr1)))
  have hmon := hmono ⟨hi.1,hi.2.trans htr⟩ ⟨hlt.trans hj.1,hj.2⟩ (hi.2.trans hj.1).le
  change dG i+Q i ≤ dG j+Q j at hmon
  have hQi := (abs_le.mp (hamp i (hsubL (Ioo_subset_Icc_self hi)))).1
  have hQj := (abs_le.mp (hamp j (hsubR (Ioo_subset_Icc_self hj)))).2
  have hslope : (G t-G l)/(t-l) ≤ (G r-G t)/(r-t)+2*M := by
    rw [← hdi,← hdj]
    linarith only [hmon,hQi,hQj]
  have hp : 0 < t-l := sub_pos.mpr hlt
  have hq : 0 < r-t := sub_pos.mpr htr
  have hspan : 0 < r-l := sub_pos.mpr (hlt.trans htr)
  have hprod := mul_le_mul_of_nonneg_right hslope (mul_nonneg hp.le hq.le)
  rw [add_mul, show (G t-G l)/(t-l)*((t-l)*(r-t)) = (G t-G l)*(r-t) by
      field_simp [hp.ne']
      ring,
    show (G r-G t)/(r-t)*((t-l)*(r-t)) = (G r-G t)*(t-l) by
      field_simp [hq.ne']
      ring] at hprod
  have hlocal : (r-l)*(F t-A t) ≤ 2*M*((t-l)*(r-t))+(r-l)*(B/2)*((t-l)*(r-t)) := by
    have h₁ := mul_le_mul_of_nonneg_right hl.1.2 hq.le
    have h₂ := mul_le_mul_of_nonneg_right hr.1.2 hp.le
    dsimp only [G] at hprod
    linear_combination hprod + h₁ + h₂
  have hα : t-l ≤ t := by linarith only [hl0]
  have hβ : r-t ≤ 1-t := by linarith only [hr1]
  have hbound := mul_le_mul hα hβ hq.le ht.1
  have hratio : (t-l)*(r-t) ≤ (r-l)*(t*(1-t)) := by
    have h₁ := mul_le_mul_of_nonneg_left hβ (mul_nonneg hp.le ht.1)
    have h₂ := mul_le_mul_of_nonneg_left hα (mul_nonneg hq.le (sub_nonneg.mpr ht.2))
    linear_combination h₁ + h₂
  have h₁ := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2*M by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hbound (show 0 ≤ (r-l)*(B/2) by positivity)
  apply le_of_mul_le_mul_left _ hspan
  linear_combination hlocal + h₁ + h₂

/-- The normalized height equation obtained from the cyclic momentum. -/
theorem normalized_height_jet_within {h dh y dy ddy omega domega : ℝ → ℝ} {p : ℝ} {U : Set ℝ}
    (hypos : ∀ x ∈ J, 0 < y x)
    (hh : ∀ x ∈ J, HasDerivWithinAt h (dh x) U x)
    (hy : ∀ x ∈ J, HasDerivWithinAt y (dy x) U x)
    (hdy : ∀ x ∈ J, HasDerivWithinAt dy (ddy x) U x)
    (hω : ∀ x ∈ J, HasDerivWithinAt omega (domega x) U x)
    (hp : ∀ x ∈ J, dh x = p*y x^2-omega x) :
    let F (x : ℝ) := h x/y x
    let Q (x : ℝ) := omega x/y x
    let dQ (x : ℝ) := (domega x*y x-omega x*dy x)/y x^2
    let ddF (x : ℝ) :=
      ((2*dy x^2-y x*ddy x)/y x^2)*F x-dQ x+Q x*(dy x/y x)
    ∃ dF : ℝ → ℝ,
      (∀ x ∈ J, HasDerivWithinAt F (dF x) U x) ∧
      (∀ x ∈ J, HasDerivWithinAt dF (ddF x) U x) ∧
      (∀ x ∈ J, HasDerivWithinAt Q (dQ x) U x) := by
  let F (x : ℝ) := h x/y x
  let Q (x : ℝ) := omega x/y x
  let Y (x : ℝ) := dy x/y x
  let dF (x : ℝ) := p*y x-Q x-F x*Y x
  let dQ (x : ℝ) := (domega x*y x-omega x*dy x)/y x^2
  let c (x : ℝ) := (2*dy x^2-y x*ddy x)/y x^2
  let ddF (x : ℝ) := c x*F x-dQ x+Q x*Y x
  have hF (x) (hx : x ∈ J) : HasDerivWithinAt F (dF x) U x := by
    have hyne := (hypos x hx).ne'
    convert (hh x hx).div (hy x hx) hyne using 1
    dsimp [dF,F,Q,Y]
    rw [hp x hx]
    field_simp [hyne]
    ring
  have hQ (x) (hx : x ∈ J) : HasDerivWithinAt Q (dQ x) U x :=
    (hω x hx).div (hy x hx) (hypos x hx).ne'
  have hDD (x) (hx : x ∈ J) : HasDerivWithinAt dF (ddF x) U x := by
    have hyne := (hypos x hx).ne'
    have hY := (hdy x hx).div (hy x hx) hyne
    have h₀ := (((hy x hx).const_mul p).sub (hQ x hx)).sub ((hF x hx).mul hY)
    convert h₀ using 1
    dsimp [ddF,c,dF,F,Q,Y]
    field_simp [hyne]
    ring
  exact ⟨dF,hF,hDD,hQ⟩

/-- The bound depending on the amplitude of the normalized one-form. -/
theorem height_chord_defect_of_momentum_within {h dh y dy ddy omega domega : ℝ → ℝ}
    {p M : ℝ} (hM : 0 ≤ M)
    (hypos : ∀ x ∈ J, 0 < y x)
    (hh : ∀ x ∈ J, HasDerivWithinAt h (dh x) J x)
    (hy : ∀ x ∈ J, HasDerivWithinAt y (dy x) J x)
    (hdy : ∀ x ∈ J, HasDerivWithinAt dy (ddy x) J x)
    (hω : ∀ x ∈ J, HasDerivWithinAt omega (domega x) J x)
    (hp : ∀ x ∈ J, dh x = p*y x^2-omega x)
    (hamp : ∀ x ∈ J, |omega x/y x| ≤ M)
    (hvy : ∀ x ∈ J, |dy x/y x| ≤ 1)
    (hsign : ∀ x ∈ J, 0 ≤ 2*dy x^2-y x*ddy x)
    {t : ℝ} (ht : t ∈ J) :
    max (h t/y t) 0 ≤ (1-t)*max (h 0/y 0) 0+t*max (h 1/y 1) 0+(5*M/2)*t*(1-t) := by
  let F (x : ℝ) := h x/y x
  let Q (x : ℝ) := omega x/y x
  let Y (x : ℝ) := dy x/y x
  let dQ (x : ℝ) := (domega x*y x-omega x*dy x)/y x^2
  let c (x : ℝ) := (2*dy x^2-y x*ddy x)/y x^2
  let ddF (x : ℝ) := c x*F x-dQ x+Q x*Y x
  obtain ⟨dF,hF,hDD,hQ⟩ := normalized_height_jet_within hypos hh hy hdy hω hp
  have hsign' (x) (hx : x ∈ J) (hFx : 0 < F x) : -M ≤ ddF x+dQ x := by
    have hc : 0 ≤ c x := div_nonneg (hsign x hx) (sq_nonneg _)
    have hmul := mul_nonneg hc hFx.le
    have hrem : |Q x*Y x| ≤ M := by
      rw [abs_mul]
      exact (mul_le_mul (hamp x hx) (hvy x hx) (abs_nonneg _) hM).trans_eq (mul_one _)
    dsimp only [ddF]
    linarith only [hmul,(abs_le.mp hrem).1]
  have hclip := positive_part_chord_defect_within hM hM hF hDD hQ hamp hsign' ht
  convert hclip using 1
  dsimp only [F]
  ring

theorem positive_part_chord_defect {F dF ddF Q dQ : ℝ → ℝ} {M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hF : ∀ x ∈ J, HasDerivAt F (dF x) x)
    (hdF : ∀ x ∈ J, HasDerivAt dF (ddF x) x)
    (hQ : ∀ x ∈ J, HasDerivAt Q (dQ x) x)
    (hamp : ∀ x ∈ J, |Q x| ≤ M)
    (heq : ∀ x ∈ J, 0 < F x → -B ≤ ddF x+dQ x)
    {t : ℝ} (ht : t ∈ J) :
    max (F t) 0 ≤ (1-t)*max (F 0) 0+t*max (F 1) 0+(2*M+B/2)*t*(1-t) :=
  positive_part_chord_defect_within hM hB (fun x hx => (hF x hx).hasDerivWithinAt) (fun x hx => (hdF x hx).hasDerivWithinAt)
    (fun x hx => (hQ x hx).hasDerivWithinAt) hamp heq ht

theorem normalized_height_jet {h dh y dy ddy omega domega : ℝ → ℝ} {p : ℝ}
    (hypos : ∀ x ∈ J, 0 < y x)
    (hh : ∀ x ∈ J, HasDerivAt h (dh x) x)
    (hy : ∀ x ∈ J, HasDerivAt y (dy x) x)
    (hdy : ∀ x ∈ J, HasDerivAt dy (ddy x) x)
    (hω : ∀ x ∈ J, HasDerivAt omega (domega x) x)
    (hp : ∀ x ∈ J, dh x = p*y x^2-omega x) :
    let F (x : ℝ) := h x/y x
    let Q (x : ℝ) := omega x/y x
    let dQ (x : ℝ) := (domega x*y x-omega x*dy x)/y x^2
    let ddF (x : ℝ) :=
      ((2*dy x^2-y x*ddy x)/y x^2)*F x-dQ x+Q x*(dy x/y x)
    ∃ dF : ℝ → ℝ,
      (∀ x ∈ J, HasDerivAt F (dF x) x) ∧
      (∀ x ∈ J, HasDerivAt dF (ddF x) x) ∧
      (∀ x ∈ J, HasDerivAt Q (dQ x) x) := by
  obtain ⟨dF,hF,hDD,hQ⟩ := normalized_height_jet_within (U := univ) hypos
    (fun x hx => (hh x hx).hasDerivWithinAt) (fun x hx => (hy x hx).hasDerivWithinAt)
    (fun x hx => (hdy x hx).hasDerivWithinAt) (fun x hx => (hω x hx).hasDerivWithinAt) hp
  exact ⟨dF,fun x hx => (hF x hx).hasDerivAt univ_mem,
    fun x hx => (hDD x hx).hasDerivAt univ_mem,fun x hx => (hQ x hx).hasDerivAt univ_mem⟩

theorem height_chord_defect_of_momentum {h dh y dy ddy omega domega : ℝ → ℝ}
    {p M : ℝ} (hM : 0 ≤ M)
    (hypos : ∀ x ∈ J, 0 < y x)
    (hh : ∀ x ∈ J, HasDerivAt h (dh x) x)
    (hy : ∀ x ∈ J, HasDerivAt y (dy x) x)
    (hdy : ∀ x ∈ J, HasDerivAt dy (ddy x) x)
    (hω : ∀ x ∈ J, HasDerivAt omega (domega x) x)
    (hp : ∀ x ∈ J, dh x = p*y x^2-omega x)
    (hamp : ∀ x ∈ J, |omega x/y x| ≤ M)
    (hvy : ∀ x ∈ J, |dy x/y x| ≤ 1)
    (hsign : ∀ x ∈ J, 0 ≤ 2*dy x^2-y x*ddy x)
    {t : ℝ} (ht : t ∈ J) :
    max (h t/y t) 0 ≤ (1-t)*max (h 0/y 0) 0+t*max (h 1/y 1) 0+(5*M/2)*t*(1-t) :=
  height_chord_defect_of_momentum_within hM hypos (fun x hx => (hh x hx).hasDerivWithinAt) (fun x hx => (hy x hx).hasDerivWithinAt)
    (fun x hx => (hdy x hx).hasDerivWithinAt) (fun x hx => (hω x hx).hasDerivWithinAt) hp hamp hvy hsign ht

/-- Scalar data obtained by writing an actual chord in height coordinates.
The sign condition concerns the ambient geodesic acceleration in the
scale coordinate. -/
structure MomentumChord (M : ℝ) where
  h : ℝ → ℝ
  dh : ℝ → ℝ
  y : ℝ → ℝ
  dy : ℝ → ℝ
  ddy : ℝ → ℝ
  omega : ℝ → ℝ
  domega : ℝ → ℝ
  momentum : ℝ
  y_pos : ∀ x ∈ J, 0 < y x
  h_deriv : ∀ x ∈ J, HasDerivAt h (dh x) x
  y_deriv : ∀ x ∈ J, HasDerivAt y (dy x) x
  dy_deriv : ∀ x ∈ J, HasDerivAt dy (ddy x) x
  omega_deriv : ∀ x ∈ J, HasDerivAt omega (domega x) x
  velocity_eq : ∀ x ∈ J, dh x = momentum*y x^2-omega x
  amplitude : ∀ x ∈ J, |omega x/y x| ≤ M
  scale_speed : ∀ x ∈ J, |dy x/y x| ≤ 1
  coefficient_sign : ∀ x ∈ J, 0 ≤ 2*dy x^2-y x*ddy x

noncomputable def MomentumChord.height {M : ℝ} (C : MomentumChord M) (t : ℝ) : ℝ := max (C.h t/C.y t) 0

theorem MomentumChord.defect {M : ℝ} (C : MomentumChord M) (hM : 0 ≤ M)
    {t : ℝ} (ht : t ∈ J) :
    C.height t ≤ (1-t)*C.height 0+t*C.height 1+(5*M/2)*t*(1-t) :=
  height_chord_defect_of_momentum hM C.y_pos C.h_deriv C.y_deriv C.dy_deriv C.omega_deriv
    C.velocity_eq C.amplitude C.scale_speed C.coefficient_sign ht

/-- Expanding the vertical Euler--Lagrange momentum on the cutoff plateau
gives the signed acceleration identity. -/
theorem vertical_coordinate_eq {y dy Ay : ℝ → ℝ} {t p ddy dAy ell : ℝ}
    (hyne : y t ≠ 0)
    (hy : HasDerivAt y (dy t) t) (hdy : HasDerivAt dy ddy t)
    (hAy : HasDerivAt Ay dAy t)
    (hEL : HasDerivAt (fun s => dy s/y s^2+p*Ay s) (-(ell^2)/y t) t) :
    2*dy t^2-y t*ddy = (y t*ell)^2+y t^3*p*dAy := by
  have h := ((hdy.div (hy.pow 2) (pow_ne_zero _ hyne)).add (hAy.const_mul p)).unique hEL
  field_simp [hyne] at h
  apply mul_left_cancel₀ (a := y t^2) (pow_ne_zero 2 hyne)
  linear_combination -h

/-- The vertical coordinate equation on the cutoff plateau preserves
the nonnegative height coefficient, with an explicit smallness threshold. -/
theorem oscillatory_height_coefficient_nonneg {a δ θ y dx dy ddy k ell : ℝ}
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hy : 0 ≤ y) (hell : 0 ≤ ell)
    (hsmall : y*a*δ ≤ 1)
    (hspeed : dx^2+dy^2+k^2 = (y*ell)^2)
    (hEL : 2*dy^2-y*ddy = (y*ell)^2+y*k*(a*δ*Real.cos θ)*dx) :
    0 ≤ 2*dy^2-y*ddy := by
  have hdx : |dx| ≤ y*ell := by
    apply le_of_sq_le_sq _ (mul_nonneg hy hell)
    rw [sq_abs]
    linarith only [hspeed,sq_nonneg dy,sq_nonneg k]
  have hk : |k| ≤ y*ell := by
    apply le_of_sq_le_sq _ (mul_nonneg hy hell)
    rw [sq_abs]
    linarith only [hspeed,sq_nonneg dx,sq_nonneg dy]
  have he : |y*k*(a*δ*Real.cos θ)*dx| ≤ (y*ell)^2 := by
    calc
      _ = (y*a*δ)*(|k| * |dx| * |Real.cos θ|) := by
        simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hδ,abs_of_nonneg hy]
        ring
      _ ≤ 1*((y*ell)*(y*ell)*1) := by
        gcongr
        exact abs_le.2 ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      _ = _ := by ring
  rw [hEL]
  linarith only [(abs_le.mp he).1]

end KKM.ClippedChordHeight
