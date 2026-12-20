import FubiniStudyReflected
import Mathlib.Analysis.Convex.Deriv

/-! The small closed balls used for trapping the reflected hull. -/

open Set
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace KKM.FubiniStudy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem unit_inner_self (x : UnitLift E) : ⟪(x : E),(x : E)⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K,x.2]

private theorem two_projection_le_one {x w : UnitLift E}
    (h : ⟪(x : E),(w : E)⟫_ℂ = 0) (o : UnitLift E) :
    ‖⟪(o : E),(x : E)⟫_ℂ‖^2 + ‖⟪(o : E),(w : E)⟫_ℂ‖^2 ≤ 1 := by
  let a := ⟪(o : E),(x : E)⟫_ℂ
  let b := ⟪(o : E),(w : E)⟫_ℂ
  let Z := (o : E) - star a • (x : E) - star b • (w : E)
  have hx : ⟪(x : E),(o : E)⟫_ℂ = star a := (inner_conj_symm _ _).symm
  have hw : ⟪(w : E),(o : E)⟫_ℂ = star b := (inner_conj_symm _ _).symm
  have hwx : ⟪(w : E),(x : E)⟫_ℂ = 0 := by
    rw [← inner_conj_symm (𝕜 := ℂ) (w : E) (x : E), h]
    simp
  have hp : ⟪Z,Z⟫_ℂ = 1 - a*star a - b*star b := by
    simp only [Z,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,unit_inner_self,
      h,hwx,hx,hw,show ⟪(o : E),(x : E)⟫_ℂ = a from rfl,show ⟪(o : E),(w : E)⟫_ℂ = b from rfl,
      star_star,one_mul,mul_one,zero_mul,mul_zero,sub_zero]
    ring
  have hnon := (norm_sq_eq_re_inner (𝕜 := ℂ) Z)
  rw [hp,show a*star a = (Complex.normSq a : ℂ) from Complex.mul_conj a,
    show b*star b = (Complex.normSq b : ℂ) from Complex.mul_conj b] at hnon
  change ‖Z‖ ^ 2 = (1 - (Complex.normSq a : ℂ) - (Complex.normSq b : ℂ)).re at hnon
  simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hnon
  change ‖a‖^2+‖b‖^2 ≤ 1
  linarith [sq_nonneg ‖Z‖]

private theorem trig_energy_concave {L A B C : ℝ} (hAB : A+B ≤ 1)
    (hbig : ∀ t ∈ Icc 0 L, 1/2 < A*Real.cos t^2+B*Real.sin t^2+C*(Real.cos t*Real.sin t)) :
    ConcaveOn ℝ (Icc 0 L)
      (fun t => A*Real.cos t^2+B*Real.sin t^2+C*(Real.cos t*Real.sin t)) := by
  let f (t : ℝ) := A*Real.cos t^2+B*Real.sin t^2+C*(Real.cos t*Real.sin t)
  let g (t : ℝ) := 2*(B-A)*Real.cos t*Real.sin t+C*(Real.cos t^2-Real.sin t^2)
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have hd := ((((Real.hasDerivAt_cos t).pow 2).const_mul A).add
      (((Real.hasDerivAt_sin t).pow 2).const_mul B)).add
      (((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).const_mul C)
    convert hd using 1
    dsimp [g]
    ring
  have hg (t : ℝ) : HasDerivAt g (2*(A+B)-4*f t) t := by
    have hd := (((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).const_mul (2*(B-A))).add
      ((((Real.hasDerivAt_cos t).pow 2).sub ((Real.hasDerivAt_sin t).pow 2)).const_mul C)
    convert hd using 1
    · ext s
      dsimp [g]
      ring
    · dsimp [f]
      linear_combination -(2*(A+B))*Real.sin_sq_add_cos_sq t
  have he : deriv f = g := funext fun t => (hf t).deriv
  apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
  · exact fun t _ => (hf t).differentiableAt.differentiableWithinAt
  · rw [he]
    exact fun t _ => (hg t).differentiableAt.differentiableWithinAt
  · intro t ht
    change deriv (deriv f) t ≤ 0
    rw [he,(hg t).deriv]
    have hfpos : 1/2 < f t := hbig t ht
    apply sub_nonpos.mpr
    have hleft : 2*(A+B) ≤ 2 := by linarith only [hAB]
    have hright : 2 ≤ 4*f t := by
      simpa only [show (4:ℝ)*(1/2) = 2 by norm_num] using
        mul_le_mul_of_nonneg_left hfpos.le (by norm_num : (0 : ℝ) ≤ 4)
    exact hleft.trans hright

/-- Closed Fubini–Study balls of radius less than π/8 trap all their
short minimizing chords. The proof controls the coordinate norm on the
whole chord, not just the endpoints. -/
theorem shortConvex_small_ball (o : UnitLift E) {ρ : ℝ}
    (hρ : ρ < Real.pi/8) : ShortConvex {p | fsDist (ray o) p ≤ ρ} := by
  intro x w ho L hL₀ hL hx hy t ht
  change fsDist (ray o) (ray x) ≤ ρ at hx
  change fsDist (ray o) (ray (circleLift x w ho L)) ≤ ρ at hy
  let a := ⟪(o : E),(x : E)⟫_ℂ
  let b := ⟪(o : E),(w : E)⟫_ℂ
  let f (t : ℝ) := ‖(Real.cos t : ℂ)*a+(Real.sin t : ℂ)*b‖^2
  have hρ₀ : 0 ≤ ρ := (fsDist_nonneg _ _).trans hx
  have hdist0 (s : ℝ) (hs : s ∈ Icc 0 L) : fsDist (ray x) (ray (circleLift x w ho s)) = s := by
    nth_rw 1 [← circleLift_zero x w ho]
    rw [fsDist_circleLift ho (by simpa only [zero_sub,abs_neg,abs_of_nonneg hs.1] using hs.2.trans hL.le : |0-s| ≤ Real.pi/2)]
    simp [abs_of_nonneg hs.1]
  have hdistL (s : ℝ) (hs : s ∈ Icc 0 L) :
      fsDist (ray (circleLift x w ho L)) (ray (circleLift x w ho s)) = L-s := by
    rw [fsDist_circleLift ho (by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]),
      abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have hLρ : L ≤ 2*ρ := by
    have he := fsDist_triangle (ray x) (ray o) (ray (circleLift x w ho L))
    rw [fsDist_comm (ray x) (ray o), hdist0 L ⟨hL₀.le,le_rfl⟩] at he
    linarith
  have hb (s : ℝ) (hs : s ∈ Icc 0 L) :
      fsDist (ray o) (ray (circleLift x w ho s)) ≤ 2*ρ := by
    have h₁ := fsDist_triangle (ray o) (ray x) (ray (circleLift x w ho s))
    have h₂ := fsDist_triangle (ray o) (ray (circleLift x w ho L)) (ray (circleLift x w ho s))
    rw [hdist0 s hs] at h₁
    rw [hdistL s hs] at h₂
    linarith
  have hcos (s : ℝ) :
      Real.cos (fsDist (ray o) (ray (circleLift x w ho s))) ^ 2 = f s := by
    rw [cos_fsDist_ray]
    change ‖⟪(o : E),circle (x : E) w s⟫_ℂ‖^2 = _
    simp only [f,a,b,circle,inner_add_right,inner_smul_right]
  have hhalf : (Real.cos (Real.pi/4))^2 = 1/2 := by
    rw [Real.cos_pi_div_four,div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hbig (s : ℝ) (hs : s ∈ Icc 0 L) : 1/2 < f s := by
    rw [← hcos,← hhalf]
    have hs' := (hb s hs).trans_lt (show 2*ρ<Real.pi/4 by linarith)
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (fsDist_nonneg _ _) (by linarith [Real.pi_pos]) hs'
    have hn : 0 ≤ Real.cos (Real.pi/4) := Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith [Real.pi_pos])
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hn,abs_of_pos (lt_of_le_of_lt hn hh)])
  have he (s : ℝ) :
      f s = ‖a‖^2*Real.cos s^2+‖b‖^2*Real.sin s^2+
        (2*(a.re*b.re+a.im*b.im))*(Real.cos s*Real.sin s) := by
    simp only [f,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,
      sub_zero,add_zero]
    ring
  have hc : ConcaveOn ℝ (Icc 0 L) f := by
    rw [funext he]
    exact trig_energy_concave (two_projection_le_one ho o) (fun u hu => he u ▸ hbig u hu)
  have hlow (s : ℝ) (hs : fsDist (ray o) (ray (circleLift x w ho s)) ≤ ρ) :
      Real.cos ρ ^ 2 ≤ f s := by
    rw [← hcos]
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (fsDist_nonneg _ _) (by linarith [Real.pi_pos]) hs
    have hn : 0 ≤ Real.cos ρ := Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith [Real.pi_pos])
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hn,abs_of_nonneg (hn.trans hh)])
  have h0 : Real.cos ρ ^ 2 ≤ f 0 := hlow 0 (by simpa only [circleLift_zero] using hx)
  have h1 : Real.cos ρ ^ 2 ≤ f L := hlow L hy
  let k := t/L
  have hk₀ : 0 ≤ k := div_nonneg ht.1 hL₀.le
  have hk₁ : k ≤ 1 := (div_le_one hL₀).mpr ht.2
  have hk : 1-k+k = 1 := by ring
  have hc' : (1-k) • f 0 + k • f L ≤ f ((1-k) • (0 : ℝ) + k • L) :=
    hc.2 (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl,hL₀.le⟩)
      (show L ∈ Icc 0 L from ⟨hL₀.le,le_rfl⟩) (sub_nonneg.mpr hk₁) hk₀ hk
  simp only [smul_eq_mul,mul_zero,zero_add,show k*L = t from div_mul_cancel₀ _ hL₀.ne'] at hc'
  have hct : Real.cos ρ ^ 2 ≤ f t := by
    nlinarith only [hc',mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hk₁),
      mul_le_mul_of_nonneg_left h1 hk₀]
  change fsDist (ray o) (ray (circleLift x w ho t)) ≤ ρ
  by_contra! hlt
  have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hρ₀
    ((fsDist_le_half_pi _ _).trans (by linarith [Real.pi_pos])) hlt
  have hnon : 0 ≤ Real.cos (fsDist (ray o) (ray (circleLift x w ho t))) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [fsDist_nonneg (ray o) (ray (circleLift x w ho t)),Real.pi_pos],
      fsDist_le_half_pi _ _⟩
  rw [← hcos] at hct
  have hstrict := sq_lt_sq.mpr (show |Real.cos (fsDist (ray o) (ray (circleLift x w ho t)))| <
      |Real.cos ρ| by rwa [abs_of_nonneg hnon,abs_of_pos (lt_of_le_of_lt hnon hh)])
  exact (not_lt_of_ge hct) hstrict

#print axioms shortConvex_small_ball

end KKM.FubiniStudy
