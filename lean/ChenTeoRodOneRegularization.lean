import ChenTeoRodOneTensor
import ChenTeoEndBound

open Set Filter
open scoped Topology Matrix
open KKM.Kerr (X)

namespace ChenTeo.PolarExtension.RodOne

noncomputable section
set_option maxHeartbeats 2000000
attribute [local fun_prop] analyticAt_fst analyticAt_snd

def validOne (p : ℝ × ℝ) : Prop :=
  p.1-p.2 ≠ 0 ∧ F p.1 p.2 ≠ 0 ∧ H p.1 p.2 ≠ 0 ∧ xx p.1 ≠ 0 ∧ ly p.2 ≠ 0

private theorem analytic_coeff {p : ℝ × ℝ} (h : validOne p) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => AA z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => BB z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => CC z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => DD z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => EE z.1 z.2) p := by
  obtain ⟨hs,hF,hH,hx,hy⟩ := h
  have hx' : AnalyticAt ℝ (fun z : ℝ × ℝ => xx z.1) p := by unfold xx L M; fun_prop
  have hy' : AnalyticAt ℝ (fun z : ℝ × ℝ => ly z.2) p := by unfold ly; fun_prop
  have hF' : AnalyticAt ℝ (fun z : ℝ × ℝ => F z.1 z.2) p := by unfold F L M Y; fun_prop
  have hH' : AnalyticAt ℝ (fun z : ℝ × ℝ => H z.1 z.2) p := by unfold H; fun_prop
  have hG' : AnalyticAt ℝ (fun z : ℝ × ℝ => G z.1 z.2) p := by unfold G L M Y; fun_prop
  unfold AA BB CC DD EE T fV fU k fiber quotientAngular quotientRadial q
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    fun_prop (disch := simp_all [mul_ne_zero,pow_ne_zero])

private theorem xyOne_analytic (z : X) : AnalyticAt ℝ xyOne z := by
  unfold xyOne
  fun_prop

theorem pairOne_analytic (z v w : X) (h : validOne (xyOne z)) :
    AnalyticAt ℝ (fun t => pairOne t v w) z := by
  obtain ⟨ha,hb,hc,hd,he⟩ := analytic_coeff h
  have h₁ := ha.comp (xyOne_analytic z)
  have h₂ := hb.comp (xyOne_analytic z)
  have h₃ := hc.comp (xyOne_analytic z)
  have h₄ := hd.comp (xyOne_analytic z)
  have h₅ := he.comp (xyOne_analytic z)
  simp only [Function.comp_def] at h₁ h₂ h₃ h₄ h₅
  unfold pairOne
  fun_prop

private theorem valid_open : IsOpen {p : ℝ × ℝ | validOne p} := by
  have h₁ : Continuous (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
  have h₂ : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by unfold F L M Y; fun_prop
  have h₃ : Continuous (fun p : ℝ × ℝ => H p.1 p.2) := by unfold H; fun_prop
  have h₄ : Continuous (fun p : ℝ × ℝ => xx p.1) := by unfold xx L M; fun_prop
  have h₅ : Continuous (fun p : ℝ × ℝ => ly p.2) := by unfold ly; fun_prop
  exact (isOpen_ne_fun h₁ continuous_const).inter ((isOpen_ne_fun h₂ continuous_const).inter
    ((isOpen_ne_fun h₃ continuous_const).inter ((isOpen_ne_fun h₄ continuous_const).inter
      (isOpen_ne_fun h₅ continuous_const))))

/-- The second rod has a positive analytic Cartesian metric along its
entire interior, with the first normalized rod as the complementary angle. -/
theorem positive_analytic_near {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) (-(65/72))) (t : ℝ) :
    ∀ᶠ z in 𝓝 (diskPoint 0 0 x t), (∀ v : X, v ≠ 0 → 0 < pairOne z v v) ∧
      ∀ v w, AnalyticAt ℝ (fun p => pairOne p v w) z := by
  let y : ℝ := -39/25
  let z₀ := diskPoint 0 0 x t
  have hxy : xyOne z₀ = (x,y) := by simp [z₀,xyOne,diskPoint,y,Matrix.vecHead,Matrix.vecTail]
  have hs : 0 < x-y := by dsimp [y]; linarith [hx.1]
  have hH : 0 < H x y := by
    have hh := EndBound.H_lower (x := x) (y := y) ⟨hx.1.le,hx.2.le⟩ (by dsimp [y]; constructor <;> norm_num)
    exact (by norm_num : (0 : ℝ) < 1/200).trans_le hh
  have hX : 0 < xx x := by
    unfold xx L M
    exact mul_pos (by linarith [hx.1]) (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2]))
      (by linarith [hx.2]))
  have hF : 0 < F x y := by
    have he : F x y = xx x*y^2 := by unfold y F Y xx; norm_num
    rw [he]
    exact mul_pos hX (sq_pos_of_ne_zero (by norm_num [y]))
  have hly : ly y < 0 := by norm_num [y,ly]
  have hk : k y = 0 := by norm_num [y,k]
  have hU : fU x y ≠ 0 := by
    intro h
    unfold fU at h
    field_simp [hF.ne'] at h
    have hb := angular_identity (y := y) hF.ne'
    rw [hk,zero_mul] at hb
    field_simp [hF.ne'] at hb
    have he : (a*d-b*c)*F x y = 0 := by linear_combination d*h-c*hb
    exact (mul_ne_zero (by norm_num [a,b,c,d]) hF.ne') he
  have hvalid : validOne (xyOne z₀) := hxy.symm ▸ ⟨hs.ne',hF.ne',hH.ne',hX.ne',hly.ne⟩
  have ⟨hA,hD,hE⟩ := axis_positive hk hH hs hX hF hly hU
  obtain ⟨ha,hb,hc,hd,he⟩ := analytic_coeff hvalid
  have ha' := (ha.comp (xyOne_analytic z₀)).continuousAt
  have hb' := (hb.comp (xyOne_analytic z₀)).continuousAt
  have hc' := (hc.comp (xyOne_analytic z₀)).continuousAt
  have hd' := (hd.comp (xyOne_analytic z₀)).continuousAt
  have he' := (he.comp (xyOne_analytic z₀)).continuousAt
  let m (z : X) := z 0^2+z 1^2
  have hm : ContinuousAt m z₀ := by dsimp [m]; fun_prop
  have hm₀ : m z₀ = 0 := by norm_num [m,z₀,diskPoint]
  have hA₀ : 0 < AA (xyOne z₀).1 (xyOne z₀).2 := hxy.symm ▸ hA
  have hD₀ : 0 < DD (xyOne z₀).1 (xyOne z₀).2 := hxy.symm ▸ hD
  have hE₀ : 0 < EE (xyOne z₀).1 (xyOne z₀).2 := hxy.symm ▸ hE
  have hR := ha'.add (hm.mul hb')
  have hS := (ha'.mul he').sub (hm.mul (hc'.pow 2))
  have hR₀ : 0 < AA (xyOne z₀).1 (xyOne z₀).2 + m z₀*BB (xyOne z₀).1 (xyOne z₀).2 := by
    simpa only [hm₀,zero_mul,add_zero] using hA₀
  have hS₀ : 0 < AA (xyOne z₀).1 (xyOne z₀).2 * EE (xyOne z₀).1 (xyOne z₀).2 -
      m z₀*(CC (xyOne z₀).1 (xyOne z₀).2)^2 := by
    simpa only [hm₀,zero_mul,sub_zero] using mul_pos hA₀ hE₀
  filter_upwards [(xyOne_analytic z₀).continuousAt.eventually (valid_open.mem_nhds hvalid),
    ha'.eventually (lt_mem_nhds hA₀),hd'.eventually (lt_mem_nhds hD₀),
    he'.eventually (lt_mem_nhds hE₀),hR.eventually (lt_mem_nhds hR₀),
    hS.eventually (lt_mem_nhds hS₀)] with z hz ha hd he hr hs
  exact ⟨fun v => pairOne_positive ha hd he hr hs,fun v w => pairOne_analytic z v w hz⟩

def rawPoint (ρ θ x t : ℝ) : X := ![x,-39/25+ρ^2,b*θ+a*t,d*θ+c*t]
def rawVelocity (ρ dr dθ dx dt : ℝ) : X := ![dx,2*ρ*dr,b*dθ+a*dt,d*dθ+c*dt]

theorem polar_pullback {ρ θ x t : ℝ} (hρ : ρ ≠ 0) (dr dθ dx dt : ℝ)
    (h : validOne (x,-39/25+ρ^2)) :
    pairOne (diskPoint ρ θ x t) (diskVelocity ρ θ dr dθ dx dt) (diskVelocity ρ θ dr dθ dx dt) =
      dotProduct (rawVelocity ρ dr dθ dx dt)
        (ChenTeo.metric (rawPoint ρ θ x t) *ᵥ rawVelocity ρ dr dθ dx dt) := by
  let y : ℝ := -39/25+ρ^2
  obtain ⟨hs,hF,_,_,hy⟩ := h
  have hk : k y = ρ^2 := by unfold k y; ring
  have hY : Y y = k y * ly y := by unfold Y k ly; ring
  have hxy : xyOne (diskPoint ρ θ x t) = (x,y) := by
    have hnorm := congrArg Prod.fst (xy_disk ρ θ x t)
    change -1+(ρ*Real.cos θ)^2+(ρ*Real.sin θ)^2 = -1+ρ^2 at hnorm
    have hnorm' : (ρ*Real.cos θ)^2+(ρ*Real.sin θ)^2 = ρ^2 := by linarith only [hnorm]
    change (x,-39/25+(ρ*Real.cos θ)^2+(ρ*Real.sin θ)^2) = (x,-39/25+ρ^2)
    congr 1
    linarith only [hnorm']
  unfold pairOne
  rw [hxy,original_quadratic]
  change _ = H x y / ((x-y)^3*xx x)*dx^2 + D x y*(2*ρ*dr)^2 +
    fiber x y * ((b*dθ+a*dt)+(G x y/F x y)*(d*dθ+c*dt))^2 +
      (x+1)*transverseFactor x y*(d*dθ+c*dt)^2
  have hT : (x+1)*transverseFactor x y = k y * T x y := by
    rw [← transverse_identity]
    unfold T
    rw [hY]
    unfold xx
    ring
  have hD : D x y * (2*ρ*dr)^2 = RR x y*dr^2 := by
    unfold D RR
    rw [hY,hk]
    field_simp [hs,hy,hρ]
    ring
  have hDr : AA x y+ρ^2*BB x y = RR x y := hk ▸ radial_identity hs hy hF
  have hθ := angular_identity hF
  have hA : fiber x y * ((b*dθ+a*dt)+(G x y/F x y)*(d*dθ+c*dt))^2 +
      k y*T x y*(d*dθ+c*dt)^2 =
      k y*AA x y*dθ^2+2*k y*CC x y*dθ*dt+EE x y*dt^2 := by
    calc
      _ = fiber x y * ((b+d*(G x y/F x y))*dθ+fU x y*dt)^2 +
          k y*T x y*(d*dθ+c*dt)^2 := by unfold fU; ring
      _ = _ := by rw [hθ]; unfold AA CC EE; ring
  rw [hT,hD,add_assoc (H x y / ((x-y)^3*xx x)*dx^2 + RR x y*dr^2),hA,hk,← hDr]
  unfold DD
  simp [diskPoint,diskVelocity,Matrix.vecHead,Matrix.vecTail,Function.comp_def]
  linear_combination
    (AA x y*(dr^2+ρ^2*dθ^2) +
      BB x y*ρ^2*dr^2*(Real.sin θ^2+Real.cos θ^2+1) +
      2*CC x y*ρ^2*dθ*dt) * Real.sin_sq_add_cos_sq θ

#print axioms positive_analytic_near
#print axioms polar_pullback

end
end ChenTeo.PolarExtension.RodOne
