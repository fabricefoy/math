import ChenTeoLastRodCoefficients
import ChenTeoEndBound

open Filter Set
open scoped Topology Matrix
open KKM.Kerr

namespace ChenTeo.PolarExtension.LastRod

noncomputable section
set_option maxHeartbeats 1500000
attribute [local fun_prop] analyticAt_fst analyticAt_snd

inductive Edge | two | three

def k (e : Edge) (x y : ℝ) : ℝ :=
  match e with | .two => edgeTwo x | .three => edgeThree y

def radialResidual (e : Edge) (x y : ℝ) : ℝ :=
  match e with | .two => xResidual x | .three => yResidual y

def otherQuartic (e : Edge) (x y : ℝ) : ℝ :=
  match e with | .two => Y y | .three => (x+1)*L x

def sign (e : Edge) : ℝ := match e with | .two => 1 | .three => -1

def alpha (e : Edge) : ℝ := match e with | .two => a-b | .three => a
def beta (e : Edge) : ℝ := match e with | .two => c-d | .three => c

def angNum (e : Edge) (x y : ℝ) : ℝ :=
  match e with
  | .two => xResidual x*((a-b)*y^2+(c-d)*(2*a₃*n*y^3+(2*n-1)*y^4))-Y y*edgeTwoAngular x
  | .three => (x+1)*L x*edgeThreeAngular y-yResidual y*(a*x^2+c*(2*a₁*n*x+n^2*x^4))

def radNum (e : Edge) (x y : ℝ) : ℝ :=
  match e with
  | .two => 4*xResidual x*y^2+Y y*edgeTwoRadial x
  | .three => (x+1)*L x*edgeThreeRadial y+4*x^2*yResidual y

def T (e : Edge) (x y : ℝ) : ℝ :=
  -H x y * radialResidual e x y * otherQuartic e x y / ((x-y)^3 * F x y)
def V (e : Edge) (x y : ℝ) : ℝ := angNum e x y / F x y

def aa (e : Edge) (x y : ℝ) : ℝ :=
  k e x y * fiber x y * (V e x y)^2 + T e x y * (beta e)^2
def bb (e : Edge) (x y : ℝ) : ℝ :=
  H x y / ((x-y)^3 * radialResidual e x y * F x y) * radNum e x y -
    fiber x y * (V e x y)^2
def cc (e : Edge) (x y : ℝ) : ℝ :=
  fiber x y * V e x y * U x y + T e x y * beta e * d
def dd (e : Edge) (x y : ℝ) : ℝ := -(sign e * H x y) / ((x-y)^3 * otherQuartic e x y)
def ee (e : Edge) (x y : ℝ) : ℝ :=
  fiber x y * (U x y)^2 + k e x y * T e x y * d^2

def xy (e : Edge) (z : X) : ℝ × ℝ :=
  match e with
  | .two => (-(65/72)-(z 0^2+z 1^2),z 2)
  | .three => (z 2,-1-(z 0^2+z 1^2))

def pair (e : Edge) (z v w : X) : ℝ :=
  let (x,y) := xy e z
  aa e x y * (v 0*w 0 + v 1*w 1) +
    bb e x y * (z 0*v 0+z 1*v 1) * (z 0*w 0+z 1*w 1) +
    cc e x y * ((z 0*v 1-z 1*v 0)*w 3 + (z 0*w 1-z 1*w 0)*v 3) +
    dd e x y * v 2*w 2 + ee e x y * v 3*w 3

/-- The divisibility identities remove the apparent singularities in the
two remaining single-rod Cartesian coefficients. -/
theorem radial_identity (e : Edge) {x y : ℝ} (hsep : x-y ≠ 0)
    (hL : radialResidual e x y ≠ 0) (hF : F x y ≠ 0) :
    aa e x y + k e x y * bb e x y = 4 * sign e * H x y / ((x-y)^3 * radialResidual e x y) := by
  have h (e : Edge) : 4*sign e*F x y + (radialResidual e x y)^2*(beta e)^2*otherQuartic e x y =
      k e x y * radNum e x y := by
    cases e
    · simpa only [sign,radialResidual,beta,otherQuartic,k,radNum,mul_one] using edgeTwo_radial_factor x y
    · convert edgeThree_radial_factor x y using 1 <;> simp [sign,radialResidual,beta,otherQuartic,k,radNum] <;> ring
  unfold aa bb T
  calc
    _ = H x y / ((x-y)^3 * radialResidual e x y * F x y) *
        (k e x y * radNum e x y - (radialResidual e x y)^2*(beta e)^2*otherQuartic e x y) := by
      field_simp [hsep,hL,hF]
      ring
    _ = _ := by
      rw [← h e]
      field_simp [hsep,hL,hF]
      ring

theorem angular_identity (e : Edge) {x y : ℝ} (hF : F x y ≠ 0) (θ t : ℝ) :
    fiber x y * ((alpha e*θ+b*t)+(G x y/F x y)*(beta e*θ+d*t))^2 +
      k e x y*T e x y*(beta e*θ+d*t)^2 =
      k e x y*aa e x y*θ^2 + 2*k e x y*cc e x y*θ*t + ee e x y*t^2 := by
  have h : alpha e * F x y + beta e * G x y = k e x y * angNum e x y := by
    cases e
    · exact edgeTwo_angular_factor x y
    · exact edgeThree_angular_factor x y
  have hv : alpha e + beta e * (G x y / F x y) = k e x y * V e x y := by
    unfold V
    field_simp
    linear_combination h
  calc
    _ = fiber x y * ((alpha e + beta e*(G x y/F x y))*θ + U x y*t)^2 +
        k e x y*T e x y*(beta e*θ+d*t)^2 := by unfold U; ring
    _ = _ := by rw [hv]; unfold aa cc ee; ring

private theorem analytic_coeff (e : Edge) (p : ℝ × ℝ) (hsep : p.1-p.2 ≠ 0)
    (hF : F p.1 p.2 ≠ 0) (hH : H p.1 p.2 ≠ 0)
    (hL : radialResidual e p.1 p.2 ≠ 0) (hQ : otherQuartic e p.1 p.2 ≠ 0) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => aa e z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => bb e z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => cc e z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => dd e z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => ee e z.1 z.2) p := by
  have hL' : AnalyticAt ℝ (fun z : ℝ × ℝ => radialResidual e z.1 z.2) p := by
    cases e <;> simp only [radialResidual,xResidual,yResidual] <;> fun_prop
  have hQ' : AnalyticAt ℝ (fun z : ℝ × ℝ => otherQuartic e z.1 z.2) p := by
    cases e <;> simp only [otherQuartic,Y,L,M] <;> fun_prop
  have hF' : AnalyticAt ℝ (fun z : ℝ × ℝ => F z.1 z.2) p := by unfold F L M Y; fun_prop
  have hH' : AnalyticAt ℝ (fun z : ℝ × ℝ => H z.1 z.2) p := by unfold H; fun_prop
  have hG' : AnalyticAt ℝ (fun z : ℝ × ℝ => G z.1 z.2) p := by unfold G L M Y; fun_prop
  have hk' : AnalyticAt ℝ (fun z : ℝ × ℝ => k e z.1 z.2) p := by
    cases e <;> simp only [k,edgeTwo,edgeThree] <;> fun_prop
  have hang : AnalyticAt ℝ (fun z : ℝ × ℝ => angNum e z.1 z.2) p := by
    cases e <;> simp only [angNum,xResidual,yResidual,Y,L,M,edgeTwoAngular,edgeThreeAngular] <;> fun_prop (disch := norm_num)
  have hrad : AnalyticAt ℝ (fun z : ℝ × ℝ => radNum e z.1 z.2) p := by
    cases e <;> simp only [radNum,xResidual,yResidual,Y,L,M,edgeTwoRadial,edgeThreeRadial] <;> fun_prop (disch := norm_num)
  unfold aa bb cc dd ee T V fiber U
  refine ⟨?_,?_,?_,?_,?_⟩ <;> fun_prop (disch := simp_all [mul_ne_zero,pow_ne_zero])

theorem pair_analytic (e : Edge) (z v w : X)
    (hsep : (xy e z).1-(xy e z).2 ≠ 0) (hF : F (xy e z).1 (xy e z).2 ≠ 0)
    (hH : H (xy e z).1 (xy e z).2 ≠ 0)
    (hL : radialResidual e (xy e z).1 (xy e z).2 ≠ 0)
    (hQ : otherQuartic e (xy e z).1 (xy e z).2 ≠ 0) :
    AnalyticAt ℝ (fun t => pair e t v w) z := by
  obtain ⟨ha,hb,hc,hd,he⟩ := analytic_coeff e (xy e z) hsep hF hH hL hQ
  have hxy : AnalyticAt ℝ (xy e) z := by cases e <;> unfold xy <;> fun_prop
  have h₁ := ha.comp hxy
  have h₂ := hb.comp hxy
  have h₃ := hc.comp hxy
  have h₄ := hd.comp hxy
  have h₅ := he.comp hxy
  unfold pair
  simp only [Function.comp_def] at h₁ h₂ h₃ h₄ h₅
  fun_prop

def rawPoint (e : Edge) (ρ θ z t : ℝ) : X :=
  let q := xy e (diskPoint ρ θ z t)
  ![q.1,q.2,alpha e*θ+b*t,beta e*θ+d*t]

def rawVelocity (e : Edge) (ρ dr dθ dz dt : ℝ) : X :=
  let (dx,dy) := match e with | .two => (-2*ρ*dr,dz) | .three => (dz,-2*ρ*dr)
  ![dx,dy,alpha e*dθ+b*dt,beta e*dθ+d*dt]

private theorem xy_polar (e : Edge) (ρ θ z t : ℝ) :
    xy e (diskPoint ρ θ z t) =
      (match e with | .two => (-(65/72)-ρ^2,z) | .three => (z,-1-ρ^2)) := by
  have h := congrArg Prod.fst (xy_disk ρ θ z t)
  have h' : (ρ*Real.cos θ)^2 + (ρ*Real.sin θ)^2 = ρ^2 := by
    change -1+(ρ*Real.cos θ)^2+(ρ*Real.sin θ)^2 = -1+ρ^2 at h
    linarith
  cases e <;> simp [xy,diskPoint,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Function.comp_def,h']

/-- In each adapted rod basis the Cartesian tensor pulls back to the
original Chen–Teo quadratic form away from the polar center. -/
theorem polar_pullback (e : Edge) {ρ θ z t : ℝ}
    (hρ : ρ ≠ 0) (dr dθ dz dt : ℝ)
    (h : let (x,y) := xy e (diskPoint ρ θ z t)
      x-y ≠ 0 ∧ F x y ≠ 0 ∧ radialResidual e x y ≠ 0) :
    pair e (diskPoint ρ θ z t) (diskVelocity ρ θ dr dθ dz dt) (diskVelocity ρ θ dr dθ dz dt) =
      dotProduct (rawVelocity e ρ dr dθ dz dt)
        (ChenTeo.metric (rawPoint e ρ θ z t) *ᵥ rawVelocity e ρ dr dθ dz dt) := by
  let x := (xy e (diskPoint ρ θ z t)).1
  let y := (xy e (diskPoint ρ θ z t)).2
  change x-y ≠ 0 ∧ F x y ≠ 0 ∧ radialResidual e x y ≠ 0 at h
  have hk : k e x y = ρ^2 := by
    dsimp only [x,y]
    rw [xy_polar]
    cases e <;> simp [k,edgeTwo,edgeThree]
  have hl := radial_identity e h.1 h.2.2 h.2.1
  rw [hk] at hl
  have ha := angular_identity e h.2.1 dθ dt
  have hdisk : pair e (diskPoint ρ θ z t) (diskVelocity ρ θ dr dθ dz dt)
        (diskVelocity ρ θ dr dθ dz dt) =
      (aa e x y+ρ^2*bb e x y)*dr^2 + ρ^2*aa e x y*dθ^2 +
        2*ρ^2*cc e x y*dθ*dt + dd e x y*dz^2 + ee e x y*dt^2 := by
    change
      aa e x y * _ + bb e x y * _ * _ + cc e x y * _ + dd e x y * _ * _ + ee e x y * _ * _ = _
    simp [diskPoint,diskVelocity,Matrix.vecHead,Matrix.vecTail,Function.comp_def]
    linear_combination
      (aa e x y*(dr^2+ρ^2*dθ^2) +
        bb e x y*ρ^2*dr^2*(Real.sin θ^2+Real.cos θ^2+1) +
        2*cc e x y*ρ^2*dθ*dt) * (Real.sin_sq_add_cos_sq θ)
  rw [hdisk,original_quadratic]
  have hT : (x+1)*transverseFactor x y = k e x y*T e x y := by
    rw [← transverse_identity]
    cases e
    · simp only [T,radialResidual,otherQuartic,k,edgeTwo_base]
      ring
    · simp only [T,radialResidual,otherQuartic,k,edgeThree_base]
      ring
  have hp : rawPoint e ρ θ z t 0 = x ∧ rawPoint e ρ θ z t 1 = y := ⟨rfl,rfl⟩
  rw [hp.1,hp.2,hT,hl,← hk]
  have hdr : H x y / ((x-y)^3 * ((x+1)*L x)) * (rawVelocity e ρ dr dθ dz dt 0)^2 +
      D x y * (rawVelocity e ρ dr dθ dz dt 1)^2 =
      4*sign e*H x y/((x-y)^3*radialResidual e x y)*dr^2 + dd e x y*dz^2 := by
    cases e
    · simp only [rawVelocity,Matrix.cons_val_zero,Matrix.cons_val_one,sign,radialResidual,
        dd,otherQuartic,edgeTwo_base,D,one_mul]
      have hk' : edgeTwo x = ρ^2 := hk
      rw [hk']
      have hL : xResidual x ≠ 0 := h.2.2
      field_simp [h.1,hL,hρ]
      ring
    · simp only [rawVelocity,Matrix.cons_val_zero,Matrix.cons_val_one,sign,radialResidual,
        dd,otherQuartic,edgeThree_base,D,mul_neg,neg_neg]
      have hk' : edgeThree y = ρ^2 := hk
      rw [hk']
      have hL : yResidual y ≠ 0 := h.2.2
      field_simp [h.1,hL,hρ]
      ring
  rw [hdr]
  have ha₂ : rawVelocity e ρ dr dθ dz dt 2 = alpha e*dθ+b*dt := by cases e <;> rfl
  have ha₃ : rawVelocity e ρ dr dθ dz dt 3 = beta e*dθ+d*dt := by cases e <;> rfl
  rw [ha₂,ha₃]
  linear_combination -ha

def openEdge (e : Edge) : Set ℝ :=
  match e with | .two => Ioo (-(39/25)) (-1) | .three => Ioo (-1) (-(65/72))

private theorem axis_geometry (e : Edge) {s : ℝ} (hs : s ∈ openEdge e)
    (x y : ℝ)
    (hxy : (x,y) = (match e with | .two => (-(65/72),s) | .three => (s,-1))) :
    k e x y = 0 ∧ 0 < x-y ∧ 0 < F x y ∧ 0 < H x y ∧
      radialResidual e x y * otherQuartic e x y < 0 ∧ sign e * otherQuartic e x y < 0 := by
  cases e
  · cases hxy
    have hs' : -(39/25) < s ∧ s < -1 := hs
    have hY : Y s < 0 := by
      unfold Y
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith [hs'.1]) (by linarith [hs'.2]))
        (by linarith [hs'.2])) (by linarith [hs'.2])
    have hH := EndBound.H_lower
      (x := -(65/72)) (y := s) (by constructor <;> norm_num) ⟨hs'.1.le,hs'.2.le⟩
    have hF : F (-(65/72)) s = -(-(65/72) : ℝ)^2 * Y s := by unfold F L M; norm_num
    have hL : 0 < xResidual (-(65/72)) := by norm_num [xResidual]
    exact ⟨by norm_num [k,edgeTwo],by linarith [hs'.2],
      hF.symm ▸ mul_pos_of_neg_of_neg (by norm_num) hY,by linarith,
      mul_neg_of_pos_of_neg hL hY,by simpa only [sign,otherQuartic,one_mul] using hY⟩
  · cases hxy
    have hs' : -1 < s ∧ s < -(65/72) := hs
    have hX : 0 < (s+1)*L s := by
      unfold L M
      exact mul_pos (by linarith [hs'.1]) (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith [hs'.1]) (by linarith [hs'.2]))
        (by linarith [hs'.2]))
    have hH := EndBound.H_lower (x := s) (y := -1) ⟨hs'.1.le,hs'.2.le⟩ (by constructor <;> norm_num)
    have hF : F s (-1) = (s+1)*L s := by unfold F Y; norm_num
    have hL : yResidual (-1) < 0 := by norm_num [yResidual]
    exact ⟨by norm_num [k,edgeThree],by linarith [hs'.1],
      hF.symm ▸ hX,by linarith,
      mul_neg_of_neg_of_pos hL hX,mul_neg_of_neg_of_pos (by norm_num [sign]) hX⟩

/-- On every interior point of either rod, the tensor extends analytically
and is positive definite on a neighborhood of the Cartesian center. -/
theorem positive_analytic_near (e : Edge) {s : ℝ} (hs : s ∈ openEdge e) (t : ℝ) :
    ∀ᶠ z in 𝓝 (diskPoint 0 0 s t), (∀ v : X, v ≠ 0 → 0 < pair e z v v) ∧
      ∀ v w : X, AnalyticAt ℝ (fun p => pair e p v w) z := by
  let z₀ := diskPoint 0 0 s t
  let x := (xy e z₀).1
  let y := (xy e z₀).2
  have hxy : (x,y) = (match e with | .two => (-(65/72),s) | .three => (s,-1)) := by
    dsimp only [x,y,z₀]
    rw [xy_polar]
    cases e <;> norm_num
  obtain ⟨hk,hsep,hF,hH,hLQ,hSQ⟩ := axis_geometry e hs x y hxy
  have hL : radialResidual e x y ≠ 0 := left_ne_zero_of_mul hLQ.ne
  have hQ : otherQuartic e x y ≠ 0 := right_ne_zero_of_mul hLQ.ne
  have hT : 0 < T e x y := by
    unfold T
    apply div_pos _ (by positivity)
    have hh := mul_neg_of_pos_of_neg hH hLQ
    linarith only [show -H x y * radialResidual e x y * otherQuartic e x y =
      -(H x y * (radialResidual e x y * otherQuartic e x y)) by ring,hh]
  have hD : 0 < dd e x y := by
    unfold dd
    rw [div_eq_mul_inv,mul_inv]
    have ha : 0 < H x y * ((x-y)^3)⁻¹ := by positivity
    have hb : 0 < -(sign e * (otherQuartic e x y)⁻¹) := by
      rw [← div_eq_mul_inv,← neg_div]
      cases e
      · have hq : otherQuartic Edge.two x y < 0 := by simpa [sign] using hSQ
        exact div_pos_of_neg_of_neg (by norm_num [sign]) hq
      · have hq : 0 < otherQuartic Edge.three x y := by simpa [sign] using hSQ
        exact div_pos (by norm_num [sign]) hq
    calc
      _ = (H x y * ((x-y)^3)⁻¹) * (-(sign e * (otherQuartic e x y)⁻¹)) := by ring
      _ > 0 := mul_pos ha hb
  have hβ : beta e ≠ 0 := by cases e <;> norm_num [beta,c,d]
  have hA : 0 < aa e x y := by
    simp only [aa,hk,zero_mul,zero_add]
    exact mul_pos hT (sq_pos_of_ne_zero hβ)
  have hU : U x y ≠ 0 := by
    intro h
    unfold U at h
    field_simp [hF.ne'] at h
    have hrod : alpha e * F x y + beta e * G x y = 0 := by
      have he : alpha e * F x y + beta e * G x y = k e x y * angNum e x y := by
        cases e
        · exact edgeTwo_angular_factor x y
        · exact edgeThree_angular_factor x y
      rw [hk,zero_mul] at he
      exact he
    have hdet : alpha e*d-b*beta e ≠ 0 := by cases e <;> norm_num [alpha,beta,a,b,c,d]
    have hh : (alpha e*d-b*beta e)*F x y = 0 := by linear_combination d*hrod - beta e*h
    exact (mul_ne_zero hdet hF.ne') hh
  have hE : 0 < ee e x y := by
    simp only [ee,hk,zero_mul,mul_zero,add_zero]
    exact mul_pos (div_pos hF (mul_pos hH hsep)) (sq_pos_of_ne_zero hU)
  obtain ⟨ha,hb,hc,hd,he⟩ := analytic_coeff e (xy e z₀) hsep.ne' hF.ne' hH.ne' hL hQ
  have hxy' : AnalyticAt ℝ (xy e) z₀ := by cases e <;> unfold xy <;> fun_prop
  have ha' := (ha.comp hxy').continuousAt
  have hb' := (hb.comp hxy').continuousAt
  have hc' := (hc.comp hxy').continuousAt
  have hd' := (hd.comp hxy').continuousAt
  have he' := (he.comp hxy').continuousAt
  let m := fun z : X => z 0^2 + z 1^2
  have hm : ContinuousAt m z₀ := by dsimp [m]; fun_prop
  have hm₀ : m z₀ = 0 := by norm_num [m,z₀,diskPoint]
  have hR : 0 < (fun z => (aa e (xy e z).1 (xy e z).2) + m z * bb e (xy e z).1 (xy e z).2) z₀ := by
    simpa only [hm₀,zero_mul,add_zero] using hA
  have hS : 0 < (fun z => aa e (xy e z).1 (xy e z).2 * ee e (xy e z).1 (xy e z).2 -
      m z * (cc e (xy e z).1 (xy e z).2)^2) z₀ := by
    simpa only [hm₀,zero_mul,sub_zero] using mul_pos hA hE
  have hR' := ha'.add (hm.mul hb')
  have hS' := (ha'.mul he').sub (hm.mul (hc'.pow 2))
  have hsafe : ∀ᶠ p : X in 𝓝 z₀, (xy e p).1-(xy e p).2 ≠ 0 ∧ F (xy e p).1 (xy e p).2 ≠ 0 ∧
      H (xy e p).1 (xy e p).2 ≠ 0 ∧ radialResidual e (xy e p).1 (xy e p).2 ≠ 0 ∧
        otherQuartic e (xy e p).1 (xy e p).2 ≠ 0 := by
    have h₁ : Continuous (fun z : ℝ × ℝ => z.1 - z.2) := by fun_prop
    have h₂ : Continuous (fun z : ℝ × ℝ => F z.1 z.2) := by unfold F L M Y; fun_prop
    have h₃ : Continuous (fun z : ℝ × ℝ => H z.1 z.2) := by unfold H; fun_prop
    have h₄ : Continuous (fun z : ℝ × ℝ => radialResidual e z.1 z.2) := by
      cases e <;> simp only [radialResidual,xResidual,yResidual] <;> fun_prop
    have h₅ : Continuous (fun z : ℝ × ℝ => otherQuartic e z.1 z.2) := by
      cases e <;> simp only [otherQuartic,Y,L,M] <;> fun_prop
    have ha₁ := (h₁.continuousAt.comp hxy'.continuousAt).eventually (isOpen_ne.mem_nhds hsep.ne')
    have ha₂ := (h₂.continuousAt.comp hxy'.continuousAt).eventually (isOpen_ne.mem_nhds hF.ne')
    have ha₃ := (h₃.continuousAt.comp hxy'.continuousAt).eventually (isOpen_ne.mem_nhds hH.ne')
    have ha₄ := (h₄.continuousAt.comp hxy'.continuousAt).eventually (isOpen_ne.mem_nhds hL)
    have ha₅ := (h₅.continuousAt.comp hxy'.continuousAt).eventually (isOpen_ne.mem_nhds hQ)
    exact ha₁.and (ha₂.and (ha₃.and (ha₄.and ha₅)))
  filter_upwards [hsafe,ha'.eventually (lt_mem_nhds hA),hd'.eventually (lt_mem_nhds hD),
    he'.eventually (lt_mem_nhds hE),hR'.eventually (lt_mem_nhds hR),
    hS'.eventually (lt_mem_nhds hS)] with z hz hA' hD' hE' hR'' hS''
  refine ⟨fun v hv => ?_,fun v w => pair_analytic e z v w hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2⟩
  have hn : ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0) := by
    rintro ⟨h₀,h₁,h₂,h₃⟩
    apply hv
    funext i
    fin_cases i <;> assumption
  have h := form_positive hA' hD' hE' hR'' hS'' hn
  simp only [Function.comp_def] at h
  unfold pair
  convert h using 1
  unfold form
  ring

#print axioms radial_identity
#print axioms angular_identity
#print axioms pair_analytic
#print axioms polar_pullback
#print axioms positive_analytic_near

end
end ChenTeo.PolarExtension.LastRod
