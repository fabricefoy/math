import ChenTeoCornerUpperCoefficients
import ChenTeoCornerLowerCoefficients
import ChenTeoLastRodMetric
import ChenTeoCornerCartesian
import ChenTeoFivePair

open Set Filter
open scoped Topology Matrix
open KKM.Kerr (X)

namespace ChenTeo.PolarExtension.LastCorner

noncomputable section
set_option maxHeartbeats 30000000
attribute [local fun_prop] analyticAt_fst analyticAt_snd

inductive Side | lower | upper

def qxx := CornerLowerCoefficients.qxx
def rxx := CornerLowerCoefficients.rxx
def qyy (e : Side) : ℝ → ℝ → ℝ := match e with
  | .lower => CornerLowerCoefficients.qyy | .upper => CornerUpperCoefficients.qyy
def qxy (e : Side) : ℝ → ℝ → ℝ := match e with
  | .lower => CornerLowerCoefficients.qxy | .upper => CornerUpperCoefficients.qxy
def ryy (e : Side) : ℝ → ℝ → ℝ := match e with
  | .lower => CornerLowerCoefficients.ryy | .upper => CornerUpperCoefficients.ryy
def yy (e : Side) (t : ℝ) : ℝ := match e with
  | .lower => -39/25+t | .upper => -1-t
def sy (e : Side) : ℝ := match e with | .lower => 1 | .upper => -1
def v (e : Side) : ℝ → ℝ := match e with
  | .lower => CornerLowerCoefficients.v | .upper => CornerUpperCoefficients.v
def ly (e : Side) : ℝ → ℝ := match e with
  | .lower => CornerLowerCoefficients.ly | .upper => CornerUpperCoefficients.ly
def otherA (e : Side) : ℝ := match e with | .lower => b | .upper => a
def otherB (e : Side) : ℝ := match e with | .lower => d | .upper => c
def xx (s : ℝ) : ℝ := -(65/72)-s

def den (x y : ℝ) : ℝ := H x y * (x-y)^4
def planeX (x y : ℝ) : ℝ := 4*H x y / ((x-y)^3*xResidual x)
def planeY (e : Side) (x y : ℝ) : ℝ := -4*H x y / ((x-y)^3*ly e y)
def corrX (x y : ℝ) : ℝ := rxx x y / (den x y*xResidual x)
def corrY (e : Side) (x y : ℝ) : ℝ := ryy e x y / (den x y*ly e y)
def cross (e : Side) (x y : ℝ) : ℝ := qxy e x y / den x y

def xy (e : Side) (z : X) : ℝ × ℝ := (xx (z 0^2+z 1^2),yy e (z 2^2+z 3^2))
def angX (z u : X) : ℝ := z 0*u 1-z 1*u 0
def angY (z u : X) : ℝ := z 2*u 3-z 3*u 2

def cartesian (e : Side) (z u w : X) : ℝ :=
  let (x,y) := xy e z
  planeX x y * (u 0*w 0+u 1*w 1) + planeY e x y * (u 2*w 2+u 3*w 3) +
    corrX x y * angX z u * angX z w + corrY e x y * angY z u * angY z w +
    cross e x y * (angX z u*angY z w+angY z u*angX z w)

theorem angular_corrections (e : Side) {x y : ℝ}
    (hh : H x y ≠ 0) (hs : x-y ≠ 0) (hx : xResidual x ≠ 0) (hy : ly e y ≠ 0) :
    qxx x y / den x y = planeX x y + edgeTwo x*corrX x y ∧
      qyy e x y / den x y = planeY e x y + v e y*corrY e x y := by
  have h₀ : qxx x y * xResidual x - 4*(H x y)^2*(x-y) = edgeTwo x*rxx x y :=
    CornerLowerCoefficients.correction_x x y
  have h₁ : qyy e x y * ly e y + 4*(H x y)^2*(x-y) = v e y * ryy e x y := by
    cases e
    · exact CornerLowerCoefficients.correction_y x y
    · exact CornerUpperCoefficients.correction_y x y
  unfold planeX planeY corrX corrY den
  constructor
  · field_simp [hh,hs,hx]
    linear_combination ((x-y)^7 * xResidual x * H x y) * h₀
  · field_simp [hh,hs,hy]
    linear_combination ((x-y)^7 * ly e y * H x y) * h₁

theorem angular_block (e : Side) {x y : ℝ} (hF : F x y ≠ 0) (hH : H x y ≠ 0)
    (hs : x-y ≠ 0) (α β : ℝ) :
    fiber x y * (((a-b)*α + otherA e*β) + G x y/F x y*((c-d)*α+otherB e*β))^2 +
      (x+1)*transverseFactor x y*((c-d)*α+otherB e*β)^2 =
    (edgeTwo x*qxx x y*α^2 + 2*edgeTwo x*v e y*qxy e x y*α*β +
      v e y*qyy e x y*β^2) / den x y := by
  let num := CornerAngular.numerator x y
  have h0 : num (a-b) (c-d) (a-b) (c-d) = edgeTwo x*qxx x y :=
    CornerLowerCoefficients.numerator_xx x y
  have h1 : num (otherA e) (otherB e) (otherA e) (otherB e) = v e y*qyy e x y := by
    cases e
    · exact CornerLowerCoefficients.numerator_yy x y
    · exact CornerUpperCoefficients.numerator_yy x y
  have h01 : num (a-b) (c-d) (otherA e) (otherB e) = edgeTwo x*v e y*qxy e x y := by
    cases e
    · exact CornerLowerCoefficients.numerator_xy x y
    · exact CornerUpperCoefficients.numerator_xy x y
  rw [CornerAngular.angular_extension x y _ _ hF hH hs]
  unfold den
  congr 1
  dsimp only [num,CornerAngular.numerator] at h0 h1 h01
  linear_combination α^2*h0 + β^2*h1 + (2*α*β)*h01

theorem analytic_coeff (e : Side) (p : ℝ × ℝ) (hsep : p.1-p.2 ≠ 0)
    (hH : H p.1 p.2 ≠ 0) (hx : xResidual p.1 ≠ 0) (hy : ly e p.2 ≠ 0) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => planeX z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => planeY e z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => corrX z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => corrY e z.1 z.2) p ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => cross e z.1 z.2) p := by
  have hH' : AnalyticAt ℝ (fun z : ℝ × ℝ => H z.1 z.2) p := by unfold H; fun_prop
  have hx' : AnalyticAt ℝ (fun z : ℝ × ℝ => xResidual z.1) p := by unfold xResidual; fun_prop
  have hy' : AnalyticAt ℝ (fun z : ℝ × ℝ => ly e z.2) p := by
    cases e <;> simp only [ly,CornerLowerCoefficients.ly,CornerUpperCoefficients.ly,yResidual] <;> fun_prop
  have hxx : AnalyticAt ℝ (fun z : ℝ × ℝ => rxx z.1 z.2) p := by
    unfold rxx CornerLowerCoefficients.rxx
    fun_prop (disch := norm_num)
  have hyy : AnalyticAt ℝ (fun z : ℝ × ℝ => ryy e z.1 z.2) p := by
    cases e <;> simp only [ryy,CornerLowerCoefficients.ryy,CornerUpperCoefficients.ryy] <;>
      fun_prop (disch := norm_num)
  have hxy : AnalyticAt ℝ (fun z : ℝ × ℝ => qxy e z.1 z.2) p := by
    cases e <;> simp only [qxy,CornerLowerCoefficients.qxy,CornerUpperCoefficients.qxy] <;>
      fun_prop (disch := norm_num)
  unfold planeX planeY corrX corrY cross den
  refine ⟨?_,?_,?_,?_,?_⟩ <;> fun_prop (disch := simp_all [mul_ne_zero,pow_ne_zero])

theorem cartesian_analytic (e : Side) (z u w : X) (hsep : (xy e z).1-(xy e z).2 ≠ 0)
    (hH : H (xy e z).1 (xy e z).2 ≠ 0) (hx : xResidual (xy e z).1 ≠ 0)
    (hy : ly e (xy e z).2 ≠ 0) : AnalyticAt ℝ (fun p => cartesian e p u w) z := by
  obtain ⟨ha,hb,hc,hd,he⟩ := analytic_coeff e (xy e z) hsep hH hx hy
  have hxy : AnalyticAt ℝ (xy e) z := by cases e <;> unfold xy xx yy <;> fun_prop
  have h₁ := ha.comp hxy
  have h₂ := hb.comp hxy
  have h₃ := hc.comp hxy
  have h₄ := hd.comp hxy
  have h₅ := he.comp hxy
  simp only [Function.comp_def] at h₁ h₂ h₃ h₄ h₅
  unfold cartesian angX angY
  fun_prop

open ChenTeo.CornerAngular (polarPoint polarVel polar_radii polar_components)

def rawPoint (e : Side) (ρ σ θ φ : ℝ) : X :=
  ![xx (ρ^2),yy e (σ^2),(a-b)*θ+otherA e*φ,(c-d)*θ+otherB e*φ]

def rawVelocity (e : Side) (ρ σ dρ dσ dθ dφ : ℝ) : X :=
  ![-2*ρ*dρ,sy e*2*σ*dσ,(a-b)*dθ+otherA e*dφ,(c-d)*dθ+otherB e*dφ]

/-- Away from the two collapsing axes the Cartesian corner metric is the
original Chen–Teo metric in the adjacent rod basis. -/
theorem polar_pullback (e : Side) {ρ σ C S D E : ℝ} (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hθ : C^2+S^2=1) (hφ : D^2+E^2=1) (θ φ dρ dσ dθ dφ : ℝ)
    (h : let x := xx (ρ^2); let y := yy e (σ^2)
      x-y ≠ 0 ∧ H x y ≠ 0 ∧ F x y ≠ 0 ∧ xResidual x ≠ 0 ∧ ly e y ≠ 0) :
    cartesian e (polarPoint ρ C S σ D E) (polarVel ρ C S σ D E dρ dθ dσ dφ)
        (polarVel ρ C S σ D E dρ dθ dσ dφ) =
      dotProduct (rawVelocity e ρ σ dρ dσ dθ dφ)
        (ChenTeo.metric (rawPoint e ρ σ θ φ) *ᵥ rawVelocity e ρ σ dρ dσ dθ dφ) := by
  let x := xx (ρ^2)
  let y := yy e (σ^2)
  change x-y ≠ 0 ∧ H x y ≠ 0 ∧ F x y ≠ 0 ∧ xResidual x ≠ 0 ∧ ly e y ≠ 0 at h
  obtain ⟨hs,hH,hF,hx,hy⟩ := h
  have hkx : edgeTwo x = ρ^2 := by dsimp [edgeTwo,xx,x]; ring
  have hky : v e y = σ^2 := by
    cases e <;> simp [v,y,yy,CornerLowerCoefficients.v,CornerUpperCoefficients.v,edgeThree] <;> ring
  have hY (w : ℝ) : Y w = v e w * ly e w := by
    cases e
    · unfold v ly CornerLowerCoefficients.v CornerLowerCoefficients.ly Y
      ring
    · exact edgeThree_base w
  have hp : xy e (polarPoint ρ C S σ D E) = (x,y) := by
    have he := polar_radii ρ C S σ D E hθ hφ
    change (xx (ChenTeo.Junction.radii (polarPoint ρ C S σ D E)).1,
      yy e (ChenTeo.Junction.radii (polarPoint ρ C S σ D E)).2) = _
    rw [he]
  obtain ⟨q0,q1,q2,q3⟩ := polar_components ρ C S σ D E dρ dθ dσ dφ hθ hφ
  have hleft : cartesian e (polarPoint ρ C S σ D E) (polarVel ρ C S σ D E dρ dθ dσ dφ)
        (polarVel ρ C S σ D E dρ dθ dσ dφ) =
      planeX x y*dρ^2 + planeY e x y*dσ^2 +
        ρ^2*(planeX x y+ρ^2*corrX x y)*dθ^2 +
        σ^2*(planeY e x y+σ^2*corrY e x y)*dφ^2 +
        2*cross e x y*(ρ^2*dθ)*(σ^2*dφ) := by
    unfold cartesian
    rw [hp]
    rw [show angX = ChenTeo.Junction.angular₁ by rfl,show angY = ChenTeo.Junction.angular₂ by rfl]
    rw [q2,q3]
    simp only [← pow_two,q0,q1]
    ring
  have hbaseR : H x y / ((x-y)^3*((x+1)*L x)) * (-2*ρ*dρ)^2 +
      PolarExtension.D x y * (sy e*2*σ*dσ)^2 = planeX x y*dρ^2 + planeY e x y*dσ^2 := by
    have hsy : sy e ^ 2 = 1 := by cases e <;> norm_num [sy]
    have hsy' : (sy e*2*σ*dσ)^2 = (2*σ*dσ)^2 := by
      rw [show sy e*2*σ*dσ = sy e*(2*σ*dσ) by ring,mul_pow,hsy,one_mul]
    unfold PolarExtension.D planeX planeY
    rw [hsy',edgeTwo_base,hkx,hY,hky]
    field_simp [hs,hx,hy,hρ,hσ]
    ring
  have ⟨ha,hb⟩ := angular_corrections e hH hs hx hy
  rw [hkx] at ha
  rw [hky] at hb
  rw [hleft,← ha,← hb,original_quadratic]
  change _ = H x y / ((x-y)^3*((x+1)*L x)) * (-2*ρ*dρ)^2 +
    PolarExtension.D x y * (sy e*2*σ*dσ)^2 +
    fiber x y * (((a-b)*dθ+otherA e*dφ) + G x y/F x y*((c-d)*dθ+otherB e*dφ))^2 +
    (x+1)*transverseFactor x y*((c-d)*dθ+otherB e*dφ)^2
  rw [hbaseR]
  have hang := angular_block e hF hH hs dθ dφ
  rw [hkx,hky] at hang
  unfold cross
  linear_combination -hang

/-- Both actual finite junctions incident to the last vertical rod have
positive analytic Cartesian extensions in the prescribed adjacent bases. -/
theorem positive_analytic_near (e : Side) :
    ∀ᶠ z : X in 𝓝 (0 : X), (∀ u : X, u ≠ 0 → 0 < cartesian e z u u) ∧
      ∀ u w, AnalyticAt ℝ (fun p => cartesian e p u w) z := by
  let p := xy e (0 : X)
  have hp : p = (xx 0,yy e 0) := by simp [p,xy]
  have hsep : p.1-p.2 ≠ 0 := by rw [hp]; cases e <;> norm_num [xx,yy]
  have hH : H p.1 p.2 ≠ 0 := by rw [hp]; cases e <;> norm_num [xx,yy,H,n,a₁,a₃]
  have hx : xResidual p.1 ≠ 0 := by rw [hp]; norm_num [xx,xResidual]
  have hy : ly e p.2 ≠ 0 := by
    rw [hp]
    cases e <;> norm_num [xx,yy,ly,CornerLowerCoefficients.ly,CornerUpperCoefficients.ly,yResidual]
  have h₀ : 0 < planeX p.1 p.2 := by
    rw [hp]
    cases e <;> norm_num [planeX,xx,yy,H,n,a₁,a₃,xResidual]
  have h₁ : 0 < planeY e p.1 p.2 := by
    rw [hp]
    cases e <;> norm_num [planeY,xx,yy,H,n,a₁,a₃,ly,CornerLowerCoefficients.ly,
      CornerUpperCoefficients.ly,yResidual]
  have hxy : AnalyticAt ℝ (xy e) (0 : X) := by cases e <;> unfold xy xx yy <;> fun_prop
  obtain ⟨ha,hb,hc,hd,he⟩ := analytic_coeff e (xy e (0 : X)) hsep hH hx hy
  have hpos := ChenTeo.FivePair.positive_near _ _ _ _ _
    (ha.comp hxy).continuousAt (hb.comp hxy).continuousAt
    (hc.comp hxy).continuousAt (hd.comp hxy).continuousAt (he.comp hxy).continuousAt h₀ h₁
  have hg₁ : Continuous (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
  have hg₂ : Continuous (fun z : ℝ × ℝ => H z.1 z.2) := by unfold H; fun_prop
  have hg₃ : Continuous (fun z : ℝ × ℝ => xResidual z.1) := by unfold xResidual; fun_prop
  have hg₄ : Continuous (fun z : ℝ × ℝ => ly e z.2) := by
    cases e <;> simp only [ly,CornerLowerCoefficients.ly,CornerUpperCoefficients.ly,yResidual] <;> fun_prop
  filter_upwards [hpos,
    (hg₁.continuousAt.comp hxy.continuousAt).eventually (isOpen_ne.mem_nhds hsep),
    (hg₂.continuousAt.comp hxy.continuousAt).eventually (isOpen_ne.mem_nhds hH),
    (hg₃.continuousAt.comp hxy.continuousAt).eventually (isOpen_ne.mem_nhds hx),
    (hg₄.continuousAt.comp hxy.continuousAt).eventually (isOpen_ne.mem_nhds hy)] with z hposz hsz hHz hxz hyz
  exact ⟨hposz,fun u w => cartesian_analytic e z u w hsz hHz hxz hyz⟩

#print axioms angular_corrections
#print axioms angular_block
#print axioms cartesian_analytic
#print axioms polar_pullback
#print axioms positive_analytic_near

end
end ChenTeo.PolarExtension.LastCorner
