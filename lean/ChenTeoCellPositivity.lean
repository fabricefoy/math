import ChenTeoCellTensor
import ChenTeoDiskTensorPositivity

open Set Filter
open scoped Topology Matrix
open KKM.Kerr (X)

namespace ChenTeo.CollapsedOrbit.Tensor

noncomputable section
set_option maxHeartbeats 8000000
attribute [local fun_prop] analyticAt_fst analyticAt_snd
open ChenTeo.PolarExtension (L M Y xResidual yResidual transverseFactor)

def detBasis (c : Cell) : ℝ := alphaX c*betaY c-alphaY c*betaX c

def angularDet (c : Cell) (p : State) : ℝ :=
  angleX c p * angleY c p - p.1*p.2*(changeXY c p)^2

def detValue (c : Cell) (p : State) : ℝ :=
  (-(xRest c (coordinateX c p.1) * yRest c (coordinateY c p.2))) /
    (coordinateX c p.1-coordinateY c p.2)^4 * (detBasis c)^2

private theorem regular_det (c : Cell) {p : State} (hp : p ∈ regularStates) :
    angularDet c p = detValue c p := by
  let x := coordinateX c p.1
  let y := coordinateY c p.2
  let F := ChenTeo.PolarExtension.F x y
  let G := ChenTeo.PolarExtension.G x y
  let q := ChenTeo.PolarExtension.fiber x y
  let t := (x+1)*transverseFactor x y
  let u := alphaX c+G/F*betaX c
  let v := alphaY c+G/F*betaY c
  let m := p.1
  let n := p.2
  have hp' : p ∈ states := ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2.1.le,hp.2.2⟩
  obtain ⟨hx,hy,hs,hl,hr⟩ := base_bounds c hp'
  have hX : (x+1)*L x = m*xRest c x := by rw [xRest_factor c,radialX_coordinateX]
  have hY : Y y = n*yRest c y := by rw [yRest_factor c,radialY_coordinateY]
  have hm : 0 < m := hp.1.1
  have hn : 0 < n := hp.2.1
  have hH : 0 < ChenTeo.PolarExtension.H x y :=
    (by norm_num : (0 : ℝ) < 1/200).trans_le (ChenTeo.EndBound.H_lower hx hy)
  have hF : 0 < F := by
    unfold F ChenTeo.PolarExtension.F
    rw [hX,hY]
    have hy' : y ≠ 0 := (show y < 0 by linarith [hy.2]).ne
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
      (mul_neg_of_pos_of_neg hn hr).le).trans_lt (mul_pos (mul_pos hm hl) (sq_pos_of_ne_zero hy')))
  have hq : q*t = m*n*(-(xRest c x*yRest c y)/(x-y)^4) := by
    change q*((x+1)*transverseFactor x y) = _
    rw [← ChenTeo.PolarExtension.transverse_identity]
    unfold q ChenTeo.PolarExtension.fiber
    rw [hX,hY]
    have hF' : ChenTeo.PolarExtension.F x y ≠ 0 := hF.ne'
    have hgap : x-y ≠ 0 := (sub_pos.mpr hs).ne'
    field_simp [hH.ne', hF', hgap]; ring
  have h₀ : q*u^2+t*(betaX c)^2 = m*angleX c p := by
    have he := regular_angular c hp 1 0
    simpa only [u,q,t,m,x,y,F,G,mul_one,mul_zero,add_zero,one_pow,zero_pow (by decide : 2 ≠ 0)]
      using he
  have h₁ : q*v^2+t*(betaY c)^2 = n*angleY c p := by
    have he := regular_angular c hp 0 1
    simp only [v,q,t,n,x,y,F,G,mul_one,mul_zero,zero_mul,add_zero,zero_add,one_pow,
      zero_pow (by decide : 2 ≠ 0)] at he ⊢
    exact he
  have h₂ : q*u*v+t*betaX c*betaY c = m*n*changeXY c p := by
    have he := regular_angular c hp 1 1
    simp only [mul_one,one_pow] at he
    dsimp only [u,v,q,t,m,n] at h₀ h₁ ⊢
    linear_combination (1/2 : ℝ)*(he-h₀-h₁)
  have hdet : u*betaY c-v*betaX c = detBasis c := by unfold u v detBasis; ring
  apply mul_left_cancel₀ (mul_ne_zero hm.ne' hn.ne')
  calc
    _ = (m*angleX c p)*(n*angleY c p) - (m*n*changeXY c p)^2 := by
      unfold angularDet m n
      ring
    _ = q*t*(detBasis c)^2 := by
      rw [← h₀,← h₁,← h₂,← hdet]
      ring
    _ = _ := by rw [hq]; unfold detValue; ring

private theorem states_convex : Convex ℝ states := (convex_Ico _ _).prod (convex_Ico _ _)

private theorem regularStates_subset : regularStates ⊆ states :=
  prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self

private theorem states_subset_closure_regularStates : states ⊆ closure regularStates := by
  unfold states regularStates
  rw [closure_prod_eq,closure_Ioo (by norm_num [widthX] : (0 : ℝ) ≠ widthX),
    closure_Ioo (by norm_num [widthY] : (0 : ℝ) ≠ widthY)]
  exact prod_mono Ico_subset_Icc_self Ico_subset_Icc_self

private theorem detValue_continuousOn (c : Cell) : ContinuousOn (detValue c) states := by
  intro p hp
  obtain ⟨_,_,h,_,_⟩ := base_bounds c hp
  have Hx : ContinuousAt (fun q : State => coordinateX c q.1) p := by unfold coordinateX; fun_prop
  have Hy : ContinuousAt (fun q : State => coordinateY c q.2) p := by unfold coordinateY; fun_prop
  have h₁ : ContinuousAt (fun q : State => xRest c (coordinateX c q.1)) p := by
    cases c <;> simp only [xRest,L,M,xResidual] <;> fun_prop
  have h₂ : ContinuousAt (fun q : State => yRest c (coordinateY c q.2)) p := by
    cases c <;> simp only [yRest,CornerAngular.R,yResidual] <;> fun_prop
  unfold detValue
  exact (((h₁.mul h₂).neg.div ((Hx.sub Hy).pow 4) (pow_ne_zero _ (sub_pos.mpr h).ne')).mul
    continuousAt_const).continuousWithinAt

private theorem angle_continuity (c : Cell) :
    ContinuousOn (angleX c) states ∧ ContinuousOn (angleY c) states ∧
      ContinuousOn (changeXY c) states := by
  refine ⟨fun p hp => ?_,fun p hp => ?_,fun p hp => ?_⟩
  · obtain ⟨hx,_,hx',_,_⟩ := analytic_coefficients c hp
    exact (hx.add (analyticAt_fst.mul hx')).continuousAt.continuousWithinAt
  · obtain ⟨_,hy,_,hy',_⟩ := analytic_coefficients c hp
    exact (hy.add (analyticAt_snd.mul hy')).continuousAt.continuousWithinAt
  · exact (analytic_coefficients c hp).2.2.2.2.continuousAt.continuousWithinAt

theorem angular_det (c : Cell) {p : State} (hp : p ∈ states) :
    angularDet c p = detValue c p := by
  haveI : NeBot (𝓝[regularStates] p) :=
    mem_closure_iff_nhdsWithin_neBot.mp (states_subset_closure_regularStates hp)
  obtain ⟨h₀,h₁,h₂⟩ := angle_continuity c
  have hl : ContinuousOn (angularDet c) states :=
    (h₀.mul h₁).sub ((continuous_fst.continuousOn.mul continuous_snd.continuousOn).mul (h₂.pow 2))
  exact tendsto_nhds_unique_of_eventuallyEq ((hl p hp).mono regularStates_subset).tendsto
    (((detValue_continuousOn c) p hp).mono regularStates_subset).tendsto
    ((show ∀ᶠ z in 𝓝[regularStates] p, z ∈ regularStates from self_mem_nhdsWithin).mono
      fun z hz => regular_det c hz)

theorem angular_det_positive (c : Cell) {p : State} (hp : p ∈ states) :
    0 < angularDet c p := by
  obtain ⟨_,_,hs,hl,hr⟩ := base_bounds c hp
  rw [angular_det c hp]
  have hd : detBasis c ≠ 0 := by
    cases c <;> norm_num [detBasis,alphaX,betaX,alphaY,betaY,
      ChenTeo.PolarExtension.a,ChenTeo.PolarExtension.b,ChenTeo.PolarExtension.c,ChenTeo.PolarExtension.d]
  exact mul_pos (div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hl hr)) (pow_pos (sub_pos.mpr hs) _))
    (sq_pos_of_ne_zero hd)

theorem angleY_positive (c : Cell) {p : State} (hp : p ∈ states) : 0 < angleY c p := by
  have hzero : (0 : State) ∈ states := by norm_num [states,widthX,widthY]
  have hs : 0 < angleY c 0 := by
    simpa [angleY] using (plane_positive c hzero).2
  by_contra! hn
  obtain ⟨q,hq,he⟩ := states_convex.isPreconnected.intermediate_value hp hzero
    (angle_continuity c).2.1 (show (0 : ℝ) ∈ Icc (angleY c p) (angleY c 0) from ⟨hn,hs.le⟩)
  have hD := angular_det_positive c hq
  unfold angularDet at hD
  rw [he,mul_zero,zero_sub,neg_pos] at hD
  have hnonneg := mul_nonneg (mul_nonneg hq.1.1 hq.2.1) (sq_nonneg (changeXY c q))
  exact (not_lt_of_ge hnonneg) hD

def radiusState (z : X) : State := (z 0^2+z 1^2,z 2^2+z 3^2)

def cartesian (c : Cell) : X → X → X → ℝ :=
  ChenTeo.FivePair.pair (coeffX c ∘ radiusState) (coeffY c ∘ radiusState)
    (changeX c ∘ radiusState) (changeY c ∘ radiusState) (changeXY c ∘ radiusState)

theorem cartesian_positive (c : Cell) {z v : X} (hz : radiusState z ∈ states) (hv : v ≠ 0) :
    0 < cartesian c z v v := by
  obtain ⟨ha,hb⟩ := plane_positive c hz
  exact ChenTeo.FivePair.pair_positive_of_blocks _ _ _ _ _ z v ha hb hv
    (angleY_positive c hz) (angular_det_positive c hz)

theorem cartesian_analytic (c : Cell) {z : X} (hz : radiusState z ∈ states) (u v : X) :
    AnalyticAt ℝ (fun x => cartesian c x u v) z := by
  have hS : AnalyticAt ℝ radiusState z := by unfold radiusState; fun_prop
  obtain ⟨ha,hb,hc,hd,he⟩ := analytic_coefficients c hz
  have h₁ := ha.comp hS
  have h₂ := hb.comp hS
  have h₃ := hc.comp hS
  have h₄ := hd.comp hS
  have h₅ := he.comp hS
  unfold cartesian ChenTeo.FivePair.pair ChenTeo.Junction.angular₁ ChenTeo.Junction.angular₂
  fun_prop

#print axioms angular_det
#print axioms cartesian_positive
#print axioms cartesian_analytic

end
end ChenTeo.CollapsedOrbit.Tensor
