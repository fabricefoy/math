import ChenTeoEndBound

open Set Filter
open scoped Topology Matrix
open KKM.Kerr (X)

namespace ChenTeo.PolarExtension

noncomputable section

/-- The first-rod tensor extends at every interior point of the rod. -/
theorem first_rod_positive_analytic_near {y : ℝ} (hy : y ∈ Ioo (-(39/25) : ℝ) (-1)) (t : ℝ) :
    ∀ᶠ z in 𝓝 (diskPoint 0 0 y t), (∀ v : X, v ≠ 0 → 0 < cartPair z v v) ∧
      ∀ v w, AnalyticAt ℝ (fun p => cartPair p v w) z := by
  let z₀ := diskPoint 0 0 y t
  have hxy : xy z₀ = (-1,y) := by
    unfold z₀
    rw [xy_disk]
    norm_num
  have hs : 0 < (-1 : ℝ)-y := sub_pos.mpr hy.2
  have hH : 0 < H (-1) y :=
    (by norm_num : (0 : ℝ) < 1/200).trans_le
      (EndBound.H_lower (by constructor <;> norm_num) ⟨hy.1.le,hy.2.le⟩)
  have hY : Y y < 0 := by
    unfold Y
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by linarith [hy.1]) (by linarith [hy.2]))
      (by linarith [hy.2])) (by linarith [hy.2])
  have hF : F (-1) y = -Y y := by unfold F; norm_num
  have hF' : 0 < F (-1) y := hF.symm ▸ neg_pos.mpr hY
  have hL : 0 < L (-1) := by norm_num [L,M]
  have hvalid : valid (xy z₀).1 (xy z₀).2 :=
    hxy.symm ▸ ⟨hs.ne',hL.ne',hF'.ne',hY.ne,hH.ne'⟩
  have hC : 0 < transverseFactor (-1) y := by
    unfold transverseFactor
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hH hL) hY))
      (mul_pos (pow_pos hs _) hF')
  have hc : c ≠ 0 := by norm_num [c]
  have hA : 0 < A (-1) y := by
    unfold A
    simpa using mul_pos hC (sq_pos_of_ne_zero hc)
  have hD : 0 < D (-1) y := div_pos_of_neg_of_neg (neg_neg_of_pos hH)
    (mul_neg_of_pos_of_neg (pow_pos hs _) hY)
  have hU : U (-1) y ≠ 0 := by
    intro h
    unfold U at h
    field_simp [hF'.ne'] at h
    have ha := rod_division (-1) y
    simp only [neg_add_cancel,zero_mul] at ha
    have he : (a*d-b*c)*F (-1) y = 0 := by linear_combination d*ha-c*h
    exact (mul_ne_zero (by norm_num [a,b,c,d]) hF'.ne') he
  have hE : 0 < E (-1) y := by
    unfold E
    simpa using mul_pos (div_pos hF' (mul_pos hH hs)) (sq_pos_of_ne_zero hU)
  obtain ⟨ha,hb,hc',hd,he⟩ := coefficients_analytic hvalid
  have h₁ := (ha.comp (f := xy) (x := z₀) (analyticAt_xy z₀)).continuousAt
  have h₂ := (hb.comp (f := xy) (x := z₀) (analyticAt_xy z₀)).continuousAt
  have h₃ := (hc'.comp (f := xy) (x := z₀) (analyticAt_xy z₀)).continuousAt
  have h₄ := (hd.comp (f := xy) (x := z₀) (analyticAt_xy z₀)).continuousAt
  have h₅ := (he.comp (f := xy) (x := z₀) (analyticAt_xy z₀)).continuousAt
  let m (z : X) := z 0^2+z 1^2
  have hm : ContinuousAt m z₀ := by dsimp [m]; fun_prop
  have hzero : m z₀ = 0 := by norm_num [m,z₀,diskPoint]
  have hA₀ : 0 < A (xy z₀).1 (xy z₀).2 := hxy.symm ▸ hA
  have hD₀ : 0 < D (xy z₀).1 (xy z₀).2 := hxy.symm ▸ hD
  have hE₀ : 0 < E (xy z₀).1 (xy z₀).2 := hxy.symm ▸ hE
  have hR := h₁.add (hm.mul h₂)
  have hS := (h₁.mul h₅).sub (hm.mul (h₃.pow 2))
  have hR₀ : 0 < A (xy z₀).1 (xy z₀).2 + m z₀*B (xy z₀).1 (xy z₀).2 := by
    simpa only [hzero,zero_mul,add_zero] using hA₀
  have hS₀ : 0 < A (xy z₀).1 (xy z₀).2 * E (xy z₀).1 (xy z₀).2 -
      m z₀*(C (xy z₀).1 (xy z₀).2)^2 := by
    simpa only [hzero,zero_mul,sub_zero] using mul_pos hA₀ hE₀
  filter_upwards [(analyticAt_xy z₀).continuousAt.eventually (valid_open.mem_nhds hvalid),
    h₁.eventually (lt_mem_nhds hA₀),h₄.eventually (lt_mem_nhds hD₀),
    h₅.eventually (lt_mem_nhds hE₀),hR.eventually (lt_mem_nhds hR₀),
    hS.eventually (lt_mem_nhds hS₀)] with z hz ha hd he hr hs
  exact ⟨fun _ => cartPair_positive ha hd he hr hs,fun v w => cartPair_analytic hz v w⟩

#print axioms first_rod_positive_analytic_near

end
end ChenTeo.PolarExtension
