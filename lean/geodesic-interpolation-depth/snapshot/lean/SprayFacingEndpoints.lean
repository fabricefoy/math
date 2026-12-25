import SpraySiblingResponse
import SprayIntervalObstruction
import Mathlib.Analysis.Convex.Topology

/-! Ordering and ratio tests for facing endpoints at a lower quadratic contact. -/

namespace KKM.SprayFacingEndpoints

open Set Filter
open scoped Topology

noncomputable section

/-- The line shear makes joins affine. A lower quadratic test then gives the
gain for every straddling pair, even at unequal distances. -/
theorem asymmetric_gain {s t κ H p Ym Yp : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hl : H-p*s+κ*s^2 ≤ Ym) (hr : H+p*t+κ*t^2 ≤ Yp) :
    κ*s*t ≤ (t*Ym+s*Yp)/(s+t)-H := by
  have hst : 0 < s+t := add_pos hs ht
  have h := add_le_add (mul_le_mul_of_nonneg_left hl ht.le)
    (mul_le_mul_of_nonneg_left hr hs.le)
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ hst).mpr
  linarith only [h, show (κ*s*t+H)*(s+t) =
    t*(H-p*s+κ*s^2)+s*(H+p*t+κ*t^2) by ring]

private def orderedPairs (K : Set (ℝ × ℝ)) (σ : ℝ) : Set (ℝ × ℝ) :=
  (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (w.1.1,w.2.1)) ''
    ((K ×ˢ K) ∩ {w | σ*w.1.2 ≤ σ*w.2.2})

private theorem orderedPairs_closed {K : Set (ℝ × ℝ)} (hK : IsCompact K) (σ : ℝ) :
    IsClosed (orderedPairs K σ) := by
  apply IsCompact.isClosed
  refine ((hK.prod hK).inter_right (isClosed_le ?_ ?_)).image ?_
  · exact continuous_const.mul (continuous_snd.comp continuous_fst)
  · exact continuous_const.mul (continuous_snd.comp continuous_snd)
  · exact (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)

/-- The interval fibers are the sections of a compact graph. Once all opposite
fibers are disjoint, one orientation works throughout the rectangle. -/
theorem fixed_order {K : Set (ℝ × ℝ)} {A B : Set ℝ} (hK : IsCompact K)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hA₀ : ∀ x ∈ A, ∃ a, (x,a) ∈ K) (hB₀ : ∀ y ∈ B, ∃ b, (y,b) ∈ K)
    (hAint : ∀ {x a b c : ℝ}, x ∈ A → (x,a) ∈ K → (x,b) ∈ K →
      a ≤ c → c ≤ b → (x,c) ∈ K)
    (hBint : ∀ {x a b c : ℝ}, x ∈ B → (x,a) ∈ K → (x,b) ∈ K →
      a ≤ c → c ≤ b → (x,c) ∈ K)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, ∀ a, (x,a) ∈ K → (y,a) ∈ K → False) :
    (∀ x ∈ A, ∀ y ∈ B, ∀ a b, (x,a) ∈ K → (y,b) ∈ K → a < b) ∨
    (∀ x ∈ A, ∀ y ∈ B, ∀ a b, (x,a) ∈ K → (y,b) ∈ K → b < a) := by
  let up := orderedPairs K 1
  let down := orderedPairs K (-1)
  have hclosedUp : IsClosed up := orderedPairs_closed hK 1
  have hclosedDown : IsClosed down := orderedPairs_closed hK (-1)
  have hu {x y a b : ℝ} (ha : (x,a) ∈ K) (hb : (y,b) ∈ K) (h : a ≤ b) :
      (x,y) ∈ up := ⟨((x,a),(y,b)), ⟨⟨ha,hb⟩,by simpa using h⟩,rfl⟩
  have hd {x y a b : ℝ} (ha : (x,a) ∈ K) (hb : (y,b) ∈ K) (h : b ≤ a) :
      (x,y) ∈ down := ⟨((x,a),(y,b)), ⟨⟨ha,hb⟩,by simpa using h⟩,rfl⟩
  have hdis {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B)
      (hup : (x,y) ∈ up) (hdown : (x,y) ∈ down) : False := by
    obtain ⟨⟨⟨x',a⟩,⟨y',b⟩⟩,⟨⟨ha,hb⟩,hab⟩,e⟩ := hup
    obtain ⟨⟨⟨x'',c⟩,⟨y'',d⟩⟩,⟨⟨hc,hd'⟩,hcd⟩,f⟩ := hdown
    change (x',y') = (x,y) at e
    change (x'',y'') = (x,y) at f
    simp only [Prod.mk.injEq] at e f
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨rfl,rfl⟩ := f
    change 1*a ≤ 1*b at hab
    change (-1)*c ≤ (-1)*d at hcd
    by_cases hac : a ≤ d
    · by_cases hdb : d ≤ b
      · exact hsep _ hx _ hy d (hAint hx ha hc hac (by linarith)) hd'
      · exact hsep _ hx _ hy b (hAint hx ha hc (by linarith) (by linarith)) hb
    · exact hsep _ hx _ hy a ha (hBint hy hd' hb (by linarith) (by linarith))
  have hcover : A ×ˢ B ⊆ upᶜ ∪ downᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases hh : (x,y) ∈ up
    · exact Or.inr fun hd' => hdis hx hy hh hd'
    · exact Or.inl hh
  have hexhaust : A ×ˢ B ⊆ up ∪ down := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨a,ha⟩ := hA₀ x hx
    obtain ⟨b,hb⟩ := hB₀ y hy
    exact (le_total a b).imp (hu ha hb) (hd ha hb)
  have hpre : IsPreconnected (A ×ˢ B) := hA.prod hB
  have hopen : IsOpen upᶜ := hclosedUp.isOpen_compl
  have hdownOpen : IsOpen downᶜ := hclosedDown.isOpen_compl
  -- Restrict the two open sets to the given preconnected set.
  by_cases hnone : ∃ q ∈ A ×ˢ B, q ∈ upᶜ
  · right
    obtain ⟨q,hq,hqn⟩ := hnone
    have hsub : A ×ˢ B ⊆ upᶜ := by
      intro v hv
      by_contra hvn
      obtain ⟨p,hp,hpU,hpD⟩ := hpre upᶜ downᶜ hopen hdownOpen hcover
        ⟨q,hq,hqn⟩ ⟨v,hv,by
          rcases hcover hv with h | h
          · exact False.elim (hvn h)
          · exact h⟩
      rcases hexhaust hp with h | h
      · exact hpU h
      · exact hpD h
    intro x hx y hy a b ha hb
    exact lt_of_not_ge fun hh => hsub (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩) (hu ha hb hh)
  · left
    intro x hx y hy a b ha hb
    apply lt_of_not_ge
    intro hh
    have hm : (x,y) ∈ up := by
      by_contra hn
      exact hnone ⟨(x,y),⟨hx,hy⟩,hn⟩
    exact hdis hx hy hm (hd ha hb hh)

/-- The scalar Lipschitz bound converts noncompatibility to an auxiliary gap. -/
theorem auxiliary_separation {s t L K a b Hm Hp : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hK : 0 ≤ K) (hL : K < L)
    (hh : |Hp-Hm| ≤ K*(s+t))
    (hbad : L*(s+t) < Real.sqrt ((b-a)^2+(Hp-Hm)^2)) :
    Real.sqrt (L^2-K^2)*(s+t) < |b-a| := by
  have hst : 0 < s+t := add_pos hs ht
  have hL₀ : 0 ≤ L := hK.trans hL.le
  have hKsq : 0 ≤ L^2-K^2 := sub_nonneg.mpr ((sq_le_sq₀ hK hL₀).mpr hL.le)
  have hH := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK hst.le)).mpr hh
  rw [sq_abs] at hH
  have hN : (L*(s+t))^2 < (b-a)^2+(Hp-Hm)^2 := by
    have h := pow_lt_pow_left₀ hbad (mul_nonneg hL₀ hst.le) two_ne_zero
    rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at h
  have hsq : (Real.sqrt (L^2-K^2)*(s+t))^2 < |b-a|^2 := by
    rw [mul_pow,Real.sq_sqrt hKsq,sq_abs]
    nlinarith only [hH,hN]
  by_contra hn
  have hh' := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hst.le)).mpr
    (le_of_not_gt hn)
  exact (not_lt_of_ge hh') hsq

/-- For equal separations the unknown secant slope cancels when the two
edge extension inequalities are added. -/
theorem combined_edge_margin {d κ L K E Jm Jp : ℝ}
    (hd : 0 < d) (hLK : K < L) (hE : 0 ≤ E)
    (hl : κ*d^2 ≤ (d*(E/(L-K))/(2*d+E/(L-K)))*Jm)
    (hr : κ*d^2 ≤ (d*(E/(L-K))/(2*d+E/(L-K)))*Jp) :
    4*(L-K)*κ*d^2 ≤ E*(Jm+Jp-2*κ*d) := by
  have hD : 0 < L-K := sub_pos.mpr hLK
  have hε : 0 ≤ E/(L-K) := div_nonneg hE hD.le
  have hden : 0 < 2*d+E/(L-K) := by linarith only [hd,hε]
  have H : 2*κ*d^2 ≤ d*(E/(L-K))*(Jm+Jp)/(2*d+E/(L-K)) := by
    calc
      _ ≤ (d*(E/(L-K))/(2*d+E/(L-K)))*Jm +
          (d*(E/(L-K))/(2*d+E/(L-K)))*Jp := by linarith only [hl,hr]
      _ = _ := by ring
  have H' := (le_div_iff₀ hden).mp H
  have h := le_of_mul_le_mul_left (show
      d*(2*κ*d*(2*d+E/(L-K))) ≤ d*((E/(L-K))*(Jm+Jp)) by
    linarith only [H']) hd
  have h' := mul_le_mul_of_nonneg_left h hD.le
  have he : (L-K)*(E/(L-K)) = E := by rw [mul_comm, div_mul_cancel₀ _ hD.ne']
  rw [show (L-K)*(2*κ*d*(2*d+E/(L-K))) =
      4*(L-K)*κ*d^2+2*κ*d*((L-K)*(E/(L-K))) by ring,
    show (L-K)*(E/(L-K)*(Jm+Jp)) = ((L-K)*(E/(L-K)))*(Jm+Jp) by ring,
    he] at h'
  linarith only [h']

/-- A budget strictly below the combined edge margin contradicts the two
resection inequalities. -/
theorem excludes_budget {d κ L K E c Jm Jp : ℝ}
    (hd : 0 < d) (hκ : 0 < κ) (hLK : K < L) (hE : 0 ≤ E)
    (hbudget : E ≤ c*d^2) (hcoef : c*(Jm+Jp-2*κ*d) < 4*(L-K)*κ)
    (hl : κ*d^2 ≤ (d*(E/(L-K))/(2*d+E/(L-K)))*Jm)
    (hr : κ*d^2 ≤ (d*(E/(L-K))/(2*d+E/(L-K)))*Jp) : False := by
  have h := combined_edge_margin hd hLK hE hl hr
  have hD := sub_pos.mpr hLK
  have hp : 0 < 4*(L-K)*κ*d^2 := by positivity
  have hden : 0 < Jm+Jp-2*κ*d := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hE (le_of_not_gt hn)
    linarith only [this, hp, h]
  have hm := mul_le_mul_of_nonneg_right hbudget hden.le
  have hlt := mul_lt_mul_of_pos_right hcoef (pow_pos hd 2)
  linarith only [h,hm,hlt]

/-- A quadratic budget for the Euclidean excess is exactly a cubic budget
for the squared facing separation. -/
theorem squared_budget {d L c G B : ℝ} (hd : 0 < d) (hL : 0 ≤ L) (hc : 0 ≤ c) :
    max 0 (Real.sqrt (G^2+B^2)-2*L*d) ≤ c*d^2 ↔
      G^2+B^2-4*L^2*d^2 ≤ 4*L*c*d^3+c^2*d^4 := by
  rw [max_le_iff]
  have hc' : 0 ≤ c*d^2 := mul_nonneg hc (sq_nonneg d)
  have h : 0 ≤ 2*L*d+c*d^2 := by positivity
  have hh := Real.sqrt_le_left (x:=G^2+B^2) h
  rw [and_iff_right hc']
  constructor
  · intro hE
    have hS := hh.mp (by linarith only [hE])
    linarith only [hS, show (2*L*d+c*d^2)^2 =
      4*L^2*d^2+4*L*c*d^3+c^2*d^4 by ring]
  · intro hS
    have hE := hh.mpr (by
      linarith only [hS, show (2*L*d+c*d^2)^2 =
        4*L^2*d^2+4*L*c*d^3+c^2*d^4 by ring])
    linarith only [hE]

/-- At the critical first-order distance, the signed quadratic change in the
facing normal displacement decides whether it meets the budget. -/
theorem critical_jet_budget {L c a p b q : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hspeed : a^2+p^2 = L^2) (hmargin : a*b+p*q < L*c)
    {r v : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      max 0 (Real.sqrt ((2*d*a+d^2*(b+r d))^2+(2*d*p+d^2*(q+v d))^2)-2*L*d) ≤
        c*d^2 := by
  have hb : Tendsto (fun d => b+r d) (𝓝[>] 0) (𝓝 b) := by
    simpa using (tendsto_const_nhds (x:=b)).add hr
  have hq : Tendsto (fun d => q+v d) (𝓝[>] 0) (𝓝 q) := by
    simpa using (tendsto_const_nhds (x:=q)).add hv
  have hId : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun d => 4*(a*(b+r d)+p*(q+v d))+
      d*((b+r d)^2+(q+v d)^2)) (𝓝[>] 0) (𝓝 (4*(a*b+p*q))) := by
    simpa using (((hb.const_mul a).add (hq.const_mul p)).const_mul 4).add
      (hId.mul ((hb.pow 2).add (hq.pow 2)))
  have hm := hlim.eventually_lt_const (show 4*(a*b+p*q) < 4*L*c by linarith)
  filter_upwards [hm,self_mem_nhdsWithin] with d h hd
  have hd' : 0 < d := hd
  apply (squared_budget hd' hL hc).mpr
  have hmul := mul_le_mul_of_nonneg_left h.le (show 0 ≤ d^3 by positivity)
  have hid : (2*d*a+d^2*(b+r d))^2+(2*d*p+d^2*(q+v d))^2-4*L^2*d^2 =
      d^3*(4*(a*(b+r d)+p*(q+v d))+d*((b+r d)^2+(q+v d)^2)) := by
    rw [← hspeed]
    ring
  rw [hid]
  nlinarith only [hmul,mul_nonneg (sq_nonneg c) (show 0 ≤ d^4 by positivity)]

/-- The local profile control has the same asymmetric gain and ordered upper
coordinates. Its defining inequalities supply no small excess. -/
theorem patch_asymmetric {R g s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (t*SprayIntervalObstruction.upper R g (-s) 0 (4*R*(-s))+
      s*SprayIntervalObstruction.upper R g t 0 (4*R*t))/(s+t) -
        SprayIntervalObstruction.upper R g 0 0 0 = R^2*s*t ∧
    4*R*t-4*R*(-s)=4*R*(s+t) := by
  refine ⟨?_,by ring⟩
  unfold SprayIntervalObstruction.upper
  field_simp [(add_pos hs ht).ne']
  ring

end
end KKM.SprayFacingEndpoints

#print axioms KKM.SprayFacingEndpoints.asymmetric_gain
#print axioms KKM.SprayFacingEndpoints.fixed_order
#print axioms KKM.SprayFacingEndpoints.auxiliary_separation
#print axioms KKM.SprayFacingEndpoints.combined_edge_margin
#print axioms KKM.SprayFacingEndpoints.squared_budget
#print axioms KKM.SprayFacingEndpoints.patch_asymmetric

#print axioms KKM.SprayFacingEndpoints.critical_jet_budget

#print axioms KKM.SprayFacingEndpoints.excludes_budget
