import SprayPairSelection

/-! Returning finite recipes along the two generator edges gives additional
price witnesses while keeping the same ratio rule. -/

open scoped unitInterval

namespace KKM.SprayEdgePrices

open SprayTreeCubic (Plane dot)
open SprayAuxiliaryIntervals (chord)
open SpraySiblingResponse (Recipe Valid root)

noncomputable section

/-- In a fixed projected line, adding the square of the line parameter
times the bend makes the normal join affine. -/
theorem line_shear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (u e : E)
    (hP : ∀ k : ℝ, P (k • e) = k^2 • P e)
    (a b t : ℝ) (z w : Plane) :
    let c := (1-t)*a+t*b
    let j := chord P (u+a • e,z) (u+b • e,w) t
    j.1=u+c • e ∧
      j.2+c^2 • P e = (1-t) • (z+a^2 • P e)+t • (w+b^2 • P e) := by
  dsimp only
  constructor
  · change (1-t) • (u+a • e)+t • (u+b • e)=_
    module
  · change (1-t) • z+t • w+(t*(1-t)) • P ((u+b • e)-(u+a • e)) +
      ((1-t)*a+t*b)^2 • P e = _
    rw [show (u+b • e)-(u+a • e) = (b-a) • e by module,hP]
    module

/-- Append one allowed edge join. The leaf set and joining rule are
preserved, and the normal coordinate obeys the sheared interpolation. -/
theorem append_edge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (u e : E)
    (hP : ∀ k : ℝ, P (k • e) = k^2 • P e)
    (allows : (E × Plane) → (E × Plane) → Prop) (S : Set (E × Plane))
    {T A : Recipe E Plane}
    (hT : Valid P allows S T) (hA : Valid P allows S A)
    (hjoin : allows (root P T) (root P A)) {a b : ℝ}
    (ha : (root P T).1=u+a • e) (hb : (root P A).1=u+b • e) (t : I) :
    let c := (1-(t:ℝ))*a+(t:ℝ)*b
    ∃ U, Valid P allows S U ∧ (root P U).1=u+c • e ∧
      (root P U).2+c^2 • P e =
        (1-(t:ℝ)) • ((root P T).2+a^2 • P e)+(t:ℝ) • ((root P A).2+b^2 • P e) := by
  have hp : root P (.join t T A) =
      chord P (u+a • e,(root P T).2) (u+b • e,(root P A).2) t := by
    change chord P (root P T) (root P A) t = _
    congr 1
    · exact Prod.ext ha rfl
    · exact Prod.ext hb rfl
  exact ⟨.join t T A,⟨hT,hA,hjoin⟩,by rw [hp]; exact (line_shear P u e hP a b t _ _).1,
    by rw [hp]; exact (line_shear P u e hP a b t _ _).2⟩

theorem return_fraction {d r : ℝ} (hd : 0 < d) (hr : d < r) :
    let t := 2*d/(r+d)
    0 ≤ t ∧ t ≤ 1 ∧ (1-t)*(-d)+t*r=d ∧ (1-t)*d+t*(-r)= -d := by
  have h : 0 < r+d := by linarith only [hd,hr]
  refine ⟨div_nonneg (by positivity) h.le,(div_le_one h).mpr (by linarith only [hr]),?_,?_⟩
  all_goals dsimp only; field_simp [h.ne']; ring

/-- The exchanged pair consists of two actual finite trees, each with
one appended edge join. The original leaf set and rule apply to both. -/
theorem exchange_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (u e : E) (hP : ∀ k : ℝ, P (k • e) = k^2 • P e)
    (allows : (E × Plane) → (E × Plane) → Prop) (S : Set (E × Plane))
    {d rm rp : ℝ} (hd : 0 < d) (hrm : d < rm) (hrp : d < rp)
    {Tm Tp Am Ap : Recipe E Plane}
    (hm : Valid P allows S Tm) (hp : Valid P allows S Tp)
    (hAm : Valid P allows S Am) (hAp : Valid P allows S Ap)
    (hjm : allows (root P Tp) (root P Am)) (hjp : allows (root P Tm) (root P Ap))
    (hpm : (root P Tm).1 = u+(-d) • e) (hpp : (root P Tp).1 = u+d • e)
    (ham : (root P Am).1 = u+(-rm) • e) (hap : (root P Ap).1 = u+rp • e) :
    let Zm := (root P Tm).2+d^2 • P e
    let Zp := (root P Tp).2+d^2 • P e
    let Vm := (1/(rm+d)) • (Zp-((root P Am).2+rm^2 • P e))
    let Vp := (1/(rp+d)) • (((root P Ap).2+rp^2 • P e)-Zm)
    ∃ Um Up, Valid P allows S Um ∧ Valid P allows S Up ∧
      (root P Um).1 = u+(-d) • e ∧ (root P Up).1 = u+d • e ∧
      (root P Um).2 = (root P Tp).2-(2*d) • Vm ∧
      (root P Up).2 = (root P Tm).2+(2*d) • Vp := by
  dsimp only
  obtain ⟨hm₀,hm₁,_,hxm⟩ := return_fraction hd hrm
  obtain ⟨hp₀,hp₁,hxp,_⟩ := return_fraction hd hrp
  let tm : I := ⟨2*d/(rm+d),hm₀,hm₁⟩
  let tp : I := ⟨2*d/(rp+d),hp₀,hp₁⟩
  obtain ⟨Um,hUm,hxm',hZm⟩ := append_edge P u e hP allows S hp hAm hjm hpp ham tm
  obtain ⟨Up,hUp,hxp',hZp⟩ := append_edge P u e hP allows S hm hAp hjp hpm hap tp
  change (root P Um).1 = u+((1-2*d/(rm+d))*d+(2*d/(rm+d))*(-rm)) • e at hxm'
  change (root P Up).1 = u+((1-2*d/(rp+d))*(-d)+(2*d/(rp+d))*rp) • e at hxp'
  rw [hxm] at hxm'
  rw [hxp] at hxp'
  dsimp [tm] at hZm
  dsimp [tp] at hZp
  rw [hxm,neg_sq,neg_sq] at hZm
  rw [hxp,neg_sq] at hZp
  refine ⟨Um,Up,hUm,hUp,hxm',hxp',?_,?_⟩
  · have h := congrArg (fun z : Plane => z-d^2 • P e) hZm
    dsimp only at h
    rw [add_sub_cancel_right] at h
    rw [h]
    module
  · have h := congrArg (fun z : Plane => z-d^2 • P e) hZp
    dsimp only at h
    rw [add_sub_cancel_right] at h
    rw [h]
    module

/-- At the two pinned projections the common shear cancels from the
difference and from the mean deficit. Swapping along the two edges
reverses the input signed displacement exactly. -/
theorem cross_statistics (d Hm Hp : ℝ) (n zm zp Vm Vp : Plane) :
    let wm := zp-(2*d) • Vm
    let wp := zm+(2*d) • Vp
    let η := (Hm+Hp-zm.2-zp.2)/2
    let ξ := dot n (zp-zm)
    ((Hm+Hp-wm.2-wp.2)/2 = η+d*(Vm.2-Vp.2)) ∧
      dot n (wp-wm) = -ξ+2*d*dot n (Vp+Vm) := by
  dsimp only
  constructor
  · change (Hm+Hp-(zp.2-2*d*Vm.2)-(zm.2+2*d*Vp.2))/2 = _
    ring
  · change n.1*((zm.1+2*d*Vp.1)-(zp.1-2*d*Vm.1))+
      n.2*((zm.2+2*d*Vp.2)-(zp.2-2*d*Vm.2)) =
        -(n.1*(zp.1-zm.1)+n.2*(zp.2-zm.2))+2*d*(n.1*(Vp.1+Vm.1)+n.2*(Vp.2+Vm.2))
    ring

/-- The average of the original pair and its exchanged pair pays only
half the scalar cost of exchanging the two recipes. -/
theorem averaged_price {d L K μ η p ξ A Δ : ℝ}
    (hd : 0 < d) (hμ : 0 ≤ μ) (hη : η ≤ p) (hA : A ≤ 2*K)
    (hprice : μ*Δ < 4*(L-K)) :
    (ξ+μ*(η-p)+(-ξ+2*d*A+μ*(η+d*Δ-p)))/2 < 2*L*d := by
  have hcost := mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hη)
  have hh := mul_lt_mul_of_pos_right hprice hd
  have ha := mul_le_mul_of_nonneg_left hA hd.le
  nlinarith only [hcost,hh,ha]

/-- At a specified budget, a vertical mixture has an exact signed score.
This provides a two-trial-pair test with explicit exchanged donors. -/
theorem mixture_at_budget {d η p Δ ξ A : ℝ} (hd : 0 < d) (hΔ : 0 < Δ)
    (hη : η ≤ p) (hp : p ≤ η+d*Δ) :
    let t := (p-η)/(d*Δ)
    0 ≤ t ∧ t ≤ 1 ∧
      (1-t)*η+t*(η+d*Δ)=p ∧
      (1-t)*ξ+t*(-ξ+2*d*A)=ξ-2*t*(ξ-d*A) := by
  dsimp only
  have h := mul_pos hd hΔ
  refine ⟨div_nonneg (sub_nonneg.mpr hη) h.le,(div_le_one h).mpr (by linarith only [hp]),?_,by ring⟩
  field_simp [hd.ne',hΔ.ne']
  ring

/-- A positive width at the central upper fiber yields witnesses up to
a positive multiple of 1/d. The scalar transport cost is linear in d. -/
theorem separated_seed_price {d w C D c μ ξ η p : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hμ : 0 ≤ μ)
    (hξ : ξ ≤ -w+C*d) (hη : η ≤ D*d) (hprice : μ*d ≤ c)
    (hroom : C*d+c*D < w) :
    ξ+μ*(η-p) < 0 := by
  have a := mul_le_mul_of_nonneg_left (show η-p ≤ D*d by linarith only [hp,hη]) hμ
  have b := mul_le_mul_of_nonneg_right hprice hD
  nlinarith only [a,b,hξ,hroom]

/-- When the covered price interval reaches M, failure of selection
requires a signed gap above the reference budget proportional to M. -/
theorem reference_gap_from_prices {C : Set Plane} (hC : Convex ℝ C)
    {p q M : ℝ} {ref : Plane} (href : ref ∈ C) (hrefp : ref.1 < p)
    (hmin : ∀ z ∈ C, z.1 ≤ p → q ≤ z.2)
    (hcover : ∀ μ : ℝ, 0 ≤ μ → μ ≤ M →
      ∃ z ∈ C, z.2+μ*(z.1-p)<q) :
    q+M*(p-ref.1)<ref.2 := by
  obtain ⟨μ,hμ,hM,hs⟩ := SprayPairSelection.budget_support hC href hrefp hmin
  have hM' : M < μ := by
    by_contra hn
    obtain ⟨z,hz,hh⟩ := hcover μ hμ (le_of_not_gt hn)
    exact (not_lt_of_ge (hs z hz)) hh
  have h := (lt_div_iff₀ (sub_pos.mpr hrefp)).mp (hM'.trans_le hM)
  linarith only [h]

/-- The local join-closed control can fail a price of order 1/d, even
allowing arbitrary lifts from its full fibers. -/
theorem patch_intermediate_price {d R α xp xm ep em : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hα : α < R^2)
    (hxp : (xp-4*R*d)^2 ≤ ep) (hxm : (xm+4*R*d)^2 ≤ em) :
    6*R*d < xp-xm+(1/(R*d))*((ep+em)/2-α*d^2) := by
  have h := mul_pos hR hd
  have hp : (R*d)^2 ≤ ep+2*R*d*(xp-4*R*d)+2*(R*d)^2 := by
    nlinarith only [hxp,sq_nonneg (xp-4*R*d+R*d)]
  have hm : (R*d)^2 ≤ em-2*R*d*(xm+4*R*d)+2*(R*d)^2 := by
    nlinarith only [hxm,sq_nonneg (xm+4*R*d-R*d)]
  have hh := mul_lt_mul_of_pos_right hα (sq_pos_of_pos hd)
  apply lt_of_mul_lt_mul_left _ h.le
  have he : (R*d)*(1/(R*d))=1 := by rw [mul_comm,div_mul_cancel₀ _ h.ne']
  rw [mul_add,show (R*d)*(1/(R*d)*((ep+em)/2-α*d^2)) =
    ((R*d)*(1/(R*d)))*((ep+em)/2-α*d^2) by ring,he,one_mul]
  nlinarith only [hp,hm,hh]

/-- At the second projection of four ordered seeds, every affine tree
reduces to the seed there and the two chords from the far endpoint. -/
theorem four_seed_slice {F : Type*} [AddCommGroup F] [Module ℝ F]
    (edge seed other far : F) {a b c w₀ w₁ w₂ w₃ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hsum : w₀+w₁+w₂+w₃=1) (hbal : a*w₀=b*w₂+c*w₃) :
    let k := 1+b/a
    let l := 1+c/a
    let cross := (1/k) • ((b/a) • edge+other)
    let ref := (1/l) • ((c/a) • edge+far)
    let m := w₂*k
    let n := w₃*l
    0 ≤ m ∧ 0 ≤ n ∧ w₁+m+n=1 ∧
      w₀ • edge+w₁ • seed+w₂ • other+w₃ • far =
        w₁ • seed+m • cross+n • ref := by
  dsimp only
  have hk : 0 < 1+b/a := by positivity
  have hl : 0 < 1+c/a := by positivity
  have hw : w₀=w₂*(b/a)+w₃*(c/a) := by
    field_simp
    linarith only [hbal]
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [hw] at hsum
    linarith only [hsum]
  · rw [smul_smul,smul_smul,
      show w₂*(1+b/a)*(1/(1+b/a))=w₂ by field_simp,
      show w₃*(1+c/a)*(1/(1+c/a))=w₃ by field_simp,hw]
    module

/-- The two cross returns each cost linearly in the separation when the
contact slope is strictly between the edge slopes. -/
theorem cross_return_individual_loss {d H p lo hi Ym Yp Vm Vp γ : ℝ}
    (hd : 0 < d)
    (hlo : lo+2*γ ≤ p) (hhi : p+2*γ ≤ hi)
    (hml : H-p*d ≤ Ym) (hpl : H+p*d ≤ Yp)
    (hmu : Ym ≤ H-lo*d) (hpu : Yp ≤ H+hi*d)
    (hm : hi-γ/2 ≤ Vm) (hp : Vp ≤ lo+γ/2) :
    γ*d ≤ Ym-(Yp-2*d*Vm) ∧ γ*d ≤ Yp-(Ym+2*d*Vp) := by
  have h₁ := mul_le_mul_of_nonneg_right hlo hd.le
  have h₂ := mul_le_mul_of_nonneg_right hhi hd.le
  have h₃ := mul_le_mul_of_nonneg_right hm hd.le
  have h₄ := mul_le_mul_of_nonneg_right hp hd.le
  constructor <;> nlinarith only [h₁,h₂,h₃,h₄,hml,hpl,hmu,hpu]

/-- A quadratic deficit budget bounds the total cross-return and
reference weights, independently of the depth of the appended trees. -/
theorem collinear_budget_weights {d α γ g m n η : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hg : 0 < g)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hcost : γ*d*m+g*n ≤ η)
    (hbudget : η ≤ 2*α*d^2) :
    m ≤ (2*α/γ)*d ∧ n ≤ (2*α/g)*d^2 := by
  have hm' : γ*d*m ≤ 2*α*d^2 :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ g*n)).trans (hcost.trans hbudget)
  have hn' : g*n ≤ 2*α*d^2 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ γ*d*m)).trans (hcost.trans hbudget)
  constructor
  · have hi : γ*d*((2*α/γ)*d)=2*α*d^2 := by field_simp; ring
    exact (mul_le_mul_left (mul_pos hγ hd)).mp (by rw [hi]; exact hm')
  · have hi : g*((2*α/g)*d^2)=2*α*d^2 := by field_simp
    exact (mul_le_mul_left hg).mp (by rw [hi]; exact hn')

/-- Moving the two outputs using cross-return and reference weights
can remove at most a quadratic term plus a small relative part of the excess. -/
theorem collinear_pair_retains_excess {F : Type*} [NormedAddCommGroup F]
    {zm zp ym yp : F} {d L K M C G E am ap bm bp : ℝ}
    (hd : 0 ≤ d) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hD : ‖zp-zm‖=2*L*d+E)
    (ha : am+ap ≤ C*d) (hb : bm+bp ≤ G*d^2)
    (hm : ‖ym-zm‖ ≤ am*(‖zp-zm‖+2*K*d)+bm*M)
    (hp : ‖yp-zp‖ ≤ ap*(‖zp-zm‖+2*K*d)+bp*M) :
    (1-C*d)*E-(2*C*(L+K)+G*M)*d^2 ≤ ‖yp-ym‖-2*L*d := by
  have hnorm : ‖zp-zm‖ ≤ ‖yp-ym‖+‖ym-zm‖+‖yp-zp‖ := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub zp yp zm
    have h₂ := norm_sub_le_norm_sub_add_norm_sub yp ym zm
    rw [norm_sub_rev zp yp] at h₁
    linarith only [h₁,h₂]
  have h₁ := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ ‖zp-zm‖+2*K*d)
  have h₂ := mul_le_mul_of_nonneg_right hb hM
  rw [hD] at hnorm h₁ hm hp
  nlinarith only [hnorm,h₁,h₂,hm,hp]

/-- Mixing the two seeds with their cross returns at the same fraction
gives a direct bound on the actual normal length. -/
theorem cross_mix_length {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N Vm Vp : F) {d L K θ : ℝ} (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hhalf : θ ≤ 1/2)
    (hm : ‖Vm‖ ≤ K) (hp : ‖Vp‖ ≤ K) (hN : 2*L*d ≤ ‖N‖) :
    ‖(1-2*θ) • N+(2*θ*d) • (Vm+Vp)‖ ≤ ‖N‖-4*(L-K)*θ*d := by
  calc
    _ ≤ ‖(1-2*θ) • N‖+‖(2*θ*d) • (Vm+Vp)‖ := norm_add_le _ _
    _ = (1-2*θ)*‖N‖+(2*θ*d)*‖Vm+Vp‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1-2*θ), abs_of_nonneg (by positivity : 0 ≤ 2*θ*d)]
    _ ≤ _ := by
      have h₁ : ‖Vm+Vp‖ ≤ 2*K := (norm_add_le _ _).trans (by linarith only [hm,hp])
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*θ*d),
        mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 2*θ)]

end
end KKM.SprayEdgePrices

#print axioms KKM.SprayEdgePrices.line_shear
#print axioms KKM.SprayEdgePrices.append_edge
#print axioms KKM.SprayEdgePrices.return_fraction
#print axioms KKM.SprayEdgePrices.cross_statistics
#print axioms KKM.SprayEdgePrices.averaged_price
#print axioms KKM.SprayEdgePrices.mixture_at_budget
#print axioms KKM.SprayEdgePrices.patch_intermediate_price

#print axioms KKM.SprayEdgePrices.exchange_finite
#print axioms KKM.SprayEdgePrices.separated_seed_price

#print axioms KKM.SprayEdgePrices.reference_gap_from_prices

#print axioms KKM.SprayEdgePrices.four_seed_slice
#print axioms KKM.SprayEdgePrices.cross_return_individual_loss
#print axioms KKM.SprayEdgePrices.collinear_budget_weights
#print axioms KKM.SprayEdgePrices.collinear_pair_retains_excess
#print axioms KKM.SprayEdgePrices.cross_mix_length
