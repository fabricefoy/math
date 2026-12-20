import SprayTreeCubic

/-! At a common scalar deficit budget, a signed projection suffices to
compare the two normal displacements. -/

namespace KKM.SprayPairSelection

open Set
open scoped unitInterval
open SprayTreeCubic (Plane)

noncomputable section

/-- The scalar difference differs from its value on the exact upper lifts
by at most the sum of the two nonnegative deficits. -/
theorem strip_bound {ep em p : ℝ} (hp : 0 ≤ ep) (hm : 0 ≤ em)
    (hbudget : (ep+em)/2 ≤ p) : |em-ep| ≤ 2*p := by
  apply abs_le.mpr
  constructor <;> linarith only [hp,hm,hbudget]

/-- Reaching an auxiliary difference of zero inside the scalar strip gives
an admissible pair. A sign change among feasible pairs would reach zero
by their vertical interpolation. -/
theorem same_sign_on_strip {C : Set Plane} (hC : Convex ℝ C)
    {r : ℝ}
    (hstrip : ∀ z ∈ C, |z.2| < r)
    (hOutside : ∀ z ∈ C, r < Real.sqrt (z.1^2+z.2^2))
    {p q : Plane} (hp : p ∈ C) (hq : q ∈ C) (hp' : 0 < p.1) : 0 < q.1 := by
  by_contra h
  have hq' : q.1 ≤ 0 := le_of_not_gt h
  have hd : 0 < p.1-q.1 := sub_pos.mpr (hq'.trans_lt hp')
  let a := -q.1/(p.1-q.1)
  let b := p.1/(p.1-q.1)
  have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hq') hd.le
  have hb : 0 ≤ b := div_nonneg hp'.le hd.le
  have hab : a+b=1 := by
    dsimp [a,b]
    field_simp [hd.ne']
    ring
  let z : Plane := a • p+b • q
  have hz : z ∈ C := hC hp hq ha hb hab
  have hz₀ : z.1 = 0 := by
    change (-q.1/(p.1-q.1))*p.1+(p.1/(p.1-q.1))*q.1=0
    field_simp [hd.ne']
    ring
  have hout := hOutside z hz
  rw [hz₀,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq_eq_abs] at hout
  exact (not_lt_of_ge (hstrip z hz).le) hout

/-- Enlarge just the oriented auxiliary component to reach the tangent
line. Its perpendicular error is then determined by the scalar strip. -/
theorem tangent_strip_budget {d L a b s x y δ D : ℝ}
    (hd : 0 < d) (hL : 0 < L) (ha : 0 ≤ a) (hs : 0 < s)
    (hn : s^2+b^2=1) (hx : 0 ≤ x) (hy : y=2*L*d*b+δ)
    (hδ : |δ| ≤ D*d^2) (hbound : s*x+b*y ≤ 2*L*d+a*d^2) :
    max 0 (Real.sqrt (x^2+y^2)-2*L*d) ≤
      a*d^2 + ((a+D)^2/(4*L*s^2))*d^3 := by
  have hD : 0 ≤ D := by
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hδ) (sq_pos_of_pos hd)
  have hB : |b| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith only [hn,sq_nonneg s]
  let X := 2*L*d*s+(a*d^2-b*δ)/s
  have hX : s*X+b*y=2*L*d+a*d^2 := by
    have hdiv : s*((a*d^2-b*δ)/s)=a*d^2-b*δ := by
      rw [mul_comm,div_mul_cancel₀ _ hs.ne']
    dsimp only [X]
    rw [hy,mul_add,hdiv]
    linear_combination 2*L*d*hn
  have hxX : x ≤ X := le_of_mul_le_mul_left (by linarith only [hX,hbound]) hs
  have hr : s*y-b*X=(δ-b*a*d^2)/s := by
    apply (eq_div_iff hs.ne').mpr
    have h := congrArg (b*·) hX
    rw [hy] at h ⊢
    dsimp only at h
    linear_combination -h + (2*L*d*b+δ)*hn
  have hR : |δ-b*a*d^2| ≤ (a+D)*d^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (sq_nonneg d)]
    have h := mul_le_mul_of_nonneg_right hB (mul_nonneg ha (sq_nonneg d))
    nlinarith only [h,hδ]
  have hperp : |s*y-b*X| ≤ (a+D)*d^2/s := by
    rw [hr,abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right hR hs.le
  have hperp' := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hperp)).mpr hperp
  rw [sq_abs] at hperp'
  have heq : X^2+y^2 = (s*X+b*y)^2+(s*y-b*X)^2 := by
    linear_combination -(X^2+y^2)*hn
  have hxx := (sq_le_sq₀ hx (hx.trans hxX)).mpr hxX
  let c := (a+D)^2/(4*L*s^2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcap : 0 ≤ 2*L*d+a*d^2+c*d^3 := by positivity
  have hq : ((a+D)*d^2/s)^2 = 4*L*c*d^4 := by
    dsimp [c]
    field_simp
    ring
  have hsum : x^2+y^2 ≤ (2*L*d+a*d^2+c*d^3)^2 := by
    rw [hq] at hperp'
    -- Compare the tangent point with the original point and square the budget.
    have hN : x^2+y^2 ≤ (2*L*d+a*d^2)^2+(s*y-b*X)^2 := by
      rw [← hX,← heq]
      linarith only [hxx]
    have hprod := mul_nonneg (mul_nonneg ha hc) (pow_nonneg hd.le 5)
    nlinarith only [hN,hperp',hprod,sq_nonneg (c*d^3)]
  have hlen := (Real.sqrt_le_left hcap).mpr hsum
  change _ ≤ a*d^2+c*d^3
  exact max_le (by positivity) (by linarith only [hlen])


/-- On the incompatible side of the ratio bound the actual perpendicular
component is of order d², even with no transverse hypothesis on the pair. -/
theorem transverse_on_shell {d L a b s x y δ D : ℝ}
    (hd : 0 < d) (hL : 0 < L) (ha : 0 ≤ a) (hs : 0 < s)
    (hn : s^2+b^2=1) (hx : 0 ≤ x) (hy : y=2*L*d*b+δ)
    (hδ : |δ| ≤ D*d^2) (hstrip : |y| ≤ 2*L*d)
    (hbound : s*x+b*y ≤ 2*L*d+a*d^2)
    (hshell : (2*L*d)^2 ≤ x^2+y^2) :
    |s*y-b*x| ≤ (D+(a+2*D)/s)*d^2 := by
  let R := 2*L*d
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : |b| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith only [hn,sq_nonneg s]
  have hs₁ : s ≤ 1 := by
    apply (sq_le_sq₀ hs.le (by norm_num)).mp
    nlinarith only [hn,sq_nonneg b]
  have hD : 0 ≤ D :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hδ) (sq_pos_of_pos hd)
  change y=R*b+δ at hy
  change |y| ≤ R at hstrip
  change s*x+b*y ≤ R+a*d^2 at hbound
  change R^2 ≤ x^2+y^2 at hshell
  have hBd : |b*δ| ≤ D*d^2 := by
    rw [abs_mul]
    exact (by simpa using mul_le_mul_of_nonneg_right hB (abs_nonneg δ) :
      |b| * |δ| ≤ |δ|).trans hδ
  have hhi : (x-R*s)*s ≤ (a+D)*d^2 := by
    have h := congrArg (R*·) hn
    rw [hy] at hbound
    dsimp only at h
    nlinarith only [h,hbound,neg_abs_le (b*δ),hBd]
  have hlo : (R*s-x)*s ≤ 2*D*d^2 := by
    by_cases hxx : x ≤ R*s
    · have hsum : |y+R*b| ≤ 2*R := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_pos hR]
        linarith only [hstrip,mul_le_mul_of_nonneg_left hB hR.le]
      have hy' : y^2-(R*b)^2 ≤ D*d^2*(2*R) := by
        rw [show y^2-(R*b)^2 = δ*(y+R*b) by rw [hy]; ring]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul hδ hsum (abs_nonneg _) ((abs_nonneg _).trans hδ)
      have he := congrArg (R^2*·) hn
      dsimp only at he
      have nonneg := mul_nonneg (sub_nonneg.mpr hxx) hx
      apply le_of_mul_le_mul_right _ hR
      nlinarith only [he,hy',hshell,nonneg]
    · have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hxx)) hs.le
      exact hh.trans (by positivity)
  have hX : |x-R*s| ≤ ((a+2*D)/s)*d^2 := by
    have h := mul_nonneg hD (sq_nonneg d)
    have h' := mul_nonneg ha (sq_nonneg d)
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_right _ hs
      have he := div_mul_cancel₀ (a+2*D) hs.ne'
      nlinarith only [hlo,h',congrArg (fun t : ℝ => t*d^2) he]
    · apply le_of_mul_le_mul_right _ hs
      have he := div_mul_cancel₀ (a+2*D) hs.ne'
      nlinarith only [hhi,h,congrArg (fun t : ℝ => t*d^2) he]
  rw [show s*y-b*x = s*δ-b*(x-R*s) by rw [hy]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hs]
  have hδ' : s*|δ| ≤ |δ| := by
    simpa using mul_le_mul_of_nonneg_right hs₁ (abs_nonneg δ)
  have hX' : |b| * |x-R*s| ≤ |x-R*s| := by
    simpa using mul_le_mul_of_nonneg_right hB (abs_nonneg (x-R*s))
  linarith only [hδ,hX,hδ',hX']

/-- The pair obtained by transporting a common seed to both projections
gives witnesses for a nonzero interval of prices. -/
theorem low_price_witness {d K L μ eta B q p : ℝ} (hd : 0 < d)
    (hLK : K < L) (hμ : 0 ≤ μ) (hB : B ≤ 2*K*d) (heta : eta ≤ (2*K+1)*d)
    (hp : 0 ≤ p) (hq : 2*L*d ≤ q) (hprice : μ*(2*K+1) ≤ L-K) :
    B+μ*(eta-p)<q := by
  have h₁ := mul_le_mul_of_nonneg_left (show eta-p ≤ (2*K+1)*d by linarith only [hp,heta]) hμ
  have h₂ := mul_le_mul_of_nonneg_right hprice hd.le
  have hh := mul_pos (sub_pos.mpr hLK) hd
  linarith only [h₁,h₂,hh,hB,hq]

/-- The convex set records (mean deficit, signed displacement). A strict
reference point below the deficit budget provides a finite common multiplier. -/
theorem budget_support {C : Set Plane} (hC : Convex ℝ C) {p q : ℝ}
    {ref : Plane} (href : ref ∈ C) (hrefp : ref.1 < p)
    (hmin : ∀ z ∈ C, z.1 ≤ p → q ≤ z.2) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ (ref.2-q)/(p-ref.1) ∧
      ∀ z ∈ C, q ≤ z.2+μ*(z.1-p) := by
  let S : Set ℝ := {v | ∃ z ∈ C, z.1 < p ∧ v=(z.2-q)/(p-z.1)}
  have hrefS : (ref.2-q)/(p-ref.1) ∈ S := ⟨ref,href,hrefp,rfl⟩
  have hSn : S.Nonempty := ⟨_,hrefS⟩
  have hS₀ : ∀ v ∈ S, 0 ≤ v := by
    intro v hv
    obtain ⟨z,hz,hl,he⟩ := hv
    rw [he]
    exact div_nonneg (sub_nonneg.mpr (hmin z hz hl.le)) (sub_nonneg.mpr hl.le)
  have hS : BddBelow S := ⟨0, fun _ hz => hS₀ _ hz⟩
  refine ⟨sInf S,le_csInf hSn hS₀,csInf_le hS hrefS,?_⟩
  intro z hz
  rcases lt_trichotomy z.1 p with hl|he|hr
  · have h := (le_div_iff₀ (sub_pos.mpr hl)).mp (csInf_le hS
        (show (z.2-q)/(p-z.1) ∈ S from ⟨z,hz,hl,rfl⟩))
    linarith only [h]
  · simpa [he] using hmin z hz he.le
  · have hlow : (q-z.2)/(z.1-p) ≤ sInf S := by
      apply le_csInf hSn
      intro v hv
      obtain ⟨w,hw,hl,he⟩ := hv
      rw [he]
      have hd : 0 < z.1-w.1 := sub_pos.mpr (hl.trans hr)
      let a := (z.1-p)/(z.1-w.1)
      let b := (p-w.1)/(z.1-w.1)
      have ha : 0 ≤ a := div_nonneg (sub_pos.mpr hr).le hd.le
      have hb : 0 ≤ b := div_nonneg (sub_pos.mpr hl).le hd.le
      have hab : a+b=1 := by
        dsimp [a,b]
        field_simp [hd.ne']
      have hproj : (a • w+b • z).1=p := by
        change a*w.1+b*z.1=p
        dsimp [a,b]
        field_simp [hd.ne']
        ring
      have hc := hmin _ (hC hw hz ha hb hab) hproj.le
      change q ≤ a*w.2+b*z.2 at hc
      have hcross : (q-z.2)*(p-w.1) ≤ (w.2-q)*(z.1-p) := by
        have H := mul_le_mul_of_nonneg_right hc hd.le
        have Hw : a*w.2*(z.1-w.1) = (z.1-p)*w.2 := by
          dsimp [a]
          field_simp [hd.ne']
        have Hz : b*z.2*(z.1-w.1) = (p-w.1)*z.2 := by
          dsimp [b]
          field_simp [hd.ne']
        rw [add_mul,Hw,Hz] at H
        linarith only [H]
      apply (div_le_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr hl)).mpr
      linarith only [hcross]
    have h := (div_le_iff₀ (sub_pos.mpr hr)).mp hlow
    linarith only [h]

/-- Strict price tests imply one feasible pair, even when the witnesses
depend on the price. The converse uses that one pair at every price. -/
theorem budget_selection {C : Set Plane} (hC : Convex ℝ C) {p q : ℝ}
    {ref : Plane} (href : ref ∈ C) (hrefp : ref.1 < p) :
    (∃ z ∈ C, z.1 ≤ p ∧ z.2 < q) ↔
    (∀ μ : ℝ, 0 ≤ μ → ∃ z ∈ C, z.2+μ*(z.1-p) < q) := by
  constructor
  · rintro ⟨z,hz,hz₁,hz₂⟩ μ hμ
    exact ⟨z,hz,by linarith only [hz₂,mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hz₁)]⟩
  · intro h
    by_contra hn
    have hlo : ∀ z ∈ C, z.1 ≤ p → q ≤ z.2 := by
      intro z hz hp
      exact le_of_not_gt fun hh => hn ⟨z,hz,hp,hh⟩
    obtain ⟨μ,hμ,_,hlo'⟩ := budget_support hC href hrefp hlo
    obtain ⟨z,hz,hlt⟩ := h μ hμ
    exact (not_lt_of_ge (hlo' z hz)) hlt


/-- At prices beyond the reference cap the same low-deficit pair is
automatically a witness. -/
theorem bounded_price_selection {C : Set Plane} (hC : Convex ℝ C) {p q : ℝ}
    {ref : Plane} (href : ref ∈ C) (hrefp : ref.1 < p)
    (h : ∀ μ : ℝ, 0 ≤ μ → μ ≤ max 0 ((ref.2-q)/(p-ref.1)) →
      ∃ z ∈ C, z.2+μ*(z.1-p) < q) :
    ∃ z ∈ C, z.1 ≤ p ∧ z.2 < q := by
  apply (budget_selection hC href hrefp).mpr
  intro μ hμ
  by_cases hcap : μ ≤ max 0 ((ref.2-q)/(p-ref.1))
  · exact h μ hμ hcap
  · have hlt : (ref.2-q)/(p-ref.1) < μ := (le_max_right _ _).trans_lt (lt_of_not_ge hcap)
    refine ⟨ref,href,?_⟩
    linarith only [(div_lt_iff₀ (sub_pos.mpr hrefp)).mp hlt]

/-- Two trial pairs bracketing the deficit budget yield a new pair by
interpolating at the same fraction at both projections. -/
theorem two_trial_pairs {C : Set Plane} (hC : Convex ℝ C)
    {p q : ℝ} {u v : Plane} (hu : u ∈ C) (hv : v ∈ C)
    (hup : u.1 < p) (hvp : p < v.1)
    (hs : (u.2-q)/(p-u.1) < (q-v.2)/(v.1-p)) :
    ∃ z ∈ C, z.1 = p ∧ z.2 < q := by
  have hd : 0 < v.1-u.1 := sub_pos.mpr (hup.trans hvp)
  let t := (p-u.1)/(v.1-u.1)
  have ht : 0 ≤ t := div_nonneg (sub_pos.mpr hup).le hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).mpr (by linarith only [hvp])
  have hts : (1-t)* (v.1-u.1) = v.1-p := by
    dsimp [t]
    field_simp [hd.ne']
  have htD : t*(v.1-u.1) = p-u.1 := div_mul_cancel₀ _ hd.ne'
  let z : Plane := (1-t) • u+t • v
  have hz : z ∈ C := hC hu hv (sub_nonneg.mpr ht₁) ht (by ring)
  have hcross := (div_lt_div_iff₀ (sub_pos.mpr hup) (sub_pos.mpr hvp)).mp hs
  refine ⟨z,hz,?_,?_⟩
  · change (1-t)*u.1+t*v.1=p
    linarith only [htD]
  · change (1-t)*u.2+t*v.2 < q
    apply lt_of_mul_lt_mul_right _ hd.le
    rw [add_mul,show (1-t)*u.2*(v.1-u.1) = ((1-t)*(v.1-u.1))*u.2 by ring,
      show t*v.2*(v.1-u.1) = (t*(v.1-u.1))*v.2 by ring,hts,htD]
    linarith only [hcross]


open SpraySiblingResponse (root fiber vertical_chord)
open SprayAuxiliaryIntervals (chord)

/-- At a prescribed projection, a convex combination is a single new
vertical split of the original finite recipes. -/
theorem finite_fiber_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (hP : P 0 = 0)
    (allows : (E × Plane) → (E × Plane) → Prop)
    (hvertical : ∀ u v, u.1 = v.1 → allows u v)
    (S : Set (E × Plane)) (x : E) :
    Convex ℝ (fiber P allows S x (fun _ => True)) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨T,hT,hx,hu,_⟩ := hu
  obtain ⟨U,hU,hx',hv,_⟩ := hv
  have hxEq := hx.trans hx'.symm
  let t : I := ⟨b,hb,by linarith only [ha,hab]⟩
  have H : root P (.join t T U) = (x,a • u+b • v) := by
    change chord P (root P T) (root P U) b = _
    rw [vertical_chord P hP _ _ hxEq, hx,hu,hv, show 1-b=a by linarith only [hab]]
  exact ⟨.join t T U,⟨hT,hU,hvertical _ _ hxEq⟩,
    congrArg Prod.fst H,congrArg Prod.snd H,trivial⟩

/-- Each point of the planar convex set records a pair of finite recipes. -/
def pairStats (Hm Hp : ℝ) (n : Plane) (Cm Cp : Set Plane) : Set Plane :=
  {w | ∃ u ∈ Cm, ∃ v ∈ Cp,
    w=((Hm+Hp-u.2-v.2)/2,SprayTreeCubic.dot n (v-u))}

theorem pairStats_convex {Hm Hp : ℝ} {n : Plane} {Cm Cp : Set Plane}
    (hm : Convex ℝ Cm) (hp : Convex ℝ Cp) : Convex ℝ (pairStats Hm Hp n Cm Cp) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u,hu,v,hv,hx⟩ := hx
  obtain ⟨u',hu',v',hv',hy⟩ := hy
  refine ⟨a • u+b • u',hm hu hu' ha hb hab,a • v+b • v',hp hv hv' ha hb hab,?_⟩
  rw [hx,hy]
  apply Prod.ext
  · change a*((Hm+Hp-u.2-v.2)/2)+b*((Hm+Hp-u'.2-v'.2)/2) =
      (Hm+Hp-(a*u.2+b*u'.2)-(a*v.2+b*v'.2))/2
    linear_combination ((Hm+Hp)/2)*hab
  · change a*(n.1*(v.1-u.1)+n.2*(v.2-u.2))+b*(n.1*(v'.1-u'.1)+n.2*(v'.2-u'.2)) =
      n.1*((a*v.1+b*v'.1)-(a*u.1+b*u'.1))+n.2*((a*v.2+b*v'.2)-(a*u.2+b*u'.2))
    ring

/-- Price tests with independent witnesses give one actual pair of finite
trees. The original leaf set and the fixed ratio bound are used throughout. -/
theorem select_finite_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (hP : P 0 = 0)
    (allows : (E × Plane) → (E × Plane) → Prop)
    (hvertical : ∀ u v, u.1 = v.1 → allows u v)
    (S : Set (E × Plane)) (xm xp : E) (Hm Hp : ℝ) (n : Plane) {p q : ℝ} {ref : Plane}
    (href : ref ∈ pairStats Hm Hp n
      (fiber P allows S xm (fun _ => True))
      (fiber P allows S xp (fun _ => True)))
    (hrefp : ref.1 < p)
    (h : ∀ μ : ℝ, 0 ≤ μ → μ ≤ max 0 ((ref.2-q)/(p-ref.1)) →
      ∃ w ∈ pairStats Hm Hp n
        (fiber P allows S xm (fun _ => True))
        (fiber P allows S xp (fun _ => True)),
        w.2+μ*(w.1-p)<q) :
    ∃ w ∈ pairStats Hm Hp n
      (fiber P allows S xm (fun _ => True))
      (fiber P allows S xp (fun _ => True)), w.1 ≤ p ∧ w.2 < q :=
  bounded_price_selection
    (pairStats_convex (finite_fiber_convex P hP allows hvertical S xm) (finite_fiber_convex P hP allows hvertical S xp))
    href hrefp h


/-- In the join-closed control, a height deficit bounds the square of
the change from the unique upper auxiliary coordinate. Even allowing a
mean deficit smaller than the contact gain leaves linear excess. -/
theorem patch_budget_obstruction {d R L K a g yp ym xp xm c : ℝ}
    (hd : 0 < d) (hR : 0 < R) (ha : a < R^2) (hR' : R = 1+L+K)
    (hyp : yp ≤ SprayIntervalObstruction.upper R g d 0 xp)
    (hym : ym ≤ SprayIntervalObstruction.upper R g (-d) 0 xm)
    (hbudget : ((SprayIntervalObstruction.upper R g d 0 (4*R*d)-yp)+
      (SprayIntervalObstruction.upper R g (-d) 0 (4*R*(-d))-ym))/2 ≤ a*d^2)
    (hc : -(2*K*d) ≤ c) :
    4*R*d < max 0 (xp-xm+c-2*L*d) := by
  let ep := xp-4*R*d
  let em := xm-4*R*(-d)
  unfold SprayIntervalObstruction.upper at hyp hym hbudget
  have hh : ep^2+em^2 ≤ 2*a*d^2 := by
    dsimp [ep,em]
    nlinarith only [hyp,hym,hbudget]
  have htri : (|ep| + |em|)^2 ≤ 2*(ep^2+em^2) := by
    have H := sq_nonneg (|ep| - |em|)
    rw [show (|ep| - |em|)^2=|ep|^2+|em|^2-2*|ep| * |em| by ring,sq_abs,sq_abs] at H
    rw [show (|ep| + |em|)^2=|ep|^2+|em|^2+2*|ep| * |em| by ring,sq_abs,sq_abs]
    linarith only [H]
  have Hstrict := mul_lt_mul_of_pos_right ha (sq_pos_of_pos hd)
  have hnorm : |ep| + |em| < 2*R*d := by
    by_contra hn
    have hl := (sq_le_sq₀ (by positivity : 0 ≤ 2*R*d) (by positivity : 0 ≤ |ep| + |em|)).mpr
      (le_of_not_gt hn)
    nlinarith only [hh,htri,Hstrict,hl]
  have he : xp-xm = 8*R*d+ep-em := by dsimp [ep,em]; ring
  have h' : xp-xm+c-2*L*d > 4*R*d := by
    have hID : 2*R*d-(2*K*d+2*L*d)=2*d := by rw [hR']; ring
    linarith only [he,hID,hc,hnorm,neg_abs_le ep,le_abs_self em,hd]
  exact h'.trans_le (le_max_right _ _)

/-- Taking exact projection closures commutes with the two statistics
whenever the two closed normal fibers are compact. -/
theorem pairStats_closure {Cm Cp : Set Plane}
    (hm : IsCompact (closure Cm)) (hp : IsCompact (closure Cp))
    (Hm Hp : ℝ) (n : Plane) :
    closure (pairStats Hm Hp n Cm Cp) = pairStats Hm Hp n (closure Cm) (closure Cp) ∧
      IsCompact (pairStats Hm Hp n (closure Cm) (closure Cp)) := by
  let f : Plane × Plane → Plane := fun z =>
    ((Hm+Hp-z.1.2-z.2.2)/2, SprayTreeCubic.dot n (z.2-z.1))
  have hf : Continuous f := by
    unfold f SprayTreeCubic.dot
    fun_prop
  have himage (A B : Set Plane) : f '' (A ×ˢ B) = pairStats Hm Hp n A B := by
    ext w
    exact ⟨fun ⟨⟨u,v⟩,h,hw⟩ => ⟨u,h.1,v,h.2,hw.symm⟩,
      fun ⟨u,hu,v,hv,hw⟩ => ⟨(u,v),⟨hu,hv⟩,hw.symm⟩⟩
  rw [← himage, ← himage]
  have hk := (hm.prod hp).image hf
  refine ⟨Subset.antisymm ?_ ?_,hk⟩
  · exact closure_minimal (image_mono (prod_mono subset_closure subset_closure)) hk.isClosed
  · rw [← closure_prod_eq]
    exact image_closure_subset_closure_image hf

/-- Exact upper height is the zero deficit face of the compact closure.
Testing every scalar penalty before taking the closure recovers that face. -/
theorem exact_upper_price_iff {F K : Set Plane} (hK : IsCompact K)
    (hclose : closure F = K) (hdef : ∀ w ∈ K, 0 ≤ w.1)
    (hzero : ∃ w ∈ K, w.1 = 0) (q : ℝ) :
    (∃ w ∈ K, w.1 = 0 ∧ w.2 ≤ q) ↔
      ∀ μ ≥ 0, ∀ ε > 0, ∃ w ∈ F, w.2+μ*w.1 < q+ε := by
  constructor
  · rintro ⟨w,hw,hzero',hscore⟩ μ _ ε hε
    let U : Set Plane := {v | v.2+μ*v.1 < q+ε}
    have hU : IsOpen U := isOpen_lt
      (continuous_snd.add (continuous_const.mul continuous_fst)) continuous_const
    have hwU : w ∈ U := by
      change w.2+μ*w.1 < q+ε
      rw [hzero',mul_zero,add_zero]
      exact hscore.trans_lt (lt_add_of_pos_right q hε)
    have hw' : w ∈ closure F := by rwa [hclose]
    obtain ⟨v,hvU,hvF⟩ := (mem_closure_iff.1 hw') U hU hwU
    exact ⟨v,hvF,hvU⟩
  · intro hprice
    by_contra! hnone
    let Z := K ∩ {w : Plane | w.1 = 0}
    have hZ : IsCompact Z := hK.inter_right (isClosed_eq continuous_fst continuous_const)
    obtain ⟨z,hz,hzmin⟩ := hZ.exists_isMinOn hzero continuous_snd.continuousOn
    have hq : q < z.2 := hnone z hz.1 hz.2
    let m := (q+z.2)/2
    have hmq : q < m := by dsimp [m]; linarith
    have hmz : m < z.2 := by dsimp [m]; linarith
    let B := K ∩ {w : Plane | w.2 ≤ m}
    have hB : IsCompact B := hK.inter_right (isClosed_le continuous_snd continuous_const)
    have incl : F ⊆ K := hclose ▸ subset_closure
    obtain ⟨v,hv,hvscore⟩ := hprice 0 le_rfl (m-q) (sub_pos.mpr hmq)
    have hvB : v ∈ B := ⟨incl hv, show v.2 ≤ m by linarith only [hvscore]⟩
    obtain ⟨w,hw,hwmin⟩ := hB.exists_isMinOn ⟨v,hvB⟩ continuous_fst.continuousOn
    have hwpos : 0 < w.1 := by
      refine lt_of_le_of_ne (hdef w hw.1) ?_
      intro he
      exact (not_lt_of_ge ((hzmin (show w ∈ Z from ⟨hw.1,he.symm⟩)).trans hw.2)) hmz
    obtain ⟨b,hb,hbmin⟩ := hK.exists_isMinOn ⟨v,incl hv⟩ continuous_snd.continuousOn
    let μ := (max 0 (m-b.2)+1)/w.1
    have hμ : 0 ≤ μ := by dsimp [μ]; positivity
    obtain ⟨p,hp,hscore⟩ := hprice μ hμ (m-q) (sub_pos.mpr hmq)
    have hpK := incl hp
    have hpB : p ∈ B := ⟨hpK, show p.2 ≤ m by
      linarith only [hscore,mul_nonneg hμ (hdef p hpK)]⟩
    have hmul := mul_le_mul_of_nonneg_left (hwmin hpB) hμ
    have hid : μ*w.1 = max 0 (m-b.2)+1 := div_mul_cancel₀ _ hwpos.ne'
    have hbLower : b.2 ≤ p.2 := hbmin hpK
    change μ*w.1 ≤ μ*p.1 at hmul
    linarith only [hscore,hmul,hid,le_max_right 0 (m-b.2),hbLower]

/-- A reference pair can have a positive quadratic deficit. Any fixed
room between its deficit and the test budget still bounds the price. -/
theorem quadratic_strip_price_bound {d α β c μ η ξ q : ℝ}
    (hd : 0 < d) (hαβ : α < β) (hμ : 0 ≤ μ) (hη : η ≤ α*d^2)
    (hξ : ξ ≤ q+c*d^2) (hprice : q ≤ ξ+μ*(η-β*d^2)) :
    μ ≤ c/(β-α) := by
  have hgap := mul_le_mul_of_nonneg_left hη hμ
  apply (le_div_iff₀ (sub_pos.mpr hαβ)).2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  nlinarith only [hgap,hξ,hprice]

open SpraySiblingResponse (Recipe Valid)

/-- A common normal rectangle gives genuine finite recipes whose scalar
values have a quadratic gain and whose normal separation has linear excess. -/
theorem finite_linear_excess_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (allows : (E × Plane) → (E × Plane) → Prop)
    (S : Set (E × Plane)) (u e : E) (c : Plane) {r ε A κ L : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hL : 0 ≤ L) (hA : L < A) (hκ : 0 < κ)
    (hbox : ∀ s : ℝ, |s| ≤ r → ∀ z : Plane, |z.1-c.1| ≤ ε → |z.2-c.2| ≤ ε →
      z ∈ fiber P allows S (u+s • e) (fun _ => True)) :
    ∃ δ > 0, ∀ d : ℝ, 0 < d → d ≤ δ →
      ∃ Tm Tp : Recipe E Plane, Valid P allows S Tm ∧ Valid P allows S Tp ∧
        root P Tm = (u+(-d) • e,(c.1-A*d,c.2+κ*d^2)) ∧
        root P Tp = (u+d • e,(c.1+A*d,c.2+κ*d^2)) ∧
        let D := (root P Tp).2-(root P Tm).2
        max 0 (Real.sqrt (D.1^2+D.2^2)-2*L*d) = 2*(A-L)*d := by
  have hA₀ : 0 < A := hL.trans_lt hA
  have hs : 0 < A+κ := add_pos hA₀ hκ
  refine ⟨min (min r 1) (ε/(A+κ)), lt_min (lt_min hr zero_lt_one) (div_pos hε hs), ?_⟩
  intro d hd hδ
  have hdr : d ≤ r := (hδ.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hd₁ : d ≤ 1 := (hδ.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ht := (le_div_iff₀ hs).1 (hδ.trans (min_le_right _ _))
  have ha : A*d ≤ ε := by nlinarith only [ht,mul_nonneg hκ.le hd.le]
  have hc : κ*d^2 ≤ ε := by
    have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd.le hd₁) hκ.le
    nlinarith only [h,ht,mul_nonneg hA₀.le hd.le]
  obtain ⟨Tm,hm,hxm,hzm,_⟩ := hbox (-d) (by rwa [abs_neg,abs_of_pos hd])
    (c.1-A*d,c.2+κ*d^2)
    (by change |c.1-A*d-c.1| ≤ ε; rw [show c.1-A*d-c.1 = -(A*d) by ring,
      abs_neg,abs_of_nonneg (by positivity)]; exact ha)
    (by change |c.2+κ*d^2-c.2| ≤ ε; rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]; exact hc)
  obtain ⟨Tp,hp,hxp,hzp,_⟩ := hbox d (by rwa [abs_of_pos hd])
    (c.1+A*d,c.2+κ*d^2)
    (by change |c.1+A*d-c.1| ≤ ε; rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]; exact ha)
    (by change |c.2+κ*d^2-c.2| ≤ ε; rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]; exact hc)
  refine ⟨Tm,Tp,hm,hp,Prod.ext hxm hzm,Prod.ext hxp hzp,?_⟩
  dsimp only
  rw [hzm,hzp]
  change max 0 (Real.sqrt ((c.1+A*d-(c.1-A*d))^2+(c.2+κ*d^2-(c.2+κ*d^2))^2)-2*L*d) = _
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
    show c.1+A*d-(c.1-A*d) = 2*A*d by ring,Real.sqrt_sq (by positivity)]
  rw [show 2*A*d-2*L*d = 2*(A-L)*d by ring, max_eq_right (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hA.le)) hd.le)]


/-- At exact upper heights the scalar difference is known, so the signed
projection alone gives an exact threshold for the full ratio excess. -/
theorem exact_upper_signed_threshold {d L c s b x y : ℝ}
    (hd : 0 < d) (hL : 0 ≤ L) (hc : 0 ≤ c) (hs : 0 < s) (hx : 0 ≤ x)
    (hy : y^2 ≤ (2*L*d)^2) :
    max 0 (Real.sqrt (x^2+y^2)-2*L*d) ≤ c*d^2 ↔
      s*x+b*y ≤ s*Real.sqrt ((2*L*d+c*d^2)^2-y^2)+b*y := by
  have hbase : 0 ≤ 2*L*d := by positivity
  have hcap : 2*L*d ≤ 2*L*d+c*d^2 := le_add_of_nonneg_right (by positivity)
  have hrad : 0 ≤ (2*L*d+c*d^2)^2-y^2 := by
    have hh := (sq_le_sq₀ hbase (hbase.trans hcap)).2 hcap
    linarith only [hy,hh]
  rw [SprayFacingEndpoints.squared_budget hd hL hc]
  have hxiff := (sq_le_sq₀ hx (Real.sqrt_nonneg ((2*L*d+c*d^2)^2-y^2))).symm
  rw [Real.sq_sqrt hrad] at hxiff
  constructor
  · intro h
    have hh : x^2 ≤ (2*L*d+c*d^2)^2-y^2 := by
      linarith only [h, show (2*L*d+c*d^2)^2 =
        4*L^2*d^2+4*L*c*d^3+c^2*d^4 by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hxiff.mpr hh) hs.le) _
  · intro h
    have hh := hxiff.mp ((mul_le_mul_left hs).mp (le_of_add_le_add_right h))
    linarith only [hh, show (2*L*d+c*d^2)^2 =
      4*L^2*d^2+4*L*c*d^3+c^2*d^4 by ring]

/-- A uniform positive scaled gap is equivalent to excluding simultaneous
arbitrarily small separations and arbitrarily small scaled excesses. -/
theorem uniform_paired_gap (cost : ℝ → ℝ → Prop) (scale : ℝ → ℝ)
    (hno : ¬ ∃ d E : ℕ → ℝ, ∀ j, 0 < d j ∧ d j < (1:ℝ)/((j:ℝ)+1) ∧
      cost (d j) (E j) ∧ E j < ((1:ℝ)/((j:ℝ)+1))*scale (d j)) :
    ∃ c > 0, ∃ r > 0, ∀ d E, 0 < d → d < r → cost d E → c*scale d ≤ E := by
  by_contra! h
  have hseq (j : ℕ) : ∃ d E, 0 < d ∧ d < (1:ℝ)/((j:ℝ)+1) ∧ cost d E ∧
      E < ((1:ℝ)/((j:ℝ)+1))*scale d := by
    obtain ⟨d,E,hd,hr,hc,hh⟩ :=
      h ((1:ℝ)/((j:ℝ)+1)) (by positivity) ((1:ℝ)/((j:ℝ)+1)) (by positivity)
    exact ⟨d,E,hd,hr,hc,hh⟩
  choose d E h using hseq
  exact hno ⟨d,E,h⟩

/-- A radial excess forces a joint auxiliary gap at the actual scalar secant.
The signed projection onto the radial direction of the ratio boundary loses
at most a quadratic error in the retained excess. -/
theorem paired_auxiliary_gap {R S B T A ε : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hSS : S^2+B^2=R^2)
    (hA : 0 ≤ A) (hε : |T| < ε)
    (hpair : (R+ε)^2 ≤ A^2+(B+T)^2) :
    let τ := ε-|T|
    S+τ ≤ A ∧
      R+τ-|T|-(R*τ/S)^2/(2*R) ≤ (S/R)*A+(B/R)*(B+T) := by
  dsimp only
  let τ := ε-|T|
  have hτ : 0 < τ := sub_pos.mpr hε
  have hε₀ : 0 < ε := (abs_nonneg T).trans_lt hε
  have hSR : S ≤ R := (sq_le_sq₀ hS.le hR.le).mp (by nlinarith only [hSS,sq_nonneg B])
  have hBR : |B| ≤ R := (sq_le_sq₀ (abs_nonneg _) hR.le).mp
    (by rw [sq_abs]; nlinarith only [hSS,sq_nonneg S])
  let X := √(A^2+B^2)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hXsq : X^2=A^2+B^2 := Real.sq_sqrt (by positivity)
  have hBX : |B| ≤ X := (sq_le_sq₀ (abs_nonneg _) hX).mp
    (by rw [sq_abs,hXsq]; nlinarith only [sq_nonneg A])
  have hBT : B*T ≤ X*|T| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hBX (abs_nonneg _))
  have hRt : R+ε ≤ X+|T| := (sq_le_sq₀ (by positivity) (by positivity)).mp
    (hpair.trans (by nlinarith only [hBT,hXsq,sq_abs T]))
  have hRt' : R+τ ≤ X := by dsimp [τ]; linarith only [hRt]
  let Q := √((R+τ)^2-B^2)
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hQsq : Q^2=(R+τ)^2-B^2 := Real.sq_sqrt
    (by nlinarith only [hSS,sq_nonneg S,sq_nonneg τ,mul_pos hR hτ])
  have hQA : Q ≤ A := (sq_le_sq₀ hQ hA).mp (by
    rw [hQsq]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ R+τ) hRt' 2
    linarith only [h,hXsq])
  have hSQ : S+τ ≤ Q := (sq_le_sq₀ (by positivity) hQ).mp (by
    rw [hQsq]
    nlinarith only [hSS,mul_nonneg hτ.le (sub_nonneg.mpr hSR)])
  refine ⟨hSQ.trans hQA, ?_⟩
  let Δ := Q-S
  have htΔ : τ ≤ Δ := by dsimp [Δ]; linarith only [hSQ]
  have hΔid : 2*S*Δ+Δ^2=2*R*τ+τ^2 := by
    dsimp [Δ]
    nlinarith only [hQsq,hSS]
  have hΔsq := pow_le_pow_left₀ hτ.le htΔ 2
  have hΔ : Δ ≤ R*τ/S := (le_div_iff₀ hS).2 (by nlinarith only [hΔid,hΔsq])
  have hsq := pow_le_pow_left₀ (hτ.le.trans htΔ) hΔ 2
  have hlin : τ-(R*τ/S)^2/(2*R) ≤ (S/R)*Δ := by
    have hbound : R*τ-(R*τ/S)^2/2 ≤ S*Δ := by
      calc
        _ ≤ R*τ-Δ^2/2 := sub_le_sub_left (div_le_div_of_nonneg_right hsq (by norm_num)) _
        _ ≤ _ := by
          have hid : S*Δ = R*τ+τ^2/2-Δ^2/2 := by linear_combination hΔid/2
          rw [hid]
          exact sub_le_sub_right (le_add_of_nonneg_right (by positivity)) _
    calc
      _ = (R*τ-(R*τ/S)^2/2)/R := by field_simp; ring
      _ ≤ (S*Δ)/R := (div_le_div_iff_of_pos_right hR).2 hbound
      _ = _ := by ring
  have hnorm : (S/R)*Q+(B/R)*B = R+(S/R)*Δ := by
    dsimp [Δ]
    field_simp
    linarith only [hSS]
  have hdelta : -|T| ≤ (B/R)*T := neg_le_of_abs_le (by
    rw [abs_mul,abs_div,abs_of_pos hR]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hR).2 hBR))
  change R+τ-|T|-(R*τ/S)^2/(2*R) ≤ (S/R)*A+(B/R)*(B+T)
  linarith only [hlin,hnorm,hdelta,mul_le_mul_of_nonneg_left hQA (by positivity : 0 ≤ S/R)]

/-- Convert the auxiliary gap into a bound on the difference of the two
unrotated weighted fourth moments. -/
theorem paired_fourth_moment_gap {A₁ A₂ V₁ V₂ C₁ C₂ Z₁ Z₂ sign gap : ℝ}
    (h₁ : Z₁=V₁/8+C₁/2-A₁) (h₂ : Z₂=V₂/8+C₂/2-A₂)
    (hgap : gap ≤ sign*(A₂-A₁)) :
    gap ≤ sign*(Z₁-Z₂)+sign*((V₂-V₁)/8+(C₂-C₁)/2) := by
  rw [h₁,h₂]
  linarith only [hgap, show
    sign*(V₁/8+C₁/2-A₁-(V₂/8+C₂/2-A₂))+sign*((V₂-V₁)/8+(C₂-C₁)/2)
      = sign*(A₂-A₁) by ring]

end
end KKM.SprayPairSelection

#print axioms KKM.SprayPairSelection.strip_bound
#print axioms KKM.SprayPairSelection.same_sign_on_strip
#print axioms KKM.SprayPairSelection.tangent_strip_budget

#print axioms KKM.SprayPairSelection.budget_support
#print axioms KKM.SprayPairSelection.budget_selection

#print axioms KKM.SprayPairSelection.bounded_price_selection
#print axioms KKM.SprayPairSelection.two_trial_pairs

#print axioms KKM.SprayPairSelection.finite_fiber_convex
#print axioms KKM.SprayPairSelection.select_finite_pair

#print axioms KKM.SprayPairSelection.transverse_on_shell
#print axioms KKM.SprayPairSelection.low_price_witness

#print axioms KKM.SprayPairSelection.patch_budget_obstruction

#print axioms KKM.SprayPairSelection.exact_upper_price_iff
#print axioms KKM.SprayPairSelection.finite_linear_excess_control
#print axioms KKM.SprayPairSelection.exact_upper_signed_threshold

#print axioms KKM.SprayPairSelection.pairStats_closure

#print axioms KKM.SprayPairSelection.quadratic_strip_price_bound

#print axioms KKM.SprayPairSelection.uniform_paired_gap
#print axioms KKM.SprayPairSelection.paired_auxiliary_gap
#print axioms KKM.SprayPairSelection.paired_fourth_moment_gap
