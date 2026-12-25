import SpraySecondOrderDetour

/-! Equal auxiliary coordinates on opposite projections and a common
contraction in the opposite-join comparison. -/

namespace KKM.SprayShrinkingAnchors

open Set
open scoped BigOperators
open SprayAuxiliaryIntervals (chord)
open SprayTreeCubic (Plane dot)

private def orderedFibers {X : Type*} (K : Set (X × ℝ)) : Set (X × X) :=
  (fun w : (X × ℝ) × (X × ℝ) => (w.1.1, w.2.1)) ''
    ((K ×ˢ K) ∩ {w | w.1.2 ≤ w.2.2})

private theorem orderedFibers_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set (X × ℝ)} (hK : IsCompact K) : IsClosed (orderedFibers K) :=
  (((hK.prod hK).inter_right (isClosed_le
    (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd))).image
    ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).isClosed

/-- Along a connected family of pairs whose ends exchange, compact interval
fibers must share a value somewhere. No continuous selection is needed. -/
theorem exists_matched_fibers {X T : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace T] {K : Set (X × ℝ)} (hK : IsCompact K)
    {A : Set T} (hA : IsPreconnected A) (p q : T → X)
    (hp : Continuous p) (hq : Continuous q)
    (hne : ∀ x ∈ A, (∃ a, (p x,a) ∈ K) ∧ (∃ b, (q x,b) ∈ K))
    (hint : ∀ {x a b c}, (x,a) ∈ K → (x,b) ∈ K → a ≤ c → c ≤ b → (x,c) ∈ K)
    {i j : T} (hi : i ∈ A) (hj : j ∈ A) (hs₁ : p i = q j) (hs₂ : q i = p j) :
    ∃ x ∈ A, ∃ a, (p x,a) ∈ K ∧ (q x,a) ∈ K := by
  classical
  let U := (fun x => (p x,q x)) ⁻¹' orderedFibers K
  let D := (fun x => (q x,p x)) ⁻¹' orderedFibers K
  have hU : IsClosed U := (orderedFibers_closed hK).preimage (hp.prodMk hq)
  have hD : IsClosed D := (orderedFibers_closed hK).preimage (hq.prodMk hp)
  have hab {u v : X} {a b : ℝ} (ha : (u,a) ∈ K) (hb : (v,b) ∈ K)
      (h : a ≤ b) : (u,v) ∈ orderedFibers K :=
    ⟨((u,a),(v,b)), ⟨⟨ha,hb⟩,h⟩,rfl⟩
  have hc : A ⊆ U ∪ D := by
    intro x hx
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hne x hx
    exact (le_total a b).imp (hab ha hb) (hab hb ha)
  have hswap : (i ∈ U ↔ j ∈ D) ∧ (i ∈ D ↔ j ∈ U) := by
    change ((p i,q i) ∈ orderedFibers K ↔ (q j,p j) ∈ orderedFibers K) ∧
      ((q i,p i) ∈ orderedFibers K ↔ (p j,q j) ∈ orderedFibers K)
    simp [hs₁,hs₂]
  obtain ⟨x,hx,hup,hdown⟩ :
      ∃ x ∈ A, x ∈ U ∧ x ∈ D := by
    apply Classical.byContradiction
    intro h
    have hsep : ∀ x ∈ A, x ∈ U → x ∈ D → False := fun x hx hu hd => h ⟨x,hx,hu,hd⟩
    have hcover : A ⊆ Uᶜ ∪ Dᶜ := by
      intro x hx
      by_cases hu : x ∈ U
      · exact Or.inr (hsep x hx hu)
      · exact Or.inl hu
    have across {s t : T} (hs : s ∈ A) (ht : t ∈ A) (hu : s ∈ U) (hd : t ∈ D) : False := by
      obtain ⟨y,hy,hyU,hyD⟩ := hA Uᶜ Dᶜ hU.isOpen_compl hD.isOpen_compl hcover
        ⟨t,ht,fun htU => hsep t ht htU hd⟩ ⟨s,hs,hsep s hs hu⟩
      exact (hc hy).elim hyU hyD
    exact (hc hi).elim (fun hu => across hi hj hu (hswap.1.mp hu))
      (fun hd => across hj hi (hswap.2.mp hd) hd)
  obtain ⟨⟨⟨u,a⟩,⟨v,b⟩⟩,⟨⟨ha,hb⟩,hab'⟩,e⟩ := hup
  obtain ⟨⟨⟨v',c⟩,⟨u',d⟩⟩,⟨⟨hc',hd'⟩,hcd⟩,g⟩ := hdown
  change (u,v) = (p x,q x) at e
  change (v',u') = (q x,p x) at g
  simp only [Prod.mk.injEq] at e g
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨rfl,rfl⟩ := g
  change a ≤ b at hab'
  change c ≤ d at hcd
  by_cases hac : a ≤ c
  · by_cases hcb : c ≤ b
    · exact ⟨x,hx,c,hint ha hd' hac hcd,hc'⟩
    · exact ⟨x,hx,b,hint ha hd' hab' (by linarith),hb⟩
  · exact ⟨x,hx,a,ha,hint hc' hb (by linarith) hab'⟩

/-- Retaining the full affine contribution of the original normal value
gives a common contraction of the original normal and horizontal jumps. -/
theorem retained_normal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E → F) (u e f : E)
    (d r t : ℝ) (z z₀ V : F) :
    (chord P (u+d • e,z) (u+r • f,z₀+r • V-r^2 • P f) t).2 =
      (1-t) • z + t • z₀ + (t*r) • V +
        t • ((1-t) • P (r • f-d • e)-r^2 • P f) := by
  simp only [chord]
  rw [show (u+r • f)-(u+d • e)=r • f-d • e by module]
  module

/-- A strict reserve in the projected distance absorbs the displacement
of the input lift from the central point when the anchor radius is A d. -/
theorem anchor_launch_slack {L K M A d J H : ℝ}
    (hd : 0 < d) (hL : 0 ≤ L) (hA : L+M < (L-K)*A)
    (hJ : J ≤ K*(A*d)+M*d) (hH : A*d-d ≤ H) : J < L*H := by
  have h := mul_lt_mul_of_pos_right hA hd
  have h' := mul_le_mul_of_nonneg_left hH hL
  nlinarith only [h, h', hJ]

/-- A bounded deficit of the joined anchors and the central cone control
both coordinates of their affine mean. -/
theorem matched_center_bound {s b μ g bend a : ℝ}
    (hs : 0 < s) (hg : 0 ≤ g) (hc : |s*a-b*g| ≤ μ*g/2) :
    |a-bend| ≤ (μ/2+|b|)*g/s + |bend| := by
  have hab : s * |a| ≤ (μ/2+|b|)*g := by
    have hj := calc
      |s*a| = |s*a-b*g+b*g| := by ring_nf
      _ ≤ |s*a-b*g|+|b*g| := abs_add_le _ _
      _ ≤ μ*g/2+|b| * g := by rw [abs_mul, abs_of_nonneg hg]; gcongr
    rw [abs_mul, abs_of_pos hs] at hj
    linarith only [hj]
  have hdiv : |a| ≤ (μ/2+|b|)*g/s := (le_div_iff₀ hs).2 (by linarith only [hab])
  have htri : |a-bend| ≤ |a|+|bend| := by simpa using abs_sub_le a 0 bend
  exact htri.trans (add_le_add_right hdiv _)

/-- Factoring the original jump before squaring retains its small excess. -/
theorem contracted_excess (N e : Plane) (a L d : ℝ) :
    dot (a • N) (a • N) - L^2*dot ((2*(a*d)) • e) ((2*(a*d)) • e) =
      a^2*(dot N N-L^2*dot ((2*d) • e) ((2*d) • e)) := by
  change (a*N.1)*(a*N.1)+(a*N.2)*(a*N.2) -
    L^2*((2*(a*d)*e.1)*(2*(a*d)*e.1)+(2*(a*d)*e.2)*(2*(a*d)*e.2)) =
    a^2*(N.1*N.1+N.2*N.2-L^2*((2*d*e.1)*(2*d*e.1)+(2*d*e.2)*(2*d*e.2)))
  ring

/-- Barycentric masses of the two balanced outputs, expressed in the
unrotated generator triangle. -/
theorem balanced_vertex_masses (x y m a b c : ℝ)
    (hm : a+b+c=m) (hx : b-a=m*x) (hy : c/4=m*y) :
    a=m*((1-4*y-x)/2) ∧ b=m*((1-4*y+x)/2) ∧ c=m*(4*y) := by
  constructor
  · nlinarith only [hm,hx,hy]
  constructor
  · nlinarith only [hm,hx,hy]
  · nlinarith only [hm,hx,hy]

/-- Opposite nonnegative masses with a specified mean are described by
one signed coefficient in the unit interval. -/
theorem paired_vertex_weight {qPlus qMinus w : ℝ} (hw : 0 < w)
    (hPlus : 0 ≤ qPlus) (hMinus : 0 ≤ qMinus) (hmean : qPlus+qMinus=2*w) :
    ∃ j, |j| ≤ 1 ∧ qPlus=w*(1+j) ∧ qMinus=w*(1-j) := by
  let j := (qPlus-qMinus)/(2*w)
  have hp : 0 < 2*w := by positivity
  have hdiv : j*(2*w)=qPlus-qMinus := div_mul_cancel₀ _ hp.ne'
  refine ⟨j, abs_le.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · exact (le_div_iff₀ hp).2 (by linarith only [hPlus, hmean])
  · exact (div_le_iff₀ hp).2 (by linarith only [hMinus, hmean])
  · nlinarith only [hdiv,hmean]
  · nlinarith only [hdiv,hmean]

/-- A common change in the three signed coefficients can make the normal
response exactly zero when its linear term dominates the remainder. -/
theorem match_vertex_response (response : ℝ → ℝ) (hc : Continuous response)
    {a slope err : ℝ} (ha : 0 ≤ a) (hmargin : err < slope*a)
    (hleft : |response (-a)-slope*(-a)| ≤ err)
    (hright : |response a-slope*a| ≤ err) :
    ∃ j ∈ Icc (-a) a, response j=0 := by
  have hab : -a ≤ a := by linarith only [ha]
  have hl : response (-a) ≤ 0 := by linarith only [(abs_le.mp hleft).2,hmargin]
  have hr : 0 ≤ response a := by linarith only [(abs_le.mp hright).1,hmargin]
  obtain ⟨j, hj, hzero⟩ := intermediate_value_Icc hab hc.continuousOn ⟨hl,hr⟩
  exact ⟨j,hj,hzero⟩

/-- Adjusting final weights by the displacement of the source preserves
the desired signed increment exactly. -/
theorem pin_vertex_move {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u x v : E) (m δ : ℝ) (weightedVertices : E)
    (h : weightedVertices = m • (u+x)+v) :
    (1-δ*m) • (u+x)+δ • weightedVertices = u+x+δ • v := by
  rw [h]
  module

/-- The error from using join fractions in place of final weights is
quadratic in their total final mass. The bound is independent of the
number of joins. -/
theorem vertex_fraction_error {ι : Type*} [Fintype ι] (t w : ι → ℝ) {m : ℝ}
    (hm : m < 1) (hmass : (∑ i, w i) = m) (h : ∀ i, (1-m)*t i ≤ w i) :
    (∑ i, t i) - m ≤ m^2/(1-m) := by
  have hp : 0 < 1-m := sub_pos.2 hm
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum, hmass] at hsum
  apply (le_div_iff₀ hp).2
  nlinarith only [hsum]

/-- A positive loss of the centered generator response forces a linear
loss for any balanced pair with small generator mass. -/
theorem direct_vertex_loss {D Δ r m err deficit : ℝ}
    (hD : 0 < D) (hΔ : 0 < Δ) (hr : r ≤ D*m)
    (herr : err ≤ (Δ/2)*m) (hloss : Δ*m-err ≤ deficit) :
    Δ*r/(2*D) ≤ deficit := by
  apply (div_le_iff₀ (by positivity : 0 < 2*D)).2
  have h := mul_le_mul_of_nonneg_left hr hΔ.le
  have hb : (Δ/2)*m ≤ deficit := by linarith only [herr,hloss]
  have hh := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2*D)
  nlinarith only [h,hh]

/-- A first-order price above the cap admits a step with strict ratio
improvement and with scalar loss below the quadratic gain. -/
theorem choose_vertex_step {C κ g Δ : ℝ} (hC : 0 ≤ C) (hg : 0 < g)
    (hΔ : 0 < Δ) (hprice : C*Δ < 2*κ*g) :
    ∃ ρ > 0, C < 2*ρ*g ∧ ρ*Δ < κ := by
  have hp : 0 < 2*g := by positivity
  have hlt : C/(2*g) < κ/Δ := by
    apply (div_lt_div_iff₀ hp hΔ).2
    linarith only [hprice]
  obtain ⟨ρ, hlow, hhigh⟩ := exists_between hlt
  refine ⟨ρ, (div_nonneg hC hp.le).trans_lt hlow, ?_, (lt_div_iff₀ hΔ).1 hhigh⟩
  have h := (div_lt_iff₀ hp).1 hlow
  linarith only [h]

/-- The supporting price bounds central displacement at each separation.
The scalar transport error is retained even if the prices diverge. -/
theorem finite_price_center_bound {s b x loss μ K L d β ξ η : ℝ}
    (hs : 0 < s) (hloss : 0 ≤ loss) (hμ : 0 ≤ μ)
    (hβ : 0 ≤ β) (hKL : K ≤ L)
    (hξ : ξ ≤ -|s*x-b*loss|+2*K*d) (hη : η ≤ loss/2+2*K*d)
    (hd : 0 ≤ d) (hprice : 2*L*d ≤ ξ+μ*(η-β*d^2)) :
    s * |x| ≤ μ*(loss/2+2*K*d)+ |b| * loss := by
  have hcost := mul_le_mul_of_nonneg_left hη hμ
  have hreserve := mul_nonneg hμ (mul_nonneg hβ (sq_nonneg d))
  have hslack := mul_le_mul_of_nonneg_right hKL (show 0 ≤ 2*d by positivity)
  have hcone : |s*x-b*loss| ≤ μ*(loss/2+2*K*d) := by
    linarith only [hcost,hreserve,hslack,hξ,hprice]
  have htri := abs_add_le (s*x-b*loss) (b*loss)
  rw [sub_add_cancel,abs_mul,abs_of_pos hs,abs_mul,abs_of_nonneg hloss] at htri
  linarith only [htri,hcone]

/-- In cube root coordinates, the anchor radius and the correction have
an exact product at the scale of the quadratic scalar budget. -/
theorem adaptive_scales {t k A ρ : ℝ} (ht : 0 < t) (hk : 0 ≤ k) :
    let d := t^3
    let E := k*t^5
    let r := A*(d+E/d)
    let δ := ρ*t^4*Real.sqrt (t+k)
    δ^2 = ρ^2*(d*E+d^3) ∧
    r*δ = A*ρ*(t+k)*Real.sqrt (t+k)*d^2 ∧
    (d+E/d)*r/d = A*t*(t+k)^2 ∧
    δ/d = ρ*t*Real.sqrt (t+k) := by
  have ht₀ := ht.ne'
  have hs : 0 ≤ t+k := add_nonneg ht.le hk
  have hd : t^3+k*t^5/t^3 = t^2*(t+k) := by
    field_simp
    ring
  dsimp only
  rw [hd]
  refine ⟨?_,by ring, ?_, ?_⟩
  · rw [mul_pow,Real.sq_sqrt hs]
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- The quadratic improvement dominates the initial excess and a
remainder bounded by half the improvement term. -/
theorem adaptive_ratio_strict {d E L c δ ρ a R : ℝ}
    (hd : 0 < d) (hE : 0 ≤ E) (hEd : E ≤ d) (hL : 0 ≤ L)
    (ha : a^2 ≤ 1) (hc : 0 < c) (hρ : 4*L+1 ≤ 2*c*ρ^2) (hρ₀ : 0 < ρ)
    (hδ : δ^2 = ρ^2*(d*E+d^3)) (hR : R ≤ 2*c*δ^2) :
    a^2*((2*L*d+E)^2-4*L^2*d^2)-4*c*δ^2+R < 0 := by
  have hbase : 0 ≤ (2*L*d+E)^2-4*L^2*d^2 := by
    nlinarith only [mul_nonneg (mul_nonneg hL hd.le) hE,sq_nonneg E]
  have hshrink := mul_le_mul_of_nonneg_right ha hbase
  have hE₂ := mul_le_mul_of_nonneg_left hEd hE
  have hdom := mul_le_mul_of_nonneg_right hρ (mul_nonneg hd.le hE)
  have hstrict : 0 < 2*c*ρ^2*d^3 := by positivity
  have hdelta : 2*c*δ^2 = 2*c*ρ^2*(d*E+d^3) := by rw [hδ]; ring
  nlinarith only [hshrink,hE₂,hdom,hstrict,hdelta,hR]

/-- One of the two assignments makes the mixed term in the squared
ratio test nonpositive and keeps its full magnitude. -/
theorem adaptive_mixed_term (N W e f : Plane) (a d L δ : ℝ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      dot (a • N+(2*s*δ) • W) (a • N+(2*s*δ) • W) -
        L^2*dot ((2*a*d) • e+(2*s*δ) • f) ((2*a*d) • e+(2*s*δ) • f) =
      a^2*(dot N N-L^2*dot ((2*d) • e) ((2*d) • e)) -
        4*a*δ*|dot N W-2*L^2*d*dot e f| - 4*δ^2*(L^2*dot f f-dot W W) := by
  let q := dot N W-2*L^2*d*dot e f
  change ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ _ =
    a^2*(dot N N-L^2*dot ((2*d) • e) ((2*d) • e)) -
      4*a*δ*|q| - 4*δ^2*(L^2*dot f f-dot W W)
  rcases le_total q 0 with h | h
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [abs_of_nonpos h]
    simp [q,dot,smul_eq_mul]
    ring
  · refine ⟨-1,Or.inr rfl,?_⟩
    rw [abs_of_nonneg h]
    simp [q,dot,smul_eq_mul]
    ring

/-- Incompatibility of the final join bounds the angular gain at a
positive contact even when the initial excess is larger than quadratic. -/
theorem adaptive_angular_necessary {d L δ E a c g R M : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hEd : E ≤ d)
    (ha : 1/2 ≤ a) (ha' : a^2 ≤ 1) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hR : R ≤ M*d^2*δ)
    (hbad : 0 ≤ a^2*((2*L*d+E)^2-4*L^2*d^2)-8*L*d*a*δ*g-4*c*δ^2+R) :
    4*L*δ*g ≤ (4*L+1)*E+M*d*δ := by
  have hb : 0 ≤ (2*L*d+E)^2-4*L^2*d^2 := by
    nlinarith only [mul_nonneg (mul_nonneg hL.le hd.le) hE,sq_nonneg E]
  have hsmall := mul_le_mul_of_nonneg_right ha' hb
  have hmix := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 8*L*d*δ*g)
  have hE₂ := mul_le_mul_of_nonneg_left hEd hE
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [hsmall,hmix,hE₂,hR,hbad,mul_nonneg hc (sq_nonneg δ)]

/-- In cube root coordinates, the angular bound has order d^(1/3) at
the d^(5/3) excess scale. -/
theorem critical_anchor_angle {s k M C B g : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hk : 0 ≤ k) (hkM : k ≤ M)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hg : g ≤ C*(k*s^2+k^2*s)+B*s^3) :
    g ≤ (C*(M+M^2)+B)*s := by
  have hks : k*s ≤ M := (mul_le_of_le_one_right hk hs₁).trans hkM
  have hkk := pow_le_pow_left₀ hk hkM 2
  have hs₂ : s^2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le hs₁ 2
  have h₁ : k*s^2+k^2*s ≤ (M+M^2)*s := by
    nlinarith only [mul_le_mul_of_nonneg_right hks hs.le,
      mul_le_mul_of_nonneg_right hkk hs.le]
  have h₂ := mul_le_mul_of_nonneg_right hs₂ (by positivity : 0 ≤ B*s)
  nlinarith only [hg,mul_le_mul_of_nonneg_left h₁ hC,h₂]

/-- Opposite anchor moves preserve the projected midpoint. Their offset
from the original target on either side has the indicated affine form. -/
theorem anchor_projection_offset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E → F)
    (u e f : E) (d r t : ℝ) (z a : F) :
    (chord P (u+d • e,z) (u+r • f,a) t).1 - (u+d • e) =
      (t*r) • f - (t*d) • e := by
  simp only [chord]
  module

/-- Transport back to the original projections can add a linear error
to the excess even when the moved pair satisfies the ratio test. -/
theorem restore_excess_bound {N N' D L K q d : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hmove : N' ≤ N+2*K*q) (hD : D ≤ 2*d+2*q) :
    max 0 (N'-2*L*d) ≤ max 0 (N-L*D)+2*(L+K)*q := by
  apply max_le
  · positivity
  · nlinarith only [hmove,mul_le_mul_of_nonneg_left hD hL,le_max_right 0 (N-L*D)]

/-- At the critical scales the projected return distance is comparable
to the anchor displacement, independently of its direction. -/
theorem anchor_offset_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e f : E} (he : ‖e‖=1) (hf : ‖f‖=1) {δ t d : ℝ}
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    δ-t*d ≤ ‖δ • f-(t*d) • e‖ ∧ ‖δ • f-(t*d) • e‖ ≤ δ+t*d := by
  have h₁ : ‖δ • f‖=δ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hδ,hf,mul_one]
  have h₂ : ‖(t*d) • e‖=t*d := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht hd),he,mul_one]
  have h := norm_sub_le_norm_sub_add_norm_sub (δ • f) ((t*d) • e) 0
  rw [sub_zero,sub_zero,h₁,h₂] at h
  exact ⟨by linarith only [h],by simpa only [h₁,h₂] using norm_sub_le (δ • f) ((t*d) • e)⟩

/-- Moving the input projection before the anchor join pins the output
exactly when the retained fraction is nonzero. -/
theorem precompensated_anchor_projection {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u e f : E) (d r t : ℝ) (z a : F) (ht : t ≠ 1) :
    (chord P (u+(1/(1-t)) • (d • e-(t*r) • f),z) (u+r • f,a) t).1 =
      u+d • e := by
  have h : 1-t ≠ 0 := sub_ne_zero.mpr ht.symm
  simp only [chord,smul_add,smul_sub,smul_smul]
  rw [show (1-t)*(1/(1-t)*d)=d by field_simp [h],
      show (1-t)*(1/(1-t)*(t*r))=t*r by field_simp [h]]
  module

/-- With a precompensated seed projection the bend is evaluated on the
anchor-to-target displacement with an exact rescaling of its coefficient. -/
theorem precompensated_anchor_normal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (hP : ∀ (c : ℝ) (x : E), P (c • x)=c^2 • P x)
    (u x v : E) (z a : F) {t : ℝ} (ht : t ≠ 1) :
    (chord P (u+(1/(1-t)) • (x-t • v),z) (u+v,a) t).2 =
      (1-t) • z+t • a+(t/(1-t)) • P (v-x) := by
  have h : 1-t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hc : 1+1/(1-t)*t=1/(1-t) := by field_simp
  have heq : (u+v)-(u+(1/(1-t)) • (x-t • v))=(1/(1-t)) • (v-x) := by
    calc
      _ = (1+1/(1-t)*t) • v-(1/(1-t)) • x := by module
      _ = _ := by rw [hc,smul_sub]
  simp only [chord]
  rw [heq,hP,smul_smul]
  rw [show t*(1-t)*(1/(1-t))^2=t/(1-t) by field_simp [h]; ring]

/-- A common bend cancels in the difference and enters the mean once. -/
theorem pinned_pair_statistics {F : Type*} [AddCommGroup F] [Module ℝ F]
    (zm zp am ap bend : F) (t : ℝ) :
    let ym := (1-t) • zm+t • am+bend
    let yp := (1-t) • zp+t • ap+bend
    yp-ym = (1-t) • (zp-zm)+t • (ap-am) ∧
      (1/2:ℝ) • (ym+yp) = ((1-t)/2) • (zm+zp)+(t/2) • (am+ap)+bend := by
  dsimp only
  constructor <;> module

/-- The transport slopes account for the quadratic bend of the boundary chord. -/
theorem edge_chord_slope_deficit {a b h rm rp ψ : ℝ} (hm : 0 < rm) (hp : 0 < rp) :
    ((a-h)/rm+rm*ψ)+((b-h)/rp+rp*ψ) =
      ((rp*a+rm*b)/(rm+rp)+rm*rp*ψ-h)*(1/rm+1/rp) := by
  field_simp [hm.ne',hp.ne',(add_pos hm hp).ne']
  ring

/-- Transporting by the same distance in opposite directions loses a
linear amount of mean height when the two scalar slopes have a gap. -/
theorem opposite_edge_transport_loss {zm zp vm vp ψ q γ : ℝ}
    (hq : 0 ≤ q) (hψ : 0 ≤ ψ) (hv : vm+vp ≤ -2*γ) :
    ((zm+q*vm-q^2*ψ)+(zp+q*vp-q^2*ψ))/2 ≤ (zm+zp)/2-γ*q := by
  nlinarith only [mul_le_mul_of_nonneg_right hv hq,mul_nonneg (sq_nonneg q) hψ]

/-- Pinning by an anchor join retains the scalar cost of shifting the seeds.
The rest of the loss is controlled by the roof difference and the bend error. -/
theorem transported_pinned_deficit {H h m mb mf bend base t γ q K d err : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hH : h-K*d ≤ H)
    (hm : mb ≤ m-γ*q) (hf : mf+base ≤ h)
    (hb : bend ≤ t*base+err) :
    (1-t)*(H-m)+(1-t)*γ*q-K*t*d-err ≤ H-((1-t)*mb+t*mf+bend) := by
  have h₁ := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left hf ht
  have h₃ := mul_le_mul_of_nonneg_left hH ht
  nlinarith only [h₁,h₂,h₃,hb]

/-- If the relative displacement tends to zero, the leading linear
return loss forces the anchor amplitude into the quadratic budget. -/
theorem edge_shift_budget_amplitude {t γ q δ d α η seed err : ℝ}
    (ht : t ≤ 1/2) (hγ : 0 < γ) (hδ : 0 ≤ δ) (hq : δ/2 ≤ q)
    (hseed : 0 ≤ seed) (herr : err ≤ γ*δ/8)
    (hloss : (1-t)*seed+(1-t)*γ*q-err ≤ η) (hbudget : η ≤ α*d^2) :
    δ ≤ (8*α/γ)*d^2 := by
  have hq₀ : 0 ≤ q := (by positivity : 0 ≤ δ/2).trans hq
  have hh := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-t by linarith) (mul_nonneg hγ.le hq₀)
  have hj := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ γ/2)
  have hs := mul_nonneg (show 0 ≤ 1-t by linarith) hseed
  have hk : γ*δ ≤ 8*α*d^2 := by nlinarith only [hh,hj,hs,herr,hloss,hbudget]
  apply (mul_le_mul_left hγ).mp
  rw [show γ*((8*α/γ)*d^2)=8*α*d^2 by field_simp]
  exact hk

/-- A small change in the normal difference cannot remove a larger
excess at the same projected separation. -/
theorem pinned_repair_retains_excess {F : Type*} [NormedAddCommGroup F]
    {N N' : F} {R E M δ : ℝ}
    (hE : ‖N‖=R+E) (hmove : ‖N'-N‖ ≤ M*δ) :
    E-M*δ ≤ max 0 (‖N'‖-R) := by
  have h := norm_sub_le_norm_sub_add_norm_sub N N' 0
  rw [sub_zero,sub_zero,norm_sub_rev N N',hE] at h
  linarith only [h,hmove,le_max_right 0 (‖N'‖-R)]

/-- The reverse launch reaches the compensating projection. The return
retains each anchor normal with coefficient t. -/
theorem opposite_launch_return {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u x v : E) (z a b : F) {s t : ℝ} (hst : (1-t)*s=t) :
    let p := (u+x,z)
    let launch := (u-v,a)
    let ret := (u+v,b)
    let seed := chord P p launch s
    let out := chord P seed ret t
    (1-t) • (seed.1-u) = (1-2*t) • x-t • v ∧
    out.1 = u+(1-2*t) • x ∧
    out.2 = (1-2*t) • z+t • (a+b) +
      (t*(1-s)) • P (launch.1-p.1)+(t*(1-t)) • P (ret.1-seed.1) := by
  have hw : (1-t)*(1-s)=1-2*t := by linarith only [hst]
  dsimp only
  simp only [chord, smul_add, smul_sub, smul_smul]
  rw [hw,hst]
  constructor
  · module
  constructor
  · module
  · rw [show (1-t)*(s*(1-s))=t*(1-s) by rw [← mul_assoc,hst]]
    module

/-- The common even bends cancel between the two returned endpoints. -/
theorem opposite_return_difference {F : Type*} [AddCommGroup F] [Module ℝ F]
    (zm zp am ap bm bp bend : F) (t : ℝ) :
    ((1-2*t) • zp+t • (am+bp)+bend)-((1-2*t) • zm+t • (ap+bm)+bend) =
      (1-2*t) • (zp-zm)+t • ((bp-bm)-(ap-am)) := by
  module

/-- Comparison with the direct transport when the reverse launch's
loss is smaller than a fixed fraction of the transport loss. -/
theorem opposite_launch_height_recovery {m seed direct q γ err : ℝ}
    (hseed : m-err ≤ seed) (hdir : direct ≤ m-γ*q)
    (herr : err ≤ γ*q/2) :
    γ*q/2 ≤ seed-direct := by
  linarith only [hseed,hdir,herr]

/-- Two scalar anchor secants at the same projections differ by at most
the sum of their four deficits from the respective upper heights. -/
theorem anchor_secant_difference {hm hp am ap bm bp : ℝ}
    (ham : am ≤ hm) (hap : ap ≤ hp) (hbm : bm ≤ hm) (hbp : bp ≤ hp) :
    |(bp-bm)-(ap-am)| ≤ (hm-am)+(hp-ap)+(hm-bm)+(hp-bp) := by
  apply abs_le.mpr
  constructor <;> linarith only [ham,hap,hbm,hbp]

/-- After exact pinning, any reduction in excess must come from the
change of anchor secants, multiplied by the return fraction. -/
theorem opposite_return_retains_excess {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N W : F} {R E t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hE : ‖N‖=R+E) :
    (1-2*t)*E-t*‖W‖ ≤ max 0 (‖(1-2*t) • N+t • W‖-(1-2*t)*R) := by
  let A := (1-2*t) • N
  let B := t • W
  have h := norm_sub_le (A+B) B
  rw [show A+B-B=A by abel] at h
  dsimp only [A,B] at h
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1-2*t by linarith), abs_of_nonneg ht, hE] at h
  linarith only [h,le_max_right 0 (‖(1-2*t) • N+t • W‖-(1-2*t)*R)]

/-- Either endpoint can supply the prescribed inward auxiliary shift
when the sum of the two available displacements has enough room. -/
theorem exists_vertical_return_shift {p m low high gain : ℝ}
    (hg : 0 ≤ gain) (hroom : 2*gain ≤ (p-low)+(high-m)) :
    ∃ wp wm : ℝ, 0 ≤ wp ∧ wp ≤ 1 ∧ 0 ≤ wm ∧ wm ≤ 1 ∧ wp*wm=0 ∧
      ((1-wp)*p+wp*low)-((1-wm)*m+wm*high)=p-m-gain := by
  rcases hg.eq_or_lt with hzero | hpos
  · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      by rw [← hzero]; ring⟩
  by_cases hp : gain ≤ p-low
  · have hden : 0 < p-low := hpos.trans_le hp
    refine ⟨gain/(p-low),0,div_nonneg hg hden.le,(div_le_one hden).mpr hp,
      le_rfl,zero_le_one,mul_zero _,?_⟩
    field_simp [hden.ne']; ring
  · have hm : gain ≤ high-m := by linarith only [hroom,lt_of_not_ge hp]
    have hden : 0 < high-m := hpos.trans_le hm
    refine ⟨0,gain/(high-m),le_rfl,zero_le_one,div_nonneg hg hden.le,
      (div_le_one hden).mpr hm,zero_mul _,?_⟩
    field_simp [hden.ne']; ring

/-- Replacing return anchors by vertical mixtures adds their scalar
losses with coefficient t/2, since the return projections are fixed. -/
theorem vertical_return_deficit {h z bend ap am bp bm t wp wm : ℝ} :
    let base := h-(z+t*(ap+am)/2+bend)
    let ret := h-(z+t*(((1-wp)*ap+wp*bp)+((1-wm)*am+wm*bm))/2+bend)
    ret=base+(t/2)*(wp*(ap-bp)+wm*(am-bm)) := by
  dsimp only
  ring

/-- A uniform scalar gap and bounded donor coordinates give a lower
price for every nonnegative mixture of the donors. -/
theorem vertical_return_gap_price {wp wm xp xm lossp lossm t g B : ℝ}
    (hwp : 0 ≤ wp) (hwm : 0 ≤ wm) (ht : 0 ≤ t) (hg : 0 ≤ g) (hB : 0 ≤ B)
    (hxp : |xp| ≤ B) (hxm : |xm| ≤ B) (hlp : g ≤ lossp) (hlm : g ≤ lossm) :
    t*g*|wp*xp-wm*xm| ≤ 2*B*((t/2)*(wp*lossp+wm*lossm)) := by
  have hdist : |wp*xp-wm*xm| ≤ |wp*xp|+|wm*xm| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (wp*xp) (-(wm*xm))
  rw [abs_mul,abs_mul,abs_of_nonneg hwp,abs_of_nonneg hwm] at hdist
  have hwidth : |wp*xp-wm*xm| ≤ B*(wp+wm) := by
    nlinarith only [hdist,mul_le_mul_of_nonneg_left hxp hwp,
      mul_le_mul_of_nonneg_left hxm hwm]
  have hheight : g*(wp+wm) ≤ wp*lossp+wm*lossm := by
    nlinarith only [mul_le_mul_of_nonneg_left hlp hwp,mul_le_mul_of_nonneg_left hlm hwm]
  calc
    t*g*|wp*xp-wm*xm| ≤ t*g*(B*(wp+wm)) :=
      mul_le_mul_of_nonneg_left hwidth (mul_nonneg ht hg)
    _ = (t*B)*(g*(wp+wm)) := by ring
    _ ≤ (t*B)*(wp*lossp+wm*lossm) := mul_le_mul_of_nonneg_left hheight (mul_nonneg ht hB)
    _ = 2*B*((t/2)*(wp*lossp+wm*lossm)) := by ring

/-- The two-sided return budget forces one endpoint to supply at
least half the requested shift within the joint scalar allowance. -/
theorem return_requires_one_sided_width {t budget base ep em lp lm xp xm q : ℝ}
    (ht : 0 < t) (hlp : 0 ≤ lp) (hlm : 0 ≤ lm) (hx : q ≤ xp+xm)
    (hbudget : base+(t/2)*(lp+lm-ep-em) ≤ budget) :
    (q/2 ≤ xp ∧ lp ≤ 2*(budget-base)/t+ep+em) ∨
    (q/2 ≤ xm ∧ lm ≤ 2*(budget-base)/t+ep+em) := by
  have hsum : lp+lm ≤ 2*(budget-base)/t+ep+em := by
    have hm : lp+lm-ep-em ≤ 2*(budget-base)/t := by
      apply (le_div_iff₀ ht).mpr
      nlinarith only [hbudget]
    linarith only [hm]
  by_cases hp : q/2 ≤ xp
  · exact Or.inl ⟨hp, (le_add_of_nonneg_right hlm).trans hsum⟩
  · exact Or.inr ⟨by linarith only [hx,lt_of_not_ge hp],
      (le_add_of_nonneg_left hlp).trans hsum⟩

/-- The scalar profile derivative, in the two directions of the bilinear
commutator of the ordered vertex cycles. -/
theorem vertex_cycle_commutator (x y a b : ℝ)
    (hv : x^2+y^2 ≠ 0) (hw : a^2+b^2 ≠ 0) :
    (2*x*y^4*a+2*y*x^4*b)/(x^2+y^2)^2 -
      (2*a*b^4*x+2*b*a^4*y)/(a^2+b^2)^2 =
    -2*(x*a-y*b)*(x*b+y*a)*(x*b-y*a)^3/((x^2+y^2)^2*(a^2+b^2)^2) := by
  field_simp [hv,hw]
  ring

/-- The zero commutator condition places two nonparallel rays on the
two perpendicular lines determined by the first ray. -/
theorem perpendicular_vertex_rays {x y a b c d : ℝ}
    (hv : x^2+y^2 ≠ 0) (hdet : a*d-b*c ≠ 0)
    (h₁ : (x*a-y*b)*(x*b+y*a)=0) (h₂ : (x*c-y*d)*(x*d+y*c)=0) :
    a*c+b*d=0 := by
  have cross : (x^2+y^2)*(a*c+b*d) =
      (x*a-y*b)*(x*c-y*d)+(x*b+y*a)*(x*d+y*c) := by ring
  rcases mul_eq_zero.mp h₁ with ha | ha <;> rcases mul_eq_zero.mp h₂ with hc | hc
  · have hx : x*(a*d-b*c)=0 := by linear_combination d*ha-b*hc
    have hy : y*(a*d-b*c)=0 := by linear_combination c*ha-a*hc
    have hx0 := (mul_eq_zero.mp hx).resolve_right hdet
    have hy0 := (mul_eq_zero.mp hy).resolve_right hdet
    exact False.elim (hv (by rw [hx0,hy0]; norm_num))
  · exact (mul_eq_zero.mp (by rw [cross,ha,hc]; ring : (x^2+y^2)*(a*c+b*d)=0)).resolve_left hv
  · exact (mul_eq_zero.mp (by rw [cross,ha,hc]; ring : (x^2+y^2)*(a*c+b*d)=0)).resolve_left hv
  · have hx : x*(a*d-b*c)=0 := by linear_combination a*hc-c*ha
    have hy : y*(a*d-b*c)=0 := by linear_combination d*ha-b*hc
    have hx0 := (mul_eq_zero.mp hx).resolve_right hdet
    have hy0 := (mul_eq_zero.mp hy).resolve_right hdet
    exact False.elim (hv (by rw [hx0,hy0]; norm_num))

/-- Three pairwise nonparallel rays cannot all have zero commutators. -/
theorem vertex_cycle_triple_noncommuting {x y a b c d : ℝ}
    (hx : x^2+y^2 ≠ 0) (ha : a^2+b^2 ≠ 0) (hc : c^2+d^2 ≠ 0)
    (hxy : x*b-y*a ≠ 0) (hxz : x*d-y*c ≠ 0) (hyz : a*d-b*c ≠ 0) :
    (x*a-y*b)*(x*b+y*a) ≠ 0 ∨
      (x*c-y*d)*(x*d+y*c) ≠ 0 ∨ (a*c-b*d)*(a*d+b*c) ≠ 0 := by
  by_contra! h
  have hb : a*c+b*d=0 := perpendicular_vertex_rays hx hyz h.1 h.2.1
  have hswap : (a*x-b*y)*(a*y+b*x)=0 := by
    calc
      _ = (x*a-y*b)*(x*b+y*a) := by ring
      _ = 0 := h.1
  have hg : x*c+y*d=0 := perpendicular_vertex_rays ha hxz hswap h.2.2
  have he : (c^2+d^2)*(x*b-y*a)=0 := by
    linear_combination (b*c-a*d)*hg+(x*d-y*c)*hb
  exact hxy ((mul_eq_zero.mp he).resolve_left hc)

/-- Euler's identity and the centered weights cancel the sum of the
first variations for an order and its reverse. -/
theorem reverse_vertex_cycle_variation {a b c pa pb pc ab ac ba bc ca cb : ℝ}
    (ha : 2*a*pa+b*ab+c*ac=0) (hb : a*ba+2*b*pb+c*bc=0)
    (hc : a*ca+b*cb+2*c*pc=0) :
    (-(a^2*pa+b^2*pb+c^2*pc)-a*b*ba-a*c*ca-b*c*cb) +
      (-(a^2*pa+b^2*pb+c^2*pc)-a*b*ab-a*c*ac-b*c*bc)=0 := by
  linear_combination -a*ha-b*hb-c*hc

/-- The budget calculation is stable under appending another centered
cycle whose stationary value has the same uniform gap and displacement bound. -/
theorem centered_cycle_mixture {m w loss next g shift change B : ℝ}
    (hm : 0 ≤ m) (hm₁ : m ≤ 1)
    (hgap : g*w ≤ loss) (hnext : g ≤ next)
    (hshift : |shift| ≤ B*w) (hchange : |change| ≤ B) :
    g*((1-m)*w+m) ≤ (1-m)*loss+m*next ∧
      |(1-m)*shift+m*change| ≤ B*((1-m)*w+m) := by
  have hn := sub_nonneg.mpr hm₁
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hgap hn,mul_le_mul_of_nonneg_left hnext hm]
  · calc
      _ ≤ |(1-m)*shift|+|m*change| := abs_add_le _ _
      _ = (1-m)*|shift|+m*|change| := by rw [abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg hm]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hshift hn,
                       mul_le_mul_of_nonneg_left hchange hm]

/-- Two independent midpoint branches land at the prescribed inner
projection. The three profile terms use the actual split differences. -/
theorem branching_midpoint {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u x f : E) (k b : ℝ) (zm zp am ap : F) :
    let left := chord P (u-x,zm) (u+(k-b) • f,am) (1/2)
    let right := chord P (u+x,zp) (u+(k+b) • f,ap) (1/2)
    let root := chord P left right (1/2)
    root.1 = u+(k/2) • f ∧
    root.2 = (1/4:ℝ) • (zm+zp+am+ap) +
      (1/8:ℝ) • (P ((k-b) • f+x)+P ((k+b) • f-x)) +
      (1/4:ℝ) • P (b • f+x) := by
  let left := chord P (u-x,zm) (u+(k-b) • f,am) (1/2)
  let right := chord P (u+x,zp) (u+(k+b) • f,ap) (1/2)
  have hl : u+(k-b) • f-(u-x)=(k-b) • f+x := by abel
  have hr : u+(k+b) • f-(u+x)=(k+b) • f-x := by abel
  have hdiff : right.1-left.1=b • f+x := by
    dsimp [left,right,chord]
    module
  change (chord P left right (1/2)).1 = _ ∧ (chord P left right (1/2)).2 = _
  constructor
  · dsimp [left,right,chord]
    module
  · simp only [chord, hdiff]
    dsimp [left,right,chord]
    rw [hl,hr]
    module

/-- The collinear part of the three bends cancels against the sampled chord. -/
theorem branching_chord_cancellation {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A V Q : F) (k b : ℝ) :
    (1/4:ℝ) • ((A+(k-b) • V-(k-b)^2 • Q)+(A+(k+b) • V-(k+b)^2 • Q)) +
      ((1/8:ℝ)*((k-b)^2+(k+b)^2)+b^2/4) • Q =
      (1/2:ℝ) • A+(k/2) • V-(k/2)^2 • Q := by
  module

/-- The center branch bounds the seed mean by the roof and the
deficit of the longer matched chord, up to the bend error. -/
theorem branching_center_bound {m A h err z : ℝ}
    (hz : z=(m+A)/2+err) (hroof : z ≤ h) :
    m-h ≤ h-A-2*err := by
  linarith only [hz,hroof]

/-- Relative to a chord sample, a signed displacement of the seed
mean is transmitted at half weight. The scalar loss has the same weight. -/
theorem branching_shift_and_loss {aux ref meanAux centerAux auxErr
    scalar refHeight meanHeight centerHeight heightErr q loss eps : ℝ}
    (ha : aux-ref=(meanAux-centerAux)/2+auxErr)
    (hs : scalar-refHeight=(meanHeight-centerHeight)/2+heightErr)
    (hq : q ≤ meanAux-centerAux) (hlo : -loss ≤ meanHeight-centerHeight)
    (haux : -eps ≤ auxErr) (hheight : -eps ≤ heightErr) :
    q/2-eps ≤ aux-ref ∧ refHeight-scalar ≤ loss/2+eps := by
  constructor
  · linarith only [ha,hq,haux]
  · linarith only [hs,hlo,hheight]

/-- Joining a candidate at an inner projection to the opposite outer
anchor bounds its improvement over the old chord sample. -/
theorem branching_inner_cap {r s z base roof bend g opposite center : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hc : center=(r*base+s*opposite)/(r+s)+bend)
    (hgap : roof-center ≤ g)
    (hjoin : (r*z+s*opposite)/(r+s)+bend ≤ roof) :
    z-base ≤ (1+s/r)*g := by
  have hrs : 0 < r+s := add_pos_of_pos_of_nonneg hr hs
  have h : r*(z-base)/(r+s) ≤ g := by
    calc
      _ = ((r*z+s*opposite)/(r+s)+bend)-center := by rw [hc]; ring
      _ ≤ roof-center := sub_le_sub_right hjoin _
      _ ≤ g := hgap
  have hbound := (div_le_iff₀ hrs).mp h
  have ht : (1+s/r)*g=(r+s)*g/r := by field_simp [hr.ne']
  rw [ht]
  exact (le_div_iff₀ hr).mpr (by nlinarith only [hbound])

/-- Pinning the root to the chord forces identical total weights on the
two seeds, because the seed direction and the chord direction are independent. -/
theorem chord_seed_weights_equal {D wp wm k ex ey fx fy : ℝ}
    (hD : D ≠ 0) (hdet : ex*fy-ey*fx ≠ 0)
    (hx : D*(wp-wm)*ex+k*fx=0) (hy : D*(wp-wm)*ey+k*fy=0) :
    wp=wm := by
  have h : D*(wp-wm)*(ex*fy-ey*fx)=0 := by
    linear_combination fy*hx-fx*hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hdet)).resolve_left hD)

/-- The collinear cancellation holds for any retained seed weight. -/
theorem weighted_branching_cancellation {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A V Q M : F) (k b w : ℝ) :
    w • M+((1-w)/2) •
        ((A+(k-b) • V-(k-b)^2 • Q)+(A+(k+b) • V-(k+b)^2 • Q)) +
      (w*(1-w)/2*((k-b)^2+(k+b)^2)+((1-w)*b)^2) • Q =
      A+((1-w)*k) • V-((1-w)*k)^2 • Q+w • (M-A) := by
  module

/-- Using the branching lift at opposite anchors in the two stages
adds the two favorable corrections on the same returned endpoint. -/
theorem opposite_branch_offer {F : Type*} [AddCommGroup F] [Module ℝ F]
    (N aMinus aPlus bMinus bPlus : F) (t : ℝ) :
    (1-2*t) • N+t • ((aPlus-bMinus)-(bPlus-aMinus)) =
      (1-2*t) • N-t • ((bPlus-aPlus)+(bMinus-aMinus)) := by
  module

/-- Four anchor weights bounded by 7/8 give the exact lower bound on
the scalar cost per unit of favorable signed displacement. -/
theorem branch_weights_price {p q : ℝ}
    (hp₀ : 0 ≤ p) (hp : p ≤ 7/4) (hq₀ : 0 ≤ q) (hq : q ≤ 7/4) :
    (9/14:ℝ)*|p-q| ≤ 2-(p+q)/2 := by
  rcases le_total q p with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hp,hq₀]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hq,hp₀]

/-- The strict coefficient test leaves a nonempty interval of return
fractions, including when the leading chord deficit vanishes. -/
theorem branch_return_fraction {motion loss excess gain : ℝ}
    (hm : 0 < motion) (he : 0 ≤ excess) (hl : 0 ≤ loss)
    (h : excess*loss < motion*gain) :
    ∃ t : ℝ, 0 < t ∧ excess < t*motion ∧ t*loss < gain := by
  have hgain : 0 < gain := (mul_pos_iff_of_pos_left hm).mp
    ((mul_nonneg he hl).trans_lt h)
  rcases eq_or_lt_of_le hl with hzero | hpos
  · use excess/motion+1
    have ht : 0 ≤ excess/motion := div_nonneg he hm.le
    have hmul : (excess/motion+1)*motion=excess+motion := by field_simp
    exact ⟨by linarith only [ht], by rw [hmul]; linarith only [hm],
      by rw [← hzero,mul_zero]; exact hgain⟩
  · have hab : excess/motion < gain/loss := by
      rw [div_lt_div_iff₀ hm hpos]
      simpa only [mul_comm] using h
    obtain ⟨t,ht₁,ht₂⟩ := exists_between hab
    exact ⟨t, (div_nonneg he hm.le).trans_lt ht₁, (div_lt_iff₀ hm).mp ht₁,
      (lt_div_iff₀ hpos).mp ht₂⟩

/-- Strict leading excess and gain margins imply the 9/14 threshold. -/
theorem branch_two_stage_coefficient {a G M C B t p q : ℝ}
    (ha : 0 < a) (hM : 0 < M) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hp₀ : 0 ≤ p) (hp : p ≤ 7/4) (hq₀ : 0 ≤ q) (hq : q ≤ 7/4)
    (he : C < t*a*M*|p-q|) (hg : t*B*(2-(p+q)/2) < G) :
    (9/14:ℝ)*C*B < a*G*M := by
  calc
    (9/14:ℝ)*C*B ≤ (9/14:ℝ)*(t*a*M*|p-q|)*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.le (by norm_num)) hB
    _ = (a*M*(t*B))*((9/14:ℝ)*|p-q|) := by ring
    _ ≤ (a*M*(t*B))*(2-(p+q)/2) :=
      mul_le_mul_of_nonneg_left (branch_weights_price hp₀ hp hq₀ hq)
        (mul_nonneg (mul_nonneg ha.le hM.le) (mul_nonneg ht hB))
    _ = (a*M)*(t*B*(2-(p+q)/2)) := by ring
    _ < (a*M)*G := mul_lt_mul_of_pos_left hg (mul_pos ha hM)
    _ = a*G*M := by ring

/-- A single off-chord donor pins an unbalanced branch back to the chord. -/
theorem off_chord_donor_projection {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u e f : E) (z a b : F) {D R s x w t : ℝ}
    (he : t*R=(1-t)*(w*D)) (hf : (1-t)*((1-w)*s)=x) :
    (chord P (chord P (u-D • e,z) (u+s • f,a) (1-w)) (u+R • e,b) t).1 =
      u+x • f := by
  simp only [chord, smul_add, smul_sub, smul_smul]
  rw [show 1-(1-w)=w by ring,he,hf]
  module

/-- Projection balance replaces the seed imbalance by the signed
transverse moment of the extra donors. -/
theorem off_chord_donor_balance {F : Type*} [AddCommGroup F] [Module ℝ F]
    (m slope donor : F) {D p q v : ℝ} (h : D*(p-q)+v=0) :
    (p+q) • m+(D*(p-q)) • slope+donor =
      (p+q) • m+(donor-v • slope) := by
  rw [show D*(p-q)=-v by linarith only [h]]
  module

/-- A two-sided scalar price charges the absolute transverse donor
moment, even if contributions from the two sides cancel in projection. -/
theorem off_chord_scalar_price {ι : Type*} (I : Finset ι)
    (w s loss : ι → ℝ) (g : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hprice : ∀ i ∈ I, g*|s i| ≤ loss i) :
    g*(∑ i ∈ I, w i*|s i|) ≤ ∑ i ∈ I, w i*loss i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [show g*(w i*|s i|)=w i*(g*|s i|) by ring]
  exact mul_le_mul_of_nonneg_left (hprice i hi) (hw i hi)

/-- The mixed variance error can be absorbed by a strict scalar
price, leaving a bound quadratic in the outer chord radius. -/
theorem off_chord_mass_bound {g C r mass err loss : ℝ}
    (hg : 0 < g) (herr : err^2 ≤ mass)
    (hcost : g*mass ≤ loss+C*r^2+C*r*err) :
    g^2*mass ≤ 2*g*loss+(2*g*C+C^2)*r^2 := by
  have h₁ := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 2*g by positivity)
  have h₂ := mul_le_mul_of_nonneg_left herr (sq_nonneg g)
  nlinarith only [h₁,h₂,sq_nonneg (g*err-C*r)]

/-- The five quantities in the paired scalar budget give a bound on
the total deficit of the four substituted anchors. -/
theorem off_chord_return_allowance {base out t old new budget : ℝ}
    (ht : 0 < t) (hbase : 0 ≤ base)
    (hout : out=base+(t/2)*(new-old)) (hb : out ≤ budget) :
    new ≤ old+2*budget/t := by
  have h : (new-old)*t ≤ 2*budget := by nlinarith only [hout,hbase,hb]
  linarith only [(le_div_iff₀ ht).mpr h]

/-- Linear continuation of the square outside the stopping strip. -/
private noncomputable def stripPotential (η x : ℝ) : ℝ :=
  if |x| ≤ η then x^2 else 2*η*|x|-η^2

private theorem strip_support {η x y : ℝ} (hy : |y| ≤ η) :
    2*y*x-y^2 ≤ stripPotential η x := by
  by_cases hx : |x| ≤ η
  · simp only [stripPotential, if_pos hx]
    nlinarith only [sq_nonneg (x-y)]
  · simp only [stripPotential, if_neg hx]
    have h := mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ 2*|x|-η-|y| by linarith only [hy,lt_of_not_ge hx])
    have hxy : y*x ≤ |y| * |x| := by simpa only [abs_mul] using le_abs_self (y*x)
    nlinarith only [h,hxy,sq_abs y]

/-- Each stopped-strip potential is an envelope of its tangents inside
the strip. -/
private theorem strip_support_attained {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    ∃ y, |y| ≤ η ∧ stripPotential η x=2*y*x-y^2 := by
  by_cases hx : |x| ≤ η
  · exact ⟨x,hx,by simp only [stripPotential,if_pos hx]; ring⟩
  by_cases hp : 0 ≤ x
  · refine ⟨η,by rw [abs_of_nonneg hη],?_⟩
    rw [stripPotential,if_neg hx,abs_of_nonneg hp]
  · refine ⟨-η,by simp [abs_neg,abs_of_nonneg hη],?_⟩
    rw [stripPotential,if_neg hx,abs_of_nonpos (le_of_not_ge hp)]
    ring

/-- The stopped variance potential has nonnegative split defect and
bounded growth on leaves outside the strip. -/
theorem off_chord_strip_bounds {η x y t : ℝ} (hη : 0 ≤ η)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    stripPotential η ((1-t)*x+t*y) ≤
        (1-t)*stripPotential η x+t*stripPotential η y ∧
      stripPotential η x ≤ 2*η*|x| := by
  constructor
  · obtain ⟨z,hz,heq⟩ := strip_support_attained hη ((1-t)*x+t*y)
    rw [heq]
    nlinarith only [mul_le_mul_of_nonneg_left (strip_support (x:=x) hz) (sub_nonneg.mpr ht₁),
      mul_le_mul_of_nonneg_left (strip_support (x:=y) hz) ht]
  · by_cases hx : |x| ≤ η
    · simp only [stripPotential,if_pos hx]
      nlinarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg x),
        mul_nonneg hη (abs_nonneg x),sq_abs x]
    · simp only [stripPotential,if_neg hx]
      nlinarith only [sq_nonneg η]

/-- If only the second child exits, charge the mixed bend to its
weighted transverse displacement. -/
theorem off_chord_single_exit {x y t : ℝ} (ht : 0 ≤ t)
    (hxy : |x| ≤ |y|) : t*(1-t)*|y-x| ≤ 2*t*|y| := by
  have h : |y-x| ≤ |y|+|x| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le y (-x)
  calc
    t*(1-t)*|y-x| ≤ t*|y-x| :=
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg t]) (abs_nonneg _)
    _ ≤ t*(|y|+|x|) := mul_le_mul_of_nonneg_left h ht
    _ ≤ 2*t*|y| := by nlinarith only [mul_le_mul_of_nonneg_left hxy ht]

/-- The donor's component along the matched chord changes the sample
parameter, while its transverse component cancels one seed. -/
theorem oblique_donor_projection {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u e f : E) (z a b : F) {D α β s x θ t : ℝ}
    (he : t*β=(1-t)*(θ*D)) (hf : (1-t)*((1-θ)*s)+t*α=x) :
    (chord P (chord P (u-D • e,z) (u+s • f,a) (1-θ))
      (u+α • f+β • e,b) t).1 = u+x • f := by
  simp only [chord, smul_add, smul_sub, smul_smul]
  rw [show 1-(1-θ)=θ by ring]
  rw [show x=(1-t)*((1-θ)*s)+t*α from hf.symm, he]
  module

/-- In the basis along the chord and the donor ray, the two pure
variances cancel the chord samples and give the donor response. -/
theorem oblique_donor_normal_balance {F : Type*} [AddCommGroup F] [Module ℝ F]
    (center mean slope secant donor bendF bendRay : F)
    {x D α β k w m imbalance sampledWeight sampledFirst sampledSecond : ℝ}
    (hmass : sampledWeight + w + m = 1)
    (hf : sampledFirst = x-m*α) (he : imbalance = -m*β) :
    sampledWeight • center + sampledFirst • slope - sampledSecond • bendF +
        (w • mean + imbalance • secant) + m • donor +
        (sampledSecond+w*k^2*D^2-x^2) • bendF + (w*D^2+m*β^2) • bendRay =
      (center+x • slope-x^2 • bendF) + w • (mean-center) +
        m • (donor-center+β^2 • bendRay-α • slope-β • secant) +
        (w*D^2) • (k^2 • bendF+bendRay) := by
  rw [show sampledWeight=1-w-m by linarith only [hmass], hf, he]
  module

/-- A fixed oblique donor has mass proportional to at most the initial
seed separation, regardless of how often that donor occurs. -/
theorem oblique_donor_mass {D β m wp wm : ℝ}
    (hD : 0 ≤ D) (hm : 0 ≤ m) (hp : 0 ≤ wp) (hq : 0 ≤ wm)
    (hw : wp+wm ≤ 1) (he : D*(wp-wm)+m*β=0) :
    m*|β| ≤ D := by
  have hd : |wp-wm| ≤ wp+wm :=
    abs_le.mpr ⟨by linarith only [hp], by linarith only [hq]⟩
  have h := congrArg abs (show m*β = -(D*(wp-wm)) by linarith only [he])
  rw [abs_mul, abs_of_nonneg hm, abs_neg, abs_mul, abs_of_nonneg hD] at h
  rw [h]
  exact mul_le_of_le_one_right hD (hd.trans hw)

/-- At either inner return projection, displacing chord mass by the
donor changes the seed-weight cap by at most its longitudinal moment. -/
theorem oblique_donor_seed_cap {x r w offset : ℝ}
    (hr : 0 < r) (hx : |x|=r/8) (hf : |x-offset| ≤ (1-w)*r) :
    w ≤ 7/8+|offset|/r := by
  have h := abs_add_le (x-offset) offset
  rw [sub_add_cancel, hx] at h
  rw [show 7/8+|offset|/r=(7/8*r+|offset|)/r by field_simp]
  apply (le_div_iff₀ hr).mpr
  linarith only [h, hf]

/-- Returning an upper lift from the opposite ray to the roof gives the
scalar price of a donor, including its quadratic bound in the contact cone. -/
theorem oblique_donor_roof_price {a h donor slope quad bend t : ℝ}
    (ht : 0 < t) (hlower : h-t*slope+t^2*quad ≤ a)
    (hroof : a+t*donor+t*(1+t)*bend ≤ (1+t)*h) :
    t*(quad+bend) ≤ h+slope-donor-bend := by
  exact le_of_mul_le_mul_left (by nlinarith only [hlower,hroof]) ht

/-- With zero leading scalar price, both strict margins can be met
when the corrected auxiliary coefficient clears the same threshold. -/
theorem oblique_donor_return_fractions {a G C B μ correction : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : (9/14:ℝ)*C*B < a*G*|μ+correction|) :
    ∃ θ τ : ℝ, 0 < θ ∧ θ < 7/8 ∧ 0 < τ ∧
      C < τ*(2*θ*a*|μ+correction|) ∧ τ*((2-θ)*B) < G := by
  let S := a*G*|μ+correction|
  let T := C*B
  have hT : 0 ≤ T := mul_nonneg hC hB
  have hTS : (9/14:ℝ)*T < S := by simpa only [S,T,mul_assoc] using h
  have hS : 0 < S :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 9/14) hT).trans_lt hTS
  have hden : 0 < T+2*S := by linarith only [hT,hS]
  have hcut : 2*T/(T+2*S) < 7/8 := by
    apply (div_lt_iff₀ hden).mpr
    linarith only [hTS]
  obtain ⟨θ,hθ,hcap⟩ := exists_between hcut
  have hθ₀ := (div_nonneg (by positivity : 0 ≤ 2*T) hden.le).trans_lt hθ
  have hpos : 0 < |μ+correction| := by
    by_contra! hz
    have hz' : |μ+correction|=0 := le_antisymm hz (abs_nonneg _)
    simp [S,hz'] at hS
  have hprice : C*((2-θ)*B) < (2*θ*a*|μ+correction|)*G := by
    have hh := (div_lt_iff₀ hden).mp hθ
    dsimp [T,S] at hh
    linear_combination hh
  obtain ⟨τ,hτ,hgain,hloss⟩ := branch_return_fraction
    (by positivity : 0 < 2*θ*a*|μ+correction|) hC
    (mul_nonneg (by linarith only [hcap]) hB) hprice
  exact ⟨θ,τ,hθ₀,hcap,hτ,hgain,hloss⟩

/-- A return from the opposite ray is pinned at the center. Its bend
is exactly linear in the return parameter. -/
theorem zero_price_reverse_join {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (hP : ∀ a : ℝ, ∀ x, P (a • x) = a^2 • P x)
    (u v : E) (z donor : F) {s : ℝ} (hs : 0 ≤ s) :
    chord P (u-s • v,z) (u+v,donor) (s/(1+s)) =
      (u,(1/(1+s)) • z+(s/(1+s)) • donor+s • P v) := by
  have hden : 1+s ≠ 0 := ne_of_gt (by linarith only [hs])
  have hweight : 1-s/(1+s)=1/(1+s) := by field_simp
  have hdisp : u+v-(u-s • v)=(1+s) • v := by module
  have hb : (s/(1+s)*(1/(1+s)))*(1+s)^2=s := by rw [pow_two]; field_simp
  apply Prod.ext
  · change (1-s/(1+s)) • (u-s • v)+(s/(1+s)) • (u+v)=u
    have hw : 1/(1+s)+s/(1+s)=1 := by field_simp
    have hcancel : (1/(1+s))*s=s/(1+s) := by ring
    calc
      _ = (1/(1+s)+s/(1+s)) • u := by
        simp only [hweight,smul_add,smul_sub,smul_smul,hcancel]
        module
      _ = u := by rw [hw,one_smul]
  · simp only [chord,hweight,hdisp,hP,smul_smul,hb]

/-- Equality of first-order scalar price bounds both the opposite
height and the defect of its exact return. -/
theorem zero_price_reverse_scalar {a h donor slope quad bend s : ℝ}
    (hzero : h+slope-donor-bend=0)
    (hlow : h-s*slope+s^2*quad ≤ a)
    (hroof : a+s*donor+s*(1+s)*bend ≤ (1+s)*h) :
    s^2*quad ≤ a-(h-s*slope) ∧
    a-(h-s*slope) ≤ -s^2*bend ∧
    0 ≤ (1+s)*h-(a+s*donor+s*(1+s)*bend) ∧
    (1+s)*h-(a+s*donor+s*(1+s)*bend) ≤ -s^2*(quad+bend) := by
  have hz : s*(h+slope-donor-bend)=0 := by rw [hzero,mul_zero]
  refine ⟨?_,?_,sub_nonneg.mpr hroof,?_⟩ <;> nlinarith only [hlow,hroof,hz]

/-- The opposite lift's normal slope is the negative donor response
up to the returned center error and the quadratic bend. -/
theorem zero_price_reverse_normal {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z donor center bend ret : F) {s : ℝ} (hs : 0 ≤ s)
    (hret : ret=(1/(1+s)) • z+(s/(1+s)) • donor+s • bend) :
    ‖z-center+s • (donor-center+bend)‖ ≤ (1+s)*‖ret-center‖+s^2*‖bend‖ := by
  have hden : 1+s ≠ 0 := ne_of_gt (by linarith only [hs])
  have hm₁ : (1+s)*(1/(1+s))=1 := by field_simp
  have hm₂ : (1+s)*(s/(1+s))=s := by field_simp
  have h : z-center+s • (donor-center+bend)=(1+s) • (ret-center)-s^2 • bend := by
    rw [hret]
    simp only [smul_add,smul_sub,smul_smul,hm₁,hm₂]
    module
  rw [h]
  calc
    _ ≤ ‖(1+s) • (ret-center)‖ + ‖s^2 • bend‖ := norm_sub_le _ _
    _ = _ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by linarith only [hs] : 0 ≤ 1+s),abs_of_nonneg (sq_nonneg s)]

/-- At radius `d^(1/2)`, both center errors and the angular excess
are small after division by their respective scales. -/
theorem zero_price_anchor_scales {s k : ℝ} (hs : 0 < s) :
    let d := s^6
    let E := k*s^10
    let r := s^3
    let Λ := 1+E/d^2
    Λ*d/r = s^3+k*s ∧ Λ*r = s^3+k*s ∧ E*r/d^2 = k*s := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> (field_simp [hs.ne']; ring)

/-- With exact opposite launch bends, the angular error is bounded
by the original excess times the radius divided by the scalar budget. -/
theorem zero_price_scaled_angle {d L δ E a c g r ε : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hEd : E ≤ d)
    (ha : 1/2 ≤ a) (ha' : a^2 ≤ 1) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hr : 0 ≤ r) (hscale : δ*r=ε*d^2)
    (hbad : 0 ≤ a^2*((2*L*d+E)^2-4*L^2*d^2)-8*L*d*a*δ*g-4*c*δ^2) :
    4*L*ε*d^2*g ≤ (4*L+1)*E*r := by
  have hangle : 4*L*δ*g ≤ (4*L+1)*E := by
    have h := adaptive_angular_necessary hd hL hδ hE hEd ha ha' hc hg
      (R:=0) (M:=0) (by simp) (by simpa only [add_zero] using hbad)
    simpa only [zero_mul,add_zero] using h
  calc
    _ = (4*L*δ*g)*r := by
      calc
        _ = 4*L*(ε*d^2)*g := by ring
        _ = _ := by rw [← hscale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hangle hr

/-- Angular equality for the matched anchors and their midpoints with
the donor slopes gives angular equality for the donor. -/
theorem zero_price_response_angle (n e W f R v : Plane) {L η : ℝ}
    (hη : η ≠ 0) (hW : dot n W=L*dot e f)
    (hmid : dot n ((1/2:ℝ) • (W+η • R))=L*dot e ((1/2:ℝ) • (f+η • v))) :
    dot n R=L*dot e v := by
  apply (mul_left_cancel₀ hη)
  simp only [dot,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul] at hW hmid ⊢
  linear_combination 2*hmid-hW

/-- Zero scalar price and the donor angular equality annihilate the
entire compensated correction appearing in the (9/14) comparison. -/
theorem zero_price_compensated_response (n e R V P f v : Plane) {L α β : ℝ}
    (hn : n.1 ≠ 0) (hv : v=α • f+β • e)
    (hR : dot n R=L*dot e v) (hV : dot n V=L*dot e f)
    (hP : dot n P=L*dot e e) (hscalar : R.2=α*V.2+β*P.2) :
    R-α • V-β • P=0 := by
  rw [hv] at hR
  have h : dot n (R-α • V-β • P)=0 := by
    simp [dot,smul_eq_mul] at hR hV hP ⊢
    linear_combination hR-α*hV-β*hP
  have h₂ : (R-α • V-β • P).2=0 := by
    simp [smul_eq_mul,hscalar]
  apply Prod.ext
  · change (R-α • V-β • P).1=0
    simp only [dot,h₂,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  · exact h₂

/-- Projection pins two donors on the same transverse side to total
mass at most the seed scale divided by their common transverse margin. -/
theorem two_donor_mass_bound {D β₁ β₂ b m₁ m₂ wp wm : ℝ}
    (hD : 0 ≤ D) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hp : 0 ≤ wp) (hw : wp+wm ≤ 1)
    (hb₁ : b ≤ β₁) (hb₂ : b ≤ β₂)
    (he : D*(wp-wm)+m₁*β₁+m₂*β₂=0) :
    b*(m₁+m₂) ≤ D := by
  have hproj : wm-wp ≤ 1 := by linarith only [hp,hw]
  have h := mul_le_mul_of_nonneg_left hproj hD
  nlinarith only [he,h,mul_le_mul_of_nonneg_left hb₁ hm₁,
    mul_le_mul_of_nonneg_left hb₂ hm₂]

/-- Cancel the affine parts and the sampled chord squares, leaving one
compensated response per donor plus the collapsed donor bend. -/
theorem two_donor_normal_balance {F : Type*} [AddCommGroup F] [Module ℝ F]
    (center mean slope secant donor₁ donor₂ bend pure : F)
    {x w m₁ m₂ α₁ α₂ β₁ β₂ imbalance sampleWeight sampleFirst sampleSecond : ℝ}
    (hmass : sampleWeight+w+m₁+m₂=1)
    (hf : sampleFirst=x-m₁*α₁-m₂*α₂)
    (he : imbalance=-(m₁*β₁+m₂*β₂)) :
    sampleWeight • center+sampleFirst • slope-sampleSecond • bend+
      (w • mean+imbalance • secant)+m₁ • donor₁+m₂ • donor₂+
      (sampleSecond-x^2) • bend+pure =
    (center+x • slope-x^2 • bend)+w • (mean-center)+
      m₁ • (donor₁-center-α₁ • slope-β₁ • secant)+
      m₂ • (donor₂-center-α₂ • slope-β₂ • secant)+pure := by
  rw [show sampleWeight=1-w-m₁-m₂ by linarith only [hmass], hf, he]
  module

/-- The error from splitting the horizontal displacement into its near
part and its donor part is bounded by the weighted mixed variation. -/
theorem two_donor_mixed_error {ι E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : Finset ι) (P : E → F) (a b : ι → E) (p : ι → ℝ) (C : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i)
    (hP : ∀ x y, ‖P (x+y)-P x-P y‖ ≤ C*(‖x‖*‖y‖)) :
    ‖(∑ i ∈ I, p i • P (a i+b i))-(∑ i ∈ I, p i • P (a i))-
      (∑ i ∈ I, p i • P (b i))‖ ≤ C*(∑ i ∈ I, p i*(‖a i‖*‖b i‖)) := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← smul_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp i hi)]
  calc
    _ ≤ p i*(C*(‖a i‖*‖b i‖)) := mul_le_mul_of_nonneg_left (hP _ _) (hp i hi)
    _ = _ := by ring

/-- For a donor-only chord merged before a launch, the mixed correction
is the response of its actual root minus the affine mean of the two responses. -/
theorem two_donor_merged_response {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u v₁ v₂ : E) (center z₁ z₂ : F) (t : ℝ) :
    let v := (1-t) • v₁+t • v₂
    let z := (chord P (u+v₁,z₁) (u+v₂,z₂) t).2
    z-center+P v =
      (1-t) • (z₁-center+P v₁)+t • (z₂-center+P v₂)+
      (P v-(1-t) • P v₁-t • P v₂+(t*(1-t)) • P (v₂-v₁)) := by
  simp only [chord]
  rw [show u+v₂-(u+v₁)=v₂-v₁ by abel]
  module

/-- The merged chord's mixed bend enters at order m, not order m squared. -/
theorem two_donor_merged_bend {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p₁ p₂ pMix pDiff : F) (t m : ℝ) :
    (m*t*(1-t)) • pDiff+(m*(1-m)) • pMix-
        (m*(1-t)) • p₁-(m*t) • p₂ =
     m • (pMix-(1-t) • p₁-t • p₂+(t*(1-t)) • pDiff)-m^2 • pMix := by
  module

/-- A positive scalar mixed bend can erase the individual prices only
by giving a zero-price merged donor. -/
theorem two_donor_merged_price {γ γ₁ γ₂ bend t : ℝ}
    (hprice : γ=(1-t)*γ₁+t*γ₂-bend) (hnonneg : 0 ≤ γ) :
    bend ≤ (1-t)*γ₁+t*γ₂ ∧ (bend=(1-t)*γ₁+t*γ₂ ↔ γ=0) := by
  constructor
  · linarith only [hprice,hnonneg]
  · constructor <;> intro h <;> linarith only [hprice,h]

/-- A fixed strict price margin bounds donor mass inside the scalar allowance,
including after a possible mixed bend. -/
theorem two_donor_net_price_bound {m₁ m₂ g γ₁ γ₂ mix z loss err : ℝ}
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hγ₁ : g ≤ γ₁) (hγ₂ : g ≤ γ₂)
    (hmix : mix ≤ (g/2)*(m₁+m₂)+err)
    (hheight : z = -m₁*γ₁-m₂*γ₂+mix) (hbudget : -loss ≤ z) :
    (g/2)*(m₁+m₂) ≤ loss+err := by
  nlinarith only [hmix,hheight,hbudget,mul_le_mul_of_nonneg_left hγ₁ hm₁,
    mul_le_mul_of_nonneg_left hγ₂ hm₂]

/-- With collinear donors, the mixed bend vanishes for any even
degree-two profile, including when the offsets point in opposite directions. -/
theorem two_donor_collinear_bend {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    (P : E → F) (hP : ∀ s : ℝ, ∀ x, P (s • x) = s^2 • P x)
    (v : E) (c t : ℝ) :
    P ((1-t) • v+t • (c • v))-(1-t) • P v-t • P (c • v)+
      (t*(1-t)) • P (c • v-v)=0 := by
  rw [show (1-t) • v+t • (c • v)=(1-t+t*c) • v by module,
    show c • v-v=(c-1) • v by module,hP,hP,hP]
  module

/-- A split crossing the donor-mass strip is charged to the weight of
the exiting child times its conditional donor mass. -/
theorem two_donor_strip_exit {E : Type*} [NormedAddCommGroup E]
    (x y : E) {qx qy C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t) (horder : qx ≤ qy)
    (hx : ‖x‖ ≤ C*qx) (hy : ‖y‖ ≤ C*qy) :
    t*(1-t)*‖y-x‖ ≤ 2*t*C*qy := by
  calc
    t*(1-t)*‖y-x‖ ≤ t*‖y-x‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg t]) (norm_nonneg _)
    _ ≤ t*(‖y‖+‖x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht
    _ ≤ 2*t*C*qy := by
      have hbound : ‖y‖+‖x‖ ≤ 2*C*qy := by
        linarith only [hx,hy,mul_le_mul_of_nonneg_left horder hC]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hbound ht

private noncomputable def donorPsi (v : Plane) : ℝ :=
  v.1^2*v.2^2/(v.1^2+v.2^2)

/-- The orthogonal unit offsets give a nonzero scalar mixed bend. -/
theorem two_donor_positive_mixed_bend :
    donorPsi (1/2,1/2) - (1/2)*donorPsi (1,0) -
      (1/2)*donorPsi (0,1) + (1/4)*donorPsi (-1,1) = 1/4 := by
  norm_num [donorPsi]

section BalancedDonors

open scoped unitInterval
open InterpolationTreeClipping.Tree (evalJoin splitCost average)
open SprayAuxiliaryOverlap (speedSq scalarProfile auxProfile scalarQuad profile_budget)

/-- Exact transverse cancellation fixes the two relative weights,
without imposing any bound on their total mass. -/
theorem balanced_donor_weights {b₁ b₂ m₁ m₂ : ℝ}
    (h₁ : 0 < b₁) (h₂ : 0 < b₂) (hbalance : b₁*m₁=b₂*m₂) :
    m₁=(m₁+m₂)*(b₂/(b₁+b₂)) ∧ m₂=(m₁+m₂)*(b₁/(b₁+b₂)) := by
  have hden : 0 < b₁+b₂ := add_pos h₁ h₂
  constructor <;> field_simp [hden.ne'] <;> nlinarith only [hbalance]

private noncomputable def balancedJoin (a b : Plane × Plane) (t : I) : Plane × Plane :=
  chord (fun v : Plane => (auxProfile v.1 v.2,scalarProfile v.1 v.2)) a b t

private noncomputable def balancedPotential (k : ℝ) (a : Plane × Plane) : ℝ :=
  a.2.2+scalarQuad k a.1.1 a.1.2

private noncomputable def balancedLoss (k : ℝ) (a b : Plane × Plane) (t : I) : ℝ :=
  let d := b.1-a.1
  (t:ℝ)*(1-(t:ℝ))*(scalarQuad k d.1 d.2-scalarProfile d.1 d.2)

/-- The quadratic scalar price telescopes over the actual tree to
the weighted mean of the leaf prices, minus a nonnegative split sum. -/
theorem balanced_donor_tree_charge (k : ℝ) (T : InterpolationTreeClipping.Tree (Plane × Plane)) :
    balancedPotential k (T.evalJoin balancedJoin) + T.splitCost balancedJoin (balancedLoss k) =
      T.average (balancedPotential k) ∧
    0 ≤ T.splitCost balancedJoin (balancedLoss k) := by
  have hsplit (a b : Plane × Plane) (t : I) :
      balancedPotential k (balancedJoin a b t)+balancedLoss k a b t =
        (1-(t:ℝ))*balancedPotential k a+(t:ℝ)*balancedPotential k b := by
    simp [balancedPotential,balancedJoin,balancedLoss,chord,scalarQuad,smul_eq_mul]
    ring
  have hnonneg (a b : Plane × Plane) (t : I) : 0 ≤ balancedLoss k a b t :=
    mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)) (profile_budget k _ _).2.1
  induction T with
  | leaf a => simp [evalJoin,average,splitCost]
  | join t l r hl hr =>
    have hh := hsplit (l.evalJoin balancedJoin) (r.evalJoin balancedJoin) t
    constructor
    · simp only [evalJoin,splitCost,average]
      linear_combination hh + (1-(t:ℝ))*hl.1 + (t:ℝ)*hr.1
    · simp only [splitCost]
      exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) hl.2)
        (mul_nonneg t.2.1 hr.2)) (hnonneg _ _ t)

/-- The best quadratic majorant in this family is the one determined
by the two weighted coordinate squares. -/
theorem balanced_donor_optimal_price {A B : ℝ} (hAB : 0 < A+B) (k : ℝ) :
    k^2*A+(1-k)^2*B = A*B/(A+B)+(A+B)*(k-B/(A+B))^2 := by
  field_simp [hAB.ne']
  ring

/-- A scalar mixed bend is bounded by the optimal quadratic majorant
of the centered donor coordinate variances. -/
theorem balanced_donor_mixed_cap {ι : Type*} (s : Finset ι) (p x y : ι → ℝ)
    {A B base : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hx : ∑ i ∈ s, p i*(x i)^2=A) (hy : ∑ i ∈ s, p i*(y i)^2=B)
    (hAB : 0 < A+B) :
    (∑ i ∈ s, p i*scalarProfile (x i) (y i))-base ≤ A*B/(A+B)-base := by
  let k := B/(A+B)
  have hq : (∑ i ∈ s, p i*scalarQuad k (x i) (y i))=k^2*A+(1-k)^2*B := by
    rw [← hx,← hy,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold scalarQuad; ring
  have hopt := balanced_donor_optimal_price hAB k
  have hle := Finset.sum_le_sum fun i (hi : i ∈ s) =>
    mul_le_mul_of_nonneg_left (sub_nonneg.mp (profile_budget k (x i) (y i)).2.1) (hp i hi)
  rw [hq] at hle
  rw [hopt] at hle
  simp only [k,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hle
  exact sub_le_sub_right hle base

/-- A strict averaged scalar price bounds donor mass independently of
transverse projection balance and of tree depth. -/
theorem balanced_donor_budget {m H π loss : ℝ}
    (hπ : 0 < π) (hH : 0 ≤ H) (hcharge : m*π+H ≤ loss) :
    m ≤ loss/π := by
  apply (le_div_iff₀ hπ).mpr
  linarith only [hcharge,hH]

/-- A wedge that charges scalar split defect improves the averaged
price test, including when the averaged price is zero. -/
theorem balanced_donor_wedge_charge {m b M A C Γ π F H : ℝ}
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hM : 0 ≤ M) (hΓ : 0 ≤ Γ)
    (hgap : m*Γ ≤ A*b+F) (hF : F^2 ≤ (M*m+b)*H)
    (hprice : H+m*π ≤ C*b) :
    (Γ^2+M*π)*m^2 ≤ (2*Γ*A+M*C-π)*m*b+C*b^2 := by
  have hl := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2*m*Γ by positivity)
  have hu := mul_le_mul_of_nonneg_left hprice (show 0 ≤ M*m+b by positivity)
  nlinarith only [hl,hu,hF,sq_nonneg (F-m*Γ)]

/-- A normalized direction where the square completion vanishes has
no quadratic price correction. -/
theorem balanced_donor_touch {k x y : ℝ} (hs : 0 < speedSq x y)
    (hk : k*speedSq x y=y^2) :
    scalarQuad k x y=scalarProfile x y := by
  have h := SprayRecipeCovariance.scalar_defect k x y
  rw [hk,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_eq_zero] at h
  exact sub_eq_zero.mp (h.resolve_left hs.ne')

/-- The limiting linear normal map has strict ratio slack off the seed
axis when it has strict slack along one matched direction. -/
theorem balanced_donor_off_axis_slack {L q c s : ℝ}
    (hunit : c^2+s^2=1)
    (hmatched : L^2*c^2+q^2*s^2<L^2) :
    q^2<L^2 := by
  by_contra! h
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg s)
  have hL : L^2*(c^2+s^2)=L^2 := by rw [hunit,mul_one]
  nlinarith only [hmatched,hh,hL]

/-- Exact transverse cancellation still allows a positive scalar mixed
bend before the leaf prices of a feasible lift are imposed. -/
theorem balanced_donor_positive_control (m : ℝ) :
    m/2*(1-0)+m/2*(-1)=0 ∧
    m*(donorPsi (1/2,1/2)+donorPsi (-1,1)/4)-
      m^2*donorPsi (1/2,1/2)-m/2*donorPsi (1,0)-m/2*donorPsi (0,1) =
      m/4-m^2/8 := by
  constructor
  · ring
  · norm_num [donorPsi]
    ring

end BalancedDonors

section FailedDonorPrices

open scoped unitInterval
open InterpolationTreeClipping.Tree (average evalJoin splitCost)
open SprayAuxiliaryOverlap (auxProfile auxQuad)

/-- At the optimizing scalar quadratic, if one donor is on a null line
then the other donor is on a null line as well. -/
theorem failed_price_null_pair {t a₁ a₂ b₁ b₂ : ℝ}
    (ht : 0 < t) (hmoment : (1-t)*(a₁*b₁)+t*(a₂*b₂)=0)
    (h₁ : a₁*b₁=0) : a₂*b₂=0 := by
  rw [h₁,mul_zero,zero_add,mul_eq_zero] at hmoment
  exact hmoment.resolve_left ht.ne'

/-- The adjacent quadrants give a positive clipped-product coefficient
whenever their transverse mean is nonzero. -/
theorem failed_price_wedge_witness {a b δ : ℝ} (ha : 0 < |a|) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < ε*δ+δ*|a|-ε*b := by
  by_cases hb : b ≤ δ
  · exact ⟨1,one_pos,by nlinarith only [hb,mul_pos hδ ha]⟩
  · have hden : 0 < 2*(b-δ) := by linarith only [lt_of_not_ge hb]
    let ε := δ*|a|/(2*(b-δ))
    have he : 0 < ε := div_pos (mul_pos hδ ha) hden
    have hmul : ε*(2*(b-δ))=δ*|a| :=
      div_mul_cancel₀ _ hden.ne'
    exact ⟨ε,he,by nlinarith only [hmul,mul_pos hδ ha]⟩

/-- With nonzero coordinates, a vanishing optimizing moment and zero
transverse mean force equal shared coordinates. -/
theorem failed_price_shared_coordinate {t a₁ a₂ b₁ b₂ : ℝ}
    (ht : 0 < t) (ha₂ : a₂ ≠ 0)
    (hmean : (1-t)*a₁+t*a₂=0)
    (hmoment : (1-t)*(a₁*b₁)+t*(a₂*b₂)=0) :
    b₂=b₁ := by
  have h : (t*a₂)*(b₂-b₁)=0 := by linear_combination hmoment-b₁*hmean
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero ht.ne' ha₂))

/-- In that shared-coordinate case the offset restriction itself
rules out a positive clipped-product coefficient. -/
theorem failed_price_flat_wedge {ε δ b : ℝ} (hε : 0 ≤ ε) (hδ : δ ≤ b) :
    ε*δ-ε*b ≤ 0 := by
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hδ hε)

private noncomputable def failedAuxPotential (k : ℝ) (a : Plane × Plane) : ℝ :=
  a.2.1+auxQuad k a.1.1 a.1.2

private noncomputable def failedAuxError (k : ℝ) (a b : Plane × Plane) (t : I) : ℝ :=
  let d := b.1-a.1
  (t:ℝ)*(1-(t:ℝ))*(auxProfile d.1 d.2-auxQuad k d.1 d.2)

/-- The coupled auxiliary shear uses the same tree and fractions as the
scalar charge. Its entire residual is the weighted split error. -/
theorem failed_price_aux_tree_charge (k : ℝ) (T : InterpolationTreeClipping.Tree (Plane × Plane)) :
    failedAuxPotential k (T.evalJoin balancedJoin) =
      T.average (failedAuxPotential k) + T.splitCost balancedJoin (failedAuxError k) := by
  have hsplit (a b : Plane × Plane) (t : I) :
      failedAuxPotential k (balancedJoin a b t) =
        (1-(t:ℝ))*failedAuxPotential k a+(t:ℝ)*failedAuxPotential k b+
          failedAuxError k a b t := by
    simp [failedAuxPotential,balancedJoin,failedAuxError,chord,auxQuad,smul_eq_mul]
    ring
  induction T with
  | leaf a => simp [evalJoin,average,splitCost]
  | join t l r hl hr =>
    have hh := hsplit (l.evalJoin balancedJoin) (r.evalJoin balancedJoin) t
    simp only [evalJoin,splitCost,average]
    linear_combination hh + (1-(t:ℝ))*hl + (t:ℝ)*hr

/-- A slope which is nonnegative to second order on both sides
of its zero must vanish. -/
theorem failed_price_two_sided_slope {p C ε : ℝ}
    (hε : 0 < ε)
    (h : ∀ s : ℝ, 0 < s → s < ε → |p| ≤ C*s) :
    p=0 := by
  by_contra hp
  have habs : 0 < |p| := abs_pos.mpr hp
  let s := min (ε/2) (|p|/(2*(|C|+1)))
  have hs : 0 < s := lt_min (by linarith only [hε]) (div_pos habs (by positivity))
  have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith only [hε])
  have hsbound : s*(2*(|C|+1)) ≤ |p| := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) hs.le
  nlinarith only [h s hs hsε,hsbound,hC,hs,habs]

/-- In the small donor-mass regime, the clipped second coordinate
energy only charges the small total variation of the near leaves. -/
theorem failed_price_split_loss_bound {r m U V C : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hnear : U ≤ C*r^2) (hdonor : V ≤ C*(r*m)) :
    U*V ≤ C^2*(r^3*m) := by
  have hCr : 0 ≤ C*r^2 := hU.trans hnear
  calc
    U*V ≤ (C*r^2)*(C*(r*m)) := mul_le_mul hnear hdonor hV hCr
    _ = _ := by ring

/-- On the scalar edge of the covariance disk, its auxiliary
coordinate is fixed. -/
theorem failed_price_aux_at_scalar_cap {χ center top height lower : ℝ}
    (hcap : height=top)
    (hdisk : (χ-center)^2 ≤ (top-height)*(height-lower)) :
    χ=center := by
  rw [hcap,sub_self,zero_mul] at hdisk
  nlinarith only [hdisk, sq_nonneg (χ-center)]

end FailedDonorPrices

/-- Launching two lifts from the same projection preserves their normal
difference with weight one minus the launch fraction. -/
theorem short_radius_center_transfer (P : Plane → Plane) (u v z zc a : Plane) (t : ℝ) :
    (chord P (u,z) (v,a) t).2 - (chord P (u,zc) (v,a) t).2 =
      (1-t) • (z-zc) := by
  ext <;> simp [chord, smul_eq_mul] <;> ring

/-- The interior sample bounds the auxiliary difference of every central lift
that can use the same launch. -/
theorem short_radius_center_bound {z zc sample small ε B D : ℝ}
    (h : sample = (7/8:ℝ)*(z-zc)+ε) (hs : |sample| ≤ B*D)
    (he : |ε| ≤ small) :
    |z-zc| ≤ (8/7:ℝ)*(B*D+small) := by
  have hdiff : (7/8:ℝ)*(z-zc) = sample + (-ε) := by linarith
  have ht := abs_add_le sample (-ε)
  rw [← hdiff, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 7/8), abs_neg] at ht
  linarith only [ht,hs,he]

/-- A fixed multiple of the seed radius gives strict launch slack. -/
theorem short_radius_launch {A K C L D jump length : ℝ}
    (hD : 0 < D) (hL : 0 ≤ L)
    (hA : L+C < A*(L-K))
    (hjump : jump ≤ K*(A*D)+C*D) (hlen : A*D-D ≤ length) :
    jump < L*length := by
  have hmargin := mul_lt_mul_of_pos_right hA hD
  have hscale := mul_le_mul_of_nonneg_left hlen hL
  nlinarith only [hmargin,hscale,hjump]

/-- The two launches on opposite projections have opposite horizontal shifts
and exactly equal profile bends. -/
theorem short_radius_symmetric_launch (P : Plane → Plane)
    (hP : ∀ v, P (-v) = P v) (u v w zPlus zMinus aPlus aMinus : Plane) (t : ℝ) :
    let p := chord P (u+v,zPlus) (u+w,aPlus) t
    let q := chord P (u-v,zMinus) (u-w,aMinus) t
    p.1-q.1 = (2*(1-t)) • v+(2*t) • w ∧
      p.2-q.2 = (1-t) • (zPlus-zMinus)+t • (aPlus-aMinus) := by
  have hshift : u-w-(u-v) = -(u+w-(u+v)) := by abel
  dsimp only [chord]
  rw [hshift, hP]
  constructor <;> (ext <;> simp [smul_eq_mul] <;> ring)

/-- At radius A*d, the correction price divided by d squared has a factor
of the cube root of d, even for bounded nonvanishing critical excess. -/
theorem short_radius_scales {s k A ρ : ℝ} (hs : 0 < s) (hk : 0 ≤ k) :
    let d := s^3
    let E := k*s^5
    let δ := ρ*s^4*Real.sqrt (s+k)
    δ^2 = ρ^2*(d*E+d^3) ∧
      A*d*δ = (A*ρ*s*Real.sqrt (s+k))*d^2 ∧
      δ/d = ρ*s*Real.sqrt (s+k) := by
  have h := adaptive_scales (A := A) (ρ := ρ) hs hk
  dsimp only at h ⊢
  exact ⟨h.1, by ring, h.2.2.2⟩

/-- One assignment makes the final squared ratio strictly admissible.
The scalar cost comparison can then use the full positive gain margin. -/
theorem short_radius_final_ratio (N W e f : Plane) {a d E L c δ ρ : ℝ}
    (hd : 0 < d) (hE : 0 ≤ E) (hEd : E ≤ d) (hL : 0 ≤ L)
    (ha₀ : 0 ≤ a) (ha : a^2 ≤ 1) (hδ₀ : 0 ≤ δ) (hc : 0 < c)
    (hρ : 4*L+1 ≤ 2*c*ρ^2) (hρ₀ : 0 < ρ)
    (hδ : δ^2 = ρ^2*(d*E+d^3)) (he : dot e e = 1)
    (hN : dot N N = (2*L*d+E)^2) (hW : c ≤ L^2*dot f f-dot W W) :
    ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      dot (a • N+(2*sign*δ) • W) (a • N+(2*sign*δ) • W) <
        L^2*dot ((2*a*d) • e+(2*sign*δ) • f) ((2*a*d) • e+(2*sign*δ) • f) := by
  obtain ⟨sign, hsign, hmixed⟩ := adaptive_mixed_term N W e f a d L δ
  have he' : dot ((2*d) • e) ((2*d) • e) = 4*d^2 := by
    calc
      _ = (4*d^2)*dot e e := by simp [dot, smul_eq_mul]; ring
      _ = _ := by rw [he, mul_one]
  rw [he', hN] at hmixed
  have hnegative := adaptive_ratio_strict hd hE hEd hL ha hc hρ hρ₀ hδ
    (show (0:ℝ) ≤ 2*c*δ^2 by positivity)
  have hmargin := mul_le_mul_of_nonneg_left hW (show 0 ≤ 4*δ^2 by positivity)
  have hmixed_nonneg : 0 ≤ 4*a*δ*|dot N W-2*L^2*d*dot e f| := by positivity
  refine ⟨sign, hsign, ?_⟩
  linarith only [hmixed,hnegative,hmargin,hmixed_nonneg]


/-- The price bound initializes the radius when the squared excess is at most
a small multiple of the cube of the separation. -/
theorem radius_iteration_initial {d E A k : ℝ}
    (hd : 0 < d) (hA : 0 ≤ A) (hE : E^2 ≤ k*d^3) :
    let R := A*(d+E/d)
    E*R ≤ A*(E/d+k)*d^2 ∧ R^2 ≤ 2*A^2*(d+k)*d := by
  dsimp only
  have hd0 := hd.ne'
  have hdiv : (E/d)^2 ≤ k*d := by
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hd)).2 (by nlinarith only [hE])
  have hED : E*(E/d) ≤ k*d^2 := by
    have h := mul_le_mul_of_nonneg_right hdiv hd.le
    have eq : (E/d)^2*d = E*(E/d) := by
      field_simp
      ring
    rw [eq] at h
    nlinarith only [h]
  have hlinear : E/d*d^2 = E*d := by
    field_simp
    ring
  constructor
  · have h := mul_le_mul_of_nonneg_left hED hA
    rw [show A*(E/d+k)*d^2 = A*(E*d+k*d^2) by rw [← hlinear]; ring]
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_left
      (show (d+E/d)^2 ≤ 2*(d+k)*d by nlinarith only [hdiv, sq_nonneg (d-E/d)])
      (sq_nonneg A)
    nlinarith only [h]

/-- The displacement scale for the inward return is small compared with
every radius between the stopping radius and the initial radius. -/
theorem radius_iteration_margins {d E R R₀ ε : ℝ}
    (hd : 0 < d) (hE : 0 ≤ E) (hR : 0 ≤ R) (hRR₀ : R ≤ R₀)
    (hsmall : d ≤ ε*R) (hbig : E*R₀ ≤ ε*d^2) :
    d+E*R^2/d^2 ≤ 2*ε*R := by
  have hprod : E*R ≤ ε*d^2 := (mul_le_mul_of_nonneg_left hRR₀ hE).trans hbig
  have hdiv : E*R^2/d^2 ≤ ε*R := (div_le_iff₀ (sq_pos_of_pos hd)).2
    (by nlinarith only [mul_le_mul_of_nonneg_right hprod hR])
  linarith only [hsmall,hdiv]

/-- A radius that can be halved uniformly reaches the stopping interval. -/
theorem radius_iteration_stop {base R₀ : ℝ} (hbase : 0 < base)
    (hR₀ : base ≤ R₀) (Good : ℝ → Prop) (hGood : Good R₀)
    (hstep : ∀ R, 2*base ≤ R → R ≤ R₀ → Good R → Good (R/2)) :
    ∃ R, base ≤ R ∧ R < 2*base ∧ Good R := by
  have hRpos := hbase.trans_le hR₀
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < 2*base/R₀ by positivity) (show (1/2:ℝ) < 1 by norm_num)
  have aux : ∀ n : ℕ, ∀ R : ℝ, base ≤ R → R ≤ R₀ → Good R →
      (1/2:ℝ)^n*R < 2*base → ∃ S, base ≤ S ∧ S < 2*base ∧ Good S := by
    intro n
    induction n with
    | zero =>
      intro R hR _ hG hsmall
      exact ⟨R,hR,by simpa using hsmall,hG⟩
    | succ n ih =>
      intro R hR hbound hG hsmall
      by_cases hsmallR : R < 2*base
      · exact ⟨R,hR,hsmallR,hG⟩
      · have hlarge := le_of_not_gt hsmallR
        apply ih (R/2) (by linarith) (by linarith) (hstep R hlarge hbound hG)
        rw [pow_succ] at hsmall
        linarith only [hsmall, show (1/2:ℝ)^n*(R/2) = (1/2)^n*(1/2)*R by ring]
  exact aux n R₀ hR₀ le_rfl hGood ((lt_div_iff₀ hRpos).1 hn)

/-- In the signed coordinates of the seed secant, an inward auxiliary
correction dominates the scalar perturbation and the initial excess. -/
theorem radius_iteration_return {d E L a n v b M q x y : ℝ}
    (hd : 0 < d) (hE : 0 ≤ E) (hEd : E ≤ d) (hL : 0 ≤ L)
    (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hb : 0 < b) (hn : b*d ≤ n)
    (hv : |v| ≤ M*d) (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hMq : 8*M*q ≤ b) (hx : 0 ≤ x) (hx' : 8*x ≤ b*d)
    (hy : |y| ≤ q*x) (hN : n^2+v^2 = (2*L*d+E)^2)
    (hwin : 2*(4*L+1)*E < b*x) :
    (a*n-x)^2+(a*v+y)^2 < 4*L^2*(a*d)^2 := by
  have ha0 : 0 ≤ a := by linarith
  have ha2 : a^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 1+a by linarith)]
  have hbase : 0 ≤ (2*L*d+E)^2-4*L^2*d^2 := by
    nlinarith only [mul_nonneg (mul_nonneg hL hd.le) hE, sq_nonneg E]
  have hg := mul_le_mul_of_nonneg_right ha2 hbase
  have hEsq := mul_le_mul_of_nonneg_right hEd hE
  have hn₁ := mul_le_mul_of_nonneg_right hn hx
  have hn₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ n*x from
    mul_nonneg ((mul_nonneg hb.le hd.le).trans hn) hx)
  have hyx : |y| ≤ x := hy.trans (by simpa using mul_le_mul_of_nonneg_right hq' hx)
  have hysq : y^2 ≤ x^2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg y) hyx 2
  have hx_sq := mul_le_mul_of_nonneg_right hx' hx
  have hvy : v*y ≤ M*d*(q*x) := by
    calc
      v*y ≤ |v * y| := le_abs_self _
      _ = |v| * |y| := abs_mul _ _
      _ ≤ M*d*(q*x) := mul_le_mul hv hy (abs_nonneg _) (mul_nonneg hM hd.le)
  have havy : a*(v*y) ≤ M*d*(q*x) :=
    (mul_le_mul_of_nonneg_left hvy ha0).trans (by
      simpa using mul_le_mul_of_nonneg_right ha'
        (mul_nonneg (mul_nonneg hM hd.le) (mul_nonneg hq hx)))
  have hq_bound := mul_le_mul_of_nonneg_right hMq (mul_nonneg hd.le hx)
  have hw := mul_lt_mul_of_pos_right hwin hd
  have hidentity : (a*n-x)^2+(a*v+y)^2-4*L^2*(a*d)^2 =
      a^2*((2*L*d+E)^2-4*L^2*d^2)-2*a*(n*x)+2*a*(v*y)+x^2+y^2 := by
    calc
      _ = a^2*(n^2+v^2-4*L^2*d^2)-2*a*(n*x)+2*a*(v*y)+x^2+y^2 := by ring
      _ = _ := by rw [hN]
  nlinarith only [hidentity,hg,hEsq,hn₁,hn₂,hysq,hx_sq,havy,hq_bound,hw]

/-- The two initialization and improvement bounds force the exponent three
halves in their common range. -/
theorem radius_iteration_tradeoff {d E A R ε : ℝ}
    (hd : 0 < d) (hE : 0 ≤ E)
    (hlaunch : A*(E/d) ≤ R) (hreturn : E*R ≤ ε*d^2) :
    A*E^2 ≤ ε*d^3 := by
  have h := (mul_le_mul_of_nonneg_left hlaunch hE).trans hreturn
  have h' := mul_le_mul_of_nonneg_right h hd.le
  have hcancel : E*(A*(E/d))*d = A*E^2 := by field_simp; ring
  rw [hcancel] at h'
  nlinarith only [h']

/-- At the stopping radius the correction uses a vanishing fraction of the
quadratic gain, including at the endpoint exponent. -/
theorem radius_iteration_terminal {s k A ρ : ℝ} (hs : 0 < s) (hk : 0 ≤ k) :
    let d := s^4
    let E := k*s^6
    let δ := ρ*s^5*Real.sqrt (k+s^2)
    δ^2 = ρ^2*(d*E+d^3) ∧
      A*d*δ = (A*ρ*s*Real.sqrt (k+s^2))*d^2 ∧
      δ/d = ρ*s*Real.sqrt (k+s^2) := by
  have hs0 := hs.ne'
  dsimp only
  refine ⟨?_, by ring, ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  · field_simp
    ring

#print axioms KKM.SprayShrinkingAnchors.radius_iteration_initial
#print axioms KKM.SprayShrinkingAnchors.radius_iteration_margins
#print axioms KKM.SprayShrinkingAnchors.radius_iteration_stop
#print axioms KKM.SprayShrinkingAnchors.radius_iteration_return
#print axioms KKM.SprayShrinkingAnchors.radius_iteration_tradeoff
#print axioms KKM.SprayShrinkingAnchors.radius_iteration_terminal

#print axioms KKM.SprayShrinkingAnchors.short_radius_center_transfer
#print axioms KKM.SprayShrinkingAnchors.short_radius_center_bound
#print axioms KKM.SprayShrinkingAnchors.short_radius_launch
#print axioms KKM.SprayShrinkingAnchors.short_radius_symmetric_launch
#print axioms KKM.SprayShrinkingAnchors.short_radius_scales
#print axioms KKM.SprayShrinkingAnchors.short_radius_final_ratio

#print axioms KKM.SprayShrinkingAnchors.failed_price_null_pair
#print axioms KKM.SprayShrinkingAnchors.failed_price_wedge_witness
#print axioms KKM.SprayShrinkingAnchors.failed_price_shared_coordinate
#print axioms KKM.SprayShrinkingAnchors.failed_price_flat_wedge
#print axioms KKM.SprayShrinkingAnchors.failed_price_aux_tree_charge
#print axioms KKM.SprayShrinkingAnchors.failed_price_two_sided_slope
#print axioms KKM.SprayShrinkingAnchors.failed_price_split_loss_bound
#print axioms KKM.SprayShrinkingAnchors.failed_price_aux_at_scalar_cap

#print axioms KKM.SprayShrinkingAnchors.balanced_donor_weights
#print axioms KKM.SprayShrinkingAnchors.balanced_donor_tree_charge
#print axioms KKM.SprayShrinkingAnchors.balanced_donor_optimal_price
#print axioms KKM.SprayShrinkingAnchors.balanced_donor_mixed_cap
#print axioms KKM.SprayShrinkingAnchors.balanced_donor_budget
#print axioms KKM.SprayShrinkingAnchors.balanced_donor_wedge_charge
#print axioms KKM.SprayShrinkingAnchors.balanced_donor_touch
#print axioms KKM.SprayShrinkingAnchors.balanced_donor_off_axis_slack
#print axioms KKM.SprayShrinkingAnchors.balanced_donor_positive_control

#print axioms KKM.SprayShrinkingAnchors.two_donor_mass_bound
#print axioms KKM.SprayShrinkingAnchors.two_donor_normal_balance
#print axioms KKM.SprayShrinkingAnchors.two_donor_mixed_error
#print axioms KKM.SprayShrinkingAnchors.two_donor_merged_response
#print axioms KKM.SprayShrinkingAnchors.two_donor_merged_bend
#print axioms KKM.SprayShrinkingAnchors.two_donor_merged_price
#print axioms KKM.SprayShrinkingAnchors.two_donor_net_price_bound
#print axioms KKM.SprayShrinkingAnchors.two_donor_collinear_bend
#print axioms KKM.SprayShrinkingAnchors.two_donor_strip_exit
#print axioms KKM.SprayShrinkingAnchors.two_donor_positive_mixed_bend

#print axioms KKM.SprayShrinkingAnchors.zero_price_reverse_join
#print axioms KKM.SprayShrinkingAnchors.zero_price_reverse_scalar
#print axioms KKM.SprayShrinkingAnchors.zero_price_reverse_normal
#print axioms KKM.SprayShrinkingAnchors.zero_price_anchor_scales
#print axioms KKM.SprayShrinkingAnchors.zero_price_scaled_angle
#print axioms KKM.SprayShrinkingAnchors.zero_price_response_angle
#print axioms KKM.SprayShrinkingAnchors.zero_price_compensated_response

#print axioms KKM.SprayShrinkingAnchors.oblique_donor_return_fractions
#print axioms KKM.SprayShrinkingAnchors.oblique_donor_projection
#print axioms KKM.SprayShrinkingAnchors.oblique_donor_normal_balance
#print axioms KKM.SprayShrinkingAnchors.oblique_donor_mass
#print axioms KKM.SprayShrinkingAnchors.oblique_donor_seed_cap
#print axioms KKM.SprayShrinkingAnchors.oblique_donor_roof_price

#print axioms KKM.SprayShrinkingAnchors.off_chord_strip_bounds
#print axioms KKM.SprayShrinkingAnchors.off_chord_single_exit

#print axioms KKM.SprayShrinkingAnchors.off_chord_donor_projection
#print axioms KKM.SprayShrinkingAnchors.off_chord_donor_balance
#print axioms KKM.SprayShrinkingAnchors.off_chord_scalar_price
#print axioms KKM.SprayShrinkingAnchors.off_chord_mass_bound
#print axioms KKM.SprayShrinkingAnchors.off_chord_return_allowance

#print axioms KKM.SprayShrinkingAnchors.branch_two_stage_coefficient
#print axioms KKM.SprayShrinkingAnchors.chord_seed_weights_equal
#print axioms KKM.SprayShrinkingAnchors.weighted_branching_cancellation
#print axioms KKM.SprayShrinkingAnchors.opposite_branch_offer
#print axioms KKM.SprayShrinkingAnchors.branch_weights_price
#print axioms KKM.SprayShrinkingAnchors.branch_return_fraction

#print axioms KKM.SprayShrinkingAnchors.branching_midpoint
#print axioms KKM.SprayShrinkingAnchors.branching_chord_cancellation
#print axioms KKM.SprayShrinkingAnchors.branching_center_bound
#print axioms KKM.SprayShrinkingAnchors.branching_shift_and_loss
#print axioms KKM.SprayShrinkingAnchors.branching_inner_cap

#print axioms KKM.SprayShrinkingAnchors.vertex_cycle_commutator
#print axioms KKM.SprayShrinkingAnchors.perpendicular_vertex_rays
#print axioms KKM.SprayShrinkingAnchors.vertex_cycle_triple_noncommuting
#print axioms KKM.SprayShrinkingAnchors.reverse_vertex_cycle_variation
#print axioms KKM.SprayShrinkingAnchors.centered_cycle_mixture

#print axioms KKM.SprayShrinkingAnchors.exists_vertical_return_shift
#print axioms KKM.SprayShrinkingAnchors.vertical_return_deficit
#print axioms KKM.SprayShrinkingAnchors.vertical_return_gap_price
#print axioms KKM.SprayShrinkingAnchors.return_requires_one_sided_width

#print axioms KKM.SprayShrinkingAnchors.opposite_launch_return
#print axioms KKM.SprayShrinkingAnchors.opposite_return_difference
#print axioms KKM.SprayShrinkingAnchors.opposite_launch_height_recovery
#print axioms KKM.SprayShrinkingAnchors.anchor_secant_difference
#print axioms KKM.SprayShrinkingAnchors.opposite_return_retains_excess

#print axioms KKM.SprayShrinkingAnchors.edge_chord_slope_deficit
#print axioms KKM.SprayShrinkingAnchors.opposite_edge_transport_loss
#print axioms KKM.SprayShrinkingAnchors.transported_pinned_deficit
#print axioms KKM.SprayShrinkingAnchors.edge_shift_budget_amplitude
#print axioms KKM.SprayShrinkingAnchors.pinned_repair_retains_excess
#print axioms KKM.SprayShrinkingAnchors.precompensated_anchor_normal
#print axioms KKM.SprayShrinkingAnchors.pinned_pair_statistics
#print axioms KKM.SprayShrinkingAnchors.adaptive_mixed_term
#print axioms KKM.SprayShrinkingAnchors.adaptive_angular_necessary
#print axioms KKM.SprayShrinkingAnchors.critical_anchor_angle
#print axioms KKM.SprayShrinkingAnchors.anchor_projection_offset
#print axioms KKM.SprayShrinkingAnchors.restore_excess_bound
#print axioms KKM.SprayShrinkingAnchors.anchor_offset_bounds
#print axioms KKM.SprayShrinkingAnchors.precompensated_anchor_projection

#print axioms KKM.SprayShrinkingAnchors.exists_matched_fibers
#print axioms KKM.SprayShrinkingAnchors.retained_normal
#print axioms KKM.SprayShrinkingAnchors.contracted_excess
#print axioms KKM.SprayShrinkingAnchors.anchor_launch_slack
#print axioms KKM.SprayShrinkingAnchors.matched_center_bound

#print axioms KKM.SprayShrinkingAnchors.balanced_vertex_masses
#print axioms KKM.SprayShrinkingAnchors.paired_vertex_weight
#print axioms KKM.SprayShrinkingAnchors.match_vertex_response
#print axioms KKM.SprayShrinkingAnchors.pin_vertex_move
#print axioms KKM.SprayShrinkingAnchors.vertex_fraction_error
#print axioms KKM.SprayShrinkingAnchors.direct_vertex_loss
#print axioms KKM.SprayShrinkingAnchors.choose_vertex_step

#print axioms KKM.SprayShrinkingAnchors.finite_price_center_bound
#print axioms KKM.SprayShrinkingAnchors.adaptive_scales
#print axioms KKM.SprayShrinkingAnchors.adaptive_ratio_strict

end KKM.SprayShrinkingAnchors
