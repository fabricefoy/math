import SprayFiveArcJoins
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian

/-! Flat signed contact selection for degree-two planar profiles. -/

open Filter Set MeasureTheory Metric
open scoped Topology ContDiff NNReal

namespace KKM.SprayFlatContactSelection

open PlanarContactSelection

noncomputable section

/-- A smooth slope profile with identically vanishing third derivative is
quadratic. The coefficients can be read off at zero. -/
theorem quadratic_of_third_derivative_zero {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p)
    (h : ∀ t, iteratedDeriv 3 p t = 0) :
    ∃ a b c : ℝ, ∀ t, p t = a+b*t+c*t^2 := by
  have hd₂ := hp.differentiable_iteratedDeriv 2 (by exact_mod_cast (show (2 : ℕ) < 3 by decide))
  have hd₁ : Differentiable ℝ (deriv p) :=
    by simpa only [iteratedDeriv_one] using hp.differentiable_iteratedDeriv 1 (by exact_mod_cast (show (1 : ℕ) < 3 by decide))
  have he₂ : iteratedDeriv 2 p = deriv (deriv p) := by
    rw [show (2 : ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  have hc : ∀ t, iteratedDeriv 2 p t = iteratedDeriv 2 p 0 :=
    fun t => is_const_of_deriv_eq_zero hd₂ (fun t => by rw [← iteratedDeriv_succ]; exact h t) t 0
  let k := iteratedDeriv 2 p 0
  have h₂ : ∀ t, HasDerivAt (deriv p) k t := by
    intro t
    have H := (hd₁ t).hasDerivAt
    rw [← he₂] at H
    rw [hc t] at H
    exact H
  let g := fun t => deriv p t-(deriv p 0+k*t)
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have hh := ((hasDerivAt_id t).const_mul k).const_add (deriv p 0)
    simpa only [id_eq,mul_one,sub_self] using (h₂ t).sub hh
  have hb (t : ℝ) : deriv p t = deriv p 0+k*t := by
    have hh := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
      (fun x => (hg x).deriv) t 0
    dsimp only [g] at hh
    linarith
  let f := fun t => p t-(p 0+deriv p 0*t+(k/2)*t^2)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have h₁ := ((hasDerivAt_id t).const_mul (deriv p 0)).const_add (p 0)
    have h₂ := ((hasDerivAt_id t).pow 2).const_mul (k/2)
    convert (((hp.differentiable (by norm_num)) t).hasDerivAt.sub (h₁.add h₂)) using 1
    rw [hb t]
    simp only [id_eq]
    ring
  refine ⟨p 0,deriv p 0,k/2,fun t => ?_⟩
  have hh := is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt)
    (fun x => (hf x).deriv) t 0
  dsimp only [f] at hh
  rw [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_self] at hh
  exact sub_eq_zero.mp hh

private abbrev finiteKernel (p : ℝ → ℝ) := slopeKernel p (deriv p)

theorem finiteKernel_straddles_diagonal {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p)
    {t : ℝ} (ht : iteratedDeriv 3 p t ≠ 0) :
    ∃ a b : ℝ, a ≠ t ∧ b ≠ t ∧
      finiteKernel p t a < iteratedDeriv 2 p t/2 ∧
      iteratedDeriv 2 p t/2 < finiteKernel p t b := by
  obtain ⟨⟨b,_,hb⟩,⟨a,_,ha⟩⟩ := diagonal_has_both_signs
    (extendedSlopeKernel_deriv_diagonal hp t) (div_ne_zero ht (by norm_num)) (univ_mem : univ ∈ 𝓝 t)
  have ha' : a ≠ t := fun he => (lt_irrefl _ (he ▸ ha))
  have hb' : b ≠ t := fun he => (lt_irrefl _ (he ▸ hb))
  simp only [extendedSlopeKernel,if_pos rfl,if_neg ha',if_neg hb'] at ha hb
  exact ⟨a,b,ha',hb',ha,hb⟩

/-- In the chart `(u,1)`, the direction transverse to the base at slope
zero includes every direction except the base line itself. -/
private abbrev reciprocalKernel (p q : ℝ → ℝ) := PlanarContactSelection.reciprocalKernel q p (deriv p)

theorem reciprocalKernel_hasDerivAt_base {p q : ℝ → ℝ} {t u : ℝ}
    (hp : DifferentiableAt ℝ p t) (hd : DifferentiableAt ℝ (deriv p) t)
    (hu : 1-t*u ≠ 0) :
    HasDerivAt (fun s => reciprocalKernel p q s u)
      (u*(2*reciprocalKernel p q t u-deriv (deriv p) t)/(1-t*u)) t :=
  reciprocalKernel_deriv_base hu hp.hasDerivAt hd.hasDerivAt

/-- If an extremum envelope is differentiable, every active branch has
the same base derivative as the envelope. -/
theorem derivative_at_active_branch {M f : ℝ → ℝ} {t m d : ℝ}
    (hM : HasDerivAt M m t) (hf : HasDerivAt f d t)
    (heq : M t = f t)
    (h : (∀ᶠ s in 𝓝 t, f s ≤ M s) ∨ (∀ᶠ s in 𝓝 t, M s ≤ f s)) : m = d := by
  have Hd := hM.sub hf
  have hz : (fun s => M s-f s) t = 0 := sub_eq_zero.mpr heq
  have he : m-d = 0 := by
    rcases h with h | h
    · have hmin : IsLocalMin (fun s => M s-f s) t := by
        exact h.mono fun s hs => by rw [hz]; exact sub_nonneg.mpr hs
      exact hmin.hasDerivAt_eq_zero Hd
    · have hmax : IsLocalMax (fun s => M s-f s) t := by
        exact h.mono fun s hs => by rw [hz]; exact sub_nonpos.mpr hs
      exact hmax.hasDerivAt_eq_zero Hd
  exact sub_eq_zero.mp he

theorem reciprocalKernel_unique_active {p q M : ℝ → ℝ} {t u v : ℝ}
    (hp : DifferentiableAt ℝ p t) (hd : DifferentiableAt ℝ (deriv p) t)
    (hM : DifferentiableAt ℝ M t) (hu : 1-t*u ≠ 0) (hv : 1-t*v ≠ 0)
    (hl : 2*M t-deriv (deriv p) t ≠ 0)
    (h₁ : M t = reciprocalKernel p q t u)
    (h₂ : M t = reciprocalKernel p q t v)
    (hsign : (∀ᶠ s in 𝓝 t, reciprocalKernel p q s u ≤ M s ∧ reciprocalKernel p q s v ≤ M s) ∨
      (∀ᶠ s in 𝓝 t, M s ≤ reciprocalKernel p q s u ∧ M s ≤ reciprocalKernel p q s v)) :
    u = v := by
  have hb₁ := hsign.imp (fun h => h.mono fun _ hi => hi.1) (fun h => h.mono fun _ hi => hi.1)
  have hb₂ := hsign.imp (fun h => h.mono fun _ hi => hi.2) (fun h => h.mono fun _ hi => hi.2)
  have e₁ := derivative_at_active_branch hM.hasDerivAt (reciprocalKernel_hasDerivAt_base hp hd hu) h₁ hb₁
  have e₂ := derivative_at_active_branch hM.hasDerivAt (reciprocalKernel_hasDerivAt_base hp hd hv) h₂ hb₂
  rw [← h₁] at e₁
  rw [← h₂] at e₂
  have he := e₁.symm.trans e₂
  have heq := (div_eq_div_iff hu hv).mp he
  apply (mul_right_cancel₀ hl)
  linear_combination heq

/-- In the reciprocal chart the numerator of the mixed derivative at any
stationary direction is exactly the discrepancy from the diagonal. -/
theorem reciprocalKernel_hasDerivAt_base_rate {p q : ℝ → ℝ} {t u : ℝ}
    (hu : 1-t*u ≠ 0)
    (hstationary : HasDerivAt (reciprocalKernel p q t) 0 u) :
    HasDerivAt
      (fun s => s*(2*reciprocalKernel p q t s-deriv (deriv p) t)/(1-t*s))
      ((2*reciprocalKernel p q t u-deriv (deriv p) t)/(1-t*u)^2) u := by
  have hD := ((hasDerivAt_id u).const_mul t).const_sub 1
  have hN := (hasDerivAt_id u).mul ((hstationary.const_mul 2).sub_const (deriv (deriv p) t))
  convert hN.div hD hu using 1
  simp only [id_eq]
  field_simp
  ring

private theorem zero_graph_at {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 1 F p)
    (hx : fderiv ℝ F p (1,0) ≠ 0) :
    ∃ O T, IsOpen O ∧ p ∈ O ∧ ∀ q ∈ O,
      F q = 0 → T q.2 = q.1 ∧ (fderiv ℝ F q (0,1) = 0 → HasDerivAt T 0 q.2) := by
  let L := fderiv ℝ F p
  let a := L (1,0)
  let b := L (0,1)
  have ha : a ≠ 0 := hx
  let f := fun q : ℝ × ℝ => (q.2,F q)
  have hfc : ContDiffAt ℝ 1 f p := contDiffAt_snd.prodMk hF
  have hfa : HasFDerivAt f ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod L) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk (hF.differentiableAt le_rfl).hasFDerivAt
  have hL (q : ℝ × ℝ) : L q = a*q.1+b*q.2 := by
    have he : q.1 • ((1,0) : ℝ × ℝ)+q.2 • ((0,1) : ℝ × ℝ) = q := by ext <;> simp
    calc
      _ = L (q.1 • (1,0)+q.2 • (0,1)) := congrArg L he.symm
      _ = _ := by simp only [a,b,map_add,map_smul,smul_eq_mul]; ring
  have hbij : Function.Bijective ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod L) := by
    constructor
    · intro u v h
      have h₁ : u.2 = v.2 := congrArg Prod.fst h
      have h₂ : L u = L v := congrArg Prod.snd h
      rw [hL,hL,h₁,add_left_inj] at h₂
      exact Prod.ext (mul_left_cancel₀ ha h₂) h₁
    · intro q
      refine ⟨((q.2-b*q.1)/a,q.1),Prod.ext rfl ?_⟩
      change L ((q.2-b*q.1)/a,q.1) = q.2
      rw [hL]
      field_simp [ha]
  let D := (LinearEquiv.ofBijective ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod L).toLinearMap
    hbij).toContinuousLinearEquiv
  have hD : HasFDerivAt f (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := hfa
  let e := hfc.toPartialHomeomorph f hD le_rfl
  have hp : p ∈ e.source := hfc.mem_toPartialHomeomorph_source hD le_rfl
  have hc : ContDiffAt ℝ 1 e.symm (f p) := hfc.to_localInverse hD le_rfl
  obtain ⟨S,hSs,hSo,hSp⟩ := _root_.mem_nhds_iff.mp (hc.eventually (by decide : (1 : WithTop ℕ∞) ≠ ∞))
  have hSN : IsOpen (e.target ∩ S) := e.open_target.inter hSo
  let G := {q : ℝ × ℝ | fderiv ℝ F q (1,0) ≠ 0 ∧ ContDiffAt ℝ 1 F q}
  have hG : IsOpen G := isOpen_iff_mem_nhds.mpr fun q hq => by
    have hqC : ContDiffAt ℝ 1 F q := hq.2
    have hDq := (hqC.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).continuous.continuousAt.tendsto.comp hDq.tendsto |>.eventually (isOpen_ne.mem_nhds hq.1)).and
      (hqC.eventually (by decide))
  let O := e.source ∩ f ⁻¹' (e.target ∩ S) ∩ G
  have hO₁ : IsOpen (e.source ∩ f ⁻¹' (e.target ∩ S)) := by
    apply e.continuousOn_toFun.isOpen_inter_preimage e.open_source hSN
  let T := fun u => (e.symm (u,0)).1
  refine ⟨O,T,hO₁.inter hG,⟨⟨hp,e.map_source hp,hSp⟩,hx,hF⟩,?_⟩
  intro q hq hFq
  have hqf : f q = (q.2,0) := Prod.ext rfl hFq
  have hi : (q.2,0) ∈ e.target := hqf ▸ hq.1.2.1
  have hs : (q.2,0) ∈ S := hqf ▸ hq.1.2.2
  have inv : e.symm (q.2,0) = q := by rw [← hqf]; exact e.left_inv hq.1.1
  have hT : T q.2 = q.1 := congrArg Prod.fst inv
  refine ⟨hT,?_⟩
  intro hder
  have hg : ContDiffAt ℝ 1 (fun u : ℝ => (u,(0 : ℝ))) q.2 := contDiffAt_id.prodMk contDiffAt_const
  have hReg : ContDiffAt ℝ 1 e.symm (q.2,0) := hSs hs
  have HH : ContDiffAt ℝ 1 (fun u : ℝ => e.symm (u,0)) q.2 := hReg.comp q.2 hg
  have hTd : DifferentiableAt ℝ T q.2 :=
    (contDiffAt_fst.comp q.2 HH).differentiableAt le_rfl
  have hj : ∀ᶠ u in 𝓝 q.2, F (T u,u) = 0 := by
    have htarget := hg.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hi)
    filter_upwards [htarget] with u hu
    have H := e.right_inv hu
    change ((e.symm (u,0)).2,F (e.symm (u,0))) = (u,0) at H
    have he : (T u,u) = e.symm (u,0) := Prod.ext rfl (congrArg Prod.fst H).symm
    rw [he]
    exact congrArg Prod.snd H
  have hFder := (show ContDiffAt ℝ 1 F q from hq.2.2).differentiableAt le_rfl |>.hasFDerivAt
  have hEq : (T q.2,q.2) = q := Prod.ext hT rfl
  have hD' : HasDerivAt (fun u : ℝ => F (T u,u)) (fderiv ℝ F q (deriv T q.2,1)) q.2 :=
    hFder.comp_hasDerivAt_of_eq _ (hTd.hasDerivAt.prodMk (hasDerivAt_id _)) hEq.symm
  have hzero := (hD'.congr_of_eventuallyEq (show (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 q.2]
      (fun u => F (T u,u)) from hj.mono fun _ h => h.symm)).deriv
  rw [deriv_const] at hzero
  have hne : fderiv ℝ F q (1,0) ≠ 0 := hq.2.1
  have heq : (deriv T q.2,1) = deriv T q.2 • ((1,0) : ℝ × ℝ)+(0,1) := by ext <;> simp
  rw [heq,map_add,map_smul,smul_eq_mul,hder,add_zero] at hzero
  exact (mul_eq_zero.mp hzero.symm).resolve_right hne ▸ hTd.hasDerivAt

/-- For a smooth equation in two variables, the parameters of stationary
zeros with nonzero derivative in the parameter form a null set. -/
theorem degenerate_zeros_null (F : ℝ × ℝ → ℝ) :
    volume (Prod.fst '' {p | ContDiffAt ℝ 1 F p ∧ F p = 0 ∧
      fderiv ℝ F p (1,0) ≠ 0 ∧ fderiv ℝ F p (0,1) = 0}) = 0 := by
  classical
  let S := {p | ContDiffAt ℝ 1 F p ∧ F p = 0 ∧
    fderiv ℝ F p (1,0) ≠ 0 ∧ fderiv ℝ F p (0,1) = 0}
  have hx (p : S) : ∃ O T, IsOpen O ∧ (p : ℝ × ℝ) ∈ O ∧ ∀ q ∈ O,
      F q = 0 → T q.2 = q.1 ∧ (fderiv ℝ F q (0,1) = 0 → HasDerivAt T 0 q.2) :=
    zero_graph_at p.2.1 p.2.2.2.1
  choose O T ho hm hg using hx
  have hc : S ⊆ ⋃ p, O p := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hm ⟨p,hp⟩⟩
  obtain ⟨J,hJ,hcover⟩ := (isLindelof_iff_isLindelof_univ.mpr (isLindelof_univ (X := S))).elim_countable_subcover O ho hc
  let C (p : S) : Set ℝ := {u | HasDerivAt (T p) 0 u}
  have hnull (p : S) : volume (T p '' C p) = 0 := critical_values_null (fun _ h => h)
  have hsub : Prod.fst '' S ⊆ ⋃ p ∈ J, T p '' C p := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hcover hq)
    obtain ⟨hpJ,hqO⟩ := mem_iUnion.mp hp
    obtain ⟨he,hde⟩ := hg p q hqO hq.2.1
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hpJ,q.2,hde hq.2.2.2,he⟩⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hJ).mpr (fun p _ => hnull p))

/-- A nonquadratic homogeneous planar profile has a nonzero third
derivative in the finite slope chart. -/
theorem exists_nonzero_slope_third_derivative
    (P : ℝ × ℝ → ℝ) (hc : Continuous P)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    (hq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ, P w = a*w.1^2+b*w.1*w.2+c*w.2^2)
    (hp : ContDiff ℝ 3 (fun t => P (1,t))) :
    ∃ t : ℝ, iteratedDeriv 3 (fun t => P (1,t)) t ≠ 0 := by
  by_contra! h
  obtain ⟨a,b,c,h⟩ := quadratic_of_third_derivative_zero hp h
  have hxy (x y : ℝ) (hx : x ≠ 0) : P (x,y) = a*x^2+b*x*y+c*y^2 := by
    have H := hP (1,y/x) x
    rw [show x • ((1,y/x) : ℝ × ℝ) = (x,y) by
      apply Prod.ext
      · simp
      · change x*(y/x) = y
        field_simp] at H
    rw [H,h]
    field_simp
    ring
  refine hq ⟨a,b,c,?_⟩
  rintro ⟨x,y⟩
  by_cases hx : x = 0
  · subst x
    have H : Tendsto (fun x : ℝ => P (x,y)) (𝓝[>] 0) (𝓝 (P (0,y))) :=
      (hc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have H' : Tendsto (fun x : ℝ => a*x^2+b*x*y+c*y^2) (𝓝[>] 0)
        (𝓝 (a*0^2+b*0*y+c*y^2)) :=
      (show Continuous (fun x : ℝ => a*x^2+b*x*y+c*y^2) by fun_prop).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique H (H'.congr' ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from
      self_mem_nhdsWithin).mono fun x hx => (hxy x y hx.ne').symm))
  · exact hxy x y hx

private theorem reciprocalKernel_eq_finite {P : ℝ × ℝ → ℝ}
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w) {t u : ℝ}
    (hu : u ≠ 0) (hnt : 1-t*u ≠ 0) :
    reciprocalKernel (fun t => P (1,t)) (fun u => P (u,1)) t u =
      finiteKernel (fun t => P (1,t)) t (1/u) := by
  have he := hP (1,1/u) u
  rw [show u • ((1,1/u) : ℝ × ℝ) = (u,1) by
    apply Prod.ext
    · simp
    · change u*(1/u) = 1
      field_simp] at he
  have hs : 1/u-t ≠ 0 := by
    intro h
    apply hnt
    calc
      1-t*u = (1/u-t)*u := by field_simp; ring
      _ = 0 := by rw [h,zero_mul]
  unfold reciprocalKernel PlanarContactSelection.reciprocalKernel finiteKernel slopeKernel
  dsimp only
  rw [he,show 1/u-t = (1-t*u)/u by field_simp; ring]
  field_simp [hu,hnt]
  ring

/-- The second derivative bound controls all divided differences of nearby
slopes at once, including slopes arbitrarily close to the diagonal. -/
theorem finiteKernel_near_zero {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ t s : ℝ, |t| ≤ ρ → |s| ≤ ρ → s ≠ t →
      |finiteKernel p t s-deriv (deriv p) 0/2| ≤ ε := by
  have hd₂ : Continuous (deriv (deriv p)) := by
    rw [← (iteratedDeriv_one (f := p)),← iteratedDeriv_succ]
    exact hp.continuous_iteratedDeriv 2 (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  let k := deriv (deriv p) 0
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (hd₂.continuousAt.tendsto
    (ball_mem_nhds k hε))
  have hd₁ : Differentiable ℝ (deriv p) := by
    simpa only [iteratedDeriv_one] using hp.differentiable_iteratedDeriv 1
      (by exact_mod_cast (show (1 : ℕ) < 3 by decide))
  let q := fun x : ℝ => (k/2)*x^2
  let q₁ := fun x : ℝ => k*x
  have hq₁ (x : ℝ) : HasDerivAt q (q₁ x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (k/2) using 1
    dsimp [q₁]
    ring
  have hq₂ (x : ℝ) : HasDerivAt q₁ k x := by
    simpa [q₁] using (hasDerivAt_id x).const_mul k
  refine ⟨δ/2,half_pos hδ,fun t s ht hs hst => ?_⟩
  have hull : uIcc t s ⊆ Icc (-(δ/2)) (δ/2) :=
    uIcc_subset_Icc (abs_le.mp ht) (abs_le.mp hs)
  have HB (x : ℝ) (hx : x ∈ uIcc t s) : |deriv (deriv p) x-k| ≤ ε := by
    have ht := (abs_le.mpr (hull hx)).trans_lt (half_lt_self hδ)
    have H := hB (show x ∈ ball 0 δ by simpa [Real.norm_eq_abs] using ht)
    exact (show |deriv (deriv p) x-k| < ε by simpa [Real.dist_eq] using H).le
  have H := KKM.SprayFiveArcDescent.slopeKernel_perturbation hst
    (fun x _ => ((hp.differentiable (by norm_num)) x).hasDerivAt) (fun x _ => hq₁ x)
    (fun x _ => (hd₁ x).hasDerivAt) (fun x _ => hq₂ x) HB
  have hqK : slopeKernel q q₁ t s = k/2 := by
    unfold slopeKernel q q₁
    field_simp [sub_ne_zero.mpr hst]
    ring
  rwa [hqK] at H

/-- Fix a compact competitor interval transverse to the chosen base.
Both signs have a strict gap from every direction outside it. -/
theorem exists_reciprocal_window
    {P : ℝ × ℝ → ℝ} (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w) :
    let p := fun t : ℝ => P (1,t)
    let q := fun u : ℝ => P (u,1)
    ContDiff ℝ 3 p → iteratedDeriv 3 p 0 ≠ 0 →
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∃ uLo ∈ Ioo (-R) R, ∃ uHi ∈ Ioo (-R) R,
      (∀ t ∈ Icc (-δ) δ, ∀ u ∈ Icc (-R) R, 1-t*u ≠ 0) ∧
      (∀ t ∈ Icc (-δ) δ,
        reciprocalKernel p q t uLo < deriv (deriv p) t/2 ∧
        deriv (deriv p) t/2 < reciprocalKernel p q t uHi ∧
        (∀ u : ℝ, R ≤ |u| → 1-t*u ≠ 0 →
          reciprocalKernel p q t uLo < reciprocalKernel p q t u ∧
          reciprocalKernel p q t u < reciprocalKernel p q t uHi) ∧
        (t ≠ 0 → reciprocalKernel p q t uLo < finiteKernel p t 0 ∧
          finiteKernel p t 0 < reciprocalKernel p q t uHi)) := by
  intro p q hp h₀
  let d := deriv (deriv p) 0/2
  have he₂ : iteratedDeriv 2 p = deriv (deriv p) := by
    rw [show (2 : ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  obtain ⟨l,b,hl,hb,hLo,hHi⟩ := finiteKernel_straddles_diagonal hp h₀
  rw [he₂] at hLo hHi
  let uLo := l⁻¹
  let uHi := b⁻¹
  have hlink (s : ℝ) (hs : s ≠ 0) :
      reciprocalKernel p q 0 s⁻¹ = finiteKernel p 0 s := by
    rw [reciprocalKernel_eq_finite hP (inv_ne_zero hs) (by simp)]
    simp [p]
  have hneg : reciprocalKernel p q 0 uLo < d := by rwa [hlink l hl]
  have hpos : d < reciprocalKernel p q 0 uHi := by rwa [hlink b hb]
  let ε := min (d-reciprocalKernel p q 0 uLo) (reciprocalKernel p q 0 uHi-d)/4
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr hneg) (sub_pos.mpr hpos)) (by norm_num)
  have hminLo : ε*4 ≤ d-reciprocalKernel p q 0 uLo := by
    have H := min_le_left (d-reciprocalKernel p q 0 uLo) (reciprocalKernel p q 0 uHi-d)
    dsimp [ε]
    linarith only [H]
  have hminHi : ε*4 ≤ reciprocalKernel p q 0 uHi-d := by
    have H := min_le_right (d-reciprocalKernel p q 0 uLo) (reciprocalKernel p q 0 uHi-d)
    dsimp [ε]
    linarith only [H]
  obtain ⟨ρ,hρ,hnear⟩ := finiteKernel_near_zero hp hε
  let R := max ρ⁻¹ (1+max |uLo| |uHi|)
  have hR : 0 < R := (inv_pos.mpr hρ).trans_le (le_max_left _ _)
  have hRM : ρ⁻¹ ≤ R := le_max_left _ _
  have hmax : max |uLo| |uHi| < R := (lt_add_of_pos_left _ zero_lt_one).trans_le (le_max_right _ _)
  have huLo : uLo ∈ Ioo (-R) R := abs_lt.mp ((le_max_left _ _).trans_lt hmax)
  have huHi : uHi ∈ Ioo (-R) R := abs_lt.mp ((le_max_right _ _).trans_lt hmax)
  have contBase (u : ℝ) : ContinuousAt (fun t => reciprocalKernel p q t u) 0 := by
    have hd : Differentiable ℝ (deriv p) := by
      simpa only [iteratedDeriv_one] using hp.differentiable_iteratedDeriv 1
        (by exact_mod_cast (show (1 : ℕ) < 3 by decide))
    exact (reciprocalKernel_hasDerivAt_base (hp.differentiable (by norm_num) 0) (hd 0) (by simp)).continuousAt
  have contD : Continuous (fun t => deriv (deriv p) t/2) := by
    simp only [← he₂]
    exact (hp.continuous_iteratedDeriv 2 (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))).div_const _
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), reciprocalKernel p q t uLo < d-2*ε :=
    (contBase uLo).tendsto.eventually_lt_const (by linarith [hminLo])
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), d+2*ε < reciprocalKernel p q t uHi :=
    (contBase uHi).tendsto.eventually_const_lt (by linarith [hminHi])
  have h₃ : ∀ᶠ t in 𝓝 (0 : ℝ), |deriv (deriv p) t/2-d| < ε :=
    contD.continuousAt.preimage_mem_nhds (ball_mem_nhds d hε)
  obtain ⟨e,he,hclose⟩ := Metric.mem_nhds_iff.mp (h₁.and (h₂.and h₃))
  let δ := min (e/2) (min ρ ((1/2)/R))
  have hδ : 0 < δ := lt_min (half_pos he) (lt_min hρ (div_pos (by norm_num) hR))
  have hδρ : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hδR : δ*R ≤ 1/2 :=
    (le_div_iff₀ hR).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨R,δ,hR,hδ,uLo,huLo,uHi,huHi,?_,?_⟩
  · intro t ht u hu hz
    have hM : |t*u| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr ht) (abs_le.mpr hu) (abs_nonneg _) hδ.le).trans hδR
    have heq : t*u = 1 := by linarith
    norm_num [heq] at hM
  · intro t ht
    have he' : t ∈ ball 0 e := by
      rw [mem_ball,Real.dist_eq,sub_zero]
      exact (abs_le.mpr ht).trans_lt ((min_le_left _ _).trans_lt (half_lt_self he))
    obtain ⟨H₁,H₂,H₃⟩ := hclose he'
    change reciprocalKernel p q t uLo < d-2*ε at H₁
    change d+2*ε < reciprocalKernel p q t uHi at H₂
    change |deriv (deriv p) t/2-d| < ε at H₃
    have hT := (abs_le.mpr ht).trans hδρ
    refine ⟨by linarith [(abs_lt.mp H₃).1],by linarith [(abs_lt.mp H₃).2],?_,?_⟩
    · intro u hu hn
      have hu₀ : u ≠ 0 := fun h => by rw [h,abs_zero] at hu; exact (not_le_of_gt hR) hu
      have huρ : |1/u| ≤ ρ := by
        rw [abs_div,abs_one]
        have hp : 0 < |u| := abs_pos.mpr hu₀
        have h := (inv_le_comm₀ hρ hp).mp (hRM.trans hu)
        simpa [one_div] using h
      have hneq : 1/u ≠ t := by
        intro ht
        apply hn
        rw [← ht]
        field_simp
      have H := abs_le.mp (hnear t (1/u) hT huρ hneq)
      have hh : reciprocalKernel p q t u = finiteKernel p t (1/u) :=
        reciprocalKernel_eq_finite hP hu₀ hn
      change -ε ≤ finiteKernel p t (1/u)-d ∧ finiteKernel p t (1/u)-d ≤ ε at H
      rw [hh]
      exact ⟨by linarith only [H.1,H₁,hε],by linarith only [H.2,H₂,hε]⟩
    · intro h
      have H := abs_le.mp (hnear t 0 hT (by simpa using hρ.le) (Ne.symm h))
      change -ε ≤ finiteKernel p t 0-d ∧ finiteKernel p t 0-d ≤ ε at H
      exact ⟨by linarith only [H.1,H₁,hε],by linarith only [H.2,H₂,hε]⟩

private def partialU (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ K q (0,1)

private theorem hasDerivAt_slice_t {K : ℝ × ℝ → ℝ} {t u : ℝ}
    (h : DifferentiableAt ℝ K (t,u)) :
    HasDerivAt (fun s => K (s,u)) (fderiv ℝ K (t,u) (1,0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))

private theorem hasDerivAt_slice_u {K : ℝ × ℝ → ℝ} {t u : ℝ}
    (h : DifferentiableAt ℝ K (t,u)) :
    HasDerivAt (fun s => K (t,s)) (partialU K (t,u)) u :=
  h.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))

private theorem partialU_smooth {K : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hK : ContDiffAt ℝ 2 K z) : ContDiffAt ℝ 1 (partialU K) z :=
  (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).contDiff.contDiffAt.comp z
    (hK.fderiv_right (m := 1) (by norm_num))

theorem reciprocalStationary_mixed {p q : ℝ → ℝ} {t u : ℝ}
    (hp : Differentiable ℝ p) (hd : Differentiable ℝ (deriv p))
    (hu : 1-t*u ≠ 0)
    (hK : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => reciprocalKernel p q z.1 z.2) (t,u))
    (hcrit : HasDerivAt (reciprocalKernel p q t) 0 u) :
    fderiv ℝ (partialU (fun z => reciprocalKernel p q z.1 z.2)) (t,u) (1,0) =
      (2*reciprocalKernel p q t u-deriv (deriv p) t)/(1-t*u)^2 := by
  let K := fun z : ℝ × ℝ => reciprocalKernel p q z.1 z.2
  let D := fderiv ℝ (fderiv ℝ K) (t,u)
  have hD : HasFDerivAt (fderiv ℝ K) D (t,u) :=
    ((hK.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hS := second_derivative_symmetric_of_eventually
    ((hK.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun z hz =>
      (hz.differentiableAt (by norm_num)).hasFDerivAt) hD (1,0) (0,1)
  have h1 : HasFDerivAt (partialU K)
      ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).comp D) (t,u) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).hasFDerivAt.comp _ hD
  let Ft := fun z : ℝ × ℝ => fderiv ℝ K z (1,0)
  have h2 : HasFDerivAt Ft
      ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).comp D) (t,u) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).hasFDerivAt.comp _ hD
  have h2u := h2.comp_hasDerivAt u ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))
  have he : (fun s => s*(2*reciprocalKernel p q t s-deriv (deriv p) t)/(1-t*s))
      =ᶠ[𝓝 u] (fun s => Ft (t,s)) := by
    have h1 : ∀ᶠ s in 𝓝 u, 1-t*s ≠ 0 :=
      (show Continuous (fun s => 1-t*s) by fun_prop).continuousAt.tendsto.eventually
        (isOpen_ne.mem_nhds hu)
    have hcont : Continuous (fun s : ℝ => (t,s)) := continuous_const.prodMk continuous_id
    have h2 := (hcont.continuousAt (x := u)).tendsto.eventually
      (hK.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))
    filter_upwards [h1,h2] with s hs H
    exact (reciprocalKernel_hasDerivAt_base (hp t) (hd t) hs).unique
      (hasDerivAt_slice_t (H.differentiableAt (by norm_num)))
  have H := h2u.unique ((reciprocalKernel_hasDerivAt_base_rate hu hcrit).congr_of_eventuallyEq he.symm)
  rw [h1.fderiv]
  exact hS.trans H

private theorem reciprocalKernel_smooth {p q : ℝ → ℝ} (hp : ContDiff ℝ 3 p)
    (hq : ContDiff ℝ 2 q) (t u : ℝ) (hu : 1-t*u ≠ 0) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => reciprocalKernel p q z.1 z.2) (t,u) := by
  have hdp : ContDiff ℝ 2 (deriv p) :=
    contDiffOn_univ.mp (hp.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
  have hfst : ContDiffAt ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) (t,u) := contDiffAt_fst
  have hsnd : ContDiffAt ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) (t,u) := contDiffAt_snd
  have H := hfst.mul hsnd
  have hD := (contDiffAt_const (c := (1 : ℝ))).sub H
  have hps : ContDiff ℝ 2 p := hp.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  have hP := hps.contDiffAt.comp (t,u) hfst
  have hQ := hq.contDiffAt.comp (t,u) contDiffAt_snd
  unfold reciprocalKernel PlanarContactSelection.reciprocalKernel
  exact ((hQ.sub (hP.mul (contDiffAt_snd.pow 2))).sub
    (((hdp.contDiffAt.comp (t,u) contDiffAt_fst).mul contDiffAt_snd).mul hD)).div
    (hD.pow 2) (pow_ne_zero _ hu)

private theorem exists_upper_envelope {K : ℝ → ℝ → ℝ} {J C : Set ℝ} {L : ℝ≥0}
    (hC : IsCompact C) (hne : C.Nonempty)
    (hk : ∀ t, ContinuousOn (K t) C)
    (hLip : ∀ u ∈ C, LipschitzOnWith L (fun t => K t u) J) :
    ∃ f : ℝ → ℝ, (∀ t, f t ∈ C ∧ ∀ u ∈ C, K t u ≤ K t (f t)) ∧
      LipschitzOnWith L (fun t => K t (f t)) J := by
  have H (t : ℝ) : ∃ u ∈ C, IsMaxOn (K t) C u := hC.exists_isMaxOn hne (hk t)
  choose f hf hm using H
  refine ⟨f,fun t => ⟨hf t,fun u hu => hm t hu⟩,?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t ht s hs
  simp only [Real.dist_eq,abs_le]
  have h₁ := (hLip (f t) (hf t)).dist_le_mul t ht s hs
  have h₂ := (hLip (f s) (hf s)).dist_le_mul t ht s hs
  rw [Real.dist_eq,Real.dist_eq,abs_le] at h₁ h₂
  have hmt : K t (f s) ≤ K t (f t) := hm t (hf s)
  have hms : K s (f t) ≤ K s (f s) := hm s (hf t)
  exact ⟨by linarith only [h₂.1,hmt],by linarith only [h₁.2,hms]⟩

/-- One parameter simultaneously admits a unique nondegenerate minimum
and maximum on the compact competitor interval. -/
theorem two_regular_reciprocal_extrema
    {p q : ℝ → ℝ} (hp : ContDiff ℝ 3 p) (hq : ContDiff ℝ 2 q)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hDen : ∀ t ∈ Icc (-δ) δ, ∀ u ∈ Icc (-R) R, 1-t*u ≠ 0)
    {lo hi : ℝ} (hlo : lo ∈ Ioo (-R) R) (hhi : hi ∈ Ioo (-R) R)
    (hGap : ∀ t ∈ Icc (-δ) δ,
      reciprocalKernel p q t lo < deriv (deriv p) t/2 ∧
      deriv (deriv p) t/2 < reciprocalKernel p q t hi ∧
      (∀ u : ℝ, R ≤ |u| → 1-t*u ≠ 0 →
        reciprocalKernel p q t lo < reciprocalKernel p q t u ∧
        reciprocalKernel p q t u < reciprocalKernel p q t hi)) :
    ∃ t ∈ Ioo (-δ) δ,
      let K := fun z : ℝ × ℝ => reciprocalKernel p q z.1 z.2
      ∃ u ∈ Ioo (-R) R, ∃ v ∈ Ioo (-R) R,
        (∀ s ∈ Icc (-R) R, s ≠ u → reciprocalKernel p q t u < reciprocalKernel p q t s) ∧
        (∀ s ∈ Icc (-R) R, s ≠ v → reciprocalKernel p q t s < reciprocalKernel p q t v) ∧
        fderiv ℝ (partialU K) (t,u) (0,1) ≠ 0 ∧
        fderiv ℝ (partialU K) (t,v) (0,1) ≠ 0 ∧
        reciprocalKernel p q t u < deriv (deriv p) t/2 ∧
        deriv (deriv p) t/2 < reciprocalKernel p q t v := by
  classical
  let J := Icc (-δ) δ
  let C := Icc (-R) R
  let K := fun z : ℝ × ℝ => reciprocalKernel p q z.1 z.2
  have hdp : ContDiff ℝ 2 (deriv p) :=
    contDiffOn_univ.mp (hp.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
  have hK (t u : ℝ) (hu : 1-t*u ≠ 0) : ContDiffAt ℝ 2 K (t,u) :=
    reciprocalKernel_smooth hp hq t u hu
  let D := fun z : ℝ × ℝ => ‖fderiv ℝ K z (1,0)‖₊
  have hD : ContinuousOn D (J ×ˢ C) := by
    intro z hz
    have H := ((hK z.1 z.2 (hDen _ hz.1 _ hz.2)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have HC : ContinuousAt (fun z => fderiv ℝ K z (1,0)) z :=
      (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).continuous.continuousAt.comp H
    exact HC.nnnorm.continuousWithinAt
  obtain ⟨L,hL⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hD).bddAbove
  have hLip (u : ℝ) (hu : u ∈ C) : LipschitzOnWith L (fun t => K (t,u)) J := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le _ _ (convex_Icc _ _)
    · intro t ht
      exact (hasDerivAt_slice_t ((hK t u (hDen t ht u hu)).differentiableAt (by norm_num))).differentiableAt
    · intro t ht
      rw [(hasDerivAt_slice_t ((hK t u (hDen t ht u hu)).differentiableAt (by norm_num))).deriv]
      exact hL ⟨(t,u),⟨ht,hu⟩,rfl⟩
  have hC₀ : C.Nonempty := ⟨0,⟨by linarith, hR.le⟩⟩
  -- Extend the base coordinate constantly past the ends of the parameter
  -- interval, so the maximizer functions can be defined on all of ℝ.
  let clip (t : ℝ) := max (-δ) (min t δ)
  have hclip (t : ℝ) : clip t ∈ J := ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have hclip_id {t : ℝ} (ht : t ∈ J) : clip t = t := by
    dsimp only [clip]
    rw [min_eq_left ht.2,max_eq_right ht.1]
  let G (t u : ℝ) := K (clip t,u)
  have hcont (t : ℝ) : ContinuousOn (G t) C := by
    intro u hu
    exact (hasDerivAt_slice_u ((hK (clip t) u (hDen _ (hclip t) _ hu)).differentiableAt
      (by norm_num))).continuousAt.continuousWithinAt
  have hGL (u : ℝ) (hu : u ∈ C) : LipschitzOnWith L (fun t => G t u) J :=
    by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro t ht s hs
      simpa [G,hclip_id ht,hclip_id hs] using (hLip u hu).dist_le_mul t ht s hs
  obtain ⟨u,hu,hUL⟩ := exists_upper_envelope isCompact_Icc hC₀ hcont hGL
  obtain ⟨v,hv,hVL⟩ := exists_upper_envelope (K := fun t s => -G t s) isCompact_Icc hC₀
    (fun t => (hcont t).neg) (fun s hs => (hGL s hs).neg)
  have hnull := degenerate_zeros_null (partialU K)
  have hAE : ∀ᵐ t : ℝ, t ∉ Prod.fst '' {z | ContDiffAt ℝ 1 (partialU K) z ∧
      partialU K z = 0 ∧ fderiv ℝ (partialU K) z (1,0) ≠ 0 ∧
      fderiv ℝ (partialU K) z (0,1) = 0} := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using hnull
  have hdense : Dense {t : ℝ | t ∈ Ioo (-δ) δ →
      DifferentiableAt ℝ (fun t => G t (u t)) t ∧
      DifferentiableAt ℝ (fun t => G t (v t)) t ∧
      t ∉ Prod.fst '' {z | ContDiffAt ℝ 1 (partialU K) z ∧
        partialU K z = 0 ∧ fderiv ℝ (partialU K) z (1,0) ≠ 0 ∧
        fderiv ℝ (partialU K) z (0,1) = 0}} := by
    apply Measure.dense_of_ae (μ := volume)
    filter_upwards [hUL.ae_differentiableWithinAt_of_mem_real,hVL.ae_differentiableWithinAt_of_mem_real,hAE]
      with t htU htV htAE ht
    have him : J ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    exact ⟨(htU (Ioo_subset_Icc_self ht)).differentiableAt him,
      ((htV (Ioo_subset_Icc_self ht)).differentiableAt him).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp),htAE⟩
  have hJne : (Ioo (-δ) δ).Nonempty := ⟨0, by exact ⟨neg_neg_of_pos hδ,hδ⟩⟩
  obtain ⟨t,htGood,ht⟩ := hdense.exists_mem_open isOpen_Ioo hJne
  obtain ⟨hDmax,hDmin,havoid⟩ := htGood ht
  have htJ : t ∈ J := Ioo_subset_Icc_self ht
  have hdiffp := hp.differentiable (by norm_num)
  have hdiffdp := hdp.differentiable (by norm_num)
  have hExtU (w : ℝ) (hw : w ∈ C) : reciprocalKernel p q t w ≤ reciprocalKernel p q t (u t) := by
    simpa [G,K,hclip_id htJ] using hu t |>.2 w hw
  have hExtV (w : ℝ) (hw : w ∈ C) : reciprocalKernel p q t (v t) ≤ reciprocalKernel p q t w := by
    simpa [G,K,hclip_id htJ] using hv t |>.2 w hw
  obtain ⟨hSub,hSup,hG⟩ := hGap t htJ
  have hmin := (hExtV lo (Ioo_subset_Icc_self hlo)).trans_lt hSub
  have hmax := hSup.trans_le (hExtU hi (Ioo_subset_Icc_self hhi))
  have hin (w : ℝ) (hw : w ∈ C) (h : (∀ s ∈ C, K (t,s) ≤ K (t,w)) ∨
      (∀ s ∈ C, K (t,w) ≤ K (t,s))) : w ∈ Ioo (-R) R := by
    by_cases hh : |w| < R
    · exact abs_lt.mp hh
    · have hG' := hG w (le_of_not_gt hh) (hDen _ htJ _ hw)
      exact (h.elim (fun h => (not_lt_of_ge (h hi (Ioo_subset_Icc_self hhi))) hG'.2)
        (fun h => (not_lt_of_ge (h lo (Ioo_subset_Icc_self hlo))) hG'.1)).elim
  have hUt := hin _ (hu t).1 (Or.inl hExtU)
  have hVt := hin _ (hv t).1 (Or.inr hExtV)
  have hm (w : ℝ) (hw : w ∈ Ioo (-R) R)
      (h : (∀ s ∈ C, K (t,s) ≤ K (t,w)) ∨ (∀ s ∈ C, K (t,w) ≤ K (t,s)))
      (hgap : 2*K (t,w)-deriv (deriv p) t ≠ 0) :
      fderiv ℝ (partialU K) (t,w) (0,1) ≠ 0 := by
    have hW := hDen _ htJ _ (Ioo_subset_Icc_self hw)
    have hKw := hK t w hW
    have hWder := hasDerivAt_slice_u (hKw.differentiableAt (by norm_num))
    have hcrit : partialU K (t,w) = 0 := by
      have hN : ∀ᶠ x in 𝓝 w, x ∈ C := mem_of_superset (isOpen_Ioo.mem_nhds hw) Ioo_subset_Icc_self
      rcases h with h | h
      · exact (show IsLocalMax (fun s => K (t,s)) w from hN.mono h).hasDerivAt_eq_zero hWder
      · exact (show IsLocalMin (fun s => K (t,s)) w from hN.mono h).hasDerivAt_eq_zero hWder
    have hstationary : HasDerivAt (reciprocalKernel p q t) 0 w := by rwa [hcrit] at hWder
    have hMixed := reciprocalStationary_mixed hdiffp hdiffdp hW hKw hstationary
    have hnon : fderiv ℝ (partialU K) (t,w) (1,0) ≠ 0 := by
      rw [hMixed]
      exact div_ne_zero hgap (pow_ne_zero _ hW)
    intro h0
    apply havoid
    exact ⟨(t,w),⟨partialU_smooth hKw,hcrit,hnon,h0⟩,rfl⟩
  refine ⟨t,ht,v t,hVt,u t,hUt,?_,?_,hm _ hVt (Or.inr hExtV) (by linarith),
    hm _ hUt (Or.inl hExtU) (by linarith),hmin,hmax⟩
  · intro w hw hne
    apply lt_of_le_of_ne (hExtV w hw)
    intro he
    apply hne
    apply Eq.symm
    apply reciprocalKernel_unique_active (q := q) (M := fun s => G s (v s))
      (hdiffp t) (hdiffdp t) hDmin (hDen t htJ _ (hv t).1) (hDen t htJ _ hw)
    · dsimp [G,K]
      rw [hclip_id htJ]
      linarith
    · simp [G,K,hclip_id htJ]
    · simpa [G,K,hclip_id htJ] using he
    · right
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have H := hclip_id (Ioo_subset_Icc_self hs)
      exact ⟨by simpa [G,K,H] using (hv s).2 (v t) (hv t).1,
        by simpa [G,K,H] using (hv s).2 w hw⟩
  · intro w hw hne
    apply lt_of_le_of_ne (hExtU w hw)
    intro he
    apply hne
    apply reciprocalKernel_unique_active (q := q) (M := fun s => G s (u s))
      (hdiffp t) (hdiffdp t) hDmax (hDen t htJ _ hw) (hDen t htJ _ (hu t).1)
    · dsimp [G,K]
      rw [hclip_id htJ]
      linarith
    · simpa [G,K,hclip_id htJ] using he.symm
    · simp [G,K,hclip_id htJ]
    · left
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have H := hclip_id (Ioo_subset_Icc_self hs)
      exact ⟨by simpa [G,K,H] using (hu s).2 w hw,
        by simpa [G,K,H] using (hu s).2 (u t) (hu t).1⟩

/-- The quadratic form tangent at the finite slope t with free coefficient c. -/
def contactQuadratic (p : ℝ → ℝ) (t c : ℝ) (w : ℝ × ℝ) : ℝ :=
  p t*w.1^2+deriv p t*w.1*(w.2-t*w.1)+c*(w.2-t*w.1)^2

/-- A strict global extremum of the divided difference gives exactly two
contact lines for its signed quadratic. -/
theorem strict_kernel_extremum_gives_contact
    (P : ℝ × ℝ → ℝ) (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    (t u σ : ℝ) :
    let p := fun s : ℝ => P (1,s)
    let q := fun s : ℝ => P (s,1)
    let c := reciprocalKernel p q t u
    (∀ v : ℝ, v ≠ u → 1-t*v ≠ 0 → 0 < σ*(c-reciprocalKernel p q t v)) →
    (t ≠ 0 → 0 < σ*(c-finiteKernel p t 0)) →
    ∀ w : ℝ × ℝ, 0 ≤ σ*(contactQuadratic p t c w-P w) ∧
      (contactQuadratic p t c w = P w ↔ w.2 = t*w.1 ∨ w.1 = u*w.2) := by
  intro p q c hK hHorizontal w
  have hhom (w : ℝ × ℝ) (r : ℝ) :
      contactQuadratic p t c (r • w) = r^2*contactQuadratic p t c w := by
    rcases w with ⟨x,y⟩
    simp only [contactQuadratic,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hdiag (h : w.2 = t*w.1) :
      contactQuadratic p t c w = P w := by
    have he : w.1 • ((1,t) : ℝ × ℝ) = w := by
      apply Prod.ext
      · simp
      · simpa [mul_comm] using h.symm
    have HP := hP (1,t) w.1
    rw [he] at HP
    rw [HP]
    simp [contactQuadratic,h,p,mul_comm]
  by_cases h : w.2 = t*w.1
  · simp [h,hdiag h]
  have hFactor (z d : ℝ) (hp : 0 < d) (hgap : contactQuadratic p t c w-P w = d*z) :
      0 ≤ σ*z → (0 ≤ σ*(contactQuadratic p t c w-P w) ∧
        (contactQuadratic p t c w = P w ↔ z = 0)) := by
    intro h
    constructor
    · rw [hgap,mul_left_comm]
      exact mul_nonneg hp.le h
    · rw [← sub_eq_zero,hgap,mul_eq_zero]
      simp [hp.ne']
  by_cases hw : w.2 = 0
  · have hx : w.1 ≠ 0 := fun hx => h (by rw [hw,hx,mul_zero])
    have ht : t ≠ 0 := fun ht => h (by rw [hw,ht,zero_mul])
    have he : w.1 • ((1,0) : ℝ × ℝ) = w := by apply Prod.ext <;> simp [hw]
    have hgap₀ : contactQuadratic p t c (1,0)-P (1,0) =
        t^2*(c-finiteKernel p t 0) := by
      unfold contactQuadratic finiteKernel slopeKernel
      simp only [sub_zero,zero_sub,one_pow,mul_one,zero_mul,neg_sq]
      field_simp [ht]
      dsimp only [p]
      ring
    have hGap : contactQuadratic p t c w-P w = (w.1*t)^2*(c-finiteKernel p t 0) := by
      have HQ := hhom (1,0) w.1
      have HP := hP (1,0) w.1
      rw [he] at HQ HP
      rw [HQ,HP,← mul_sub,hgap₀]
      ring
    have hpos := hHorizontal ht
    obtain ⟨h₀,hEq⟩ := hFactor _ _ (sq_pos_of_ne_zero (mul_ne_zero hx ht)) hGap hpos.le
    exact ⟨h₀,by simp [hEq,h,hw,hx,ht,show c-finiteKernel p t 0 ≠ 0 from
      fun he => by rw [he,mul_zero] at hpos; exact (lt_irrefl _ hpos)]⟩
  · let v := w.1/w.2
    have he : w.2 • ((v,1) : ℝ × ℝ) = w := by
      apply Prod.ext
      · change w.2*(w.1/w.2) = w.1
        field_simp
      · simp
    have hn : 1-t*v ≠ 0 := by
      intro hn
      have ee : w.2*(1-t*v) = w.2-t*w.1 := by dsimp [v]; field_simp
      rw [hn,mul_zero] at ee
      exact h (sub_eq_zero.mp ee.symm)
    have hgap₀ :
        contactQuadratic p t c (v,1)-P (v,1) = (1-t*v)^2*(c-reciprocalKernel p q t v) := by
      unfold contactQuadratic reciprocalKernel PlanarContactSelection.reciprocalKernel
      dsimp only [q]
      field_simp [hn]
      ring
    have hgap : contactQuadratic p t c w-P w =
        (w.2*(1-t*v))^2*(c-reciprocalKernel p q t v) := by
      calc
        _ = w.2^2*(contactQuadratic p t c (v,1)-P (v,1)) := by
          have H := hhom (v,1) w.2
          have HP := hP (v,1) w.2
          rw [he] at H HP
          rw [H,HP]
          ring
        _ = _ := by rw [hgap₀]; ring
    have hz : 0 ≤ σ*(c-reciprocalKernel p q t v) := by
      by_cases hv : v = u
      · simp [c,hv]
      · exact (hK v hv hn).le
    obtain ⟨h₀,hEq⟩ := hFactor _ _ (sq_pos_of_ne_zero (mul_ne_zero hw hn)) hgap hz
    have hiff : c-reciprocalKernel p q t v = 0 ↔ v = u := by
      constructor
      · intro he
        by_cases hh : v = u
        · exact hh
        · have H := hK v hh hn
          rw [he,mul_zero] at H
          exact (lt_irrefl _ H).elim
      · intro h
        simp [h,c]
    exact ⟨h₀,by rw [hEq,hiff,or_iff_right h]; exact div_eq_iff hw⟩

/-- A unique maximizer forces all maximizers for nearby parameters into
any prescribed neighborhood, even before uniqueness has been proved there. -/
theorem eventually_maximizers_near {K : ℝ × ℝ → ℝ} {C : Set ℝ}
    (hC : IsCompact C) {t u : ℝ} (hu : u ∈ C)
    (hKu : ∀ v ∈ C, ContinuousAt K (t,v))
    (hstrict : ∀ v ∈ C, v ≠ u → K (t,v) < K (t,u)) {N : Set ℝ} (hN : N ∈ 𝓝 u) :
    ∀ᶠ s in 𝓝 t, ∀ v ∈ C, IsMaxOn (fun q => K (s,q)) C v → v ∈ N := by
  classical
  obtain ⟨O,hO,hOo,huO⟩ := _root_.mem_nhds_iff.mp hN
  let B := {s | ∃ v ∈ C ∩ Oᶜ, IsMaxOn (fun q => K (s,q)) C v}
  have hB : ¬ ∃ᶠ s in 𝓝 t, s ∈ B := by
    intro hbad
    obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hbad.mem_closure
    choose v hv hm using hs
    obtain ⟨w,hw,φ,hφ,hlim⟩ := (hC.inter_right hOo.isClosed_compl).tendsto_subseq hv
    have hs' := ht.comp hφ.tendsto_atTop
    have hU := (hKu u hu).tendsto.comp (hs'.prodMk_nhds (tendsto_const_nhds (x := u)))
    have hW := (hKu w hw.1).tendsto.comp (hs'.prodMk_nhds hlim)
    have hle : K (t,u) ≤ K (t,w) := le_of_tendsto_of_tendsto hU hW
      (Eventually.of_forall fun n => hm (φ n) hu)
    exact (not_lt_of_ge hle) (hstrict w hw.1 (fun h => hw.2 (h.symm ▸ huO)))
  rw [Filter.Frequently,not_not] at hB
  filter_upwards [hB] with s hs v hv hm
  have he : v ∈ O := by
    by_cases h : v ∈ O
    · exact h
    · exact (hs ⟨v,⟨hv,h⟩,hm⟩).elim
  exact hO he

/-- The stationary equation is single-valued in both coordinates near a
nondegenerate extremum with a nonzero mixed derivative. -/
theorem stationary_locally_injective {F : ℝ × ℝ → ℝ} {t u : ℝ}
    (hF : ContDiffAt ℝ 1 F (t,u))
    (h₁ : fderiv ℝ F (t,u) (1,0) ≠ 0) (h₂ : fderiv ℝ F (t,u) (0,1) ≠ 0) :
    ∃ O, IsOpen O ∧ (t,u) ∈ O ∧ ∀ x ∈ O, ∀ y ∈ O,
      F x = 0 → F y = 0 → (x.1 = y.1 ↔ x.2 = y.2) := by
  obtain ⟨O,T,hOo,hO,hT⟩ := zero_graph_at hF h₁
  have hswap : ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have H := hF.comp (u,t) hswap.contDiffAt
  have hs : fderiv ℝ (F ∘ Prod.swap) (u,t) (1,0) ≠ 0 := by
    have hh := (hF.differentiableAt le_rfl).hasFDerivAt.comp (u,t)
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
    change fderiv ℝ (F ∘ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)) (u,t) (1,0) ≠ 0
    rw [hh.fderiv]
    exact h₂
  obtain ⟨Q,U,hQo,hQ,hU⟩ := zero_graph_at H hs
  refine ⟨O ∩ Prod.swap ⁻¹' Q,hOo.inter (hQo.preimage continuous_swap),⟨hO,hQ⟩,?_⟩
  intro x hx y hy hFx hFy
  have hA := (hT x hx.1 hFx).1
  have hB := (hT y hy.1 hFy).1
  have hC := (hU x.swap hx.2 hFx).1
  have hD := (hU y.swap hy.2 hFy).1
  constructor
  · intro h
    change U x.1 = x.2 at hC
    change U y.1 = y.2 at hD
    exact hC.symm.trans (h ▸ hD)
  · intro h
    exact hA.symm.trans (h ▸ hB)

/-- A nondegenerate maximum persists as a unique, injective partner branch.
The local stationary equation is used in both orders. -/
theorem stable_injective_maximum_branch {K : ℝ × ℝ → ℝ} {l r t u : ℝ}
    (hu : u ∈ Ioo l r)
    (hK : ∀ v ∈ Icc l r, ContDiffAt ℝ 2 K (t,v))
    (hstrict : ∀ v ∈ Icc l r, v ≠ u → K (t,v) < K (t,u))
    (h₁ : fderiv ℝ (partialU K) (t,u) (1,0) ≠ 0)
    (h₂ : fderiv ℝ (partialU K) (t,u) (0,1) ≠ 0) :
    ∃ S f, IsOpen S ∧ t ∈ S ∧ InjOn f S ∧ ContinuousOn f S ∧
      (∀ s ∈ S, f s ∈ Ioo l r ∧
        (∀ v ∈ Icc l r, v ≠ f s → K (s,v) < K (s,f s)) ∧
        fderiv ℝ (partialU K) (s,f s) (0,1) ≠ 0) := by
  classical
  let C := Icc l r
  have huC : u ∈ C := Ioo_subset_Icc_self hu
  obtain ⟨O,hOo,hO,hgraph⟩ := stationary_locally_injective (partialU_smooth (hK u huC)) h₁ h₂
  have hD : ContinuousAt (fderiv ℝ (partialU K)) (t,u) :=
    ((partialU_smooth (hK u huC)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hE : ContinuousAt (fun z => fderiv ℝ (partialU K) z (0,1)) (t,u) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).continuous.continuousAt.comp hD
  have hW : O ∩ {z | fderiv ℝ (partialU K) z (0,1) ≠ 0} ∈ 𝓝 (t,u) :=
    inter_mem (hOo.mem_nhds hO) (hE.tendsto.eventually (isOpen_ne.mem_nhds h₂))
  obtain ⟨S,hS,W,hW,hSW⟩ := mem_nhds_prod_iff.mp hW
  have hnear := eventually_maximizers_near isCompact_Icc huC
    (fun v hv => (hK v hv).continuousAt) hstrict (inter_mem hW (isOpen_Ioo.mem_nhds hu))
  have hWin : ∀ᶠ s in 𝓝 t, ∀ v ∈ C, ContDiffAt ℝ 2 K (s,v) := by
    have hopen : IsOpen {z | ContDiffAt ℝ 2 K z} :=
      isOpen_iff_mem_nhds.mpr fun z hz =>
        (show ContDiffAt ℝ 2 K z from hz).eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)
    obtain ⟨U,V,hU,_,htU,hCV,hcover⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hopen
      (show ({t} : Set ℝ) ×ˢ C ⊆ {z | ContDiffAt ℝ 2 K z} from by
        rintro ⟨x,y⟩ ⟨hx,hy⟩
        change x = t at hx
        subst x
        exact hK y hy)
    have HU : ∀ᶠ s in 𝓝 t, s ∈ U := hU.mem_nhds (htU (mem_singleton t))
    exact HU.mono fun s hs v hv => hcover ⟨hs,hCV hv⟩
  have Hall : ∀ᶠ s in 𝓝 t, s ∈ S ∧
      ∀ v ∈ C, ContDiffAt ℝ 2 K (s,v) ∧
        (IsMaxOn (fun q => K (s,q)) C v → v ∈ W ∩ Ioo l r) := by
    filter_upwards [hS,hnear,hWin] with s hs hnear hWin
    exact ⟨hs,fun v hv => ⟨hWin v hv,hnear v hv⟩⟩
  obtain ⟨J,hJ,hJo,htJ⟩ := _root_.mem_nhds_iff.mp Hall
  have hStationary (s v : ℝ) (hs : s ∈ J) (hv : v ∈ C)
      (hm : IsMaxOn (fun q => K (s,q)) C v) :
      (s,v) ∈ O ∧ v ∈ Ioo l r ∧ partialU K (s,v) = 0 ∧
      fderiv ℝ (partialU K) (s,v) (0,1) ≠ 0 := by
    have H := hJ hs
    have hL := (H.2 v hv).2 hm
    have haxis := hSW (show (s,v) ∈ S ×ˢ W from ⟨H.1,hL.1⟩)
    have hder := hasDerivAt_slice_u ((H.2 v hv).1.differentiableAt (by norm_num))
    have hN : ∀ᶠ x in 𝓝 v, x ∈ C :=
      mem_of_superset (isOpen_Ioo.mem_nhds hL.2) Ioo_subset_Icc_self
    have hloc : IsLocalMax (fun q => K (s,q)) v := hN.mono fun q hq => hm hq
    exact ⟨haxis.1,hL.2,hloc.hasDerivAt_eq_zero hder,haxis.2⟩
  have Hex (s : ℝ) (hs : s ∈ J) : ∃ v ∈ C, IsMaxOn (fun q => K (s,q)) C v :=
    isCompact_Icc.exists_isMaxOn ⟨u,huC⟩ fun x hx =>
      (hasDerivAt_slice_u (((hJ hs).2 x hx).1.differentiableAt (by norm_num))).continuousAt.continuousWithinAt
  choose f hf hm using Hex
  let g := fun s => if h : s ∈ J then f s h else u
  have hg (s : ℝ) (hs : s ∈ J) : g s ∈ C ∧ IsMaxOn (fun q => K (s,q)) C (g s) := by
    simpa only [g,dif_pos hs] using And.intro (hf s hs) (hm s hs)
  have hstrict' (s : ℝ) (hs : s ∈ J) : ∀ v ∈ C, v ≠ g s → K (s,v) < K (s,g s) := by
    obtain ⟨hOg,_,hZg,_⟩ := hStationary s _ hs (hg s hs).1 (hg s hs).2
    intro v hv hn
    apply lt_of_le_of_ne ((hg s hs).2 hv)
    intro he
    have hvM : IsMaxOn (fun q => K (s,q)) C v := fun w hw => ((hg s hs).2 hw).trans he.symm.le
    obtain ⟨hOv,_,hZv,_⟩ := hStationary s _ hs hv hvM
    exact hn ((hgraph _ hOv _ hOg hZv hZg).mp rfl)
  refine ⟨J,g,hJo,htJ,?_,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨hO₁,_,hZ₁,_⟩ := hStationary x _ hx (hg x hx).1 (hg x hx).2
    obtain ⟨hO₂,_,hZ₂,_⟩ := hStationary y _ hy (hg y hy).1 (hg y hy).2
    exact (hgraph _ hO₁ _ hO₂ hZ₁ hZ₂).mpr he
  · intro s hs
    apply (continuousWithinAt_iff_continuousAt (hJo.mem_nhds hs)).mpr
    refine _root_.tendsto_nhds.mpr fun V hVo hV => ?_
    have H := eventually_maximizers_near (K := K) isCompact_Icc (hg s hs).1
      (fun v hv => ((hJ hs).2 v hv).1.continuousAt) (hstrict' s hs) (hVo.mem_nhds hV)
    filter_upwards [hJo.mem_nhds hs,H] with s' hs' HH
    exact HH (g s') (hg s' hs').1 (hg s' hs').2
  · intro s hs
    obtain ⟨_,hin,_,hDg⟩ := hStationary s _ hs (hg s hs).1 (hg s hs).2
    exact ⟨hin,hstrict' s hs,hDg⟩

/-- A family of two-contact majorants and minorants with injective partners. -/
def HasStrictFlatContacts (P : ℝ × ℝ → ℝ) : Prop :=
    ∃ (shift : ℝ) (S : Set ℝ) (lo hi : ℝ → ℝ),
      IsOpen S ∧ S.Nonempty ∧ InjOn lo S ∧ InjOn hi S ∧ ContinuousOn lo S ∧ ContinuousOn hi S ∧
      let F := fun w : ℝ × ℝ => P (w.1,w.2+shift*w.1)
      let p := fun s : ℝ => F (1,s)
      let q := fun s : ℝ => F (s,1)
      let K := fun z : ℝ × ℝ => reciprocalKernel p q z.1 z.2
      ∀ t ∈ S,
        let cl := K (t,lo t)
        let ch := K (t,hi t)
        1-t*lo t ≠ 0 ∧ 1-t*hi t ≠ 0 ∧
        cl < deriv (deriv p) t/2 ∧ deriv (deriv p) t/2 < ch ∧
        fderiv ℝ (partialU K) (t,lo t) (0,1) ≠ 0 ∧
        fderiv ℝ (partialU K) (t,hi t) (0,1) ≠ 0 ∧
        (∀ w, contactQuadratic p t cl w ≤ F w ∧ F w ≤ contactQuadratic p t ch w ∧
          (contactQuadratic p t cl w = F w ↔ w.2 = t*w.1 ∨ w.1 = lo t*w.2) ∧
          (contactQuadratic p t ch w = F w ↔ w.2 = t*w.1 ∨ w.1 = hi t*w.2))

/-- A nonquadratic planar profile supplies one open family of strict
quadratic contacts. Each sign has an injective partner map on that family. -/
theorem arbitrary_profile_has_strict_flat_contacts
    (P : ℝ × ℝ → ℝ) (hcont : Continuous P)
    (hsm : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    (hnq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ, P w = a*w.1^2+b*w.1*w.2+c*w.2^2) :
    HasStrictFlatContacts P := by
  unfold HasStrictFlatContacts
  let p₀ := fun s : ℝ => P (1,s)
  have hp₀ : ContDiff ℝ 3 p₀ := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    have hn : ((1,s) : ℝ × ℝ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    have hN : ContDiffAt ℝ 3 P (1,s) := (hsm _ hn).of_le (WithTop.coe_le_coe.mpr le_top)
    exact hN.comp s (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨shift,hshift⟩ := exists_nonzero_slope_third_derivative P hcont hP hnq hp₀
  let F := fun w : ℝ × ℝ => P (w.1,w.2+shift*w.1)
  have hF (w : ℝ × ℝ) (r : ℝ) : F (r • w) = r^2*F w := by
    rw [show F (r • w) = P (r • (w.1,w.2+shift*w.1)) by
      apply congrArg P
      apply Prod.ext
      · rfl
      · change r*w.2+shift*(r*w.1) = r*(w.2+shift*w.1)
        ring]
    exact hP _ _
  let p := fun s : ℝ => F (1,s)
  let q := fun s : ℝ => F (s,1)
  have hep : p = fun s => p₀ (s+shift) := by funext s; simp [p,p₀,F]
  have hp : ContDiff ℝ 3 p := by rw [hep]; exact hp₀.comp (contDiff_id.add contDiff_const)
  have hq : ContDiff ℝ 2 q := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    have hn : ((s,1+shift*s) : ℝ × ℝ) ≠ 0 := by
      intro h
      have hx : s = 0 := congrArg Prod.fst h
      have hy : 1+shift*s = 0 := congrArg Prod.snd h
      norm_num [hx] at hy
    exact ((hsm _ hn).of_le (WithTop.coe_le_coe.mpr le_top)).comp s
      (show ContDiffAt ℝ 2 (fun x : ℝ => (x,1+shift*x)) s by fun_prop)
  have hthird : iteratedDeriv 3 p 0 ≠ 0 := by
    rw [hep,iteratedDeriv_comp_add_const]
    simpa using hshift
  obtain ⟨R,δ,hR,hδ,u,hu,v,hv,hden,hgap⟩ := exists_reciprocal_window hF hp hthird

  obtain ⟨t₀,ht₀,lo₀,hlo₀,hi₀,hhi₀,hLo₀,hHi₀,hDL₀,hDH₀,hL₀,hH₀⟩ :=
    two_regular_reciprocal_extrema hp hq hR hδ hden hu hv
      (fun t ht => ⟨(hgap t ht).1,(hgap t ht).2.1,(hgap t ht).2.2.1⟩)
  let K := fun z : ℝ × ℝ => reciprocalKernel p q z.1 z.2
  let N := fun z => -K z
  have hn : partialU N = fun z => -partialU K z := by
    funext z
    simp [partialU,N,fderiv_neg]
  have hpD := hp.differentiable (by norm_num)
  have hdp : Differentiable ℝ (deriv p) := by
    simpa only [iteratedDeriv_one] using hp.differentiable_iteratedDeriv 1
      (by exact_mod_cast (show (1 : ℕ) < 3 by decide))
  have htk : t₀ ∈ Icc (-δ) δ := Ioo_subset_Icc_self ht₀
  have hK (w : ℝ) (hw : w ∈ Icc (-R) R) : ContDiffAt ℝ 2 K (t₀,w) :=
    reciprocalKernel_smooth hp hq t₀ w (hden _ htk _ hw)
  have hmixed (w : ℝ) (hw : w ∈ Ioo (-R) R)
      (h : (∀ s ∈ Icc (-R) R, K (t₀,s) ≤ K (t₀,w)) ∨
        (∀ s ∈ Icc (-R) R, K (t₀,w) ≤ K (t₀,s)))
      (hg : 2*K (t₀,w)-deriv (deriv p) t₀ ≠ 0) :
      fderiv ℝ (partialU K) (t₀,w) (1,0) ≠ 0 := by
    have H := hK w (Ioo_subset_Icc_self hw)
    have hd := hasDerivAt_slice_u (H.differentiableAt (by norm_num))
    have hn : ∀ᶠ s in 𝓝 w, s ∈ Icc (-R) R :=
      mem_of_superset (isOpen_Ioo.mem_nhds hw) Ioo_subset_Icc_self
    have hzero : partialU K (t₀,w) = 0 := h.elim
      (fun h => (show IsLocalMax (fun s => K (t₀,s)) w from hn.mono h).hasDerivAt_eq_zero hd)
      (fun h => (show IsLocalMin (fun s => K (t₀,s)) w from hn.mono h).hasDerivAt_eq_zero hd)
    rw [hzero] at hd
    rw [reciprocalStationary_mixed hpD hdp (hden _ htk _ (Ioo_subset_Icc_self hw)) H hd]
    exact div_ne_zero hg (pow_ne_zero _ (hden _ htk _ (Ioo_subset_Icc_self hw)))
  have hmin₀ : ∀ s ∈ Icc (-R) R, K (t₀,lo₀) ≤ K (t₀,s) := fun s hs =>
    if he : s = lo₀ then he.symm ▸ le_rfl else (hLo₀ s hs he).le
  have hmax₀ : ∀ s ∈ Icc (-R) R, K (t₀,s) ≤ K (t₀,hi₀) := fun s hs =>
    if he : s = hi₀ then he.symm ▸ le_rfl else (hHi₀ s hs he).le
  have hmixLo := hmixed _ hlo₀ (Or.inr hmin₀) (by dsimp only [K]; linarith)
  have hmixHi := hmixed _ hhi₀ (Or.inl hmax₀) (by dsimp only [K]; linarith)
  have hneg (e : ℝ × ℝ) : fderiv ℝ (partialU N) (t₀,lo₀) e =
      -fderiv ℝ (partialU K) (t₀,lo₀) e := by simp [hn,fderiv_neg]
  obtain ⟨S₀,L,hS₀,htS₀,hInjL,hContL,hL⟩ := stable_injective_maximum_branch hlo₀
    (fun w hw => (hK w hw).neg) (fun w hw hne => neg_lt_neg (hLo₀ w hw hne))
    (by rwa [hneg,neg_ne_zero]) (by rwa [hneg,neg_ne_zero])
  obtain ⟨S₁,U,hS₁,htS₁,hInjU,hContU,hU⟩ := stable_injective_maximum_branch hhi₀
    hK hHi₀ hmixHi hDH₀
  let S := S₀ ∩ S₁ ∩ Ioo (-δ) δ
  refine ⟨shift,S,L,U,(hS₀.inter hS₁).inter isOpen_Ioo,⟨t₀,⟨htS₀,htS₁⟩,ht₀⟩,
    hInjL.mono (fun _ h => h.1.1),hInjU.mono (fun _ h => h.1.2),
    hContL.mono (fun _ h => h.1.1),hContU.mono (fun _ h => h.1.2),?_⟩
  dsimp only
  intro t ht
  let lo := L t
  let hi := U t
  obtain ⟨hlo,hL',hDL⟩ := hL t ht.1.1
  obtain ⟨hhi,hHi,hDH⟩ := hU t ht.1.2
  have he : fderiv ℝ (partialU K) (t,lo) (0,1) ≠ 0 := by
    change fderiv ℝ (partialU N) (t,lo) (0,1) ≠ 0 at hDL
    simpa only [hn,fderiv_neg,ContinuousLinearMap.neg_apply,neg_ne_zero] using hDL
  have hLo (w : ℝ) (hw : w ∈ Icc (-R) R) (hne : w ≠ lo) :
      reciprocalKernel p q t lo < reciprocalKernel p q t w :=
    neg_lt_neg_iff.mp (hL' w hw hne)
  have htc := Ioo_subset_Icc_self ht.2
  have hL₀' : reciprocalKernel p q t lo ≤ reciprocalKernel p q t u := by
    by_cases hu' : u = lo
    · rw [hu']
    · exact (hLo u (Ioo_subset_Icc_self hu) hu').le
  have hH₀' : reciprocalKernel p q t v ≤ reciprocalKernel p q t hi := by
    by_cases hv' : v = hi
    · rw [hv']
    · exact (hHi v (Ioo_subset_Icc_self hv) hv').le
  have hL := hL₀'.trans_lt (hgap t htc).1
  have hH := (hgap t htc).2.1.trans_le hH₀'
  have strictLo (w : ℝ) (hw : w ≠ lo) (hd : 1-t*w ≠ 0) :
      reciprocalKernel p q t lo < reciprocalKernel p q t w := by
    by_cases he : w ∈ Icc (-R) R
    · exact hLo w he hw
    · have hR' : R ≤ |w| := le_of_not_ge (fun h => he (abs_le.mp h))
      have hs := ((hgap t htc).2.2.1 w hR' hd).1
      have haux : reciprocalKernel p q t lo ≤ reciprocalKernel p q t u := by
        by_cases hu' : u = lo
        · exact hu' ▸ le_rfl
        · exact (hLo u (Ioo_subset_Icc_self hu) hu').le
      exact haux.trans_lt hs
  have strictHi (w : ℝ) (hw : w ≠ hi) (hd : 1-t*w ≠ 0) :
      reciprocalKernel p q t w < reciprocalKernel p q t hi := by
    by_cases he : w ∈ Icc (-R) R
    · exact hHi w he hw
    · have hR' : R ≤ |w| := le_of_not_ge (fun h => he (abs_le.mp h))
      have hs := ((hgap t htc).2.2.1 w hR' hd).2
      have haux : reciprocalKernel p q t v ≤ reciprocalKernel p q t hi := by
        by_cases hv' : v = hi
        · exact hv' ▸ le_rfl
        · exact (hHi v (Ioo_subset_Icc_self hv) hv').le
      exact hs.trans_le haux
  have hhoriz (h : t ≠ 0) : reciprocalKernel p q t lo < finiteKernel p t 0 ∧
      finiteKernel p t 0 < reciprocalKernel p q t hi := by
    obtain ⟨hL₀,hH₀⟩ := (hgap t htc).2.2.2 h
    refine ⟨?_,?_⟩
    · by_cases he : u = lo
      · simpa [he] using hL₀
      · exact (hLo u (Ioo_subset_Icc_self hu) he).trans hL₀
    · by_cases he : v = hi
      · simpa [he] using hH₀
      · exact hH₀.trans (hHi v (Ioo_subset_Icc_self hv) he)
  have hCL := strict_kernel_extremum_gives_contact F hF t lo (-1)
    (fun v h₁ hd => by linarith only [strictLo v h₁ hd])
    (fun ht => by linarith only [(hhoriz ht).1])
  have hCH := strict_kernel_extremum_gives_contact F hF t hi 1
    (fun v h₁ hd => by linarith only [strictHi v h₁ hd])
    (fun ht => by linarith only [(hhoriz ht).2])

  exact ⟨hden t htc lo (Ioo_subset_Icc_self hlo),hden t htc hi (Ioo_subset_Icc_self hhi),
    hL,hH,he,hDH,fun w =>
      ⟨by linarith only [(hCL w).1],by linarith only [(hCH w).1],(hCL w).2,(hCH w).2⟩⟩

section Reciprocity

open KKM.SpraySignedPartners KKM.SprayFiveArcDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem quadratic_eval_add_smul (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (u v : E) (a b : ℝ) :
    B (a • u+b • v) (a • u+b • v) = a^2*B u u+2*a*b*B u v+b^2*B v v := by
  have h := hB v u
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,h]
  ring

/-- Only the restriction of the majorant to the tested line is needed to
identify the derivative of the profile in that line. -/
theorem quadratic_contact_line_derivative {P : E → ℝ} {u v : E}
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (hP : DifferentiableAt ℝ P u) (he : P u = B u u)
    (h : ∀ t : ℝ, P (u+t • v) ≤ B (u+t • v) (u+t • v)) :
    fderiv ℝ P u v = 2*B u v := by
  let f := fun t : ℝ => B (u+t • v) (u+t • v)-P (u+t • v)
  have hder : HasDerivAt (fun t : ℝ => u+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hp := hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 hder (by simp)
  have hq : HasDerivAt (fun t : ℝ => B (u+t • v) (u+t • v)) (2*B u v) 0 := by
    have Hd := ((((hasDerivAt_id (0 : ℝ)).const_mul (2*B u v)).const_add (B u u)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (B v v)))
    convert Hd using 1
    · funext t
      have H := quadratic_eval_add_smul B hB u v 1 t
      rw [one_smul] at H
      simpa only [id_eq,one_pow,one_mul] using H.trans (by ring)
    · simp
  have hf : HasDerivAt f (2*B u v-fderiv ℝ P u v) 0 := hq.sub hp
  have hmin : IsLocalMin f 0 := Eventually.of_forall fun t => by
    simpa only [f,zero_smul,add_zero,he,sub_self] using sub_nonneg.mpr (h t)
  exact (sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hf)).symm

/-- A two-contact quadratic is reciprocal. An independent touching
direction paired with one of its contacts must itself touch that quadratic. -/
theorem reciprocal_touching_pair {P : E → ℝ} {u v z : E} {a b : ℝ}
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (hP : DifferentiableAt ℝ P u) (hu : P u = B u u) (hv : P v = B v v)
    (hC : ∀ s : ℝ, P (u+s • z) ≤ B (u+s • z) (u+s • z))
    (hz : z = a • u+b • v) (hb : b ≠ 0)
    (hT : TouchingPair P u z) :
    B z z ≤ P z := by
  have hd := quadratic_contact_line_derivative B hB hP hu hC
  have he : (-a/b) • u+b⁻¹ • z = v := by
    rw [hz,smul_add,smul_smul,smul_smul,← add_assoc,← add_smul]
    have he : -a/b+b⁻¹*a = 0 := by field_simp
    rw [he,zero_smul,inv_mul_cancel₀ hb,one_smul,zero_add]
  have H := hT.majorant (-a/b) b⁻¹
  rw [he,hd,hu,hv] at H
  have HQ := quadratic_eval_add_smul B hB u z (-a/b) b⁻¹
  rw [he] at HQ
  have H' : (b⁻¹)^2*(B z z-P z) ≤ 0 := by linarith only [HQ,H]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right H' (sq_pos_of_ne_zero (inv_ne_zero hb)))

/-- A strict second-order gap and a second contact give a strict competitor
in every transverse slope chart. -/
theorem strict_contact_gives_diagonal_gap {P : E → ℝ} {v w : E} {a b d : ℝ}
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (hP : ∀ (r : ℝ) (z : E), P (r • z) = r^2*P z)
    (hv : P v = B v v) (hd : fderiv ℝ P v w = 2*B v w)
    (hsec : d < B w w) (hb : b ≠ 0)
    (hc : P (a • v+b • w) = B (a • v+b • w) (a • v+b • w))
    (hcont : ContinuousAt P (a • v+b • w)) :
    ∃ s : ℝ, P v+fderiv ℝ P v w*s+d*s^2 < P (v+s • w) := by
  let F (t : ℝ) := P (t • v+b • w)-(t^2*B v v+2*t*b*B v w+d*b^2)
  have hF : ContinuousAt F a := by
    have h₁ : Continuous (fun t : ℝ => t • v+b • w) := continuous_id.smul continuous_const |>.add continuous_const
    exact (hcont.comp (x := a) h₁.continuousAt).sub
      (show Continuous (fun t : ℝ => t^2*B v v+2*t*b*B v w+d*b^2) by fun_prop).continuousAt
  have hp : 0 < F a := by
    unfold F
    rw [hc,quadratic_eval_add_smul B hB]
    nlinarith only [mul_pos (sub_pos.mpr hsec) (sq_pos_of_ne_zero hb)]
  have hf : ∀ᶠ t in 𝓝[>] a, 0 < F t :=
    hF.tendsto.eventually_const_lt hp |>.filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ t in 𝓝[>] a, t ≠ 0 := by
    by_cases ha : a = 0
    · subst a
      exact (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono fun _ h => h.ne'
    · exact (show ∀ᶠ t in 𝓝 a, t ≠ 0 from isOpen_ne.mem_nhds ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hF⟩ := (hne.and hf).exists
  have he : t • (v+(b/t) • w) = t • v+b • w := by
    rw [smul_add,smul_smul, mul_div_cancel₀ _ ht]
  have hT : P (t • v+b • w) = t^2*P (v+(b/t) • w) := by rw [← he,hP]
  refine ⟨b/t,?_⟩
  rw [hv,hd]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  unfold F at hF
  rw [hT] at hF
  have hh : t^2*(B v v+2*B v w*(b/t)+d*(b/t)^2) =
      t^2*B v v+2*t*b*B v w+d*b^2 := by field_simp; ring
  rw [hh]
  exact sub_pos.mp hF

end Reciprocity

open KKM.CoupledQuarticSpray KKM.SprayMovingPlanes KKM.SprayScaledEndpoints KKM.SprayFiveArcDescent KKM.SpraySignedPartners KKM.SprayFiveArcJoins
open ContinuousLinearMap

/-- A planar touching form gives the ambient simple-foot data even when the
ambient derivative of the residual has a component normal to the plane.
The correction vanishes on pairs of horizontal vectors. -/
theorem simpleFlatFoot_of_planar_hessian
    {P : Coord3 → ℝ} {u v : Coord3}
    (B : Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (huh : u 2 = 0) (hv : v 2 = 0) (hv₀ : v ≠ 0)
    (hPu : ContDiffAt ℝ 2 P u) (hPv : DifferentiableAt ℝ P v)
    (huv : fderiv ℝ (fun x => P x-B x x) u v = 0)
    (hplane : ∀ w : Coord3, w 2 = 0 → fderiv ℝ (fun x => P x-B x x) v w = 0)
    {H : Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ}
    (hH : HasFDerivAt (fderiv ℝ (fun x => P x-B x x)) H u)
    (hHv : H v v ≠ 0) :
    SimpleFlatFoot P u v := by
  let D := fderiv ℝ (fun x => P x-B x x) v
  let normal : Coord3 →L[ℝ] ℝ := vertical
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, v i ≠ 0 := by
    classical
    by_contra! h
    exact hv₀ (funext h)
  let ξ : Coord3 →L[ℝ] ℝ := (v i)⁻¹ • proj i
  have hξ : ξ v = 1 := by simp [ξ,hi]
  let K : Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ :=
    (D verticalUnit/2) • (normal.smulRight ξ + ξ.smulRight normal)
  have hK (x y : Coord3) :
      K x y = (D verticalUnit/2)*(normal x*ξ y+ξ x*normal y) := by
    simp only [K,smul_apply,add_apply,smulRight_apply,smul_eq_mul]
  have hD (w : Coord3) : D w = D verticalUnit*normal w := by
    have hz : (w-normal w • verticalUnit) 2 = 0 := by
      simp [normal,vertical,verticalUnit,Pi.single_apply,Pi.sub_apply,Pi.smul_apply]
    have h := hplane _ hz
    change D (w-normal w • verticalUnit) = 0 at h
    simp only [map_sub,map_smul,smul_eq_mul] at h
    linarith
  have hKx (x y : Coord3) : K x y = K y x := by simp only [hK]; ring
  have hvK : K v v = 0 := by simp [hK,normal,vertical,hv]
  let Q := B+K
  have hQ (x y : Coord3) : Q x y = Q y x := by simp only [Q,add_apply,hB x y,hKx x y]
  have quad (M : Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ) (hM : ∀ x y, M x y = M y x) (x : Coord3) :
      HasFDerivAt (fun w => M w w) ((2 : ℝ) • M x) x := by
    have H := (M.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
    convert H using 1
    apply ContinuousLinearMap.ext
    intro y
    simp [hM x y,two_mul]
  have H₁ : fderiv ℝ P u v = 2*B u v := by
    have he := ((hPu.differentiableAt (by norm_num)).hasFDerivAt.sub (quad B hB u)).fderiv
    rw [he] at huv
    simp only [sub_apply,smul_apply,smul_eq_mul] at huv
    linarith
  have H₂ : fderiv ℝ P v u = 2*B v u := by
    have h := hplane u huh
    have he := (hPv.hasFDerivAt.sub (quad B hB v)).fderiv
    rw [he] at h
    simp only [sub_apply,smul_apply,smul_eq_mul] at h
    linarith
  refine ⟨by simp [contactResidual,H₁,H₂,hB u v],Q,H-(2 : ℝ) • K,hQ,?_,?_,?_⟩
  · have he := (hPv.hasFDerivAt.sub (quad Q hQ v)).fderiv
    have hd := (hPv.hasFDerivAt.sub (quad B hB v)).fderiv
    have hd' : D = fderiv ℝ P v-(2 : ℝ) • B v := hd
    rw [he]
    apply ContinuousLinearMap.ext
    intro w
    have hk := hK v w
    simp only [normal,vertical,proj_apply,hv,zero_mul,zero_add,hξ,one_mul] at hk
    have hh := hD w
    change D w = D verticalUnit * w 2 at hh
    have he' : fderiv ℝ P v w - 2 * B v w = D verticalUnit*w 2 := by
      rw [← hh,hd',sub_apply,smul_apply,smul_eq_mul]
    change fderiv ℝ P v w - 2 * (B v w + K v w) = 0
    rw [hk]
    have hh := he' 
    linarith only [hh]
  · have hK₂ := (K.hasFDerivAt (x := u)).const_smul (2 : ℝ)
    apply (hH.sub hK₂).congr_of_eventuallyEq
    filter_upwards [hPu.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with w hw
    have hDiff := hw.differentiableAt (by norm_num)
    rw [(hDiff.hasFDerivAt.sub (quad B hB w)).fderiv,
      (hDiff.hasFDerivAt.sub (quad Q hQ w)).fderiv]
    simp only [Q,two_smul,add_apply]
    abel
  · simpa only [sub_apply,smul_apply,smul_eq_mul,hvK,mul_zero,sub_zero] using hHv

/-- The planar residual has the strict second derivative prescribed by the
kernel gap at the base. -/
theorem contact_base_second_derivative {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p)
    (t c : ℝ) :
    HasDerivAt (deriv (fun s => contactQuadratic p t c (1,s)-p s))
      (2*c-deriv (deriv p) t) t := by
  have hd₁ := hp.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ (deriv p) := by
    simpa only [iteratedDeriv_one] using hp.differentiable_iteratedDeriv 1
      (by exact_mod_cast (show (1 : ℕ) < 3 by decide))
  have hG (s : ℝ) : HasDerivAt (fun s => contactQuadratic p t c (1,s)-p s)
      (deriv p t+2*c*(s-t)-deriv p s) s := by
    have h₁ := ((hasDerivAt_id s).sub_const t).const_mul (deriv p t)
    have h₂ := (((hasDerivAt_id s).sub_const t).pow 2).const_mul c
    have Hd := ((h₁.const_add (p t)).add h₂).sub (hd₁ s).hasDerivAt
    convert Hd using 1
    · funext x
      simp [contactQuadratic]
    · simp
      ring
  have he : deriv (fun s => contactQuadratic p t c (1,s)-p s) =
      fun s => deriv p t+2*c*(s-t)-deriv p s := funext fun s => (hG s).deriv
  rw [he]
  convert ((((hasDerivAt_id t).sub_const t).const_mul (2*c)).const_add (deriv p t)).sub
    (hd₂ t).hasDerivAt using 1
  ring

/-- In the reciprocal slope chart the second derivative of the quadratic
gap at the partner is a positive factor times the signed kernel Hessian. -/
theorem contact_partner_second_derivative
    {P : ℝ × ℝ → ℝ} {t u : ℝ}
    (hp : ContDiff ℝ 3 (fun s : ℝ => P (1,s))) (hq : ContDiff ℝ 2 (fun s : ℝ => P (s,1)))
    (hu : 1-t*u ≠ 0) :
    let p := fun s : ℝ => P (1,s)
    let q := fun s : ℝ => P (s,1)
    let K := fun z : ℝ × ℝ => reciprocalKernel p q z.1 z.2
    let c := K (t,u)
    partialU K (t,u) = 0 →
    HasDerivAt (deriv (fun s => contactQuadratic p t c (s,1)-P (s,1)))
      (-(1-t*u)^2*fderiv ℝ (partialU K) (t,u) (0,1)) u := by
  intro p q K c hcrit
  let W := fun s : ℝ => (1-t*s)^2
  let w := fun s : ℝ => -2*t*(1-t*s)
  let J := fun s : ℝ => c-K (t,s)
  let j := fun s : ℝ => -partialU K (t,s)
  have hW (s : ℝ) : HasDerivAt W (w s) s := by
    convert (((hasDerivAt_id s).const_mul t).const_sub 1).pow 2 using 1
    simp [w]
    ring
  have hw (s : ℝ) : HasDerivAt w (2*t^2) s := by
    convert (((hasDerivAt_id s).const_mul t).const_sub 1).const_mul (-2*t) using 1
    ring
  have hJ' (s : ℝ) (hs : 1-t*s ≠ 0) : HasDerivAt J (j s) s :=
    (hasDerivAt_slice_u ((reciprocalKernel_smooth hp hq t s hs).differentiableAt
      (by norm_num))).const_sub c
  have hj := (hasDerivAt_slice_u (K := partialU K)
    ((partialU_smooth (reciprocalKernel_smooth hp hq t u hu)).differentiableAt le_rfl)).neg
  change HasDerivAt j (-fderiv ℝ (partialU K) (t,u) (0,1)) u at hj
  have hnear : ∀ᶠ s in 𝓝 u, 1-t*s ≠ 0 :=
    (show Continuous (fun s => 1-t*s) by fun_prop).continuousAt.tendsto.eventually
      (isOpen_ne.mem_nhds hu)
  have hEq : (fun s => contactQuadratic p t c (s,1)-P (s,1)) =ᶠ[𝓝 u] fun s => W s*J s := by
    filter_upwards [hnear] with s hs
    dsimp only [W,J,K]
    unfold contactQuadratic reciprocalKernel PlanarContactSelection.reciprocalKernel
    dsimp only [q]
    field_simp [hs]
    ring
  have hDer : deriv (fun s => contactQuadratic p t c (s,1)-P (s,1)) =ᶠ[𝓝 u]
      fun s => w s*J s+W s*j s := by
    filter_upwards [hnear,hEq.eventuallyEq_nhds] with s hs hs'
    exact (((hW s).mul (hJ' s hs)).congr_of_eventuallyEq hs').deriv
  have H := (((hw u).mul (hJ' u hu)).add ((hW u).mul hj)).congr_of_eventuallyEq hDer
  have hzero : J u = 0 := sub_self _
  simpa only [hzero,j,hcrit,neg_zero,mul_zero,zero_mul,zero_add,add_zero,W,mul_neg,neg_mul,mul_comm]
    using H

section HessianTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative in an affine chart is the Hessian evaluated on
its direction twice. -/
theorem affine_profile_second_derivative {P : E → ℝ} {x v : E}
    (hP : ContDiffAt ℝ 2 P x) :
    HasDerivAt (deriv (fun s : ℝ => P (x+s • v)))
      (fderiv ℝ (fderiv ℝ P) x v v) 0 := by
  have hD := ((hP.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  let f (s : ℝ) := x+s • v
  have hf (s : ℝ) : HasDerivAt f v s := by
    simpa only [f,one_smul] using ((hasDerivAt_id s).smul_const v).const_add x
  have h₁ := hD.comp_hasDerivAt_of_eq 0 (hf 0) (by simp [f])
  have h₂ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h₁
  refine h₂.congr_of_eventuallyEq ?_
  have H := (hf 0).continuousAt.tendsto
  rw [show f 0 = x by simp [f]] at H
  filter_upwards [H.eventually (hP.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with s hs
  exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hf s)).deriv

open private fderiv_smul_of_homogeneous from SprayFiveArcDescent

/-- At a stationary direction the radial Hessian terms vanish. In a
two-dimensional plane every transverse direction then has the same
Hessian sign. -/
theorem homogeneous_hessian_transverse {P : E → ℝ} {x v : E} {a b : ℝ}
    (hP : ContDiffAt ℝ 2 P x) (hhom : ∀ (r : ℝ) (w : E), P (r • w) = r^2*P w)
    (hx : fderiv ℝ P x x = 0) (hv : fderiv ℝ P x v = 0) :
    let H := fderiv ℝ (fderiv ℝ P) x
    H (a • x+b • v) (a • x+b • v) = b^2*H v v := by
  intro H
  have hD : HasFDerivAt (fderiv ℝ P) H x :=
    ((hP.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have Hs := second_derivative_symmetric_of_eventually
    ((hP.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun z hz =>
      (hz.differentiableAt (by norm_num)).hasFDerivAt) hD
  have hs := ((hasDerivAt_id (1 : ℝ)).smul_const x)
  have Hd := hD.comp_hasDerivAt_of_eq 1 hs (by simp)
  have H' : HasDerivAt (fun t : ℝ => t • fderiv ℝ P x) (fderiv ℝ P x) 1 := by
    simpa only [one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const (fderiv ℝ P x)
  have Heq : H x = fderiv ℝ P x := by
    have Hd₀ : HasDerivAt (fun t : ℝ => fderiv ℝ P (t • x)) (H x) 1 := by
      simpa only [id_eq,one_smul,Function.comp_apply] using Hd
    refine Hd₀.unique (H'.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ne.mem_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with t ht
    exact fderiv_smul_of_homogeneous hhom ht (hP.differentiableAt (by norm_num))
  have hxx : H x x = 0 := by rw [Heq,hx]
  have hxv : H x v = 0 := by rw [Heq,hv]
  rw [quadratic_eval_add_smul H Hs,hxx,hxv]
  ring

end HessianTransport

/-- The planar profile is the signed normal component of the actual spray
on the horizontal plane at the marked point. -/
def horizontalSprayProfile (A : Coord3 × Coord3 → Coord3)
    (w : ℝ × ℝ) : ℝ :=
  signedProfile A 0 vertical 1 ![w.1,w.2,0]

theorem arbitrary_spray_has_strict_flat_contacts {A : Coord3 × Coord3 → Coord3}
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsm : SmoothOffRest A)
    (hnq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ,
      horizontalSprayProfile A w = a*w.1^2+b*w.1*w.2+c*w.2^2) :
    HasStrictFlatContacts (horizontalSprayProfile A) := by
  let lift (w : ℝ × ℝ) : Coord3 := ![w.1,w.2,0]
  have hl : ContDiff ℝ ∞ lift := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  obtain ⟨R,hR,hA⟩ := hsm
  have hA₀ : ∀ v ≠ 0, ContDiffAt ℝ ∞ A (0,v) := fun v hv =>
    hA 0 v (by simpa only [norm_zero] using hR) hv
  have hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v) := fun v hv =>
    (hA₀ v hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have ht (w : ℝ × ℝ) :
      ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => ((0 : Coord3),lift w)) w :=
    contDiffAt_const.prodMk hl.contDiffAt
  apply arbitrary_profile_has_strict_flat_contacts _ _ _ _ hnq
  · apply continuous_iff_continuousAt.mpr
    intro w
    have Hb : Tendsto (fun w => ((0 : Coord3),lift w)) (𝓝 w) (𝓝 ((0 : Coord3),lift w)) :=
      (ht w).continuousAt.tendsto
    have Ha : ContinuousAt (fun w => A ((0 : Coord3),lift w)) w :=
      (profile_at_base_continuous hhom hC (lift w)).tendsto.comp Hb
    exact continuousAt_const.mul (vertical.continuous.continuousAt.comp Ha)
  · intro w hw
    have hn : lift w ≠ 0 := by
      intro hz
      apply hw
      apply Prod.ext
      · exact congrFun hz 0
      · exact congrFun hz 1
    exact contDiffAt_const.mul (vertical.contDiff.contDiffAt.comp _
      ((hA₀ (lift w) hn).comp w (ht w)))
  · intro w r
    have he : lift (r • w) = r • lift w := by
      funext i
      fin_cases i <;> simp [lift]
    change signedProfile A 0 vertical 1 (lift (r • w)) = r^2*signedProfile A 0 vertical 1 (lift w)
    rw [he]
    simp only [signedProfile,hhom,map_smul,smul_eq_mul]
    ring

open private frameProfile framePhase slopeD slopeD_smooth slope_hasDeriv frameProfile_smooth from SprayMovingPlanes

/-- The moving-plane implementation of the flat slope derivative equals
the Hessian of the normal component restricted to the slope direction. -/
theorem flatSlopeSecond_eq_hessian {A : Coord3 × Coord3 → Coord3}
    {v w : Coord3} (m : Coord3 →L[ℝ] ℝ) (hA : ContDiffAt ℝ 2 A (0,v)) :
    flatSlopeSecond A m v w =
      fderiv ℝ (fderiv ℝ (signedProfile A 0 m 1)) v w w := by
  let p : Coord3 × ((Coord3 →L[ℝ] ℝ) × (Coord3 × Coord3)) := (0,(m,(v,w)))
  have hF : ContDiffAt ℝ 2 (frameProfile A) (p,0) := frameProfile_smooth
    (by simpa only [framePhase,p,zero_smul,add_zero] using hA)
  have hD := slopeD_smooth (n := 1) hF
  have H := slope_hasDeriv (hD.differentiableAt le_rfl)
  have hEq : deriv (fun s => frameProfile A (p,s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => slopeD (frameProfile A) (p,s) := by
    have Hc : Continuous (fun s : ℝ => (p,s)) := continuous_const.prodMk continuous_id
    filter_upwards [(Hc.continuousAt (x := (0 : ℝ))).tendsto.eventually
      (hF.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with s hs
    exact (slope_hasDeriv (hs.differentiableAt (by norm_num))).deriv
  have hP : ContDiffAt ℝ 2 (signedProfile A 0 m 1) v := by
    have hz : ContDiffAt ℝ 2 (fun v : Coord3 => ((0 : Coord3),v)) v :=
      contDiffAt_const.prodMk contDiffAt_id
    exact contDiffAt_const.mul (m.contDiff.contDiffAt.comp v (hA.comp v hz))
  have H' := affine_profile_second_derivative (v := w) hP
  exact (H.congr_of_eventuallyEq hEq).unique H'

/-- The strict contact Hessian has the sign required by the diagonal-gap
test used for the actual moving arcs. -/
theorem signed_diagonalGap_of_quadratic
    {A : Coord3 × Coord3 → Coord3} {v w : Coord3} {a b : ℝ}
    (m : Coord3 →L[ℝ] ℝ) (B : Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x)
    (hhom : ∀ (x z : Coord3) (r : ℝ), A (x,r • z) = r^2 • A (x,z))
    (hA : ContDiffAt ℝ 2 A (0,v)) :
    let P := signedProfile A 0 m 1
    P v = B v v →
    (∀ t : ℝ, P (v+t • w) ≤ B (v+t • w) (v+t • w)) →
    fderiv ℝ (fderiv ℝ P) v w w < 2*B w w →
    b ≠ 0 → P (a • v+b • w) = B (a • v+b • w) (a • v+b • w) →
    ContinuousAt P (a • v+b • w) → DiagonalGap A m v w := by
  intro P hv hquad hsec hb hsecond hcont
  have hP : DifferentiableAt ℝ P v := by
    have hz : DifferentiableAt ℝ (fun v : Coord3 => ((0 : Coord3),v)) v :=
      (differentiableAt_const (0 : Coord3)).prodMk differentiableAt_id
    exact (differentiableAt_const _).mul (m.differentiableAt.comp v ((hA.differentiableAt (by norm_num)).comp v hz))
  have hPs (r : ℝ) (z : Coord3) : P (r • z) = r^2*P z := by
    simp only [P,signedProfile,hhom,map_smul,smul_eq_mul]
    ring
  have hK := quadratic_contact_line_derivative B hB hP hv hquad
  have hEq := flatSlopeSecond_eq_hessian (w := w) m hA
  exact strict_contact_gives_diagonal_gap B hB hPs hv hK
    (d := flatSlopeSecond A m v w/2) (by rw [hEq]; linarith only [hsec]) hb hsecond hcont

/-- A thin triangle has all its edge directions and both opposite-edge
vertex pencils in the old slope interval. Both specified transverse
directions meet the base at distinct interior points. -/
theorem select_thin_triangle_parameters {S : Set ℝ}
    (hS : S ∈ 𝓝 (0 : ℝ)) {u₁ v₁ u₂ v₂ : ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hd : u₁*v₂-u₂*v₁ ≠ 0) :
    ∃ b > (0 : ℝ), Icc (-(2*b)) (2*b) ⊆ S ∧
      (1/2-b*u₁/v₁) ∈ Ioo (0 : ℝ) 1 ∧ (1/2-b*u₂/v₂) ∈ Ioo (0 : ℝ) 1 ∧
      (1/2-b*u₁/v₁) ≠ (1/2-b*u₂/v₂) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, t*b/(1-t/2) ∈ S ∧ t*b/(-1+t/2) ∈ S := by
  have H (u v : ℝ) : Tendsto (fun b : ℝ => b*u/v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun b : ℝ => b*u/v) := by fun_prop
    simpa only [zero_mul,zero_div] using hc.continuousAt (x := (0 : ℝ)).tendsto
  have hᵢ (u v : ℝ) : ∀ᶠ b in 𝓝 (0 : ℝ), |b*u/v| < 1/2 := by
    have hh := (H u v).abs
    rw [abs_zero] at hh
    exact hh.eventually_lt_const (by norm_num)
  obtain ⟨d,hdp,hD⟩ := Metric.mem_nhds_iff.mp hS
  have hh : ∀ᶠ b in 𝓝 (0 : ℝ), b < d/3 := Iio_mem_nhds (div_pos hdp (by norm_num))
  obtain ⟨b,hb,h₁,h₂,hsmall⟩ := Filter.Eventually.exists_gt (a := (0 : ℝ))
    ((hᵢ u₁ v₁).and ((hᵢ u₂ v₂).and hh))
  have hs : Icc (-(2*b)) (2*b) ⊆ S := by
    intro t ht
    apply hD
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt (by linarith only [hsmall,hb])
  refine ⟨b,hb,hs,⟨by linarith [(abs_lt.mp h₁).2],by linarith [(abs_lt.mp h₁).1]⟩,
    ⟨by linarith [(abs_lt.mp h₂).2],by linarith [(abs_lt.mp h₂).1]⟩,?_,?_⟩
  · intro he
    have h : b*u₁/v₁ = b*u₂/v₂ := by linarith only [he]
    have H := (div_eq_div_iff hv₁ hv₂).mp h
    apply hd
    apply mul_left_cancel₀ hb.ne'
    calc
      _ = b*u₁*v₂-b*u₂*v₁ := by ring
      _ = 0 := sub_eq_zero.mpr H
      _ = b*0 := by ring
  · intro t ht
    have hd : 0 < 1-t/2 := by linarith [ht.2]
    have he : t*b/(1-t/2) ∈ Icc (0 : ℝ) (2*b) := by
      refine ⟨div_nonneg (mul_nonneg ht.1 hb.le) hd.le,(div_le_iff₀ hd).mpr ?_⟩
      nlinarith only [mul_le_mul_of_nonneg_right ht.2 hb.le]
    have hn : t*b/(-1+t/2) = -(t*b/(1-t/2)) := by
      rw [show -1+t/2 = -(1-t/2) by ring,div_neg]
    exact ⟨hs ⟨by linarith only [he.1,hb],he.2⟩,
      hs (by rw [hn]; exact ⟨by linarith only [he.2],by linarith only [he.1,hb]⟩)⟩

/-- The determinant convention at a horizontal triangle differs from the
vertical convention by its signed horizontal area. -/
theorem flatProfile_horizontal_normalization {A : Coord3 × Coord3 → Coord3}
    {a b c : Coord3} (h₁ : (b-a) 2 = 0) (h₂ : (c-a) 2 = 0) (σ : ℝ) :
    flatProfile A a b c σ = fun v => minor (b-a) (c-a) * signedProfile A 0 vertical σ v := by
  funext v
  simp only [flatProfile,signedProfile,volumeNormal_horizontal _ _ h₁ h₂,smul_apply,smul_eq_mul]
  ring

/-- Scaling the normal scales the residual and its Hessian by the same
factor, so it preserves simplicity at a nonzero scale. -/
theorem simpleFlatFoot_mul {P : Coord3 → ℝ} {u v : Coord3}
    (hPu : ContDiffAt ℝ 2 P u) (hPv : DifferentiableAt ℝ P v)
    (hf : SimpleFlatFoot P u v) {k : ℝ} (hk : k ≠ 0) :
    SimpleFlatFoot (fun w => k*P w) u v := by
  have he (w : Coord3) (h : DifferentiableAt ℝ P w) :
      fderiv ℝ (fun w => k*P w) w = k • fderiv ℝ P w :=
    (h.hasFDerivAt.const_mul k).fderiv
  refine ⟨?_,?_⟩
  · unfold contactResidual at *
    have H := hf.contact
    unfold contactResidual at H
    rw [he u (hPu.differentiableAt (by norm_num)),he v hPv]
    simp only [smul_apply,smul_eq_mul]
    linear_combination k*H
  obtain ⟨B,H,hBs,hv,hH,hu⟩ := hf.transverse
  let Q := fun w : Coord3 => P w-B w w
  have hQ : ContDiffAt ℝ 2 Q u := hPu.sub
    (B.contDiff.contDiffAt.clm_apply contDiffAt_id)
  have hQv : DifferentiableAt ℝ Q v :=
    hPv.sub (B.differentiableAt.clm_apply differentiableAt_id)
  have hK : (fun w => k*P w-(k • B) w w) = fun w => k*Q w := by
    funext w
    simp only [Q,smul_apply,smul_eq_mul]
    ring
  refine ⟨k • B,k • H,fun x y => by simp [hBs x y],?_,?_,?_⟩
  · rw [hK,(hQv.hasFDerivAt.const_mul k).fderiv,hv,smul_zero]
  · rw [hK]
    apply (hH.const_smul k).congr_of_eventuallyEq
    filter_upwards [hQ.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with w hw
    exact ((hw.differentiableAt (by norm_num)).hasFDerivAt.const_mul k).fderiv
  · simpa only [smul_apply,smul_eq_mul] using mul_ne_zero hk hu

/-- Shrinking the slope interval separates the two partner images from each
other and from all the old directions. -/
theorem disjoint_partner_neighborhood
    {S : Set ℝ} (hS : IsOpen S) {t : ℝ} (ht : t ∈ S)
    {lo hi : ℝ → ℝ} (hlo : ContinuousOn lo S) (hhi : ContinuousOn hi S)
    (hne : lo t ≠ hi t) (hL : 1-t*lo t ≠ 0) (hH : 1-t*hi t ≠ 0) :
    ∃ δ > (0 : ℝ), ball t δ ⊆ S ∧ ∀ x ∈ ball t δ, ∀ y ∈ ball t δ,
      lo x ≠ hi y ∧ 1-x*lo y ≠ 0 ∧ 1-x*hi y ≠ 0 := by
  have hleft := (hlo t ht).continuousAt (hS.mem_nhds ht)
  have hright := (hhi t ht).continuousAt (hS.mem_nhds ht)
  have hlp := hleft.comp (continuous_fst.continuousAt (x := (t,t)))
  have hrp := hright.comp (continuous_snd.continuousAt (x := (t,t)))
  have hL' : ContinuousAt (fun z : ℝ × ℝ => 1-z.1*lo z.2) (t,t) :=
    continuousAt_const.sub (continuous_fst.continuousAt.mul
    (hleft.comp (continuous_snd.continuousAt (x := (t,t)))))
  have hH' : ContinuousAt (fun z : ℝ × ℝ => 1-z.1*hi z.2) (t,t) :=
    continuousAt_const.sub (continuous_fst.continuousAt.mul hrp)
  have hne' : ∀ᶠ z in 𝓝 (t,t), lo z.1 ≠ hi z.2 := by
    have he : ∀ᶠ z in 𝓝 (t,t), lo z.1-hi z.2 ≠ 0 :=
      (hlp.sub hrp).tendsto.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))
    exact he.mono fun _ hz => sub_ne_zero.mp hz
  have hN : ∀ᶠ z in 𝓝 (t,t), lo z.1 ≠ hi z.2 ∧ 1-z.1*lo z.2 ≠ 0 ∧ 1-z.1*hi z.2 ≠ 0 :=
    hne'.and
      ((hL'.tendsto.eventually (isOpen_ne.mem_nhds hL)).and
        (hH'.tendsto.eventually (isOpen_ne.mem_nhds hH)))
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨r,hr',hs⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds ht)
  refine ⟨min R r,lt_min hR hr',ball_subset_ball (min_le_right _ _) |>.trans hs,?_⟩
  intro x hx y hy
  exact hr (show (x,y) ∈ ball (t,t) R by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(ball_subset_ball (min_le_left _ _) hx), (ball_subset_ball (min_le_left _ _) hy)⟩)

end
end KKM.SprayFlatContactSelection

#print axioms KKM.SprayFlatContactSelection.degenerate_zeros_null

#print axioms KKM.SprayFlatContactSelection.arbitrary_spray_has_strict_flat_contacts

#print axioms KKM.SprayFlatContactSelection.select_thin_triangle_parameters

#print axioms KKM.SprayFlatContactSelection.signed_diagonalGap_of_quadratic

#print axioms KKM.SprayFlatContactSelection.simpleFlatFoot_of_planar_hessian

#print axioms KKM.SprayFlatContactSelection.flatProfile_horizontal_normalization
