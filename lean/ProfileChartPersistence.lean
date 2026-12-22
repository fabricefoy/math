import SprayContactPersistence

open Filter Set
open scoped Topology ContDiff
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth KKM.SprayContactPersistence

namespace KKM.ProfileChartPersistence
noncomputable section

def d (t u : ℝ) := 1-t*u
def m (p q : ℝ → ℝ) (t u : ℝ) :=
  d t u * deriv q u + 2*t*q u - 2*p t*u - deriv p t * d t u
def ku (p q : ℝ → ℝ) (t u : ℝ) := m p q t u / (d t u)^3
def kuu (p q : ℝ → ℝ) (t u : ℝ) :=
  (d t u * (d t u * deriv (deriv q) u + t * deriv q u - 2*p t + t*deriv p t)
    + 3*t*m p q t u) / (d t u)^4
def ktu (p q : ℝ → ℝ) (t u : ℝ) :=
  (d t u * (-u*deriv q u + 2*q u - deriv p t*u - deriv (deriv p) t * d t u)
    + 3*u*m p q t u) / (d t u)^4

theorem kernel_u {p q : ℝ → ℝ} {t u : ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hd : d t u ≠ 0) :
    HasDerivAt (fun v => kernel p q (t,v)) (ku p q t u) u := by
  have hp' := (hp.differentiable (by simp)) t
  have hq' := (hq.differentiable (by simp)) u
  have hD : HasDerivAt (d t) (-t) u := by
    convert ((hasDerivAt_id u).const_mul t).const_sub 1 using 1 <;> simp [d]
  have hN := ((hq'.hasDerivAt.sub
    (((hasDerivAt_id u).pow 2).const_mul (p t))).sub
      ((((hasDerivAt_id u).const_mul (deriv p t)).mul hD)))
  have H := hN.div (hD.pow 2) (pow_ne_zero _ hd)
  convert H using 1
  dsimp [ku, m, d] at *
  field_simp [hd] <;> ring

theorem kernel_partial {p q : ℝ → ℝ} {t u : ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hd : d t u ≠ 0) :
    contactPartialU (kernel p q) (t,u) = ku p q t u := by
  have hk : DifferentiableAt ℝ (kernel p q) (t,u) :=
    (kernel_smooth hp hq (z := (t,u)) hd).differentiableAt (by simp)
  have H : HasDerivAt (fun v => kernel p q (t,v))
      (contactPartialU (kernel p q) (t,u)) u :=
    hk.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const _ t).prodMk (hasDerivAt_id _))
  exact H.unique (kernel_u hp hq hd)

theorem ku_u {p q : ℝ → ℝ} {t u : ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hd : d t u ≠ 0) :
    HasDerivAt (ku p q t) (kuu p q t u) u := by
  have hp' := (hp.differentiable (by simp)) t
  have hq' := (hq.differentiable (by simp)) u
  have hq'' := (((contDiff_infty_iff_deriv.mp hq).2).differentiable (by simp)) u
  have hD : HasDerivAt (d t) (-t) u := by
    convert ((hasDerivAt_id u).const_mul t).const_sub 1 using 1 <;> simp [d]
  have hM := ((hD.mul hq''.hasDerivAt).add (hq'.hasDerivAt.const_mul (2*t)) |>.sub
    ((hasDerivAt_id u).const_mul (2*p t)) |>.sub (hD.const_mul (deriv p t)))
  have H := hM.div (hD.pow 3) (pow_ne_zero _ hd)
  convert H using 1
  dsimp [kuu, m, d] at *
  field_simp [hd] <;> ring

theorem ku_t {p q : ℝ → ℝ} {t u : ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hd : d t u ≠ 0) :
    HasDerivAt (fun v => ku p q v u) (ktu p q t u) t := by
  have hp' := (hp.differentiable (by simp)) t
  have hp'' := (((contDiff_infty_iff_deriv.mp hp).2).differentiable (by simp)) t
  have hD : HasDerivAt (fun v => d v u) (-u) t := by
    convert ((hasDerivAt_id t).mul_const u).const_sub 1 using 1 <;> simp [d]
  have hM := ((hD.mul_const (deriv q u)).add (((hasDerivAt_id t).const_mul 2).mul_const (q u)) |>.sub
    ((hp'.hasDerivAt.const_mul 2).mul_const u) |>.sub (hp''.hasDerivAt.mul hD))
  have H := hM.div (hD.pow 3) (pow_ne_zero _ hd)
  convert H using 1
  dsimp [ktu, m, d] at *
  field_simp [hd] <;> ring

/-- The two derivatives used by persistence depend only on the
second jets of the two chart profiles. -/
theorem kernel_partials {p q : ℝ → ℝ} {t u : ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hd : d t u ≠ 0) :
    fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1) = kuu p q t u ∧
    fderiv ℝ (contactPartialU (kernel p q)) (t,u) (1,0) = ktu p q t u := by
  have hsm := contactPartialU_smooth (kernel_smooth hp hq (z := (t,u)) hd)
  have he : contactPartialU (kernel p q) =ᶠ[𝓝 (t,u)] (fun z => ku p q z.1 z.2) := by
    have hval : ∀ᶠ y : ℝ in 𝓝 (d t u), y ≠ 0 := isOpen_ne.mem_nhds hd
    have hc : ContinuousAt (fun z : ℝ × ℝ => d z.1 z.2) (t,u) := by unfold d; fun_prop
    have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,u), d z.1 z.2 ≠ 0 := hc.tendsto.eventually hval
    exact hn.mono fun z hz => kernel_partial hp hq hz
  have he₁ : (fun v => contactPartialU (kernel p q) (t,v)) =ᶠ[𝓝 u] ku p q t :=
    (show Tendsto (fun v : ℝ => (t,v)) (𝓝 u) (𝓝 (t,u)) from
      continuousAt_const.prodMk continuousAt_id).eventually he
  have he₂ : (fun v => contactPartialU (kernel p q) (v,u)) =ᶠ[𝓝 t]
      (fun v => ku p q v u) :=
    (show Tendsto (fun v : ℝ => (v,u)) (𝓝 t) (𝓝 (t,u)) from
      continuousAt_id.prodMk continuousAt_const).eventually he
  have h₁ : HasDerivAt (fun v => contactPartialU (kernel p q) (t,v))
      (fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1)) u :=
    (hsm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const _ t).prodMk (hasDerivAt_id _))
  have h₂ : HasDerivAt (fun v => contactPartialU (kernel p q) (v,u))
      (fderiv ℝ (contactPartialU (kernel p q)) (t,u) (1,0)) t := by
    have hp' : HasDerivAt (fun v : ℝ => (v,u)) ((1,0) : ℝ × ℝ) t :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ u)
    exact (hsm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp'
  exact ⟨h₁.unique ((ku_u hp hq hd).congr_of_eventuallyEq he₁),
    h₂.unique ((ku_t hp hq hd).congr_of_eventuallyEq he₂)⟩

/-- The finite jets needed away from the repeated direction. -/
abbrev Jet := ℝ × ℝ × ℝ

def jet (p : ℝ → ℝ) (t : ℝ) : Jet := (p t, deriv p t, deriv (deriv p) t)

def jetEval (z : ℝ × ℝ) (a b : Jet) : ℝ × ℝ × ℝ :=
  let t := z.1
  let u := z.2
  let D := d t u
  let M := D*b.2.1 + 2*t*b.1 - 2*a.1*u - a.2.1*D
  ((b.1-a.1*u^2-a.2.1*u*D)/D^2,
    (D*(D*b.2.2+t*b.2.1-2*a.1+t*a.2.1)+3*t*M)/D^4,
    (D*(-u*b.2.1+2*b.1-a.2.1*u-a.2.2*D)+3*u*M)/D^4)

theorem jet_cont {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) : Continuous (jet p) := by
  have h₁ := (contDiff_infty_iff_deriv.mp hp).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact hp.continuous.prodMk (h₁.continuous.prodMk h₂.continuous)

theorem jetEval_cont {z : ℝ × ℝ} {a b : Jet} (hz : d z.1 z.2 ≠ 0) :
    ContinuousAt (fun w : (ℝ × ℝ) × Jet × Jet => jetEval w.1 w.2.1 w.2.2) (z,a,b) := by
  unfold jetEval
  have h₂ : d z.1 z.2 ^ 2 ≠ 0 := pow_ne_zero _ hz
  have h₄ : d z.1 z.2 ^ 4 ≠ 0 := pow_ne_zero _ hz
  unfold d at *
  fun_prop (disch := assumption)

theorem jetEval_eq {p q : ℝ → ℝ} {t u : ℝ} :
    jetEval (t,u) (jet p t) (jet q u) =
      (kernel p q (t,u), kuu p q t u, ktu p q t u) := rfl

set_option maxHeartbeats 1600000 in
/-- Uniform chart estimates on a compact set disjoint from the pole.
The error is measured in the two ordinary slope-chart 2-jets. -/
theorem compact_jet_control {p q : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hd : ∀ z ∈ C, d z.1 z.2 ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ C, ∀ a b : Jet,
      dist a (jet p z.1) < δ → dist b (jet q z.2) < δ →
      dist (jetEval z a b) (jetEval z (jet p z.1) (jet q z.2)) < ε := by
  let G := fun w : (Jet × Jet) × (ℝ × ℝ) =>
    jetEval w.2 (jet p w.2.1 + w.1.1) (jet q w.2.2 + w.1.2)
  let G₀ := fun w : (Jet × Jet) × (ℝ × ℝ) => jetEval w.2 (jet p w.2.1) (jet q w.2.2)
  have hG (z : ℝ × ℝ) (hz : z ∈ C) : ContinuousAt G (0,z) := by
    have H : ContinuousAt
        (fun w : (Jet × Jet) × (ℝ × ℝ) =>
          (w.2,jet p w.2.1 + w.1.1,jet q w.2.2 + w.1.2)) (0,z) := by
      exact continuousAt_snd.prodMk
        ((((jet_cont hp).continuousAt.comp (continuousAt_fst.comp continuousAt_snd)).add
          (continuousAt_fst.comp continuousAt_fst)).prodMk
        (((jet_cont hq).continuousAt.comp (continuousAt_snd.comp continuousAt_snd)).add
          (continuousAt_snd.comp continuousAt_fst)))
    exact (jetEval_cont (a := jet p z.1 + 0) (b := jet q z.2 + 0) (hd z hz)).comp_of_eq H (by simp)
  have hG₀ (z : ℝ × ℝ) (hz : z ∈ C) : ContinuousAt G₀ (0,z) := by
    have H : ContinuousAt
        (fun w : (Jet × Jet) × (ℝ × ℝ) => (w.2,jet p w.2.1,jet q w.2.2)) (0,z) :=
      continuousAt_snd.prodMk
        (((jet_cont hp).continuousAt.comp (continuousAt_fst.comp continuousAt_snd)).prodMk
          ((jet_cont hq).continuousAt.comp (continuousAt_snd.comp continuousAt_snd)))
    exact (jetEval_cont (hd z hz)).comp_of_eq H rfl
  have H : ∀ᶠ e : Jet × Jet in 𝓝 0, ∀ z ∈ C, dist (G (e,z)) (G₀ (e,z)) < ε := by
    apply hC.eventually_forall_of_forall_eventually
    intro z hz
    have heq : G (0,z) = G₀ (0,z) := by simp [G,G₀]
    exact ((hG z hz).dist (hG₀ z hz)).eventually
      (isOpen_Iio.mem_nhds (show dist (G (0,z)) (G₀ (0,z)) < ε by simpa [heq] using he))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp H
  refine ⟨δ,hδ,?_⟩
  intro z hz a b ha hb
  have hab : (a-jet p z.1,b-jet q z.2) ∈ Metric.ball (0 : Jet × Jet) δ := by
    simpa [Metric.mem_ball,Prod.dist_eq,dist_eq_norm] using And.intro ha hb
  have HH := hδ' hab z hz
  simpa [G,G₀,sub_add_cancel,add_sub_cancel_left,add_comm] using HH

/-- Value, curvature and mixed-derivative estimates for perturbed
off-pole reciprocal kernels. The compact window is fixed first. -/
theorem compact_kernel_control {p q : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hd : ∀ z ∈ C, d z.1 z.2 ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ z ∈ C, dist (jet p' z.1) (jet p z.1) < δ ∧
        dist (jet q' z.2) (jet q z.2) < δ) →
      ∀ z ∈ C, |kernel p' q' z - kernel p q z| < ε ∧
        |fderiv ℝ (contactPartialU (kernel p' q')) z (0,1) -
          fderiv ℝ (contactPartialU (kernel p q)) z (0,1)| < ε ∧
        |fderiv ℝ (contactPartialU (kernel p' q')) z (1,0) -
          fderiv ℝ (contactPartialU (kernel p q)) z (1,0)| < ε := by
  obtain ⟨δ,hδ,H⟩ := compact_jet_control hp hq hC hd he
  refine ⟨δ,hδ,?_⟩
  intro p' q' hp' hq' hj z hz
  obtain ⟨h₁,h₂⟩ := hj z hz
  have H' := H z hz _ _ h₁ h₂
  obtain ⟨hu,hv⟩ := kernel_partials hp hq (hd z hz)
  obtain ⟨hu',hv'⟩ := kernel_partials hp' hq' (hd z hz)
  rcases z with ⟨t,u⟩
  simp only [jetEval_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq] at H'
  rw [hu,hu',hv,hv']
  exact H'

/-- Divided-difference control on a bounded slope interval, including the
repeated direction. -/
theorem extended_interval_control {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) {M ε t v : ℝ}
    (ht : t ∈ Icc (-M) M) (hv : v ∈ Icc (-M) M)
    (hC : ∀ x ∈ Icc (-M) M, |deriv (deriv p) x - deriv (deriv q) x| ≤ ε) :
    |PlanarContactSelection.extendedSlopeKernel p t v -
      PlanarContactSelection.extendedSlopeKernel q t v| ≤ ε := by
  have hp₁ := hp.differentiable (by simp)
  have hq₁ := hq.differentiable (by simp)
  have hp₂ := (contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp)
  have hq₂ := (contDiff_infty_iff_deriv.mp hq).2.differentiable (by simp)
  have hs : uIcc t v ⊆ Icc (-M) M := uIcc_subset_Icc ht hv
  by_cases he : v = t
  · have H := hC t ht
    simp only [PlanarContactSelection.extendedSlopeKernel, he, ite_true]
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
    rw [← sub_div, abs_div]
    norm_num
    have hn : 0 ≤ ε := (abs_nonneg _).trans H
    linarith
  · simp only [PlanarContactSelection.extendedSlopeKernel, he, ite_false]
    exact KKM.SprayFiveArcDescent.slopeKernel_perturbation he
      (fun x _ => (hp₁ x).hasDerivAt) (fun x _ => (hq₁ x).hasDerivAt)
      (fun x _ => (hp₂ x).hasDerivAt) (fun x _ => (hq₂ x).hasDerivAt)
      (fun x hx => hC x (hs hx))

/-- A projective direction can be read in either slope chart. -/
def projectiveValue (p q : ℝ → ℝ) (t a b : ℝ) : ℝ :=
  if a = 0 then kernel p q (t,0)
  else PlanarContactSelection.extendedSlopeKernel p t (b/a)

theorem projectiveValue_reciprocal {p q : ℝ → ℝ} {t a b : ℝ}
    (hb : b ≠ 0) (hd : d t (a/b) ≠ 0)
    (hq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    projectiveValue p q t a b = kernel p q (t,a/b) := by
  by_cases ha : a = 0
  · simp [projectiveValue, ha]
  · have hu : a/b ≠ 0 := div_ne_zero ha hb
    have he : 1/(a/b) = b/a := by field_simp
    have hv : b/a ≠ t := by
      intro h
      apply hd
      unfold d
      field_simp [hb,ha] at h ⊢
      nlinarith
    have H := reciprocal_kernel_overlap (p := p) (q := q) hu hd (hq _ hu)
    rw [he] at H
    simpa only [projectiveValue, ha, ite_false,
      PlanarContactSelection.extendedSlopeKernel, hv] using H.symm

#print axioms extended_interval_control
#print axioms projectiveValue_reciprocal
private theorem pole_free {N c t u : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c)
    (hsmall : 2*N*c < 1) (ht : |t| ≤ N) (hu : |u| ≤ 2*c) : d t u ≠ 0 := by
  have H : |t*u| < 1 := calc
    |t*u| = |t| * |u| := abs_mul _ _
    _ ≤ N*(2*c) := mul_le_mul ht hu (abs_nonneg _) hN
    _ < 1 := by linarith
  intro he
  have : t*u = 1 := by dsimp [d] at he; linarith
  rw [this,abs_one] at H
  exact (lt_irrefl _) H

private theorem circle_bounds {a b c : ℝ} (hab : a^2+b^2 = 1)
    (hc : c ≤ 1/2) (ha : |a| < c) :
    |a| ≤ 1 ∧ |b| ≤ 1 ∧ 1/2 ≤ |b| := by
  have ha' := abs_nonneg a
  have hb' := abs_nonneg b
  have ha2 := sq_abs a
  have hb2 := sq_abs b
  constructor
  · linarith
  constructor <;> nlinarith

/-- The finite and reciprocal charts cover the unit circle. With a fixed
bounded base interval, one chart contains the diagonal and the other
is uniformly away from its pole. -/
theorem projective_control {p q : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u))
    {N c M ε : ℝ} (hN : 0 ≤ N) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hsmall : 2*N*c < 1) (hNM : N ≤ M) (hiM : 1/c ≤ M)
    (hcM : 2*c ≤ M) (he : 0 < ε) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ u : ℝ, u ≠ 0 → q' u = u^2*p' (1/u)) →
      (∀ x ∈ Icc (-M) M, dist (jet p' x) (jet p x) < δ ∧
        dist (jet q' x) (jet q x) < δ) →
      ∀ t a b : ℝ, |t| ≤ N → a^2+b^2 = 1 →
        |projectiveValue p' q' t a b - projectiveValue p q t a b| < ε := by
  let C := Icc (-N) N ×ˢ Icc (-(2*c)) (2*c)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hd : ∀ z ∈ C, d z.1 z.2 ≠ 0 := by
    intro z hz
    exact pole_free hN hc.le hsmall (abs_le.mpr hz.1) (abs_le.mpr hz.2)
  obtain ⟨δ,hδ,hctrl⟩ := compact_kernel_control hp hq hC hd he
  let δ' := min δ (ε/2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  refine ⟨δ',hδ',?_⟩
  intro p' q' hp' hq' hpq' hj t a b ht hab
  have htM : t ∈ Icc (-M) M := abs_le.mp (ht.trans hNM)
  by_cases ha : c ≤ |a|
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h,abs_zero] at ha
      linarith
    have hb1 : |b| ≤ 1 := by
      have := sq_abs b
      have := abs_nonneg b
      nlinarith [sq_nonneg a]
    have hv : b/a ∈ Icc (-M) M := by
      apply abs_le.mp
      rw [abs_div]
      apply le_trans _ hiM
      apply (div_le_div_iff₀ (abs_pos.mpr ha0) hc).mpr
      nlinarith [abs_nonneg b]
    have herr (x : ℝ) (hx : x ∈ Icc (-M) M) :
        |deriv (deriv p') x - deriv (deriv p) x| ≤ δ' := by
      have H := (hj x hx).1
      simp only [jet,Prod.dist_eq,max_lt_iff,Real.dist_eq] at H
      exact H.2.2.le
    have H := extended_interval_control hp' hp htM hv herr
    have hlt : δ' < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    simpa only [projectiveValue,ha0,ite_false] using H.trans_lt hlt
  · have ha' : |a| < c := lt_of_not_ge ha
    obtain ⟨_,_,hb⟩ := circle_bounds hab hc' ha'
    have hb0 : b ≠ 0 := by
      intro h
      rw [h,abs_zero] at hb
      linarith
    have hv : |a/b| ≤ 2*c := by
      rw [abs_div]
      apply (div_le_iff₀ (abs_pos.mpr hb0)).mpr
      nlinarith
    have hz : (t,a/b) ∈ C := ⟨abs_le.mp ht,abs_le.mp hv⟩
    have ht' := hj t htM
    have hvM : a/b ∈ Icc (-M) M := abs_le.mp (hv.trans hcM)
    have hv' := hj (a/b) hvM
    have H := hctrl hp' hq' (fun z hz =>
      ⟨((hj z.1 (abs_le.mp ((abs_le.mpr hz.1).trans hNM))).1).trans_le (min_le_left _ _),
       ((hj z.2 (abs_le.mp ((abs_le.mpr hz.2).trans hcM))).2).trans_le (min_le_left _ _)⟩) _ hz
    rw [projectiveValue_reciprocal hb0 (hd _ hz) hpq',
      projectiveValue_reciprocal hb0 (hd _ hz) hpq]
    exact H.1

/-- Persistence on a fixed projective window. The direction representatives
are normalized, and the local chart reads the reciprocal slope. The base
and partner windows and all margins are chosen before the perturbation. -/
theorem profile_persistent_maximum {X : Type*}
    {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u))
    {A B : X → ℝ} (hab : ∀ x, (A x)^2+(B x)^2 = 1)
    {φ : ℝ → X} {S : Set ℝ} {l r ε N c M : ℝ} {a : ℝ → ℝ}
    (hS : IsOpen S) (ha : ∀ s ∈ S, a s ∈ Ioo l r)
    (hφ : InjOn φ (Icc l r))
    (hB : ∀ u ∈ Icc l r, B (φ u) ≠ 0)
    (hrep : ∀ u ∈ Icc l r, A (φ u) / B (φ u) = u)
    (hN : 0 ≤ N) (hc : 0 < c) (hc' : c ≤ 1/2) (hsmall : 2*N*c < 1)
    (hNM : N ≤ M) (hiM : 1/c ≤ M) (hcM : 2*c ≤ M)
    (hbase : S ⊆ Icc (-N) N)
    (hlr : Icc l r ⊆ Icc (-M) M)
    (hd : ∀ s ∈ Icc (-N) N, ∀ u ∈ Icc l r, d s u ≠ 0)
    (he : 0 < ε)
    (hgap : ∀ s ∈ S, ∀ x ∉ φ '' Ioo l r,
      projectiveValue p q s (A x) (B x) + 3*ε ≤
        projectiveValue p q s (A (φ (a s))) (B (φ (a s))))
    (hcurv : ∀ s ∈ S, ∀ u ∈ Icc l r,
      fderiv ℝ (contactPartialU (kernel p q)) (s,u) (0,1) ≤ -2*ε)
    (hmix : ∀ s ∈ S, ∀ u ∈ Icc l r,
      2*ε ≤ |fderiv ℝ (contactPartialU (kernel p q)) (s,u) (1,0)|) :
    ∃ δ > 0, ∀ {p' q' : ℝ → ℝ}, ContDiff ℝ ∞ p' → ContDiff ℝ ∞ q' →
      (∀ u : ℝ, u ≠ 0 → q' u = u^2*p' (1/u)) →
      (∀ x ∈ Icc (-M) M, dist (jet p' x) (jet p x) < δ ∧
        dist (jet q' x) (jet q x) < δ) →
      ∃ b : ℝ → ℝ, ContinuousOn b S ∧ ∀ s ∈ S, b s ∈ Ioo l r ∧
        (∀ x, x ≠ φ (b s) →
          projectiveValue p' q' s (A x) (B x) <
            projectiveValue p' q' s (A (φ (b s))) (B (φ (b s)))) ∧
        ContDiffAt ℝ ∞ b s ∧
        HasDerivAt b (-(fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (1,0)) /
          fderiv ℝ (contactPartialU (kernel p' q')) (s,b s) (0,1)) s ∧
        deriv b s ≠ 0 := by
  obtain ⟨δ₁,hδ₁,H₁⟩ := projective_control hp hq hpq hN hc hc' hsmall hNM hiM hcM he
  let C := Icc (-N) N ×ˢ Icc l r
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hdC : ∀ z ∈ C, d z.1 z.2 ≠ 0 := fun z hz => hd _ hz.1 _ hz.2
  obtain ⟨δ₂,hδ₂,H₂⟩ := compact_kernel_control hp hq hC hdC he
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro p' q' hp' hq' hpq' hj
  have h₁ : ∀ s ∈ S, ∀ x,
      |projectiveValue p' q' s (A x) (B x) -
        projectiveValue p q s (A x) (B x)| ≤ ε := by
    intro s hs x
    have hj' : ∀ y ∈ Icc (-M) M, dist (jet p' y) (jet p y) < δ₁ ∧
        dist (jet q' y) (jet q y) < δ₁ := fun y hy =>
      ⟨((hj y hy).1).trans_le (min_le_left _ _),
       ((hj y hy).2).trans_le (min_le_left _ _)⟩
    exact (H₁ hp' hq' hpq' hj' s (A x) (B x) (abs_le.mpr (hbase hs)) (hab x)).le
  have h₂ : ∀ s ∈ S, ∀ u ∈ Icc l r,
      |fderiv ℝ (contactPartialU (kernel p' q')) (s,u) (0,1) -
        fderiv ℝ (contactPartialU (kernel p q)) (s,u) (0,1)| ≤ ε ∧
      |fderiv ℝ (contactPartialU (kernel p' q')) (s,u) (1,0) -
        fderiv ℝ (contactPartialU (kernel p q)) (s,u) (1,0)| ≤ ε := by
    have hj' : ∀ z ∈ C, dist (jet p' z.1) (jet p z.1) < δ₂ ∧
        dist (jet q' z.2) (jet q z.2) < δ₂ := by
      intro z hz
      exact ⟨((hj _ (abs_le.mpr hz.1 |>.trans hNM |> abs_le.mp)).1).trans_le
          (min_le_right _ _),
        ((hj _ (hlr hz.2)).2).trans_le (min_le_right _ _)⟩
    intro s hs u hu
    have H := H₂ hp' hq' hj' (s,u) (show (s,u) ∈ C from ⟨hbase hs,hu⟩)
    exact ⟨H.2.1.le,H.2.2.le⟩
  have hbridge : ∀ s ∈ S, ∀ u ∈ Icc l r,
      kernel p' q' (s,u) = projectiveValue p' q' s (A (φ u)) (B (φ u)) := by
    intro s hs u hu
    have hd' := hd s (hbase hs) u hu
    have hd'' : d s (A (φ u) / B (φ u)) ≠ 0 := by rwa [hrep u hu]
    rw [projectiveValue_reciprocal (hB u hu) hd'' hpq', hrep u hu]
  have hsm : ∀ s ∈ S, ∀ u ∈ Icc l r, ∀ᶠ z in 𝓝 (s,u),
      ContDiffAt ℝ ∞ (kernel p' q') z := by
    intro s hs u hu
    exact kernel_eventually_smooth hp' hq' (hd s (hbase hs) u hu)
  exact persistent_maximum hS ha hφ hbridge hsm he hgap h₁ hcurv hmix h₂

#print axioms profile_persistent_maximum
#print axioms projective_control
#print axioms compact_kernel_control
#print axioms compact_jet_control
#print axioms jetEval_eq
#print axioms kernel_partials
#print axioms kernel_u
#print axioms kernel_partial
#print axioms ku_u
#print axioms ku_t
end
end KKM.ProfileChartPersistence
