import AnalyticDirectionalJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Normal-degree induction for first-order analytic Cauchy systems, with
finite jet matching and uniqueness as two instances of the same induction. -/

open Filter Set
open scoped Topology

namespace KKM.AnalyticCauchyMatching

open AnalyticDirectionalJets

universe u
variable {E F I : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Fintype I] [DecidableEq I]

noncomputable def input (v : Option I → E) (U : E → F) (x : E) : E × F × (I → F) :=
  (x, U x, fun a => d (v (some a)) U x)

omit [CompleteSpace E] [DecidableEq I] in
theorem input_analytic (v : Option I → E) {U : E → F} {x : E} (ha : AnalyticAt ℝ U x) :
    AnalyticAt ℝ (input v U) x :=
  analyticAt_id.prod (ha.prod (AnalyticAt.pi (fun a => analytic_d ha (v (some a)))))

/-- The finite induction determines every mixed jet through order `N`
from tangential initial jets and the equation differentiated through
order `N-1`. Taking `N = ⊤` yields the full recurrence. -/
theorem match_jets (v : Option I → E) (R : E × F × (I → F) → F)
    {x : E} {U V : E → F} (hU : AnalyticAt ℝ U x) (hV : AnalyticAt ℝ V x)
    (hR : AnalyticAt ℝ R (input v U x)) (N : WithTop ℕ)
    (hinit : ∀ w : List (Option I), none ∉ w → (w.length : WithTop ℕ) ≤ N →
      jet v w U x = jet v w V x)
    (heU : ∀ w : List (Option I), ((w.length + 1 : ℕ) : WithTop ℕ) ≤ N →
      jet v w (d (v none) U) x = jet v w (R ∘ input v U) x)
    (heV : ∀ w : List (Option I), ((w.length + 1 : ℕ) : WithTop ℕ) ≤ N →
      jet v w (d (v none) V) x = jet v w (R ∘ input v V) x) :
    ∀ w : List (Option I), (w.length : WithTop ℕ) ≤ N → jet v w U x = jet v w V x := by
  letI : BEq (Option I) := instBEqOfDecidableEq
  have hh (k : ℕ) : ∀ w : List (Option I), w.count none ≤ k →
      (w.length : WithTop ℕ) ≤ N → jet v w U x = jet v w V x := by
    induction k with
    | zero =>
      intro w hw hN
      exact hinit w (List.not_mem_of_count_eq_zero (Nat.eq_zero_of_le_zero hw)) hN
    | succ k ih =>
      intro w hw hN
      by_cases hn : none ∈ w
      · let z := w.erase none
        have hp : w.Perm (none :: z) := by simpa only [z] using List.perm_cons_erase hn
        have hz : z.count none ≤ k := by
          have he := hp.count_eq none
          rw [List.count_cons_self] at he
          omega
        have hlen : (((z.length + 1 : ℕ)) : WithTop ℕ) ≤ N := by
          simpa [hp.length_eq] using hN
        have hle : (z.length : WithTop ℕ) ≤ N :=
          (WithTop.coe_le_coe.mpr (Nat.le_succ _)).trans hlen
        have hEq : Agree v z x U V := fun y hy =>
          ih y ((hy.count_le none).trans hz) ((WithTop.coe_le_coe.mpr hy.length_le).trans hle)
        have hd (a : I) : Agree v z x (d (v (some a)) U) (d (v (some a)) V) := by
          intro y hy
          exact ih (some a :: y) (by simpa using (hy.count_le none).trans hz)
            (by exact (WithTop.coe_le_coe.mpr (Nat.succ_le_succ hy.length_le)).trans hlen)
        have hder := Agree.pi (AnalyticAt.pi (fun a => analytic_d hU (v (some a))))
          (AnalyticAt.pi (fun a => analytic_d hV (v (some a)))) hd
        have hIn : Agree v z x (input v U) (input v V) :=
          (show Agree v z x id id from fun _ _ => rfl).prod
            (hEq.prod hder hU hV (AnalyticAt.pi fun a => analytic_d hU _)
              (AnalyticAt.pi fun a => analytic_d hV _))
            analyticAt_id analyticAt_id
            (hU.prod (AnalyticAt.pi fun a => analytic_d hU _))
            (hV.prod (AnalyticAt.pi fun a => analytic_d hV _))
        have h := hIn.comp z (input_analytic v hU) (input_analytic v hV) hR
        rw [jet_permutation v hp hU, jet_permutation v hp hV, jet, jet,
          heU z hlen, heV z hlen]
        exact h _ (List.Sublist.refl _)
      · exact hinit w hn hN
  exact fun w hw => hh (w.count none) w le_rfl hw

omit [CompleteSpace E] [CompleteSpace F] in
theorem derivative_on_slice (q : E →L[ℝ] ℝ) (a : E) (ha : q a = 0)
    {O : Set E} (hO : IsOpen O) {f g : E → F}
    (hf : AnalyticOnNhd ℝ f O) (hg : AnalyticOnNhd ℝ g O)
    (he : ∀ y ∈ O, q y = 0 → f y = g y) (x : E) (hx : x ∈ O) (hqx : q x = 0) :
    d a f x = d a g x := by
  let l (t : ℝ) := x + t • a
  have hl : HasDerivAt l a 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x)
  have h0 : l 0 = x := by simp [l]
  have hmem : O ∈ 𝓝 (l 0) := by rw [h0]; exact hO.mem_nhds hx
  have hgerm : (fun t => f (l t)) =ᶠ[𝓝 0] fun t => g (l t) := by
    filter_upwards [hl.continuousAt.tendsto.eventually hmem] with t ht
    exact he (l t) ht (by simp [l, hqx, ha])
  have hfa : DifferentiableAt ℝ f (l 0) := by rw [h0]; exact (hf x hx).differentiableAt
  have hga : DifferentiableAt ℝ g (l 0) := by rw [h0]; exact (hg x hx).differentiableAt
  have hdf := (hfa.hasFDerivAt.comp_hasDerivAt 0 hl).deriv
  have hdg := (hga.hasFDerivAt.comp_hasDerivAt 0 hl).deriv
  simpa only [d, h0] using hdf.symm.trans (hgerm.deriv_eq.trans hdg)

omit [CompleteSpace E] [Fintype I] [DecidableEq I] in
theorem tangential_jets_on_slice (v : Option I → E) (q : E →L[ℝ] ℝ)
    (hv : ∀ a, q (v (some a)) = 0) {O : Set E} (hO : IsOpen O) {f g : E → F}
    (hf : AnalyticOnNhd ℝ f O) (hg : AnalyticOnNhd ℝ g O)
    (he : ∀ y ∈ O, q y = 0 → f y = g y) {x : E} (hx : x ∈ O) (hqx : q x = 0)
    (w : List (Option I)) (hw : none ∉ w) :
    jet v w f x = jet v w g x := by
  induction w generalizing f g with
  | nil => exact he x hx hqx
  | cons a w ih =>
    have hn : none ∉ w := fun hn => hw (List.mem_cons_of_mem _ hn)
    cases a with
    | none => exact (hw (List.mem_cons_self ..)).elim
    | some a =>
      exact ih (fun y hy => analytic_d (hf y hy) _) (fun y hy => analytic_d (hg y hy) _)
        (derivative_on_slice q (v (some a)) (hv a) hO hf hg he) hn


private theorem analytic_eq_on_interval {f g : ℝ → F} {s : Set ℝ}
    (hconn : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s)
    (he : ∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0) :
    EqOn f g s := by
  let b := f - g
  have hb : AnalyticOnNhd ℝ b s := fun t ht => (hf t ht).sub (hg t ht)
  obtain ⟨p, hp⟩ := hb 0 h0
  obtain ⟨r, hpr⟩ := hp
  have hp0 : p = 0 := by
    ext n w
    have hh := hpr.factorial_smul (1 : ℝ) n
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_sub (hf 0 h0).contDiffAt
      (hg 0 h0).contDiffAt, he, sub_self] at hh
    have hz : p n (fun _ => 1) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℝ] at hh
      exact (smul_eq_zero.mp hh).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)
    have hw : (fun i => w i • (1 : ℝ)) = w := by funext i; simp
    rw [← hw, (p n).map_smul_univ, hz, smul_zero]
    rfl
  have hgerm : b =ᶠ[𝓝 0] 0 :=
    (show HasFPowerSeriesAt b 0 0 from by rw [← hp0]; exact ⟨r, hpr⟩).eventually_eq_zero
  intro t ht
  exact sub_eq_zero.mp (hb.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn h0 hgerm ht)

omit [CompleteSpace E] [CompleteSpace F] [Fintype I] [DecidableEq I] in
private theorem jet_replicate_succ (v : Option I → E) (n : ℕ) (f : E → F) :
    jet v (List.replicate (n + 1) none) f = d (v none) (jet v (List.replicate n none) f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, jet, ih, List.replicate_succ, jet]

omit [CompleteSpace E] [Fintype I] [DecidableEq I] in
private theorem line_jet (v : Option I → E) (x₀ : E) {s : Set ℝ} (hs : IsOpen s)
    {f : E → F} (hf : ∀ t ∈ s, AnalyticAt ℝ f (x₀ + t • v none)) (n : ℕ)
    (t : ℝ) (ht : t ∈ s) :
    iteratedDeriv n (fun t => f (x₀ + t • v none)) t =
      jet v (List.replicate n none) f (x₀ + t • v none) := by
  let l (t : ℝ) := x₀ + t • v none
  have hL (t : ℝ) : HasDerivAt l (v none) t := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const (v none)).const_add x₀)
  have hj (n : ℕ) {y : E} {g : E → F} (ha : AnalyticAt ℝ g y) :
      AnalyticAt ℝ (jet v (List.replicate n none) g) y := by
    induction n with
    | zero => exact ha
    | succ n ih => rw [jet_replicate_succ]; exact analytic_d ih _
  induction n generalizing t with
  | zero => simp [jet]
  | succ n ih =>
    change iteratedDeriv (n + 1) (f ∘ l) t = _
    rw [iteratedDeriv_succ, jet_replicate_succ]
    have he : iteratedDeriv n (f ∘ l) =ᶠ[𝓝 t]
        fun z => jet v (List.replicate n none) f (l z) :=
      (show ∀ᶠ z in 𝓝 t, z ∈ s from hs.mem_nhds ht).mono fun z hz => ih z hz
    rw [he.deriv_eq]
    exact ((hj n (hf t ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hL t)).deriv

/-- Two analytic solutions of the same solved Cauchy system coincide
along every open interval of a normal line contained in their common
domain and meeting the initial hypersurface. -/
theorem unique_on_line (v : Option I → E) (q : E →L[ℝ] ℝ)
    (hv : ∀ a, q (v (some a)) = 0) (R : E × F × (I → F) → F)
    {O : Set E} (hO : IsOpen O) {U V : E → F} (hU : AnalyticOnNhd ℝ U O)
    (hV : AnalyticOnNhd ℝ V O) (hR : ∀ x ∈ O, q x = 0 → AnalyticAt ℝ R (input v U x))
    (hi : ∀ x ∈ O, q x = 0 → U x = V x)
    (heU : EqOn (d (v none) U) (R ∘ input v U) O)
    (heV : EqOn (d (v none) V) (R ∘ input v V) O)
    {x₀ : E} (hq : q x₀ = 0) {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (h0 : (0 : ℝ) ∈ s) (hline : ∀ t ∈ s, x₀ + t • v none ∈ O) {t : ℝ} (ht : t ∈ s) :
    U (x₀ + t • v none) = V (x₀ + t • v none) := by
  have hx : x₀ ∈ O := by simpa using hline 0 h0
  have hjet := match_jets v R (hU x₀ hx) (hV x₀ hx) (hR x₀ hx hq) ⊤
    (fun w hw _ => tangential_jets_on_slice v q hv hO hU hV hi hx hq w hw)
    (fun w _ => (congr_jet v w ((show ∀ᶠ y in 𝓝 x₀, y ∈ O from hO.mem_nhds hx).mono
      fun y hy => heU hy)).self_of_nhds)
    (fun w _ => (congr_jet v w ((show ∀ᶠ y in 𝓝 x₀, y ∈ O from hO.mem_nhds hx).mono
      fun y hy => heV hy)).self_of_nhds)
  let l (s : ℝ) := x₀ + s • v none
  have hl (s : ℝ) : AnalyticAt ℝ l s :=
    analyticAt_const.add (((ContinuousLinearMap.id ℝ ℝ).smulRight (v none)).analyticAt s)
  have hu : AnalyticOnNhd ℝ (U ∘ l) s := fun t ht => AnalyticAt.comp (f := l) (hU _ (hline t ht)) (hl t)
  have hh : AnalyticOnNhd ℝ (V ∘ l) s := fun t ht => AnalyticAt.comp (f := l) (hV _ (hline t ht)) (hl t)
  apply analytic_eq_on_interval hconn h0 hu hh _ ht
  intro n
  change iteratedDeriv n (fun t => U (x₀ + t • v none)) 0 =
    iteratedDeriv n (fun t => V (x₀ + t • v none)) 0
  rw [line_jet v x₀ hs (fun t ht => hU _ (hline t ht)) n 0 h0,
    line_jet v x₀ hs (fun t ht => hV _ (hline t ht)) n 0 h0]
  simpa using hjet (List.replicate n none) le_top

end KKM.AnalyticCauchyMatching
