import SprayFlatContactSelection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Set
open scoped Topology ContDiff

namespace KKM.SprayContactBranchSmooth

noncomputable section

/-- Smoothness and derivative of a continuous selected zero branch. -/
theorem smooth_zero_branch {F : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {s : ℝ}
    (hF : ContDiffAt ℝ ∞ F (s,b s)) (hb : ContinuousAt b s)
    (hz : ∀ᶠ t in 𝓝 s, F (t,b t) = 0)
    (hu : fderiv ℝ F (s,b s) (0,1) ≠ 0) :
    ContDiffAt ℝ ∞ b s ∧
      HasDerivAt b (-(fderiv ℝ F (s,b s) (1,0)) /
        fderiv ℝ F (s,b s) (0,1)) s := by
  let p := (s,b s)
  let L := fderiv ℝ F p
  let a := L (1,0)
  let c := L (0,1)
  have hc : c ≠ 0 := hu
  have hL (q : ℝ × ℝ) : L q = a*q.1+c*q.2 := by
    have he : q.1 • ((1,0) : ℝ × ℝ)+q.2 • (0,1) = q := by ext <;> simp
    calc
      _ = L (q.1 • (1,0)+q.2 • (0,1)) := congrArg L he.symm
      _ = _ := by simp only [a,c,map_add,map_smul,smul_eq_mul]; ring
  let f := fun q : ℝ × ℝ => (q.1,F q)
  have hf : ContDiffAt ℝ ∞ f p := contDiffAt_fst.prodMk hF
  have hfa : HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod L) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      (hF.differentiableAt (by simp)).hasFDerivAt
  have hbij : Function.Bijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod L) := by
    constructor
    · intro u v h
      change (u.1,L u) = (v.1,L v) at h
      have h₁ : u.1 = v.1 := (Prod.mk.inj h).1
      have h₂ : L u = L v := (Prod.mk.inj h).2
      rw [hL,hL,h₁] at h₂
      have : c*u.2 = c*v.2 := add_left_cancel h₂
      exact Prod.ext h₁ (mul_left_cancel₀ hc this)
    · intro q
      refine ⟨(q.1,(q.2-a*q.1)/c),Prod.ext rfl ?_⟩
      change L (q.1,(q.2-a*q.1)/c) = q.2
      rw [hL]
      field_simp [hc]
  let D := (LinearEquiv.ofBijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod L).toLinearMap
    hbij).toContinuousLinearEquiv
  have hD : HasFDerivAt f (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := hfa
  let e := hf.toPartialHomeomorph f hD (by simp)
  have hp : p ∈ e.source := hf.mem_toPartialHomeomorph_source hD (by simp)
  have hi : ContDiffAt ℝ ∞ e.symm (f p) := hf.to_localInverse hD (by simp)
  have hp0 : F p = 0 := hz.self_of_nhds
  have heq : f p = (s,0) := Prod.ext rfl hp0
  rw [heq] at hi
  have hi' : ContDiffAt ℝ ∞ (fun t : ℝ => (e.symm (t,0)).2) s :=
    contDiffAt_snd.comp s (hi.comp s (contDiffAt_id.prodMk contDiffAt_const))
  have ht : Tendsto (fun t => (t,b t)) (𝓝 s) (𝓝 p) :=
    continuousAt_id.prodMk hb
  have hevent : b =ᶠ[𝓝 s] (fun t => (e.symm (t,0)).2) := by
    filter_upwards [ht.eventually (e.open_source.mem_nhds hp),hz] with t ht hz
    have H := e.left_inv ht
    change e.symm (t,F (t,b t)) = (t,b t) at H
    rw [hz] at H
    exact (congrArg Prod.snd H).symm
  have hbsm : ContDiffAt ℝ ∞ b s := hi'.congr_of_eventuallyEq hevent
  refine ⟨hbsm,?_⟩
  have hd := (hbsm.differentiableAt (by simp)).hasDerivAt
  have H : HasDerivAt (fun t => F (t,b t)) (L (1,deriv b s)) s :=
    (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk hd)
  have H0 : L (1,deriv b s) = 0 :=
    H.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (hz.mono fun _ h => h))
  rw [hL] at H0
  change a*1+c*deriv b s = 0 at H0
  have he : deriv b s = -a / c := by
    apply (eq_div_iff hc).2
    rw [mul_comm (deriv b s) c]
    linarith only [H0]
  simpa only [he] using hd

/-- The derivative in the partner coordinate, used in the contact equation. -/
def contactPartialU (K : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ K z (0,1)

theorem contactPartialU_smooth {K : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (h : ContDiffAt ℝ ∞ K z) : ContDiffAt ℝ ∞ (contactPartialU K) z :=
  (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).contDiff.contDiffAt.comp z
    (h.fderiv_right (by simp))

/-- A selected stationary branch is smooth and regular where the two
coordinate derivatives of the stationary equation are nonzero. -/
theorem selected_contact_smooth {K : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hb : ContinuousOn b S)
    (hK : ∀ s ∈ S, ContDiffAt ℝ ∞ K (s,b s))
    (hz : ∀ s ∈ S, contactPartialU K (s,b s) = 0)
    (ht : ∀ s ∈ S, fderiv ℝ (contactPartialU K) (s,b s) (1,0) ≠ 0)
    (hu : ∀ s ∈ S, fderiv ℝ (contactPartialU K) (s,b s) (0,1) ≠ 0) :
    ∀ s ∈ S, ContDiffAt ℝ ∞ b s ∧
      HasDerivAt b (-(fderiv ℝ (contactPartialU K) (s,b s) (1,0)) /
        fderiv ℝ (contactPartialU K) (s,b s) (0,1)) s ∧ deriv b s ≠ 0 := by
  intro s hs
  have H := smooth_zero_branch (contactPartialU_smooth (hK s hs))
    ((hb s hs).continuousAt (hS.mem_nhds hs))
    (show ∀ᶠ x in 𝓝 s, contactPartialU K (x,b x) = 0 from
      Filter.Eventually.mono (hS.mem_nhds hs) fun x hx => hz x hx) (hu s hs)
  exact ⟨H.1,H.2, H.2.deriv ▸ div_ne_zero (neg_ne_zero.mpr (ht s hs)) (hu s hs)⟩

/-- The stable strict maximum selection has a smooth regular partner on
its open parameter set when the mixed derivative stays nonzero on the
contact strip. The smoothness hypothesis is local to the initial contact. -/
theorem smooth_strict_maximum_branch {K : ℝ × ℝ → ℝ} {l r t u : ℝ}
    (hu : u ∈ Ioo l r)
    (hK : ∀ v ∈ Icc l r, ContDiffAt ℝ 2 K (t,v))
    (hstrict : ∀ v ∈ Icc l r, v ≠ u → K (t,v) < K (t,u))
    (ht : fderiv ℝ (contactPartialU K) (t,u) (1,0) ≠ 0)
    (huu : fderiv ℝ (contactPartialU K) (t,u) (0,1) ≠ 0)
    (hsm : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ K z) :
    ∃ S b, IsOpen S ∧ t ∈ S ∧ InjOn b S ∧ ContinuousOn b S ∧
      ∀ s ∈ S, b s ∈ Ioo l r ∧
        (∀ v ∈ Icc l r, v ≠ b s → K (s,v) < K (s,b s)) ∧
        ContDiffAt ℝ ∞ b s ∧
        HasDerivAt b (-(fderiv ℝ (contactPartialU K) (s,b s) (1,0)) /
          fderiv ℝ (contactPartialU K) (s,b s) (0,1)) s ∧ deriv b s ≠ 0 := by
  obtain ⟨S,b,hS,htS,hinj,hb,hmax⟩ :=
    SprayFlatContactSelection.stable_injective_maximum_branch hu hK hstrict ht huu
  have hbt : b t = u := by
    by_contra hn
    have h₁ := hstrict (b t) (Ioo_subset_Icc_self (hmax t htS).1) hn
    have h₂ := (hmax t htS).2.1 u (Ioo_subset_Icc_self hu) (Ne.symm hn)
    exact (not_lt_of_ge h₁.le) h₂
  have hd : ContinuousAt (fderiv ℝ (contactPartialU K)) (t,u) :=
    ((contactPartialU_smooth hsm.self_of_nhds).fderiv_right
      (m := 0) (by simp)).continuousAt
  have hm : ContinuousAt (fun z => fderiv ℝ (contactPartialU K) z (1,0)) (t,u) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).continuous.continuousAt.comp hd
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ S ∧ ContDiffAt ℝ ∞ K (s,b s) ∧
      fderiv ℝ (contactPartialU K) (s,b s) (1,0) ≠ 0 := by
    have htend : Tendsto (fun s => (s,b s)) (𝓝 t) (𝓝 (t,u)) := by
      rw [← hbt]
      exact continuousAt_id.prodMk ((hb t htS).continuousAt (hS.mem_nhds htS))
    filter_upwards [hS.mem_nhds htS, htend.eventually hsm,
      htend.eventually (hm.tendsto.eventually (isOpen_ne.mem_nhds ht))] with s hs hk hm
    exact ⟨hs,hk,hm⟩
  obtain ⟨J,hJ,hJo,htJ⟩ := _root_.mem_nhds_iff.mp hnear
  have hz (s : ℝ) (hs : s ∈ J) : contactPartialU K (s,b s) = 0 := by
    have hm : IsLocalMax (fun v => K (s,v)) (b s) := by
      filter_upwards [show ∀ᶠ v in 𝓝 (b s), v ∈ Icc l r from
        mem_of_superset (isOpen_Ioo.mem_nhds (hmax s (hJ hs).1).1) Ioo_subset_Icc_self] with v hv
      by_cases he : v = b s
      · simp [he]
      · exact ((hmax s (hJ hs).1).2.1 v hv he).le
    have hd : HasDerivAt (fun v => K (s,v)) (contactPartialU K (s,b s)) (b s) :=
      ((hJ hs).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (b s) ((hasDerivAt_const _ s).prodMk (hasDerivAt_id _))
    exact hm.hasDerivAt_eq_zero hd
  have hu' (s : ℝ) (hs : s ∈ J) :
      fderiv ℝ (contactPartialU K) (s,b s) (0,1) ≠ 0 := (hmax s (hJ hs).1).2.2
  have hbJ : ContinuousOn b J := hb.mono (fun _ hs => (hJ hs).1)
  have H := selected_contact_smooth hJo hbJ
    (fun s hs => (hJ hs).2.1) hz (fun s hs => (hJ hs).2.2) hu'
  refine ⟨J,b,hJo,htJ,hinj.mono (fun _ hs => (hJ hs).1),hbJ,?_⟩
  intro s hs
  exact ⟨(hmax s (hJ hs).1).1,(hmax s (hJ hs).1).2.1,(H s hs).1,(H s hs).2⟩

/-- On a nonempty compact subinterval, a regular smooth branch has a
uniform positive derivative margin. -/
theorem compact_derivative_margin {b : ℝ → ℝ} {S C : Set ℝ}
    (hC : IsCompact C) (hne : C.Nonempty) (hCS : C ⊆ S)
    (hb : ∀ s ∈ S, ContDiffAt ℝ ∞ b s ∧ deriv b s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, δ ≤ |deriv b s| := by
  have hd : ContinuousOn (fun s => |deriv b s|) C := by
    intro s hs
    have hf := (((hb s (hCS hs)).1.fderiv_right (m := 0) (by simp)).continuousAt)
    have hh := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp hf
    have hh' : ContinuousAt (deriv b) s := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, fderiv_deriv] using hh
    exact hh'.abs.continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := hC.exists_isMinOn hne hd
  exact ⟨|deriv b x|,abs_pos.mpr (hb x (hCS hx)).2,fun s hs => hmin hs⟩

/-- A derivative perturbation smaller than the margin preserves regularity. -/
theorem derivative_nonzero_of_margin {a b δ : ℝ}
    (h : δ ≤ |a|) (hδ : 0 < δ) (he : |b-a| < δ) : b ≠ 0 := by
  intro hb
  have _ := hδ
  rw [hb,zero_sub,abs_neg] at he
  exact (not_lt_of_ge h) he

#print axioms compact_derivative_margin
#print axioms derivative_nonzero_of_margin
#print axioms smooth_strict_maximum_branch
#print axioms smooth_zero_branch
#print axioms selected_contact_smooth

end
end KKM.SprayContactBranchSmooth
