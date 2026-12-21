import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Filter
open scoped Topology

section
variable {P X Y : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private noncomputable def triangularEquiv (D : P × X →L[ℝ] Y)
    (e : X ≃L[ℝ] Y) (he : ∀ x, D (0, x) = e x) :
    (P × X) ≃L[ℝ] (P × Y) := by
  let L : P × X →L[ℝ] P × Y := (ContinuousLinearMap.fst ℝ P X).prod D
  have hi : Function.Injective L := by
    intro a b hab
    have hp : a.1 = b.1 := congrArg (fun z : P × Y => z.1) hab
    have hd : D a = D b := congrArg (fun z : P × Y => z.2) hab
    have hz : D (0, a.2 - b.2) = 0 := by
      have : (0, a.2 - b.2) = a - b := by ext <;> simp [hp]
      rw [this, map_sub, hd, sub_self]
    have hx : a.2 = b.2 := sub_eq_zero.mp (e.injective (by simpa [he] using hz))
    exact Prod.ext hp hx
  have hs : Function.Surjective L := by
    rintro ⟨p, y⟩
    refine ⟨(p, e.symm (y - D (p, 0))), ?_⟩
    have : (p, e.symm (y - D (p, 0))) =
        (p, 0) + (0, e.symm (y - D (p, 0))) := by simp
    apply Prod.ext
    · rfl
    · change D (p, _) = y
      rw [this, map_add, he, e.apply_symm_apply]
      abel
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)

theorem analytic_branch {F : P × X → Y} {u : P → X} {p : P}
    (hF : AnalyticAt ℝ F (p, u p)) (hu : ContinuousAt u p)
    (e : X ≃L[ℝ] Y) (he : ∀ x, (fderiv ℝ F (p, u p)) (0, x) = e x)
    (hc : ∀ᶠ t in 𝓝 p, F (t, u t) = F (p, u p)) :
    AnalyticAt ℝ u p := by
  let G : P × X → P × Y := fun z => (z.1, F z)
  let i := triangularEquiv (fderiv ℝ F (p, u p)) e he
  have hG : AnalyticAt ℝ G (p, u p) := analyticAt_fst.prod hF
  have hd : HasFDerivAt G (i : (P × X) →L[ℝ] (P × Y)) (p, u p) := by
    exact ((ContinuousLinearMap.fst ℝ P X).hasFDerivAt.prodMk
      hF.differentiableAt.hasFDerivAt)
  have hs := hG.hasStrictFDerivAt
  rw [hd.fderiv] at hs
  let H := hs.toPartialHomeomorph G
  have hsrc : (p, u p) ∈ H.source := hs.mem_toPartialHomeomorph_source
  have hco : (H : P × X → P × Y) = G := hs.toPartialHomeomorph_coe
  have ha : AnalyticAt ℝ H.symm (G (p, u p)) := by
    rw [← hco]
    apply H.analyticAt_symm' hsrc
    · simpa [hco] using hG
    · simpa [hco] using hd.fderiv
  have ht : AnalyticAt ℝ (fun t : P => (t, F (p, u p))) p :=
    analyticAt_id.prod analyticAt_const
  change AnalyticAt ℝ H.symm (p, F (p, u p)) at ha
  have hcomp : AnalyticAt ℝ (fun t => H.symm (t, F (p, u p))) p := ha.comp (f := fun t : P => (t, F (p, u p))) ht
  have hnear : ∀ᶠ t in 𝓝 p, (t, u t) ∈ H.source :=
    (continuousAt_id.prodMk hu).eventually (H.open_source.mem_nhds hsrc)
  have heq : (fun t => (H.symm (t, F (p, u p))).2) =ᶠ[𝓝 p] u := by
    filter_upwards [hnear, hc] with t ht' hc'
    have hh := H.left_inv ht'
    rw [hco] at hh
    simpa [G, hc'] using congrArg Prod.snd hh
  exact (analyticAt_snd.comp hcomp).congr heq


theorem analytic_branch_evaluation {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : P × X → Y} {u : P → X} {p : P} {ev : P × X → Z}
    (hF : AnalyticAt ℝ F (p, u p)) (hu : ContinuousAt u p)
    (e : X ≃L[ℝ] Y) (he : ∀ x, (fderiv ℝ F (p, u p)) (0, x) = e x)
    (hc : ∀ᶠ t in 𝓝 p, F (t, u t) = F (p, u p))
    (hev : AnalyticAt ℝ ev (p, u p)) :
    AnalyticAt ℝ (fun t => ev (t, u t)) p := by
  have h := analytic_branch hF hu e he hc
  exact hev.comp (f := fun t => (t, u t)) (analyticAt_id.prod h)


theorem analytic_translated_evaluation {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : P × X → Y} {u : P → X} {p : P}
    {shift : P → V} {ev : X × V → Z} {x : V}
    (hF : AnalyticAt ℝ F (p, u p)) (hu : ContinuousAt u p)
    (e : X ≃L[ℝ] Y) (he : ∀ v, (fderiv ℝ F (p, u p)) (0, v) = e v)
    (hc : ∀ᶠ t in 𝓝 p, F (t, u t) = F (p, u p))
    (hs : AnalyticAt ℝ shift p) (hv : AnalyticAt ℝ ev (u p, x + shift p)) :
    AnalyticAt ℝ (fun t => ev (u t, x + shift t)) p := by
  have h := analytic_branch hF hu e he hc
  exact hv.comp (f := fun t => (u t, x + shift t))
    (h.prod (analyticAt_const.add hs))


theorem analytic_branch_rhs {F : P × X → Y} {u : P → X} {p : P}
    {r : P → Y} (hF : AnalyticAt ℝ F (p, u p))
    (hr : AnalyticAt ℝ r p) (hu : ContinuousAt u p)
    (e : X ≃L[ℝ] Y) (he : ∀ x, (fderiv ℝ F (p, u p)) (0, x) = e x)
    (hc : ∀ᶠ t in 𝓝 p, F (t, u t) = r t) :
    AnalyticAt ℝ u p := by
  let K : P × X → Y := fun z => F z - r z.1
  have hr' : AnalyticAt ℝ (fun z : P × X => r z.1) (p, u p) :=
    hr.comp analyticAt_fst
  have hk : AnalyticAt ℝ K (p, u p) := hF.sub hr'
  have hd : ∀ x, (fderiv ℝ K (p, u p)) (0, x) = e x := by
    intro x
    have h := hr.differentiableAt.hasFDerivAt.comp (p, u p)
      (ContinuousLinearMap.fst ℝ P X).hasFDerivAt
    have h' : HasFDerivAt K _ (p, u p) := hF.differentiableAt.hasFDerivAt.sub h
    rw [h'.fderiv]
    simpa using he x
  apply analytic_branch hk hu e hd
  filter_upwards [hc] with t ht
  have hp : F (p, u p) = r p := hc.self_of_nhds
  simp [K, ht, hp]


theorem analytic_local_inverse {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → E} {a : E} (hg : AnalyticAt ℝ g a)
    (i : E ≃L[ℝ] E) (hi : fderiv ℝ g a = i) :
    ∃ H : PartialHomeomorph E E, (H : E → E) = g ∧ a ∈ H.source ∧
      AnalyticAt ℝ H.symm (g a) := by
  have hs := hg.hasStrictFDerivAt
  rw [hi] at hs
  let H := hs.toPartialHomeomorph g
  have hc : (H : E → E) = g := hs.toPartialHomeomorph_coe
  have ha : a ∈ H.source := hs.mem_toPartialHomeomorph_source
  refine ⟨H, hc, ha, ?_⟩
  rw [← hc]
  apply H.analyticAt_symm' ha
  · simpa [hc] using hg
  · simpa [hc] using hi

end

#print axioms analytic_local_inverse
#print axioms analytic_branch_rhs
#print axioms analytic_translated_evaluation
#print axioms analytic_branch_evaluation
#print axioms analytic_branch
