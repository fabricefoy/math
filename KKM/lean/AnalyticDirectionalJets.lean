import AnalyticCauchyUniqueness

/-! Equality of mixed analytic derivatives is preserved by the first-order
operations used in the Gaussian Cauchy systems. -/

open Filter Set
open scoped Topology

namespace KKM.AnalyticDirectionalJets

universe u
variable {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {I : Type*}

noncomputable def d (v : E) (f : E → F) (x : E) : F := fderiv ℝ f x v

/-- Derivative directions listed from innermost to outermost. -/
noncomputable def jet (v : I → E) : List I → (E → F) → E → F
  | [], f => f
  | a :: w, f => jet v w (d (v a) f)

theorem analytic_d {x : E} {f : E → F} (hf : AnalyticAt ℝ f x) (v : E) :
    AnalyticAt ℝ (d v f) x :=
  ((ContinuousLinearMap.apply ℝ F v).analyticAt _).comp hf.fderiv

omit [CompleteSpace F] in
theorem congr_jet (v : I → E) (w : List I) {x : E} {f g : E → F} (h : f =ᶠ[𝓝 x] g) :
    jet v w f =ᶠ[𝓝 x] jet v w g := by
  induction w generalizing f g with
  | nil => exact h
  | cons a w ih => exact ih (h.fderiv.mono fun _ hy => congrFun (congrArg DFunLike.coe hy) (v a))

theorem jet_add (v : I → E) (w : List I) {x : E} {f g : E → F}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    jet v w (fun y => f y + g y) x = jet v w f x + jet v w g x := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih =>
    have he : d (v a) (fun y => f y + g y) =ᶠ[𝓝 x] fun y => d (v a) f y + d (v a) g y := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hy hz
      simp [d, fderiv_add hy.differentiableAt hz.differentiableAt]
    simp only [jet]
    rw [(congr_jet v w he).self_of_nhds]
    exact ih (analytic_d hf _) (analytic_d hg _)

/-- Equality on every subword of a given word of derivative directions. -/
def Agree (v : I → E) (w : List I) (x : E) (f g : E → F) : Prop :=
  ∀ z : List I, z.Sublist w → jet v z f x = jet v z g x

omit [CompleteSpace F] in
theorem Agree.mono {v : I → E} {w z : List I} {x : E} {f g : E → F}
    (h : Agree v w x f g) (hz : z.Sublist w) : Agree v z x f g :=
  fun _ hy => h _ (hy.trans hz)

omit [CompleteSpace F] in
theorem Agree.value {v : I → E} {w : List I} {x : E} {f g : E → F}
    (h : Agree v w x f g) : f x = g x := h [] (List.nil_sublist _)

omit [CompleteSpace F] in
theorem Agree.derivative {v : I → E} {a : I} {w : List I} {x : E} {f g : E → F}
    (h : Agree v (a :: w) x f g) : Agree v w x (d (v a) f) (d (v a) g) :=
  fun z hz => h (a :: z) (List.Sublist.cons_cons a hz)

omit [CompleteSpace F] in
theorem Agree.congr {v : I → E} {w : List I} {x : E} {f g f' g' : E → F}
    (h : Agree v w x f g) (hf : f' =ᶠ[𝓝 x] f) (hg : g' =ᶠ[𝓝 x] g) :
    Agree v w x f' g' := fun z hz =>
  (congr_jet v z hf).self_of_nhds.trans ((h z hz).trans (congr_jet v z hg).self_of_nhds.symm)

theorem Agree.add {v : I → E} {w : List I} {x : E} {f g f' g' : E → F}
    (hf : Agree v w x f f') (hg : Agree v w x g g')
    (hfa : AnalyticAt ℝ f x) (hga : AnalyticAt ℝ g x)
    (hfa' : AnalyticAt ℝ f' x) (hga' : AnalyticAt ℝ g' x) :
    Agree v w x (fun y => f y + g y) (fun y => f' y + g' y) := by
  intro z hz
  rw [jet_add v z hfa hga, jet_add v z hfa' hga', hf z hz, hg z hz]

omit [CompleteSpace F] in
private theorem agree_of_value_derivative {v : I → E} {w : List I} {a : I} {x : E}
    {f g : E → F} (hw : Agree v w x f g)
    (hd : Agree v w x (d (v a) f) (d (v a) g)) : Agree v (a :: w) x f g := by
  intro z hz
  cases hz with
  | cons _ hz => exact hw _ hz
  | cons₂ _ hz => exact hd _ hz

omit [CompleteSpace F] [CompleteSpace G] in
private theorem analytic_eval {x : E} {f : E → F →L[ℝ] G} {g : E → F}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y (g y)) x := by
  let B : (F →L[ℝ] G) × F → G := fun z => z.1 z.2
  have hB : AnalyticAt ℝ B ((fun y => (f y, g y)) x) :=
    ((ContinuousLinearMap.apply ℝ G : F →L[ℝ] (F →L[ℝ] G) →L[ℝ] G).flip).analyticAt_bilinear _
  exact AnalyticAt.comp (f := fun y : E => (f y, g y)) (g := B) hB (hf.prod hg)

private theorem d_clm_apply_eventually {x : E} (v : E) {f : E → F →L[ℝ] G} {g : E → F}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    d v (fun y => f y (g y)) =ᶠ[𝓝 x] fun y => d v f y (g y) + f y (d v g y) := by
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hy hz
  simp only [d, (hy.differentiableAt.hasFDerivAt.clm_apply hz.differentiableAt.hasFDerivAt).fderiv]
  simp [add_comm]

theorem Agree.clm_apply {v : I → E} {w : List I} {x : E}
    {f f' : E → F →L[ℝ] G} {g g' : E → F}
    (hf : Agree v w x f f') (hg : Agree v w x g g')
    (ha : AnalyticAt ℝ f x) (hb : AnalyticAt ℝ g x)
    (ha' : AnalyticAt ℝ f' x) (hb' : AnalyticAt ℝ g' x) :
    Agree v w x (fun y => f y (g y)) (fun y => f' y (g' y)) := by
  induction w generalizing f f' g g' with
  | nil =>
    intro z hz
    have hz' : z = [] := List.sublist_nil.mp hz
    subst z
    exact congrArg₂ (fun (L : F →L[ℝ] G) y => L y) hf.value hg.value
  | cons a w ih =>
    have hsub := List.Sublist.cons a (List.Sublist.refl w)
    apply agree_of_value_derivative (ih (hf.mono hsub) (hg.mono hsub) ha hb ha' hb')
    apply Agree.congr _ (d_clm_apply_eventually (v a) ha hb) (d_clm_apply_eventually (v a) ha' hb')
    exact (ih hf.derivative (hg.mono hsub) (analytic_d ha _) hb (analytic_d ha' _) hb').add
      (ih (hf.mono hsub) hg.derivative ha (analytic_d hb _) ha' (analytic_d hb' _))
      (analytic_eval (analytic_d ha _) hb) (analytic_eval ha (analytic_d hb _))
      (analytic_eval (analytic_d ha' _) hb') (analytic_eval ha' (analytic_d hb' _))

private theorem d_comp_eventually (v : E) {x : E} {A : F → G} {f : E → F}
    (hf : AnalyticAt ℝ f x) (hA : AnalyticAt ℝ A (f x)) :
    d v (A ∘ f) =ᶠ[𝓝 x] fun y => fderiv ℝ A (f y) (d v f y) := by
  filter_upwards [hf.eventually_analyticAt, hf.continuousAt.tendsto.eventually hA.eventually_analyticAt]
    with y hy hAy
  exact congrFun (congrArg DFunLike.coe (hAy.differentiableAt.hasFDerivAt.comp y
    hy.differentiableAt.hasFDerivAt).fderiv) v

theorem Agree.comp {v : I → E} (w : List I) {x : E} {f g : E → F}
    (h : Agree v w x f g) (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {A : F → G},
      AnalyticAt ℝ A (f x) → Agree v w x (A ∘ f) (A ∘ g) := by
  induction w with
  | nil =>
    intro G _ _ _ A hA z hz
    have hz' : z = [] := List.sublist_nil.mp hz
    subst z
    exact congrArg A h.value
  | cons a w ih =>
    intro G _ _ _ A hA
    have hAg : AnalyticAt ℝ A (g x) := h.value ▸ hA
    have hs := h.mono (List.Sublist.cons a (List.Sublist.refl w))
    apply agree_of_value_derivative (ih hs hA)
    exact ((ih hs hA.fderiv).clm_apply h.derivative (hA.fderiv.comp hf) (analytic_d hf _)
      (hAg.fderiv.comp hg) (analytic_d hg _)).congr
      (d_comp_eventually (v a) hf hA) (d_comp_eventually (v a) hg hAg)

omit [CompleteSpace G] in
/-- A continuous linear map commutes with every derivative in a word. -/
theorem jet_clm (v : I → E) (w : List I) (A : F →L[ℝ] G) {x : E} {f : E → F}
    (hf : AnalyticAt ℝ f x) : jet v w (A ∘ f) x = A (jet v w f x) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    have he : d (v a) (A ∘ f) =ᶠ[𝓝 x] A ∘ d (v a) f := by
      filter_upwards [hf.eventually_analyticAt] with y hy
      simp only [d, Function.comp_apply, (A.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
    simp only [jet]
    rw [(congr_jet v w he).self_of_nhds]
    exact ih (analytic_d hf _)

theorem Agree.prod {v : I → E} {w : List I} {x : E} {f f' : E → F} {g g' : E → G}
    (hf : Agree v w x f f') (hg : Agree v w x g g')
    (ha : AnalyticAt ℝ f x) (ha' : AnalyticAt ℝ f' x)
    (hb : AnalyticAt ℝ g x) (hb' : AnalyticAt ℝ g' x) :
    Agree v w x (fun y => (f y, g y)) (fun y => (f' y, g' y)) := by
  intro z hz
  apply Prod.ext
  · exact (jet_clm v z (ContinuousLinearMap.fst ℝ F G) (ha.prod hb)).symm.trans
      ((hf z hz).trans (jet_clm v z (ContinuousLinearMap.fst ℝ F G) (ha'.prod hb')))
  · exact (jet_clm v z (ContinuousLinearMap.snd ℝ F G) (ha.prod hb)).symm.trans
      ((hg z hz).trans (jet_clm v z (ContinuousLinearMap.snd ℝ F G) (ha'.prod hb')))

theorem Agree.pi {κ : Type u} [Fintype κ] {v : I → E} {w : List I} {x : E}
    {f g : E → κ → F} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (he : ∀ i, Agree v w x (fun y => f y i) (fun y => g y i)) :
    Agree v w x f g := by
  intro z hz
  funext i
  exact (jet_clm v z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => F) i) hf).symm.trans
    ((he i z hz).trans (jet_clm v z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => F) i) hg))

theorem jet_permutation (v : I → E) {w z : List I} (p : w.Perm z)
    {x : E} {f : E → F} (hf : AnalyticAt ℝ f x) : jet v w f x = jet v z f x := by
  induction p generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih (analytic_d hf _)
  | swap a b w =>
    have he : d (v b) (d (v a) f) =ᶠ[𝓝 x] d (v a) (d (v b) f) := by
      filter_upwards [hf.eventually_analyticAt] with y hy
      have hsym := hy.contDiffAt (n := (2 : WithTop ℕ∞))
      change fderiv ℝ (fun z => fderiv ℝ f z (v a)) y (v b) =
        fderiv ℝ (fun z => fderiv ℝ f z (v b)) y (v a)
      have hclm (c : I) := ((ContinuousLinearMap.apply ℝ F (v c)).hasFDerivAt.comp y
        ((hy.fderiv).differentiableAt.hasFDerivAt)).fderiv
      change fderiv ℝ (((ContinuousLinearMap.apply ℝ F (v a))) ∘ fderiv ℝ f) y (v b) =
        fderiv ℝ (((ContinuousLinearMap.apply ℝ F (v b))) ∘ fderiv ℝ f) y (v a)
      rw [hclm a, hclm b]
      exact (hsym.isSymmSndFDerivAt (by simp)).eq _ _
    exact (congr_jet v w he).self_of_nhds.symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

omit [CompleteSpace F] in
theorem jet_map {J : Type*} (v : I → E) (a : J → I) (w : List J) (f : E → F) :
    jet v (w.map a) f = jet (v ∘ a) w f := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih => exact ih (d (v (a b)) f)

omit [CompleteSpace F] in
/-- Mixed derivatives under an affine slice have precisely the lifted
directions. -/
theorem jet_affine (v : I → E) (w : I → F) (L : E →L[ℝ] F) (c : F)
    (hv : ∀ i, L (v i) = w i) (z : List I) {x : E} {f : F → G}
    (hf : AnalyticAt ℝ f (L x + c)) :
    jet v z (fun y => f (L y + c)) x = jet w z f (L x + c) := by
  let l (y : E) := L y + c
  induction z generalizing f with
  | nil => rfl
  | cons a z ih =>
    have hl (y : E) : HasFDerivAt l L y := L.hasFDerivAt.add_const _
    have h : d (v a) (f ∘ l) =ᶠ[𝓝 x] (d (w a) f) ∘ l := by
      filter_upwards [(hl x).continuousAt.tendsto.eventually hf.eventually_analyticAt] with y hy
      simp only [d, Function.comp_apply, (hy.differentiableAt.hasFDerivAt.comp y (hl y)).fderiv,
        ContinuousLinearMap.comp_apply, hv]
    change jet v z (d (v a) (f ∘ l)) x = _
    rw [(congr_jet v z h).self_of_nhds]
    exact ih (analytic_d hf _)

omit [CompleteSpace F] in
theorem jet_zero (v : I → E) (w : List I) (x : E) :
    jet v w (fun _ => (0 : F)) x = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change jet v w (d (v a) (fun _ => (0 : F))) x = 0
    rw [show d (v a) (fun _ => (0 : F)) = 0 from funext fun y => by simp [d]]
    exact ih

end KKM.AnalyticDirectionalJets
