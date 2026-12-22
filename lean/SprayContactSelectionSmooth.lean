import SprayContactBranchSmooth

open Filter Set
open scoped Topology ContDiff
open KKM.SprayContactBranchSmooth KKM.SprayFlatContactSelection

namespace KKM.SprayContactSelectionSmooth

noncomputable section

abbrev kernel (p q : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun z => PlanarContactSelection.reciprocalKernel q p (deriv p) z.1 z.2

theorem kernel_smooth {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) {z : ℝ × ℝ} (hz : 1-z.1*z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (kernel p q) z := by
  have hd : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.mp hp).2
  unfold kernel PlanarContactSelection.reciprocalKernel
  exact (((hq.contDiffAt.comp z contDiffAt_snd).sub
    ((hp.contDiffAt.comp z contDiffAt_fst).mul (contDiffAt_snd.pow 2))).sub
    ((((hd.contDiffAt.comp z contDiffAt_fst).mul contDiffAt_snd).mul
      (contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_snd))))).div
      ((contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_snd)).pow 2) (pow_ne_zero _ hz)

theorem kernel_eventually_smooth {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) {z : ℝ × ℝ} (hz : 1-z.1*z.2 ≠ 0) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (kernel p q) w :=
  ((show Continuous (fun w : ℝ × ℝ => 1-w.1*w.2) by fun_prop).continuousAt.tendsto.eventually
    (isOpen_ne.mem_nhds hz)).mono fun _ h => kernel_smooth hp hq h

/-- The mixed derivative at a stationary reciprocal kernel. -/
theorem kernel_mixed_ne {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) {t u : ℝ} (hd : 1-t*u ≠ 0)
    (he : IsLocalMin (fun v => kernel p q (t,v)) u ∨
          IsLocalMax (fun v => kernel p q (t,v)) u)
    (hg : 2*kernel p q (t,u)-deriv (deriv p) t ≠ 0) :
    fderiv ℝ (contactPartialU (kernel p q)) (t,u) (1,0) ≠ 0 := by
  have hK : ContDiffAt ℝ 2 (kernel p q) (t,u) :=
    (kernel_smooth hp hq hd).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdv : HasDerivAt (fun v => kernel p q (t,v))
      (contactPartialU (kernel p q) (t,u)) u :=
    (hK.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const _ t).prodMk (hasDerivAt_id _))
  have hz : contactPartialU (kernel p q) (t,u) = 0 :=
    he.elim (fun h => h.hasDerivAt_eq_zero hdv) (fun h => h.hasDerivAt_eq_zero hdv)
  have hc : HasDerivAt (fun v => kernel p q (t,v)) 0 u := hz ▸ hdv
  have H := reciprocalStationary_mixed (hp.differentiable (by simp))
    ((contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp)) hd hK hc
  change fderiv ℝ (contactPartialU (kernel p q)) (t,u) (1,0) = _ at H
  rw [H]
  exact div_ne_zero hg (pow_ne_zero _ hd)

private theorem neg_partial (K : ℝ × ℝ → ℝ) :
    contactPartialU (fun z => -K z) = fun z => -contactPartialU K z := by
  funext z
  simp [contactPartialU, fderiv_neg]

private theorem neg_partial_deriv (K : ℝ × ℝ → ℝ) (z e : ℝ × ℝ) :
    fderiv ℝ (contactPartialU (fun w => -K w)) z e =
      -fderiv ℝ (contactPartialU K) z e := by
  simp only [neg_partial]
  rw [fderiv_neg]
  rfl

/-- Smooth partners for the two extrema selected in the reciprocal window. -/
theorem smooth_reciprocal_window {p q : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hDen : ∀ t ∈ Icc (-δ) δ, ∀ u ∈ Icc (-R) R, 1-t*u ≠ 0)
    {lo hi : ℝ} (hlo : lo ∈ Ioo (-R) R) (hhi : hi ∈ Ioo (-R) R)
    (hGap : ∀ t ∈ Icc (-δ) δ,
      kernel p q (t,lo) < deriv (deriv p) t/2 ∧
      deriv (deriv p) t/2 < kernel p q (t,hi) ∧
      (∀ u : ℝ, R ≤ |u| → 1-t*u ≠ 0 →
        kernel p q (t,lo) < kernel p q (t,u) ∧
        kernel p q (t,u) < kernel p q (t,hi))) :
    ∃ t ∈ Ioo (-δ) δ, ∃ u ∈ Ioo (-R) R, ∃ v ∈ Ioo (-R) R,
      ∃ S b c, IsOpen S ∧ t ∈ S ∧ b t = u ∧ c t = v ∧
        InjOn b S ∧ InjOn c S ∧ b t ≠ c t ∧
        ∀ s ∈ S, b s ∈ Ioo (-R) R ∧ c s ∈ Ioo (-R) R ∧
          (∀ w ∈ Icc (-R) R, w ≠ b s → kernel p q (s,b s) < kernel p q (s,w)) ∧
          (∀ w ∈ Icc (-R) R, w ≠ c s → kernel p q (s,w) < kernel p q (s,c s)) ∧
          ContDiffAt ℝ ∞ b s ∧ ContDiffAt ℝ ∞ c s ∧ deriv b s ≠ 0 ∧ deriv c s ≠ 0 ∧
          HasDerivAt b (-(fderiv ℝ (contactPartialU (kernel p q)) (s,b s) (1,0)) /
            fderiv ℝ (contactPartialU (kernel p q)) (s,b s) (0,1)) s ∧
          HasDerivAt c (-(fderiv ℝ (contactPartialU (kernel p q)) (s,c s) (1,0)) /
            fderiv ℝ (contactPartialU (kernel p q)) (s,c s) (0,1)) s := by
  have hp3 : ContDiff ℝ 3 p := hp.of_le (WithTop.coe_le_coe.mpr le_top)
  have hq2 : ContDiff ℝ 2 q := hq.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨t,ht,u,hu,v,hv,hmin,hmax,hdu,hdv,hgu,hgv⟩ :=
    two_regular_reciprocal_extrema hp3 hq2 hR hδ hDen hlo hhi hGap
  have htc := Ioo_subset_Icc_self ht
  have hlocal (w : ℝ) (hw : w ∈ Ioo (-R) R) :
      ∀ᶠ x in 𝓝 w, x ∈ Icc (-R) R :=
    mem_of_superset (isOpen_Ioo.mem_nhds hw) Ioo_subset_Icc_self
  have hmin' : IsLocalMin (fun w => kernel p q (t,w)) u := by
    filter_upwards [hlocal u hu] with w hw
    by_cases he : w = u
    · simp [he]
    · exact (hmin w hw he).le
  have hmax' : IsLocalMax (fun w => kernel p q (t,w)) v := by
    filter_upwards [hlocal v hv] with w hw
    by_cases he : w = v
    · simp [he]
    · exact (hmax w hw he).le
  have hmu := kernel_mixed_ne hp hq (hDen t htc u (Ioo_subset_Icc_self hu))
    (Or.inl hmin') (show 2*kernel p q (t,u)-deriv (deriv p) t ≠ 0 by
      change kernel p q (t,u) < _ at hgu
      linarith)
  have hmv := kernel_mixed_ne hp hq (hDen t htc v (Ioo_subset_Icc_self hv))
    (Or.inr hmax') (show 2*kernel p q (t,v)-deriv (deriv p) t ≠ 0 by
      change _ < kernel p q (t,v) at hgv
      linarith)
  have hk (w : ℝ) (hw : w ∈ Icc (-R) R) : ContDiffAt ℝ 2 (kernel p q) (t,w) :=
    (kernel_smooth hp hq (hDen t htc w hw)).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨S₀,b,hS₀,ht₀,hi₀,hb₀,hb⟩ := smooth_strict_maximum_branch (K := fun z => -kernel p q z)
    hu (fun w hw => (hk w hw).neg) (fun w hw hn => neg_lt_neg (hmin w hw hn))
    (by rw [neg_partial_deriv]; exact neg_ne_zero.mpr hmu)
    (by rw [neg_partial_deriv]; exact neg_ne_zero.mpr hdu)
    ((kernel_eventually_smooth hp hq (hDen t htc u (Ioo_subset_Icc_self hu))).mono
      fun _ h => h.neg)
  obtain ⟨S₁,c,hS₁,ht₁,hi₁,hc₁,hc⟩ := smooth_strict_maximum_branch
    hv hk hmax hmv hdv (kernel_eventually_smooth hp hq (hDen t htc v (Ioo_subset_Icc_self hv)))
  have hbt : b t = u := by
    by_contra hn
    have H := (hb t ht₀).2.1 u (Ioo_subset_Icc_self hu) (Ne.symm hn)
    have H' := hmin (b t) (Ioo_subset_Icc_self (hb t ht₀).1) hn
    linarith
  have hct : c t = v := by
    by_contra hn
    have H := (hc t ht₁).2.1 v (Ioo_subset_Icc_self hv) (Ne.symm hn)
    have H' := hmax (c t) (Ioo_subset_Icc_self (hc t ht₁).1) hn
    linarith
  have huv : u ≠ v := by
    intro he
    have heq : kernel p q (t,u) = kernel p q (t,v) := congrArg (fun w => kernel p q (t,w)) he
    change kernel p q (t,u) < _ at hgu
    change _ < kernel p q (t,v) at hgv
    linarith only [hgu,hgv,heq]
  refine ⟨t,ht,u,hu,v,hv,S₀ ∩ S₁,b,c,hS₀.inter hS₁,⟨ht₀,ht₁⟩,hbt,hct,
    hi₀.mono inter_subset_left,hi₁.mono inter_subset_right,by simpa [hbt,hct] using huv,?_⟩
  intro s hs
  obtain ⟨hb₁,hb₂,hb₃,hb₄,hb₅⟩ := hb s hs.1
  obtain ⟨hc₁',hc₂,hc₃,hc₄,hc₅⟩ := hc s hs.2
  refine ⟨hb₁,hc₁',fun w hw hn => neg_lt_neg_iff.mp (hb₂ w hw hn),
    hc₂,hb₃,hc₃,hb₅,hc₅,?_,hc₄⟩
  convert hb₄ using 1
  simp only [neg_partial_deriv]
  ring

private theorem strict_min_global {K : ℝ × ℝ → ℝ} {s R b lo : ℝ}
    (hl : lo ∈ Ioo (-R) R)
    (hm : ∀ w ∈ Icc (-R) R, w ≠ b → K (s,b) < K (s,w))
    (ho : ∀ w, R ≤ |w| → 1-s*w ≠ 0 → K (s,lo) < K (s,w)) :
    ∀ w, w ≠ b → 1-s*w ≠ 0 → K (s,b) < K (s,w) := by
  intro w hw hd
  by_cases hw' : w ∈ Icc (-R) R
  · exact hm w hw' hw
  · have hr : R ≤ |w| := le_of_not_ge (fun h => hw' (abs_le.mp h))
    have hl' : K (s,b) ≤ K (s,lo) := by
      by_cases he : lo = b
      · exact he ▸ le_rfl
      · exact (hm lo (Ioo_subset_Icc_self hl) he).le
    exact hl'.trans_lt (ho w hr hd)

private theorem strict_max_global {K : ℝ × ℝ → ℝ} {s R c hi : ℝ}
    (hh : hi ∈ Ioo (-R) R)
    (hm : ∀ w ∈ Icc (-R) R, w ≠ c → K (s,w) < K (s,c))
    (ho : ∀ w, R ≤ |w| → 1-s*w ≠ 0 → K (s,w) < K (s,hi)) :
    ∀ w, w ≠ c → 1-s*w ≠ 0 → K (s,w) < K (s,c) := by
  intro w hw hd
  have H := strict_min_global (K := fun z => -K z) hh
    (fun v hv hn => neg_lt_neg (hm v hv hn))
    (fun v hv hn => neg_lt_neg (ho v hv hn)) w hw hd
  exact neg_lt_neg_iff.mp H

/-- Separate the two partner images and the base and reciprocal charts on
one open neighborhood. -/
theorem separate_partner_charts {b c : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hS : IsOpen S) (ht : t ∈ S) (hb : ContinuousAt b t) (hc : ContinuousAt c t)
    (hne : b t ≠ c t) (hdb : 1-t*b t ≠ 0) (hdc : 1-t*c t ≠ 0) :
    ∃ J : Set ℝ, IsOpen J ∧ t ∈ J ∧ J ⊆ S ∧
      ∀ x ∈ J, ∀ y ∈ J, b x ≠ c y ∧ 1-x*b y ≠ 0 ∧ 1-x*c y ≠ 0 := by
  have hb' : ContinuousAt (fun z : ℝ × ℝ => b z.1) (t,t) :=
    hb.comp continuousAt_fst
  have hc' : ContinuousAt (fun z : ℝ × ℝ => c z.2) (t,t) :=
    hc.comp continuousAt_snd
  have hb'' : ContinuousAt (fun z : ℝ × ℝ => b z.2) (t,t) :=
    hb.comp continuousAt_snd
  have hc'' : ContinuousAt (fun z : ℝ × ℝ => c z.2) (t,t) :=
    hc.comp continuousAt_snd
  have h₁ := (hb'.sub hc').tendsto.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))
  have h₂ := (continuousAt_const.sub (continuousAt_fst.mul hb'')).tendsto.eventually
    (isOpen_ne.mem_nhds hdb)
  have h₃ := (continuousAt_const.sub (continuousAt_fst.mul hc'')).tendsto.eventually
    (isOpen_ne.mem_nhds hdc)
  have H : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), b z.1 ≠ c z.2 ∧
      1-z.1*b z.2 ≠ 0 ∧ 1-z.1*c z.2 ≠ 0 := by
    filter_upwards [h₁,h₂,h₃] with z h₁ h₂ h₃
    exact ⟨sub_ne_zero.mp h₁,h₂,h₃⟩
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp H
  obtain ⟨J,hJ,hJo,htJ⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (inter_mem hU hV) (hS.mem_nhds ht))
  exact ⟨J,hJo,htJ,fun _ hx => (hJ hx).2,
    fun x hx y hy => by
      have HH : (x,y) ∈ {z : ℝ × ℝ | b z.1 ≠ c z.2 ∧
          1-z.1*b z.2 ≠ 0 ∧ 1-z.1*c z.2 ≠ 0} :=
        hUV (show (x,y) ∈ U ×ˢ V from ⟨(hJ hx).1.1,(hJ hy).1.2⟩)
      exact HH⟩

/-- The reciprocal-window selection applied to a smooth nonquadratic profile.
The two selected partners are smooth and regular on the same open set. -/
theorem smooth_profile_window
    (P : ℝ × ℝ → ℝ) (hcont : Continuous P)
    (hsm : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    (hnq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ, P w = a*w.1^2+b*w.1*w.2+c*w.2^2) :
    ∃ shift : ℝ,
      let F := fun w : ℝ × ℝ => P (w.1,w.2+shift*w.1)
      let p := fun s : ℝ => F (1,s)
      let q := fun s : ℝ => F (s,1)
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q ∧
      ∃ t S b c, IsOpen S ∧ t ∈ S ∧ InjOn b S ∧ InjOn c S ∧
        (∀ x ∈ S, ∀ y ∈ S, b x ≠ c y ∧ 1-x*b y ≠ 0 ∧ 1-x*c y ≠ 0) ∧
        ∀ s ∈ S, ContDiffAt ℝ ∞ b s ∧ ContDiffAt ℝ ∞ c s ∧
          deriv b s ≠ 0 ∧ deriv c s ≠ 0 ∧
          (1-s*b s ≠ 0 ∧ 1-s*c s ≠ 0) ∧
          (∀ w, w ≠ b s → 1-s*w ≠ 0 → kernel p q (s,b s) < kernel p q (s,w)) ∧
          (∀ w, w ≠ c s → 1-s*w ≠ 0 → kernel p q (s,w) < kernel p q (s,c s)) ∧
          HasDerivAt b (-(fderiv ℝ (contactPartialU (kernel p q)) (s,b s) (1,0)) /
            fderiv ℝ (contactPartialU (kernel p q)) (s,b s) (0,1)) s ∧
          HasDerivAt c (-(fderiv ℝ (contactPartialU (kernel p q)) (s,c s) (1,0)) /
            fderiv ℝ (contactPartialU (kernel p q)) (s,c s) (0,1)) s := by
  let p₀ := fun s : ℝ => P (1,s)
  have hp₀ : ContDiff ℝ ∞ p₀ := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    have hn : ((1,s) : ℝ × ℝ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    exact (hsm _ hn).comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hp₃ : ContDiff ℝ 3 p₀ := hp₀.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨shift,hshift⟩ := exists_nonzero_slope_third_derivative P hcont hP hnq hp₃
  let F := fun w : ℝ × ℝ => P (w.1,w.2+shift*w.1)
  let p := fun s : ℝ => F (1,s)
  let q := fun s : ℝ => F (s,1)
  have hp : ContDiff ℝ ∞ p := by
    have he : p = fun s => p₀ (s+shift) := by funext s; simp [p,p₀,F]
    rw [he]
    exact hp₀.comp (contDiff_id.add contDiff_const)
  have hq : ContDiff ℝ ∞ q := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    have hn : ((s,1+shift*s) : ℝ × ℝ) ≠ 0 := by
      intro h
      have hx : s = 0 := congrArg Prod.fst h
      have hy : 1+shift*s = 0 := congrArg Prod.snd h
      norm_num [hx] at hy
    exact (hsm _ hn).comp s
      (contDiffAt_id.prodMk (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))
  have hF (w : ℝ × ℝ) (r : ℝ) : F (r • w) = r^2*F w := by
    rw [show F (r • w) = P (r • (w.1,w.2+shift*w.1)) by
      apply congrArg P
      apply Prod.ext
      · rfl
      · change r*w.2+shift*(r*w.1) = r*(w.2+shift*w.1)
        ring]
    exact hP _ _
  have hthird : iteratedDeriv 3 p 0 ≠ 0 := by
    have he : p = fun s => p₀ (s+shift) := by funext s; simp [p,p₀,F]
    rw [he,iteratedDeriv_comp_add_const]
    simpa using hshift
  obtain ⟨R,δ,hR,hδ,u,hu,v,hv,hden,hgap⟩ := exists_reciprocal_window hF
    (hp.of_le (WithTop.coe_le_coe.mpr le_top)) hthird
  obtain ⟨t,ht,u',hu',v',hv',S,b,c,hS,htS,hbt,hct,hbi,hci,hbc,h⟩ :=
    smooth_reciprocal_window hp hq hR hδ hden hu hv
      (fun t ht => ⟨(hgap t ht).1,(hgap t ht).2.1,(hgap t ht).2.2.1⟩)
  let J := S ∩ Ioo (-δ) δ
  have htJ : t ∈ J := ⟨htS,ht⟩
  have hbct : b t ≠ c t := hbc
  have hdb := hden t (Ioo_subset_Icc_self ht) (b t) (Ioo_subset_Icc_self (h t htS).1)
  have hdc := hden t (Ioo_subset_Icc_self ht) (c t) (Ioo_subset_Icc_self (h t htS).2.1)
  obtain ⟨J',hJo,htJ',hJJ',hsep⟩ := separate_partner_charts (hS.inter isOpen_Ioo) htJ
    ((h t htS).2.2.2.2.1.continuousAt) ((h t htS).2.2.2.2.2.1.continuousAt) hbct hdb hdc
  refine ⟨shift,hp,hq,t,J',b,c,hJo,htJ',hbi.mono (hJJ'.trans inter_subset_left),
    hci.mono (hJJ'.trans inter_subset_left),hsep,?_⟩
  intro s hs
  have hs' : s ∈ Ioo (-δ) δ := (hJJ' hs).2
  obtain ⟨hb,hc,hmin,hmax,hbs,hcs,hbd,hcd,hbD,hcD⟩ := h s (hJJ' hs).1
  have hsc := Ioo_subset_Icc_self hs'
  exact ⟨hbs,hcs,hbd,hcd,
    ⟨hden s hsc _ (Ioo_subset_Icc_self hb),hden s hsc _ (Ioo_subset_Icc_self hc)⟩,
    strict_min_global hu hmin (fun w hw hd => ((hgap s hsc).2.2.1 w hw hd).1),
    strict_max_global hv hmax (fun w hw hd => ((hgap s hsc).2.2.1 w hw hd).2),
    hbD,hcD⟩

/-- Uniform margins for the stationary equation on a compact piece of a
smooth selected branch. Perturbations of the two derivative values by less
than this margin preserve both nonvanishing conditions there. -/
theorem compact_stationary_margins {K : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {C : Set ℝ}
    (hC : IsCompact C) (hne : C.Nonempty)
    (hK : ∀ s ∈ C, ContDiffAt ℝ ∞ K (s,b s))
    (hb : ∀ s ∈ C, ContinuousAt b s)
    (ht : ∀ s ∈ C, fderiv ℝ (contactPartialU K) (s,b s) (1,0) ≠ 0)
    (hu : ∀ s ∈ C, fderiv ℝ (contactPartialU K) (s,b s) (0,1) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C,
      δ ≤ |fderiv ℝ (contactPartialU K) (s,b s) (1,0)| ∧
      δ ≤ |fderiv ℝ (contactPartialU K) (s,b s) (0,1)| := by
  let A := fun s => |fderiv ℝ (contactPartialU K) (s,b s) (1,0)|
  let B := fun s => |fderiv ℝ (contactPartialU K) (s,b s) (0,1)|
  have hcont (v : ℝ × ℝ) :
      ContinuousOn (fun s => |fderiv ℝ (contactPartialU K) (s,b s) v|) C := by
    intro s hs
    have hd := ((contactPartialU_smooth (hK s hs)).fderiv_right
      (m := 0) (by simp)).continuousAt
    have he : ContinuousAt
        (fun z : ℝ × ℝ => |fderiv ℝ (contactPartialU K) z v|) (s,b s) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp hd).abs
    have hp : ContinuousAt (fun x : ℝ => (x,b x)) s :=
      continuousAt_id.prodMk (hb s hs)
    exact (he.comp_of_eq hp rfl).continuousWithinAt
  have hmin : ContinuousOn (fun s => min (A s) (B s)) C := by
    intro s hs
    exact ((hcont (1,0) s hs).min (hcont (0,1) s hs))
  obtain ⟨s,hs,hsmall⟩ := hC.exists_isMinOn hne hmin
  refine ⟨min (A s) (B s),lt_min (abs_pos.mpr (ht s hs)) (abs_pos.mpr (hu s hs)),?_⟩
  intro x hx
  exact ⟨(hsmall hx).trans (min_le_left _ _),(hsmall hx).trans (min_le_right _ _)⟩

/-- The compact margin bounds the allowed error in each derivative value
on the original graph. -/
theorem compact_stationary_perturbation {K L : ℝ × ℝ → ℝ} {b : ℝ → ℝ}
    {C : Set ℝ} {δ : ℝ}
    (hd : 0 < δ)
    (hm : ∀ s ∈ C, δ ≤ |fderiv ℝ (contactPartialU K) (s,b s) (1,0)| ∧
      δ ≤ |fderiv ℝ (contactPartialU K) (s,b s) (0,1)|)
    (he : ∀ s ∈ C,
      |fderiv ℝ (contactPartialU L) (s,b s) (1,0) -
        fderiv ℝ (contactPartialU K) (s,b s) (1,0)| < δ ∧
      |fderiv ℝ (contactPartialU L) (s,b s) (0,1) -
        fderiv ℝ (contactPartialU K) (s,b s) (0,1)| < δ) :
    ∀ s ∈ C, fderiv ℝ (contactPartialU L) (s,b s) (1,0) ≠ 0 ∧
      fderiv ℝ (contactPartialU L) (s,b s) (0,1) ≠ 0 := by
  intro s hs
  exact ⟨derivative_nonzero_of_margin (hm s hs).1 hd (he s hs).1,
    derivative_nonzero_of_margin (hm s hs).2 hd (he s hs).2⟩

#print axioms compact_stationary_margins
#print axioms compact_stationary_perturbation
#print axioms smooth_profile_window
#print axioms separate_partner_charts
#print axioms smooth_reciprocal_window
#print axioms kernel_smooth
#print axioms kernel_mixed_ne

end
end KKM.SprayContactSelectionSmooth
