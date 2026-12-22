import ProjectiveQuadraticContacts

open Set Filter
open scoped Topology ContDiff
open KKM.ProjectiveCirclePersistence KKM.ProjectiveQuadraticContacts
open KKM.SprayFlatContactSelection KKM.PlanarContactSelection
open KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth
open KKM.SprayContactPersistence KKM.ProfileDirectionContinuity

namespace KKM.NonquadraticReferenceContacts

noncomputable section

private theorem second_nonneg {f : ℝ → ℝ} {u k : ℝ}
    (hmin : IsLocalMin f u) (hf : ∀ᶠ s in 𝓝 u, DifferentiableAt ℝ f s)
    (hk : HasDerivAt (deriv f) k u) : 0 ≤ k := by
  by_contra! hn
  have hz := hmin.deriv_eq_zero
  have he : ∀ᶠ s in 𝓝[>] u, slope (deriv f) u s < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hk).mono_left
      (nhdsGT_le_nhdsNE u) |>.eventually (Iio_mem_nhds hn)
  have hd : ∀ᶠ s in 𝓝[>] u, deriv f s < 0 := by
    filter_upwards [he, self_mem_nhdsWithin] with s hs (hu : u < s)
    rw [slope_def_field, hz, sub_zero] at hs
    exact ((div_neg_iff.mp hs).resolve_left
      (fun h => (not_lt_of_ge (sub_nonneg.mpr hu.le)) h.2)).1
  obtain ⟨b,hb,hdb⟩ := (nhdsGT_basis u).eventually_iff.mp hd
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.and hmin)
  let a := min b (u + ε/2)
  have hua : u < a := lt_min hb (by linarith)
  have hab : a ≤ b := min_le_left _ _
  have haε : a ≤ u+ε/2 := min_le_right _ _
  have hs (s : ℝ) (hs : s ∈ Icc u a) : DifferentiableAt ℝ f s ∧ f u ≤ f s := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  obtain ⟨s,hsa,hsd⟩ := exists_deriv_eq_slope f hua
    (fun x hx => (hs x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hs x (Ioo_subset_Icc_self hx)).1.differentiableWithinAt)
  have hneg := hdb ⟨hsa.1,hsa.2.trans_le hab⟩
  rw [hsd] at hneg
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr (hs a ⟨hua.le,le_rfl⟩).2)
    (sub_nonneg.mpr hua.le))) hneg

private theorem slice_second {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) {t u : ℝ} (hden : 1-t*u ≠ 0) :
    (∀ᶠ s in 𝓝 u, DifferentiableAt ℝ (fun v => kernel p q (t,v)) s) ∧
    HasDerivAt (deriv (fun v => kernel p q (t,v)))
      (fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1)) u := by
  have ha (s : ℝ) : HasDerivAt (fun v : ℝ => (t,v)) (0,1) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  have hpull : ∀ᶠ s in 𝓝 u, ContDiffAt ℝ ∞ (kernel p q) (t,s) :=
    (ha u).continuousAt.tendsto.eventually (kernel_eventually_smooth hp hq hden)
  have hd : ∀ᶠ s in 𝓝 u, HasDerivAt (fun v => kernel p q (t,v))
      (contactPartialU (kernel p q) (t,s)) s := hpull.mono fun s hs =>
    (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (ha s)
  have hPartial : DifferentiableAt ℝ (contactPartialU (kernel p q)) (t,u) := by
    apply (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).differentiableAt.comp
    exact (((kernel_smooth hp hq hden).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by
      exact WithTop.coe_le_coe.mpr le_top)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  exact ⟨hd.mono fun _ h => h.differentiableAt,
    (hPartial.hasFDerivAt.comp_hasDerivAt u (ha u)).congr_of_eventuallyEq
      (hd.mono fun _ h => h.deriv)⟩

/-- A nonquadratic homogeneous profile has a simultaneous strict projective
maximum and minimum with the Hessian and mixed derivative signs used by persistence. -/
theorem nonquadratic_reference (P : ℝ × ℝ → ℝ) (hcont : Continuous P)
    (hsm : ∀ w ≠ 0, ContDiffAt ℝ ∞ P w)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    (hnq : ¬ ∃ a b c : ℝ, ∀ w : ℝ × ℝ, P w = a*w.1^2+b*w.1*w.2+c*w.2^2) :
    ∃ shift : ℝ,
      let F := fun w : ℝ × ℝ => P (w.1,w.2+shift*w.1)
      let p := fun s : ℝ => F (1,s)
      let q := fun s : ℝ => F (s,1)
      (∀ w (r : ℝ), F (r • w) = r^2*F w) ∧
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q ∧
      ∃ t u v : ℝ, 1-t*u ≠ 0 ∧ 1-t*v ≠ 0 ∧
        (∀ x, x ≠ chart u → directionValue p q t x < directionValue p q t (chart u)) ∧
        (∀ x, x ≠ chart v → directionValue p q t (chart v) < directionValue p q t x) ∧
        fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1) < 0 ∧
        0 < fderiv ℝ (contactPartialU (kernel p q)) (t,v) (0,1) ∧
        fderiv ℝ (contactPartialU (kernel p q)) (t,u) (1,0) ≠ 0 ∧
        fderiv ℝ (contactPartialU (kernel p q)) (t,v) (1,0) ≠ 0 := by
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
  obtain ⟨t,ht,lo,hlo,hi,hhi,hloMin,hhiMax,hlo2,hhi2,hlod,hhid⟩ :=
    two_regular_reciprocal_extrema (hp.of_le (WithTop.coe_le_coe.mpr le_top))
      (hq.of_le (WithTop.coe_le_coe.mpr le_top)) hR hδ hden hu hv
      (fun t ht => ⟨(hgap t ht).1,(hgap t ht).2.1,(hgap t ht).2.2.1⟩)
  have ht' := Ioo_subset_Icc_self ht
  have hlo' := Ioo_subset_Icc_self hlo
  have hhi' := Ioo_subset_Icc_self hhi
  have hLo : 1-t*lo ≠ 0 := hden t ht' lo hlo'
  have hHi : 1-t*hi ≠ 0 := hden t ht' hi hhi'
  have hle (s : ℝ) (hs : s ∈ Icc (-R) R) : kernel p q (t,lo) ≤ kernel p q (t,s) := by
    by_cases he : s = lo
    · subst s
      exact le_rfl
    · exact (hloMin s hs he).le
  have hge (s : ℝ) (hs : s ∈ Icc (-R) R) : kernel p q (t,s) ≤ kernel p q (t,hi) := by
    by_cases he : s = hi
    · subst s
      exact le_rfl
    · exact (hhiMax s hs he).le
  have hmin : IsLocalMin (fun s => kernel p q (t,s)) lo :=
    (show ∀ᶠ s in 𝓝 lo, s ∈ Ioo (-R) R from isOpen_Ioo.mem_nhds hlo).mono fun s hs => hle s (Ioo_subset_Icc_self hs)
  have hmax : IsLocalMax (fun s => kernel p q (t,s)) hi :=
    (show ∀ᶠ s in 𝓝 hi, s ∈ Ioo (-R) R from isOpen_Ioo.mem_nhds hhi).mono fun s hs => hge s (Ioo_subset_Icc_self hs)
  have hloPos : 0 < fderiv ℝ (contactPartialU (kernel p q)) (t,lo) (0,1) :=
    lt_of_le_of_ne (second_nonneg hmin (slice_second hp hq hLo).1 (slice_second hp hq hLo).2)
      (Ne.symm hlo2)
  have hhiNeg : fderiv ℝ (contactPartialU (kernel p q)) (t,hi) (0,1) < 0 := by
    have hh := (slice_second hp hq hHi).2.neg
    rw [← deriv.neg'] at hh
    have h := second_nonneg hmax.neg ((slice_second hp hq hHi).1.mono fun _ h => h.neg) hh
    exact lt_of_le_of_ne (neg_nonneg.mp h) hhi2
  have hqP (s : ℝ) (hs : s ≠ 0) : q s = s^2*p (1/s) := profile_reciprocal_chart hF hs
  have hloAll : ∀ s, s ≠ lo → 1-t*s ≠ 0 → kernel p q (t,lo) < kernel p q (t,s) := by
    intro s hs hds
    by_cases hsR : s ∈ Icc (-R) R
    · exact hloMin s hsR hs
    · have ha : R ≤ |s| := le_of_not_gt fun h => hsR (Ioo_subset_Icc_self (abs_lt.mp h))
      exact (hle u (Ioo_subset_Icc_self hu)).trans_lt ((hgap t ht').2.2.1 s ha hds).1
  have hhiAll : ∀ s, s ≠ hi → 1-t*s ≠ 0 → kernel p q (t,s) < kernel p q (t,hi) := by
    intro s hs hds
    by_cases hsR : s ∈ Icc (-R) R
    · exact hhiMax s hsR hs
    · have ha : R ≤ |s| := le_of_not_gt fun h => hsR (Ioo_subset_Icc_self (abs_lt.mp h))
      exact ((hgap t ht').2.2.1 s ha hds).2.trans_le (hge v (Ioo_subset_Icc_self hv))
  have hloGlob := strict_global_of_kernel_tests (σ := -1) hLo hqP
    (fun s hs hd => by linarith [hloAll s hs hd]) (by linarith only [hlod])
    (fun ht0 => by
      have h := (hle u (Ioo_subset_Icc_self hu)).trans_lt ((hgap t ht').2.2.2 ht0).1
      linarith only [h])
  have hhiGlob := strict_global_of_kernel_tests (σ := 1) hHi hqP
    (fun s hs hd => by linarith [hhiAll s hs hd]) (by linarith only [hhid])
    (fun ht0 => by
      have h := ((hgap t ht').2.2.2 ht0).2.trans_le (hge v (Ioo_subset_Icc_self hv))
      linarith only [h])
  refine ⟨shift,hF,hp,hq,t,hi,lo,hHi,hLo,?_,?_,hhiNeg,hloPos,?_,?_⟩
  · intro x hx
    linarith only [hhiGlob x hx]
  · intro x hx
    linarith only [hloGlob x hx]
  · exact kernel_mixed_ne hp hq hHi (Or.inr hmax) (by linarith only [hhid])
  · exact kernel_mixed_ne hp hq hLo (Or.inl hmin) (by linarith only [hlod])

#print axioms nonquadratic_reference

end
end KKM.NonquadraticReferenceContacts
