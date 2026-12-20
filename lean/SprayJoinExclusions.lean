import CoupledQuarticSupportDescent
import PlanarContactSelection

/-! Stability at merging directions and at the two simple roots of the
signed contact equation. -/

open Set Filter Metric
open scoped Topology ContDiff

namespace KKM.SprayFiveArcDescent

open KKM.PlanarContactSelection

section Roots

/-- A simple root persists in a fixed interval under a jointly (C^1)
perturbation. The interval can be chosen inside a prescribed neighborhood. -/
theorem simple_root_persists {F : ℝ × ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 1 F (0,t)) (hz : F (0,t) = 0)
    (hp : 0 < fderiv ℝ F (0,t) (0,1)) {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    ∃ l u : ℝ, l < t ∧ t < u ∧ Icc l u ⊆ U ∧
      ∀ᶠ r : ℝ in 𝓝 0, ∃! s, s ∈ Ioo l u ∧ F (r,s) = 0 := by
  have hD : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ F p (0,1)) (0,t) :=
    (ContinuousLinearMap.apply ℝ ℝ (0,1)).continuous.continuousAt.comp
      (hF.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t), ContDiffAt ℝ 1 F p ∧
      0 < fderiv ℝ F p (0,1) :=
    (hF.eventually (by norm_num)).and (hD.eventually (Ioi_mem_nhds hp))
  obtain ⟨δ,hδ,hbox⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨ρ,hρ,hρU⟩ := Metric.mem_nhds_iff.mp hU
  let d := min δ ρ / 2
  let l := t-d
  let u := t+d
  have hd : 0 < d := half_pos (lt_min hδ hρ)
  have hdδ : d < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
  have hdρ : d < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
  have hlt : l < t := sub_lt_self _ hd
  have htu : t < u := lt_add_of_pos_right _ hd
  have hsub (s : ℝ) (hs : s ∈ Icc l u) : |s-t| ≤ d := (abs_le.mpr
    ⟨by dsimp [l] at hs; linarith [hs.1],by dsimp [u] at hs; linarith [hs.2]⟩)
  have hC (r : ℝ) (hr : |r| < δ) (s : ℝ) (hs : s ∈ Icc l u) :
      ContDiffAt ℝ 1 F (r,s) ∧ 0 < fderiv ℝ F (r,s) (0,1) :=
    hbox (by
      simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
      exact ⟨hr,(hsub s hs).trans_lt hdδ⟩)
  have hders (r : ℝ) (hr : |r| < δ) (s : ℝ) (hs : s ∈ Icc l u) :
      HasDerivAt (fun z => F (r,z)) (fderiv ℝ F (r,s) (0,1)) s := by
    have A : HasDerivAt (fun z : ℝ => (r,z)) (0,1) s :=
      (hasDerivAt_const s r).prodMk (hasDerivAt_id s)
    exact ((hC r hr s hs).1.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s A
  have hzδ : |(0 : ℝ)| < δ := by simpa using hδ
  have hmono : StrictMonoOn (fun z => F (0,z)) (Icc l u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l u)
      (fun s hs => (hders 0 hzδ s hs).continuousAt.continuousWithinAt)
    intro s hs
    have hmem : s ∈ Icc l u := interior_subset hs
    rw [(hders 0 hzδ s hmem).deriv]
    exact (hC 0 hzδ s hmem).2
  have hlu : l ≤ u := hlt.le.trans htu.le
  have hL : F (0,l) < 0 := by
    simpa only [hz] using hmono (left_mem_Icc.mpr hlu) ⟨hlt.le,htu.le⟩ hlt
  have hR : 0 < F (0,u) := by
    simpa only [hz] using hmono ⟨hlt.le,htu.le⟩ (right_mem_Icc.mpr hlu) htu
  have hf (s : ℝ) (hs : s ∈ Icc l u) : ContinuousAt (fun r => F (r,s)) 0 := by
    have hg : ContinuousAt (fun r : ℝ => (r,s)) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h₀ : Tendsto (fun r : ℝ => (r,s)) (𝓝 0) (𝓝 (0,s)) := hg
    have h₁ : Tendsto F (𝓝 (0,s)) (𝓝 (F (0,s))) := (hC 0 hzδ s hs).1.continuousAt
    exact h₁.comp h₀
  refine ⟨l,u,hlt,htu,fun s hs => hρU (by
    rw [Metric.mem_ball,Real.dist_eq]; exact (hsub s hs).trans_lt hdρ),?_⟩
  filter_upwards [(show ∀ᶠ r : ℝ in 𝓝 0, |r| < δ by
    simpa [Real.norm_eq_abs] using (continuous_norm.continuousAt (x := (0 : ℝ))).eventually
      (Iio_mem_nhds (by simpa using hδ : ‖(0 : ℝ)‖ < δ))),
    (hf l (left_mem_Icc.mpr hlu)).eventually (Iio_mem_nhds hL),
    (hf u (right_mem_Icc.mpr hlu)).eventually (Ioi_mem_nhds hR)] with r hr hl hu
  exact exists_unique_bracketed_foot (hlt.trans htu)
    (fun s hs => (hders r hr s hs).continuousAt.continuousWithinAt)
    (fun s hs => hders r hr s (Ioo_subset_Icc_self hs))
    (fun s hs => (hC r hr s (Ioo_subset_Icc_self hs)).2.ne') hl hu

/-- The derivative may have either sign. -/
theorem simple_root_persists_of_ne {F : ℝ × ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 1 F (0,t)) (hz : F (0,t) = 0)
    (hn : fderiv ℝ F (0,t) (0,1) ≠ 0) {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    ∃ l u : ℝ, l < t ∧ t < u ∧ Icc l u ⊆ U ∧
      ∀ᶠ r : ℝ in 𝓝 0, ∃! s, s ∈ Ioo l u ∧ F (r,s) = 0 := by
  rcases lt_or_gt_of_ne hn with hn | hp
  · have hDn := (hF.differentiableAt le_rfl).hasFDerivAt.neg
    have hp : 0 < fderiv ℝ (fun p => -F p) (0,t) (0,1) := by
      rw [hDn.fderiv,ContinuousLinearMap.neg_apply]
      exact neg_pos.mpr hn
    obtain ⟨l,u,hlt,htu,hsub,h⟩ := simple_root_persists hF.neg (by simp [hz]) hp hU
    exact ⟨l,u,hlt,htu,hsub,h.mono fun _ hr => by simpa only [neg_eq_zero] using hr⟩
  · exact simple_root_persists hF hz hp hU

/-- Both signed roots persist simultaneously in disjoint intervals in the open base. -/
theorem two_signed_roots_persist {F₁ F₂ : ℝ × ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (0 : ℝ) 1) (ht : t₁ ≠ t₂)
    (h₁ : ContDiffAt ℝ 1 F₁ (0,t₁)) (hz₁ : F₁ (0,t₁) = 0)
    (hn₁ : fderiv ℝ F₁ (0,t₁) (0,1) ≠ 0)
    (h₂ : ContDiffAt ℝ 1 F₂ (0,t₂)) (hz₂ : F₂ (0,t₂) = 0)
    (hn₂ : fderiv ℝ F₂ (0,t₂) (0,1) ≠ 0) :
    ∃ l₁ u₁ l₂ u₂ : ℝ, l₁ < t₁ ∧ t₁ < u₁ ∧ l₂ < t₂ ∧ t₂ < u₂ ∧
      Icc l₁ u₁ ⊆ Ioo 0 1 ∧ Icc l₂ u₂ ⊆ Ioo 0 1 ∧ Disjoint (Icc l₁ u₁) (Icc l₂ u₂) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (∃! s, s ∈ Ioo l₁ u₁ ∧ F₁ (r,s) = 0) ∧ (∃! s, s ∈ Ioo l₂ u₂ ∧ F₂ (r,s) = 0) := by
  obtain ⟨V,W,hV,hW,hVW⟩ := t2_separation_nhds ht
  obtain ⟨l₁,u₁,hl₁,hu₁,hsub₁,hz₁⟩ := simple_root_persists_of_ne h₁ hz₁ hn₁
    (inter_mem hV (isOpen_Ioo.mem_nhds ht₁))
  obtain ⟨l₂,u₂,hl₂,hu₂,hsub₂,hz₂⟩ := simple_root_persists_of_ne h₂ hz₂ hn₂
    (inter_mem hW (isOpen_Ioo.mem_nhds ht₂))
  refine ⟨l₁,u₁,l₂,u₂,hl₁,hu₁,hl₂,hu₂,
    hsub₁.trans inter_subset_right,hsub₂.trans inter_subset_right,?_,?_⟩
  · exact hVW.mono (hsub₁.trans inter_subset_left) (hsub₂.trans inter_subset_left)
  · exact (hz₁.and hz₂).filter_mono nhdsWithin_le_nhds

/-- For the reversed foot test the old foot is already a root at each
scale. The simple-root estimate rules out any second root nearby. -/
theorem eventually_reversed_foot_unique {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 1 F (0,0))
    (hz : ∀ r : ℝ, F (r,0) = 0)
    (hn : fderiv ℝ F (0,0) (0,1) ≠ 0) :
    ∃ l u : ℝ, l < 0 ∧ 0 < u ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ s ∈ Ioo l u, F (r,s) = 0 → s = 0 := by
  obtain ⟨l,u,hl,hu,_,h⟩ := simple_root_persists_of_ne hF (hz 0) hn
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 0)
  refine ⟨l,u,hl,hu,?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with r hr s hs hz'
  obtain ⟨x,_,hx⟩ := hr
  exact (hx s ⟨hs,hz'⟩).trans (hx 0 ⟨⟨hl,hu⟩,hz r⟩).symm

end Roots

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a flat contact, after subtracting the common touching quadratic,
the derivative of the foot equation is the indicated transverse Hessian. -/
theorem flat_foot_residual_derivative {P : E → ℝ} {U V : E}
    {H : E →L[ℝ] (E →L[ℝ] ℝ)}
    (hH : HasFDerivAt (fderiv ℝ P) H U) (hV : fderiv ℝ P V = 0) :
    HasDerivAt (fun t : ℝ => contactResidual P (U-t • V) V) (-(H V V)) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => U-t • V) (-V) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) U).sub ((hasDerivAt_id (0 : ℝ)).smul_const V)
  have hd := (ContinuousLinearMap.apply ℝ ℝ V).hasFDerivAt.comp_hasDerivAt 0
    ((show HasFDerivAt (fderiv ℝ P) H (U-(0 : ℝ) • V) by simpa using hH).comp_hasDerivAt 0 hpath)
  simpa [contactResidual,hV] using hd

/-- Centering at the common point retains transversality for arbitrarily
small nonzero displacement on either side of an older chord. -/
theorem centered_join_transverse {f f' : ℝ → E} {v : E} {s ε : ℝ} (hs : s ≠ 0)
    (hd : ∀ t ∈ uIcc 0 s, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ uIcc 0 s, ‖f' t-v‖ ≤ ε)
    (n : E →L[ℝ] ℝ) (hn : n (f 0) = 0) (hε : ‖n‖*ε < |n v|) :
    n (s⁻¹ • (f s-f 0)) ≠ 0 ∧ n (f s) ≠ 0 := by
  have hclose := centered_join_direction hs hd hb
  have hne : n (s⁻¹ • (f s-f 0)) ≠ 0 := by
    intro hz
    have hbnd := (n.le_opNorm (s⁻¹ • (f s-f 0)-v)).trans
      (mul_le_mul_of_nonneg_left hclose (norm_nonneg n))
    rw [map_sub,hz,zero_sub,norm_neg,Real.norm_eq_abs] at hbnd
    exact (not_lt_of_ge hbnd) hε
  refine ⟨hne,?_⟩
  intro he
  apply hne
  simp [he,hn]

/-- Subtraction and division by the signed displacement leave the join
plane unchanged when the log to the common point lies on the old line. -/
theorem centered_join_span {v w z : E} {a s : ℝ} (hs : s ≠ 0) (hz : z = a • v) :
    Submodule.span ℝ {v,w} = Submodule.span ℝ {v,s⁻¹ • (w-z)} := by
  have hv₁ : v ∈ Submodule.span ℝ {v,w} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hv₂ : v ∈ Submodule.span ℝ {v,s⁻¹ • (w-z)} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hw₁ : w ∈ Submodule.span ℝ {v,w} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hw₂ : s⁻¹ • (w-z) ∈ Submodule.span ℝ {v,s⁻¹ • (w-z)} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with hy | hy
    · rwa [hy]
    · rw [Set.mem_singleton_iff.mp hy]
      have h := (Submodule.span ℝ {v,s⁻¹ • (w-z)}).smul_mem s hw₂
      rw [smul_smul,mul_inv_cancel₀ hs,one_smul] at h
      have ha := (Submodule.span ℝ {v,s⁻¹ • (w-z)}).smul_mem a hv₂
      rw [← hz] at ha
      simpa using (Submodule.span ℝ {v,s⁻¹ • (w-z)}).add_mem h ha
  · rw [Submodule.span_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with hy | hy
    · rwa [hy]
    · rw [Set.mem_singleton_iff.mp hy,hz]
      exact (Submodule.span ℝ {v,w}).smul_mem _ ((Submodule.span ℝ {v,w}).sub_mem hw₁
        ((Submodule.span ℝ {v,w}).smul_mem a hv₁))

end Geometry

section SignedSlope

/-- The quadratic divided difference is stable under a second-derivative
bound. Neither the estimate nor its hypotheses divide by a lower bound for
the slope separation. -/
theorem slopeKernel_abs_le_of_second {p p₁ p₂ : ℝ → ℝ} {t s C : ℝ} (h : s ≠ t)
    (h₁ : ∀ x ∈ uIcc t s, HasDerivAt p (p₁ x) x)
    (h₂ : ∀ x ∈ uIcc t s, HasDerivAt p₁ (p₂ x) x)
    (hC : ∀ x ∈ uIcc t s, |p₂ x| ≤ C) :
    |slopeKernel p p₁ t s| ≤ C := by
  have hstep (x : ℝ) (hx : x ∈ uIcc t s) : |x-t| ≤ |s-t| := by
    rcases le_total t s with hts | hst
    · rw [uIcc_of_le hts] at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg (sub_nonneg.mpr hts)]
      linarith only [hx.2]
    · rw [uIcc_of_ge hst] at hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr hst)]
      linarith only [hx.1]
  have hC₀ := (abs_nonneg _).trans (hC t left_mem_uIcc)
  have hlin (x : ℝ) (hx : x ∈ uIcc t s) : |p₁ x-p₁ t| ≤ C*|s-t| := by
    have H := (convex_uIcc (𝕜 := ℝ) t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (h₂ z hz).hasDerivWithinAt) (fun z hz => by simpa using hC z hz) left_mem_uIcc hx
    exact (by simpa only [Real.norm_eq_abs] using H : |p₁ x-p₁ t| ≤ C*|x-t|).trans
      (mul_le_mul_of_nonneg_left (hstep x hx) hC₀)
  let g := fun x : ℝ => p x - (x-t)*p₁ t
  have hg (x : ℝ) (hx : x ∈ uIcc t s) : HasDerivWithinAt g (p₁ x-p₁ t) (uIcc t s) x := by
    have H := (h₁ x hx).sub (((hasDerivAt_id x).sub_const t).mul_const (p₁ t))
    simpa [g] using H.hasDerivWithinAt (s := uIcc t s)
  have H := (convex_uIcc (𝕜 := ℝ) t s).norm_image_sub_le_of_norm_hasDerivWithin_le hg
    (fun z hz => by simpa only [Real.norm_eq_abs] using hlin z hz) left_mem_uIcc right_mem_uIcc
  rw [slopeKernel,abs_div,abs_pow,div_le_iff₀ (sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr h)))]
  have H' : |p s-p t-p₁ t*(s-t)| ≤ (C*|s-t|)*|s-t| := by
    convert H using 1
    · simp only [Real.norm_eq_abs,g,sub_self,zero_mul,sub_zero]
      congr 1
      ring
  simpa only [pow_two,mul_assoc] using H'

/-- The preceding estimate applies to the difference of two profiles. -/
theorem slopeKernel_perturbation {p q p₁ q₁ p₂ q₂ : ℝ → ℝ} {t s C : ℝ} (h : s ≠ t)
    (hp₁ : ∀ x ∈ uIcc t s, HasDerivAt p (p₁ x) x)
    (hq₁ : ∀ x ∈ uIcc t s, HasDerivAt q (q₁ x) x)
    (hp₂ : ∀ x ∈ uIcc t s, HasDerivAt p₁ (p₂ x) x)
    (hq₂ : ∀ x ∈ uIcc t s, HasDerivAt q₁ (q₂ x) x)
    (hC : ∀ x ∈ uIcc t s, |p₂ x-q₂ x| ≤ C) :
    |slopeKernel p p₁ t s-slopeKernel q q₁ t s| ≤ C := by
  have he : slopeKernel p p₁ t s-slopeKernel q q₁ t s =
      slopeKernel (fun x => p x-q x) (fun x => p₁ x-q₁ x) t s := by
    unfold slopeKernel
    rw [← sub_div]
    congr 1
    ring
  rw [he]
  exact slopeKernel_abs_le_of_second h (fun x hx => (hp₁ x hx).sub (hq₁ x hx))
    (fun x hx => (hp₂ x hx).sub (hq₂ x hx)) hC

/-- A signed quadratic touching two different slopes forces the second
slope out of any neighborhood separated by a strict kernel gap. -/
theorem second_contact_outside_near_diagonal {p K : ℝ → ℝ} {t c s w ε : ℝ} {N : Set ℝ}
    (hst : s ≠ t) (hwt : w ≠ t)
    (hmajor : ∀ u, p u ≤ tangentQuadratic p (deriv p) t c u)
    (hs : p s = tangentQuadratic p (deriv p) t c s)
    (hε : 0 < ε)
    (hclose : ∀ u, |extendedSlopeKernel p t u - K u| ≤ ε)
    (hgap : ∀ u ∈ N, K u + 3*ε ≤ K w) :
    s ∉ N := by
  have h := (majorant_second_contact_maximizes hst hmajor hs).2 w hwt
  have h₁ := (abs_le.mp (hclose s)).2
  have h₂ := (abs_le.mp (hclose w)).1
  rw [extendedSlopeKernel,if_neg hst] at h₁
  rw [extendedSlopeKernel,if_neg hwt] at h₂
  intro hsN
  linarith only [h,h₁,h₂,hgap s hsN,hε]

/-- A second contact selected by a perturbed objective converges to the
unique strict limiting partner. The competitors may be in either slope chart. -/
theorem active_partner_tendsto {X ι : Type*} [TopologicalSpace X]
    {l : Filter ι} {S : Set X} {K : X → ℝ} {K' : ι → X → ℝ} {u : ι → X} {w : X}
    (hS : IsCompact S) (hw : w ∈ S) (hK : ContinuousOn K S)
    (hstrict : ∀ v ∈ S, v ≠ w → K v < K w)
    (hunif : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ v ∈ S, |K' i v-K v| ≤ ε)
    (hactive : ∀ᶠ i in l, u i ∈ S ∧ K' i w ≤ K' i (u i)) :
    Tendsto u l (𝓝 w) := by
  apply _root_.tendsto_nhds.mpr
  intro U hUo hwU
  let T := S ∩ Uᶜ
  by_cases hne : T.Nonempty
  · have hT : IsCompact T := hS.inter_right hUo.isClosed_compl
    obtain ⟨v,hv,hmax⟩ := hT.exists_isMaxOn hne (hK.mono inter_subset_left)
    have hvne : v ≠ w := fun he => hv.2 (he ▸ hwU)
    let ε := (K w-K v)/3
    have hε : 0 < ε := div_pos (sub_pos.mpr (hstrict v hv.1 hvne)) (by norm_num)
    filter_upwards [hactive,hunif ε hε] with i hi herr
    by_contra hnot
    have hh : K (u i) ≤ K v := hmax (show u i ∈ T from ⟨hi.1,hnot⟩)
    have hu := (abs_le.mp (herr (u i) hi.1)).2
    have hw' := (abs_le.mp (herr w hw)).1
    dsimp [ε] at hu hw' hε
    linarith only [hi.2,hh,hu,hw',hε]
  · filter_upwards [hactive] with i hi
    change u i ∈ U
    by_contra hnot
    exact hne ⟨u i,hi.1,hnot⟩

end SignedSlope

end KKM.SprayFiveArcDescent


namespace KKM.CoupledQuarticSpray

open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization
open private homogeneous_bounds from CoupledQuarticRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {F : E × E → E}

omit [ProperSpace E] in
private theorem differentiableOn_position_cylinder (hreg : LocalC11 F)
    (hhom : ∀ (x v : E) (c : ℝ), F (x,c • v) = c^2 • F (x,v)) :
    ∃ R > (0 : ℝ), ∀ y v : E, ‖y‖ < R → DifferentiableAt ℝ F (y,v) := by
  obtain ⟨R,hR,_,hd,_,_,_,_⟩ := hreg
  refine ⟨R,hR,fun y v hy => ?_⟩
  let c := R/(2*(‖v‖+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hmem : velocityDilation c (y,v) ∈ Metric.ball ((0 : E),0) R := by
    simp only [velocityDilation_apply,Metric.mem_ball,Prod.dist_eq,dist_zero_right,Prod.fst_zero,
      Prod.snd_zero,max_lt_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    refine ⟨hy,?_⟩
    dsimp [c]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hR.le (norm_nonneg v),hR]
  have heq : (fun z : E × E => (c^2)⁻¹ • F (velocityDilation c z)) = F := by
    funext z
    rw [velocityDilation_apply,hhom,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_smul]
  rw [← heq]
  exact ((hd _ hmem).comp (y,v) (velocityDilation (E := E) c).differentiableAt).const_smul _

/-- The normalized actual logarithm difference retains the reference
direction when the displacement tends to zero on either side of a crossing.
The radius is independent of that displacement. -/
theorem centered_short_log {ε : ℝ} (he : 0 < ε)
    (g : ShortExponential F 0) (hreg : LocalC11 F) :
    ∃ d > (0 : ℝ), ∀ (y : E), ‖y‖ < d → ∀ {s : ℝ}, s ≠ 0 →
      ∀ (arc arc' : ℝ → E) (v : E) (M η : ℝ),
      (∀ t ∈ uIcc 0 s, ‖arc t‖ < d) →
      (∀ t ∈ uIcc 0 s, HasDerivAt arc (arc' t) t) →
      (∀ t ∈ uIcc 0 s, ‖arc' t‖ ≤ M ∧ ‖arc' t-v‖ ≤ η) →
      ‖s⁻¹ • (pairLog g y (arc s)-pairLog g y (arc 0))-v‖ ≤ ε*M+η := by
  obtain ⟨d,hd,hbox⟩ := Metric.mem_nhds_iff.mp (short_normalized_endpoint_and_log_variation g hreg ε he)
  classical
  refine ⟨d,hd,fun y hy s hs arc arc' v M η hnear hder hvel => ?_⟩
  have hD (t : ℝ) (ht : t ∈ uIcc 0 s) :
      ∃ B : E →L[ℝ] E, HasFDerivAt (pairLog g y) B (arc t) ∧
        ‖B-ContinuousLinearMap.id ℝ E‖ ≤ ε := by
    have hm : (y,arc t) ∈ Metric.ball ((0 : E),0) d := by
      simpa only [Metric.mem_ball,Prod.dist_eq,dist_zero_right,Prod.fst_zero,Prod.snd_zero,
        max_lt_iff] using And.intro hy (hnear t ht)
    obtain ⟨_,_,B,_,hB,herr⟩ := hbox hm
    exact ⟨B,hB,herr⟩
  let B (t : ℝ) (ht : t ∈ uIcc 0 s) := Classical.choose (hD t ht)
  let q (t : ℝ) := if ht : t ∈ uIcc 0 s then B t ht (arc' t) else 0
  apply KKM.SprayFiveArcDescent.centered_join_direction (f' := q) hs
  · intro t ht
    simpa only [q,dif_pos ht,B] using (Classical.choose_spec (hD t ht)).1.comp_hasDerivAt t (hder t ht)
  · intro t ht
    have hle := ((B t ht-ContinuousLinearMap.id ℝ E).le_opNorm (arc' t)).trans
      ((mul_le_mul_of_nonneg_right (Classical.choose_spec (hD t ht)).2 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hvel t ht).1 he.le))
    have hcle : ‖B t ht (arc' t)-arc' t‖ ≤ ε*M := hle
    simpa only [q,dif_pos ht,sub_add_sub_cancel] using
      (norm_add_le (B t ht (arc' t)-arc' t) (arc' t-v)).trans
        (add_le_add hcle (hvel t ht).2)

/-- Actual short-chord support test for an even degree-two acceleration.
The covector comes from a support at an interior point of the incoming chord.
Its pullback at a join with an older chord satisfies the signed quadratic
majorant on both chord tangents. The radius is independent of chord lengths. -/
theorem reversible_spray_actual_join
    (hhom : ∀ (x v : E) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 F (0,v)) :
    ∃ g : ShortExponential F 0, ∀ ε > (0 : ℝ),
      ∃ d > (0 : ℝ), ∀ (Q : Set E) (p y b c : E),
      ‖p‖ < d → ‖y‖ < d → ‖b‖ < d → ‖c‖ < d →
      p ∈ Q → y ∈ Q → b ∈ Q → c ∈ Q →
      (∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ Icc (0 : ℝ) 1, g.segment ab t ∈ Q) →
      ∀ s ∈ Ioo (0 : ℝ) 1, g.segment (b,c) s = y →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m : E →L[ℝ] ℝ, ArcSupport Q (g.segment (p,y) t) m →
      let U := -(g.path (g.endpointChart.symm (p,y)) 1).2
      let V := (g.path (g.endpointChart.symm (b,c)) s).2
      ∃ n : E →L[ℝ] ℝ, ArcSupport Q y n ∧ ‖n-m‖ ≤ ε*‖m‖ ∧ n U = 0 ∧ n V = 0 ∧
        let P := fun w => n ((-1/2 : ℝ) • F (y,w))
        (∀ a b : ℝ, P (a • U+b • V) ≤ a^2*P U+a*b*(fderiv ℝ P U V)+b^2*P V) ∧
          KKM.SprayFiveArcDescent.contactResidual P U V = 0 := by
  have hreg := homogeneous_c11 hhom hC
  have hregData := hreg
  obtain ⟨ρ,hρ,L,hd,_,hrest,hLipD,hLipF⟩ := hregData
  have hU := Metric.ball_mem_nhds ((0 : E),(0 : E)) hρ
  obtain ⟨g⟩ := shortExponential_of_c11 hU hhom hd
    (hrest 0 (Metric.mem_ball_self hρ)) hLipD
  refine ⟨g,fun ε he => ?_⟩
  obtain ⟨_,hLp,_⟩ := phase_lipschitz_of_c11 hd hLipD hLipF
  obtain ⟨R,hR,hdf⟩ := differentiableOn_position_cylinder hreg hhom
  obtain ⟨ρ₀,hρ₀,C,hC₀,hbound⟩ := homogeneous_bounds hhom hC
  obtain ⟨d₀,hd₀,hlog⟩ := short_chord_second_order_of_bound g hR
    (fun y v hy => (hdf y v hy).continuousAt) hhom
    (short_chord_uniform_velocity_of_bound g hρ₀ hC₀ fun z hz => (hbound z hz).1)
  obtain ⟨d₁,hd₁,hbox⟩ := Metric.mem_nhds_iff.mp
    ((short_pair_affine g hhom ⟨_,_,hU,hLp⟩).and (short_terminal_support g hreg hhom ε he))
  let d := min R (min d₀ d₁)
  have hdR : d ≤ R := min_le_left _ _
  have hd₀' : d ≤ d₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₁' : d ≤ d₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hpair {x j : E} (hx : ‖x‖ < d) (hj : ‖j‖ < d) :
      (x,j) ∈ Metric.ball ((0 : E),0) d₁ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,dist_zero_right,Prod.fst_zero,Prod.snd_zero,
      max_lt_iff] using And.intro (hx.trans_le hd₁') (hj.trans_le hd₁')
  have hproj (y : E) (hy : ‖y‖ < d) (v : E) (n : E →L[ℝ] ℝ) :
      DifferentiableAt ℝ (fun w => n ((-1/2 : ℝ) • F (y,w))) v := by
    have hf := (hdf y v (hy.trans_le hdR)).comp v
      ((differentiableAt_const y).prodMk differentiableAt_id)
    exact n.differentiableAt.comp v (hf.const_smul (-1/2 : ℝ))
  have hj := short_actual_join_signed_majorant g hhom hproj
    (fun hx hy => (hbox (hpair hx hy)).1) (fun y w hy => hlog y w (hy.trans_le hd₀'))
  refine ⟨d,lt_min hR (lt_min hd₀ hd₁),?_⟩
  intro Q p y b c hp hy hb hc hpQ hyQ hbQ hcQ hQ s hs hsy t ht m hm
  obtain ⟨n,hn,hclose,hUzero⟩ := (hbox (hpair hp hy)).2 t ht Q hpQ hyQ hQ m hm
  change (g.path (g.endpointChart.symm (b,c)) s).1 = y at hsy
  have hV := short_arc_support_vanishes_on_chord g
    (hQ (b,c) hbQ hcQ).1.1.2
    hs (hQ (b,c) hbQ hcQ).2 (m := n) (by simpa only [hsy] using hn)
  have hUn : n (-(g.path (g.endpointChart.symm (p,y)) 1).2) = 0 := by simp [hUzero]
  exact ⟨n,hn,hclose,hUn,hV,hj Q p y b c hp hy hb hc hpQ hyQ hbQ hcQ hQ s hs hsy n hn hUn hV⟩

end KKM.CoupledQuarticSpray

#print axioms KKM.CoupledQuarticSpray.reversible_spray_actual_join
#print axioms KKM.CoupledQuarticSpray.centered_short_log
#print axioms KKM.SprayFiveArcDescent.centered_join_span
#print axioms KKM.SprayFiveArcDescent.slopeKernel_perturbation
#print axioms KKM.SprayFiveArcDescent.second_contact_outside_near_diagonal
#print axioms KKM.SprayFiveArcDescent.active_partner_tendsto
#print axioms KKM.SprayFiveArcDescent.flat_foot_residual_derivative
#print axioms KKM.SprayFiveArcDescent.two_signed_roots_persist
#print axioms KKM.SprayFiveArcDescent.eventually_reversed_foot_unique
