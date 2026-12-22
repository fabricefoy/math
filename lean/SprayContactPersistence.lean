import SprayContactSelectionSmooth
import Mathlib.Analysis.Convex.Deriv

open Filter Set
open scoped Topology ContDiff
open KKM.SprayContactBranchSmooth KKM.SprayFlatContactSelection

namespace KKM.SprayContactPersistence

noncomputable section

/-- The second derivative of a partner slice is the vertical derivative
of its stationary equation. -/
theorem slice_deriv2 {K : ℝ × ℝ → ℝ} {s u : ℝ}
    (hK : ∀ᶠ z in 𝓝 (s,u), ContDiffAt ℝ ∞ K z) :
    deriv^[2] (fun v => K (s,v)) u =
      fderiv ℝ (contactPartialU K) (s,u) (0,1) := by
  have H (v : ℝ) (hv : ContDiffAt ℝ ∞ K (s,v)) :
      deriv (fun w => K (s,w)) v = contactPartialU K (s,v) :=
    ((hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const _ s).prodMk (hasDerivAt_id _))).deriv
  have he : deriv (fun w => K (s,w)) =ᶠ[𝓝 u] (fun w => contactPartialU K (s,w)) := by
    have ht : Tendsto (fun w : ℝ => (s,w)) (𝓝 u) (𝓝 (s,u)) :=
      continuousAt_const.prodMk continuousAt_id
    exact (ht.eventually hK).mono fun v hv => H v hv
  change deriv (deriv (fun v => K (s,v))) u = _
  rw [he.deriv_eq]
  exact ((contactPartialU_smooth hK.self_of_nhds).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const _ s).prodMk (hasDerivAt_id _)) |>.deriv

/-- A uniform gap to an outside competitor survives two errors of size ε. -/
theorem gap_survives {a b a' b' ε : ℝ} (he : 0 < ε)
    (hg : b + 3*ε ≤ a) (ha : |a'-a| ≤ ε) (hb : |b'-b| ≤ ε) : b' < a' := by
  have := (abs_le.mp ha).1
  have := (abs_le.mp hb).2
  linarith

/-- Persistence on a fixed base set and fixed partner chart. The outside
value gap and derivative margins are chosen before the perturbed objective.
The hypotheses are bounds on the divided differences themselves. -/
theorem persistent_maximum {X : Type*} {S : Set ℝ} {l r ε : ℝ}
    {φ : ℝ → X} {a : ℝ → ℝ} {L₀ L : ℝ → X → ℝ} {K₀ K : ℝ × ℝ → ℝ}
    (hS : IsOpen S) (ha : ∀ s ∈ S, a s ∈ Ioo l r)
    (hφ : InjOn φ (Icc l r))
    (hbridge : ∀ s ∈ S, ∀ u ∈ Icc l r, K (s,u) = L s (φ u))
    (hsm : ∀ s ∈ S, ∀ u ∈ Icc l r, ∀ᶠ z in 𝓝 (s,u), ContDiffAt ℝ ∞ K z)
    (he : 0 < ε)
    (hgap : ∀ s ∈ S, ∀ x ∉ φ '' Ioo l r, L₀ s x + 3*ε ≤ L₀ s (φ (a s)))
    (hval : ∀ s ∈ S, ∀ x, |L s x - L₀ s x| ≤ ε)
    (hcurv : ∀ s ∈ S, ∀ u ∈ Icc l r,
      fderiv ℝ (contactPartialU K₀) (s,u) (0,1) ≤ -2*ε)
    (hmix : ∀ s ∈ S, ∀ u ∈ Icc l r,
      2*ε ≤ |fderiv ℝ (contactPartialU K₀) (s,u) (1,0)|)
    (herr : ∀ s ∈ S, ∀ u ∈ Icc l r,
      |fderiv ℝ (contactPartialU K) (s,u) (0,1) -
        fderiv ℝ (contactPartialU K₀) (s,u) (0,1)| ≤ ε ∧
      |fderiv ℝ (contactPartialU K) (s,u) (1,0) -
        fderiv ℝ (contactPartialU K₀) (s,u) (1,0)| ≤ ε) :
    ∃ b : ℝ → ℝ, ContinuousOn b S ∧ ∀ s ∈ S, b s ∈ Ioo l r ∧
      (∀ x, x ≠ φ (b s) → L s x < L s (φ (b s))) ∧
      ContDiffAt ℝ ∞ b s ∧
      HasDerivAt b (-(fderiv ℝ (contactPartialU K) (s,b s) (1,0)) /
        fderiv ℝ (contactPartialU K) (s,b s) (0,1)) s ∧ deriv b s ≠ 0 := by
  classical
  let D := Icc l r
  have hne (s : ℝ) (hs : s ∈ S) : (Ioo l r).Nonempty := ⟨a s,ha s hs⟩
  have hneg (s) (hs : s ∈ S) (u) (hu : u ∈ D) :
      fderiv ℝ (contactPartialU K) (s,u) (0,1) < 0 := by
    have h := (abs_le.mp (herr s hs u hu).1).2
    linarith [hcurv s hs u hu]
  have hnz (s) (hs : s ∈ S) (u) (hu : u ∈ D) :
      fderiv ℝ (contactPartialU K) (s,u) (1,0) ≠ 0 := by
    have h := (herr s hs u hu).2
    have h' := hmix s hs u hu
    intro hz
    rw [hz,zero_sub,abs_neg] at h
    linarith
  have hconc (s) (hs : s ∈ S) : StrictConcaveOn ℝ D (fun u => K (s,u)) := by
    apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _)
    · intro u hu
      exact (((hsm s hs u hu).self_of_nhds.continuousAt).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · intro u hu
      rw [slice_deriv2 (hsm s hs u hu)]
      exact hneg s hs u hu
  have hex (s : ℝ) (hs : s ∈ S) : ∃ u ∈ D, IsMaxOn (fun v => K (s,v)) D u := by
    apply isCompact_Icc.exists_isMaxOn ⟨a s,Ioo_subset_Icc_self (ha s hs)⟩
    intro u hu
    have hp : ContinuousAt (fun v : ℝ => (s,v)) u :=
      continuousAt_const.prodMk continuousAt_id
    exact (((hsm s hs u hu).self_of_nhds.continuousAt).comp_of_eq hp rfl).continuousWithinAt
  choose f hf hm using hex
  let b := fun s => if hs : s ∈ S then f s hs else l
  have hb (s) (hs : s ∈ S) : b s ∈ D ∧ IsMaxOn (fun v => K (s,v)) D (b s) := by
    simpa only [b,dif_pos hs] using And.intro (hf s hs) (hm s hs)
  have hglobal (s) (hs : s ∈ S) (x : X) (hx : x ∉ φ '' Ioo l r) :
      L s x < L s (φ (a s)) :=
    gap_survives he (hgap s hs x hx) (hval s hs _) (hval s hs _)
  have hbin (s) (hs : s ∈ S) : b s ∈ Ioo l r := by
    by_contra hn
    have hn' : φ (b s) ∉ φ '' Ioo l r := by
      rintro ⟨u,hu,heq⟩
      have he : u = b s := hφ (Ioo_subset_Icc_self hu) (hb s hs).1 heq
      exact hn (he ▸ hu)
    have H := hglobal s hs _ hn'
    rw [← hbridge s hs _ (hb s hs).1,
      ← hbridge s hs _ (Ioo_subset_Icc_self (ha s hs))] at H
    exact (not_lt_of_ge ((hb s hs).2 (Ioo_subset_Icc_self (ha s hs)))) H
  have hstrict (s) (hs : s ∈ S) (u) (hu : u ∈ D) (hne : u ≠ b s) :
      K (s,u) < K (s,b s) := by
    apply lt_of_le_of_ne ((hb s hs).2 hu)
    intro heq
    have hm' : IsMaxOn (fun v => K (s,v)) D u := fun v hv =>
      ((hb s hs).2 hv).trans heq.symm.le
    exact hne ((hconc s hs).eq_of_isMaxOn hm' (hb s hs).2 hu (hb s hs).1)
  have hcont : ContinuousOn b S := by
    intro s hs
    apply (continuousWithinAt_iff_continuousAt (hS.mem_nhds hs)).mpr
    refine _root_.tendsto_nhds.mpr fun V hVo hV => ?_
    have H := eventually_maximizers_near (K := fun z => K z)
      isCompact_Icc (hb s hs).1
      (fun u hu => (hsm s hs u hu).self_of_nhds.continuousAt) (hstrict s hs) (hVo.mem_nhds hV)
    filter_upwards [hS.mem_nhds hs,H] with t ht hnear
    exact hnear (b t) (hb t ht).1 (hb t ht).2
  have hz (s) (hs : s ∈ S) : contactPartialU K (s,b s) = 0 := by
    have hd : HasDerivAt (fun u => K (s,u)) (contactPartialU K (s,b s)) (b s) :=
      (((hsm s hs _ (hb s hs).1).self_of_nhds.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt _
        ((hasDerivAt_const _ s).prodMk (hasDerivAt_id _))
    have hm' : IsLocalMax (fun u => K (s,u)) (b s) := by
      filter_upwards [show ∀ᶠ u in 𝓝 (b s), u ∈ D from
        mem_of_superset (isOpen_Ioo.mem_nhds (hbin s hs)) Ioo_subset_Icc_self] with u hu
      exact (hb s hs).2 hu
    exact hm'.hasDerivAt_eq_zero hd
  have hreg := selected_contact_smooth hS hcont
    (fun s hs => (hsm s hs _ (hb s hs).1).self_of_nhds) hz
    (fun s hs => hnz s hs _ (hb s hs).1)
    (fun s hs => (hneg s hs _ (hb s hs).1).ne)
  refine ⟨b,hcont,?_⟩
  intro s hs
  refine ⟨hbin s hs,?_,(hreg s hs).1,(hreg s hs).2.1,(hreg s hs).2.2⟩
  intro x hx
  by_cases hx' : x ∈ φ '' Ioo l r
  · obtain ⟨u,hu,rfl⟩ := hx'
    rw [← hbridge s hs _ (Ioo_subset_Icc_self hu), ← hbridge s hs _ (hb s hs).1]
    exact hstrict s hs u (Ioo_subset_Icc_self hu) (fun he => hx (congrArg φ he))
  · exact (hglobal s hs x hx').trans_le (by
      rw [← hbridge s hs _ (Ioo_subset_Icc_self (ha s hs)), ← hbridge s hs _ (hb s hs).1]
      exact (hb s hs).2 (Ioo_subset_Icc_self (ha s hs)))

/-- The divided difference in a slope chart is controlled by the second
profile derivative even at the repeated direction. -/
theorem extended_kernel_perturbation {p q p₁ q₁ p₂ q₂ : ℝ → ℝ} {t u C : ℝ}
    (hp₁ : ∀ x, HasDerivAt p (p₁ x) x) (hq₁ : ∀ x, HasDerivAt q (q₁ x) x)
    (hp₂ : ∀ x, HasDerivAt p₁ (p₂ x) x) (hq₂ : ∀ x, HasDerivAt q₁ (q₂ x) x)
    (hC : ∀ x, |p₂ x-q₂ x| ≤ C) :
    |PlanarContactSelection.extendedSlopeKernel p t u -
      PlanarContactSelection.extendedSlopeKernel q t u| ≤ C := by
  have hp : deriv p = p₁ := funext fun x => (hp₁ x).deriv
  have hq : deriv q = q₁ := funext fun x => (hq₁ x).deriv
  by_cases he : u = t
  · have hC' : 0 ≤ C := (abs_nonneg _).trans (hC t)
    have hp' : iteratedDeriv 2 p = p₂ := by
      rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hp]
      exact funext fun x => (hp₂ x).deriv
    have hq' : iteratedDeriv 2 q = q₂ := by
      rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hq]
      exact funext fun x => (hq₂ x).deriv
    simp only [PlanarContactSelection.extendedSlopeKernel,he,ite_true,hp',hq']
    rw [← sub_div,abs_div]
    norm_num
    linarith [hC t]
  · simp only [PlanarContactSelection.extendedSlopeKernel,he,ite_false,hp,hq]
    exact SprayFiveArcDescent.slopeKernel_perturbation he
      (fun x _ => hp₁ x) (fun x _ => hq₁ x)
      (fun x _ => hp₂ x) (fun x _ => hq₂ x) (fun x _ => hC x)

/-- A strict optimum on a compact direction space gives a gap outside
any fixed open neighborhood, uniformly for nearby base slopes. -/
theorem uniform_outside_gap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {L : ℝ × X → ℝ} (hL : Continuous L) {t : ℝ} {x₀ : X}
    {O : Set X} (hO : IsOpen O) (hx : x₀ ∈ O)
    (hmax : ∀ x, x ≠ x₀ → L (t,x) < L (t,x₀)) :
    ∃ J : Set ℝ, IsOpen J ∧ t ∈ J ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ s ∈ J, ∀ x ∉ O, L (s,x) + 3*ε ≤ L (s,x₀) := by
  classical
  by_cases he : Oᶜ.Nonempty
  · obtain ⟨y,hy,hmy⟩ := (isCompact_univ.inter_right hO.isClosed_compl).exists_isMaxOn
      (show (univ ∩ Oᶜ).Nonempty from by simpa using he)
      (show ContinuousOn (fun x => L (t,x)) (univ ∩ Oᶜ) from
        (hL.comp (continuous_const.prodMk continuous_id)).continuousOn)
    have hy' : y ∉ O := hy.2
    have hlt : L (t,y) < L (t,x₀) := hmax y (fun h => hy' (h ▸ hx))
    let ε := (L (t,x₀) - L (t,y))/4
    have heps : 0 < ε := by dsimp [ε]; linarith
    have H : ∀ x ∈ Oᶜ, ∀ᶠ z : ℝ × X in 𝓝 (t,x), L z + 3*ε < L (z.1,x₀) := by
      intro x hx'
      have hle : L (t,x) ≤ L (t,y) := hmy ⟨mem_univ _,hx'⟩
      have hlt' : L (t,x) + 3*ε < L (t,x₀) := by dsimp [ε]; linarith
      have h₁ : ContinuousAt (fun z : ℝ × X => L z + 3*ε) (t,x) :=
        hL.continuousAt.add continuousAt_const
      have h₂ : ContinuousAt (fun z : ℝ × X => L (z.1,x₀)) (t,x) :=
        (hL.comp (continuous_fst.prodMk continuous_const)).continuousAt
      exact (h₁.eventually_lt h₂ hlt')
    have hcomp : IsCompact (Oᶜ) := (isCompact_univ : IsCompact (univ : Set X)).of_isClosed_subset
      hO.isClosed_compl (subset_univ _)
    have H' : ∀ᶠ s in 𝓝 t, ∀ x ∈ Oᶜ, L (s,x) + 3*ε < L (s,x₀) :=
      hcomp.eventually_forall_of_forall_eventually H
    obtain ⟨J,hJ,hJo,htJ⟩ := _root_.mem_nhds_iff.mp H'
    exact ⟨J,hJo,htJ,ε,heps,fun s hs x hx => (hJ hs x hx).le⟩
  · have hall : ∀ x, x ∈ O := by
      intro x
      by_contra hx'
      exact he ⟨x,hx'⟩
    exact ⟨univ,isOpen_univ,mem_univ _,1,by norm_num,
      fun _ _ x hx => (hx (hall x)).elim⟩

/-- On the overlap of the two slope charts the reciprocal expression
is the same divided difference. -/
theorem reciprocal_kernel_overlap {p q : ℝ → ℝ} {t u : ℝ}
    (hu : u ≠ 0) (hd : 1-t*u ≠ 0) (hq : q u = u^2*p (1/u)) :
    SprayContactSelectionSmooth.kernel p q (t,u) =
      PlanarContactSelection.slopeKernel p (deriv p) t (1/u) := by
  have he : 1/u-t = (1-t*u)/u := by field_simp; ring
  unfold SprayContactSelectionSmooth.kernel PlanarContactSelection.reciprocalKernel
    PlanarContactSelection.slopeKernel
  rw [hq,he]
  field_simp [hu,hd]
  ring

/-- Homogeneity identifies the two profile charts. -/
theorem profile_reciprocal_chart {F : ℝ × ℝ → ℝ}
    (hF : ∀ w (r : ℝ), F (r • w) = r^2 * F w) {u : ℝ} (hu : u ≠ 0) :
    F (u,1) = u^2 * F (1,1/u) := by
  rw [← hF]
  congr 1
  ext <;> simp [smul_eq_mul,hu]

/-- Choose a fixed partner interval and a base neighborhood before
perturbing. Both derivative margins hold throughout their product. -/
theorem local_stationary_margins {K : ℝ × ℝ → ℝ} {t u : ℝ}
    (hK : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ K z)
    (hc : fderiv ℝ (contactPartialU K) (t,u) (0,1) < 0)
    (hm : fderiv ℝ (contactPartialU K) (t,u) (1,0) ≠ 0) :
    ∃ J : Set ℝ, IsOpen J ∧ t ∈ J ∧ ∃ l r ε : ℝ, u ∈ Ioo l r ∧ 0 < ε ∧
      ∀ s ∈ J, ∀ v ∈ Icc l r,
        ContDiffAt ℝ ∞ K (s,v) ∧
        fderiv ℝ (contactPartialU K) (s,v) (0,1) ≤ -2*ε ∧
        2*ε ≤ |fderiv ℝ (contactPartialU K) (s,v) (1,0)| := by
  let A := fun z => fderiv ℝ (contactPartialU K) z (0,1)
  let B := fun z => fderiv ℝ (contactPartialU K) z (1,0)
  let ε := min (-A (t,u)/4) (|B (t,u)|/4)
  have he : 0 < ε := lt_min (by dsimp [A]; linarith) (by
    exact div_pos (abs_pos.mpr hm) (by norm_num))
  have ha : A (t,u) < -2*ε := by
    have H := min_le_left (-A (t,u)/4) (|B (t,u)|/4)
    dsimp only [ε] at he ⊢
    linarith
  have hb : 2*ε < |B (t,u)| := by
    have H := min_le_right (-A (t,u)/4) (|B (t,u)|/4)
    dsimp only [ε] at he ⊢
    linarith
  have hd := ((contactPartialU_smooth hK.self_of_nhds).fderiv_right (m := 0) (by simp)).continuousAt
  have hA : ContinuousAt A (t,u) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).continuous.continuousAt.comp hd
  have hB : ContinuousAt B (t,u) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).continuous.continuousAt.comp hd
  have hnear : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ K z ∧
      A z ≤ -2*ε ∧ 2*ε ≤ |B z| := by
    filter_upwards [hK,
      hA.tendsto.eventually (isOpen_Iio.mem_nhds ha),
      hB.abs.tendsto.eventually (isOpen_Ioi.mem_nhds hb)] with z hz hza hzb
    exact ⟨hz,hza.le,hzb.le⟩
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨J,hJ,hJo,htJ⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨l,r,hu,hlr,hlV⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  have hu' : u ∈ Ioo l r := by
    have H : u ∈ interior (Icc l r) := mem_interior_iff_mem_nhds.mpr hlr
    simpa only [interior_Icc] using H
  exact ⟨J,hJo,htJ,l,r,ε,hu',he,fun s hs v hv => hUV ⟨hJ hs,hlV hv⟩⟩

/-- Fix the neighborhoods and a common margin using only the reference
objective. The resulting bounds can be passed to `persistent_maximum`
for every perturbation satisfying its error hypotheses. -/
theorem reference_neighborhoods {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {L₀ : ℝ × X → ℝ} {K₀ : ℝ × ℝ → ℝ} {φ : ℝ → X} {t u : ℝ}
    (hL : Continuous L₀) (hopen : IsOpenMap φ)
    (hmax : ∀ x, x ≠ φ u → L₀ (t,x) < L₀ (t,φ u))
    (hK : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ K₀ z)
    (hc : fderiv ℝ (contactPartialU K₀) (t,u) (0,1) < 0)
    (hm : fderiv ℝ (contactPartialU K₀) (t,u) (1,0) ≠ 0) :
    ∃ J : Set ℝ, IsOpen J ∧ t ∈ J ∧ ∃ l r ε : ℝ, u ∈ Ioo l r ∧ 0 < ε ∧
      (∀ s ∈ J, ∀ x ∉ φ '' Ioo l r, L₀ (s,x) + 3*ε ≤ L₀ (s,φ u)) ∧
      ∀ s ∈ J, ∀ v ∈ Icc l r, ContDiffAt ℝ ∞ K₀ (s,v) ∧
        fderiv ℝ (contactPartialU K₀) (s,v) (0,1) ≤ -2*ε ∧
        2*ε ≤ |fderiv ℝ (contactPartialU K₀) (s,v) (1,0)| := by
  obtain ⟨J₁,hJ₁,ht₁,l,r,ε₁,hu,he₁,hder⟩ := local_stationary_margins hK hc hm
  obtain ⟨J₂,hJ₂,ht₂,ε₂,he₂,hgap⟩ := uniform_outside_gap hL
    (hopen _ isOpen_Ioo) (show φ u ∈ φ '' Ioo l r from ⟨u,hu,rfl⟩) hmax
  let ε := min ε₁ ε₂
  have he : 0 < ε := lt_min he₁ he₂
  refine ⟨J₁ ∩ J₂,hJ₁.inter hJ₂,⟨ht₁,ht₂⟩,l,r,ε,hu,he,?_,?_⟩
  · intro s hs x hx
    have H := hgap s hs.2 x hx
    have := min_le_right ε₁ ε₂
    dsimp only [ε]
    linarith
  · intro s hs v hv
    obtain ⟨hsm,hcv,hmv⟩ := hder s hs.1 v hv
    have H := min_le_left ε₁ ε₂
    exact ⟨hsm,by dsimp only [ε]; linarith,by dsimp only [ε]; linarith⟩

#print axioms reference_neighborhoods
#print axioms local_stationary_margins
#print axioms profile_reciprocal_chart
#print axioms reciprocal_kernel_overlap
#print axioms uniform_outside_gap
#print axioms extended_kernel_perturbation
#print axioms slice_deriv2
#print axioms gap_survives
#print axioms persistent_maximum

end
end KKM.SprayContactPersistence
