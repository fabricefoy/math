import OscillatoryCurvatureComparison
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Continuation of the oscillatory geodesic spray in the half-space. -/

open Filter Metric Set Real ContinuousLinearMap Function
open scoped unitInterval InnerProductSpace Topology ContDiff NNReal

set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

namespace KKM.VariationalFlow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Extend a smooth field from a neighborhood of a compact set to a field
with compact support, preserving its values on the compact set. -/
theorem exists_compact_extension {V : F → F} {K O : Set F} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hV : ∀ x ∈ O, ContDiffAt ℝ ∞ V x) :
    ∃ V₀ : F → F, ContDiff ℝ ∞ V₀ ∧ HasCompactSupport V₀ ∧ EqOn V₀ V K := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  let W := O ∩ ball (0 : F) (R+1)
  have hW : IsOpen W := hO.inter isOpen_ball
  have hKW : K ⊆ W := fun x hx => ⟨hKO hx,mem_ball_zero_iff.mpr ((hR x hx).trans_lt (lt_add_one R))⟩
  obtain ⟨U,hU,hKU,hcl⟩ := normal_exists_closure_subset hK.isClosed hW hKW
  obtain ⟨f,hf,hfs,hfpos⟩ := hU.exists_smooth_support_eq
  obtain ⟨g,hg,hgs,hgpos⟩ := hK.isClosed.isOpen_compl.exists_smooth_support_eq
  have hn (x : F) : f x + g x ≠ 0 := by
    have hn₁ := (hfpos (mem_range_self x)).1
    have hn₂ := (hgpos (mem_range_self x)).1
    by_cases hx : x ∈ K
    · have hfx : x ∈ support f := hf.symm ▸ hKU hx
      exact ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hn₁ (Ne.symm hfx)) hn₂)
    · have hgx : x ∈ support g := hg.symm ▸ hx
      exact ne_of_gt (add_pos_of_nonneg_of_pos hn₁ (lt_of_le_of_ne hn₂ (Ne.symm hgx)))
  let V₀ (x : F) := (f x / (f x + g x)) • V x
  have hzero : EqOn V₀ (fun _ => 0) Uᶜ := by
    intro x hx
    have hfx : f x = 0 := not_ne_iff.mp
      (fun he : x ∈ support f => hx (hf ▸ he))
    simp [V₀,hfx]
  have hs : support V₀ ⊆ U := by
    intro x hx
    exact not_not.mp (fun h => hx (hzero h))
  have hcd : ContDiff ℝ ∞ V₀ := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ O
    · exact (hfs.contDiffAt.div (hfs.add hgs).contDiffAt (hn x)).smul (hV x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds
          (show x ∉ closure U from fun h => hx (hcl h).1)) fun y hy =>
          hzero (show y ∉ U from fun h => hy (subset_closure h)))
  refine ⟨V₀,hcd,?_,?_⟩
  · exact (isCompact_closedBall (0 : F) (R+1)).of_isClosed_subset isClosed_closure
      ((closure_mono hs).trans (fun x hx => ball_subset_closedBall (hcl hx).2))
  · intro x hx
    have hfx : x ∈ support f := hf.symm ▸ hKU hx
    have hgx : g x = 0 := not_ne_iff.mp
      (fun h : x ∈ support g => (hg ▸ h : x ∈ Kᶜ) hx)
    change f x ≠ 0 at hfx
    simp [V₀,hgx,hfx]

/-- A bounded Lipschitz field has a solution on the whole unit interval. -/
theorem exists_bounded_field_solution {V : F → F} {L : ℝ≥0}
    (hL : LipschitzWith L V) {C : ℝ} (hC : 0 ≤ C) (hV : ∀ x, ‖V x‖ ≤ C) (z : F) :
    ∃ p : ℝ → F, p 0 = z ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt p (V (p t)) (Icc 0 1) t := by
  have h : IsPicardLindelof (fun _ => V) 0 0 1 z L C C :=
    ⟨⟨le_rfl,zero_le_one⟩,hC,fun _ _ => hL.lipschitzOnWith,fun _ _ => continuousOn_const,
      fun _ _ x _ => hV x,by norm_num⟩
  exact h.exists_forall_hasDerivWithinAt_Icc_eq z

/-- A compact trap yields existence on the unit interval when every solution
in the trap on a prefix ends in its interior. -/
theorem exists_trapped_solution {V : F → F} {K O : Set F}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hV : ∀ x ∈ O, ContDiffAt ℝ ∞ V x) {z : F} (hz : z ∈ interior K)
    (htrap : ∀ (p : ℝ → F) (b : ℝ), b ∈ Icc (0 : ℝ) 1 → p 0 = z →
      MapsTo p (Icc 0 b) K →
      (∀ t ∈ Icc 0 b, HasDerivWithinAt p (V (p t)) (Icc 0 b) t) → p b ∈ interior K) :
    ∃ p : ℝ → F, p 0 = z ∧ MapsTo p (Icc (0 : ℝ) 1) K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt p (V (p t)) (Icc 0 1) t := by
  obtain ⟨V₀,hcd,hs,hEq⟩ := exists_compact_extension hK hO hKO hV
  obtain ⟨L,hL⟩ := hcd.lipschitzWith_of_hasCompactSupport hs (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hcd.continuous
  obtain ⟨p,hp₀,hp⟩ := exists_bounded_field_solution hL ((norm_nonneg _).trans (hC z)) hC z
  have hcont : ContinuousOn p (Icc (0 : ℝ) 1) := fun t ht => (hp t ht).continuousWithinAt
  have hpK : MapsTo p (Icc (0 : ℝ) 1) (interior K) := by
    by_contra h
    have hne : (Icc (0 : ℝ) 1 ∩ p ⁻¹' (interior K)ᶜ).Nonempty := by
      by_cases he : (Icc (0 : ℝ) 1 ∩ p ⁻¹' (interior K)ᶜ).Nonempty
      · exact he
      exfalso
      apply h
      intro t ht
      exact not_not.mp (fun hn => he ⟨t,ht,hn⟩)
    have hco := isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc
      (isOpen_interior (s := K)).isClosed_compl) inter_subset_left
    obtain ⟨b,hb,hleast⟩ := hco.exists_isLeast hne
    have hb₀ : 0 < b := by
      rcases hb.1.1.eq_or_lt with he | hlt
      · exact False.elim (hb.2 (by simpa only [← he,hp₀] using hz))
      · exact hlt
    have hpre : MapsTo p (Ico 0 b) K := fun t ht => interior_subset (by
      exact not_not.mp (fun hbad =>
        (not_le_of_gt ht.2) (hleast ⟨⟨ht.1,ht.2.le.trans hb.1.2⟩,hbad⟩)))
    have hbK : p b ∈ K := by
      have hbcl : b ∈ closure (Ico (0 : ℝ) b) := by rw [closure_Ico hb₀.ne]; exact ⟨hb₀.le,le_rfl⟩
      have hh := hcont b hb.1 |>.mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hb.1.2))
      haveI : (𝓝[Ico (0 : ℝ) b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hbcl
      exact hK.isClosed.mem_of_tendsto hh.tendsto (eventually_of_mem self_mem_nhdsWithin hpre)
    have hmap : MapsTo p (Icc 0 b) K := fun t ht => by
      rcases ht.2.lt_or_eq with hlt | rfl
      · exact hpre ⟨ht.1,hlt⟩
      · exact hbK
    exact hb.2 (htrap p b hb.1 hp₀ hmap fun t ht => by
      rw [← hEq (hmap ht)]
      exact (hp t (Icc_subset_Icc_right hb.1.2 ht)).mono (Icc_subset_Icc_right hb.1.2))
  refine ⟨p,hp₀,hpK.mono_right interior_subset,?_⟩
  intro t ht
  rw [← hEq (interior_subset (hpK ht))]
  exact hp t ht

/-- Uniqueness for a smooth field on an open coordinate domain. -/
theorem smooth_field_solution_unique {V : F → F} {O : Set F} (hO : IsOpen O)
    (hV : ∀ z ∈ O, ContDiffAt ℝ ∞ V z) {p q : ℝ → F}
    (hm₁ : MapsTo p (Icc (0 : ℝ) 1) O) (hm₂ : MapsTo q (Icc (0 : ℝ) 1) O)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt p (V (p t)) (Icc 0 1) t)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (V (q t)) (Icc 0 1) t)
    (h₀ : p 0 = q 0) : EqOn p q (Icc (0 : ℝ) 1) := by
  have hc₁ : ContinuousOn p (Icc (0 : ℝ) 1) := fun t ht => (hp t ht).continuousWithinAt
  have hc₂ : ContinuousOn q (Icc (0 : ℝ) 1) := fun t ht => (hq t ht).continuousWithinAt
  have hK := (isCompact_Icc.image_of_continuousOn hc₁).union (isCompact_Icc.image_of_continuousOn hc₂)
  obtain ⟨V₀,hV₀,hs,hEq⟩ := exists_compact_extension hK hO
    (union_subset (image_subset_iff.mpr hm₁) (image_subset_iff.mpr hm₂)) hV
  obtain ⟨L,hL⟩ := hV₀.lipschitzWith_of_hasCompactSupport hs (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  apply ODE_solution_unique (fun _ => hL) hc₁ _ hc₂ _ h₀
  · intro t ht
    rw [hEq (Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht)))]
    exact (hp t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · intro t ht
    rw [hEq (Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht)))]
    exact (hq t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

end KKM.VariationalFlow

namespace KKM.OscillatoryHadamard

open OscillatoryMetric OscillatoryCollarSplit OscillatorySplitMinimization
open NormalChartLength GaussLemma VariationalFlow ShortGeodesicChart CovariantJacobi NoConjugatePoints
open OscillatoryKleinFan (Domain)
open private coord_abs ycoord met speed_lower_global speed_upper_global le_curveLength from OscillatoryHadamard
open private pairing_contDiffAt from OscillatoryCurvatureComparison

noncomputable section

private abbrev J := Icc (0 : ℝ) 1
abbrev Phase := XE × XE
abbrev phaseDomain (a δ : ℝ) : Set Phase := Prod.fst ⁻¹' (lengthConnection a δ).domain
abbrev field (a δ : ℝ) : Phase → Phase :=
  spray (christoffelAcceleration (lengthConnection a δ).Γ)

private theorem open_phaseDomain (a δ : ℝ) : IsOpen (phaseDomain a δ) :=
  (halfSpace_open.preimage toCoordinates.continuous).preimage continuous_fst

private theorem field_smooth (a δ : ℝ) {z : Phase} (hz : z ∈ phaseDomain a δ) :
    ContDiffAt ℝ ∞ (field a δ) z := by
  have H := (connection_contDiffAt a δ hz).comp z (contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst z)
  exact contDiffAt_snd.prodMk (((H.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg)

/-- Constant speed on any prefix controls its length and its final phase. -/
private theorem phase_prefix_bound {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    {p : ℝ → Phase} {t : ℝ} (ht : t ∈ J) (hm : MapsTo p (Icc 0 t) (phaseDomain a δ))
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt p (field a δ (p s)) (Icc 0 t) s) :
    let m := lengthConnection a δ
    let x : Domain := ⟨(p 0).1,hm ⟨le_rfl,ht.1⟩⟩
    let y : Domain := ⟨(p t).1,hm ⟨ht.1,le_rfl⟩⟩
    let B := √(m.g (p 0).1 (p 0).2 (p 0).2)
    lengthDist a δ x y ≤ B ∧ ‖(p t).2‖ ≤ 4*ycoord (p t).1*B := by
  let m := lengthConnection a δ
  let x : Domain := ⟨(p 0).1,hm ⟨le_rfl,ht.1⟩⟩
  let y : Domain := ⟨(p t).1,hm ⟨ht.1,le_rfl⟩⟩
  let B := √(m.g (p 0).1 (p 0).2 (p 0).2)
  change lengthDist a δ x y ≤ B ∧ ‖(p t).2‖ ≤ 4*ycoord (p t).1*B
  have hpos (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt (fun u => (p u).1) (p s).2 (Icc 0 t) s :=
    (ContinuousLinearMap.fst ℝ XE XE).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
  have hvel (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt (fun u => (p u).2)
      (-(m.Γ (p s).1 (p s).2 (p s).2)) (Icc 0 t) s :=
    (ContinuousLinearMap.snd ℝ XE XE).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
  have hsquare (s : ℝ) (hs : s ∈ Icc 0 t) :
      m.g (p s).1 (p s).2 (p s).2 = m.g (p 0).1 (p 0).2 (p 0).2 := by
    have H (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivWithinAt
        (fun v => m.g (p v).1 (p v).2 (p v).2) 0 (Icc 0 t) u := by
      simpa only [neg_add_cancel, map_zero, ContinuousLinearMap.zero_apply, add_zero] using
        m.pairing_deriv (hpos u hu) (hm hu) (hvel u hu) (hvel u hu)
    simpa only [norm_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' H (fun _ _ => norm_zero.le) s hs
  have hmaps : MapsTo (fun s : ℝ => s*t) J (Icc 0 t) := fun s hs =>
    ⟨mul_nonneg hs.1 ht.1,mul_le_of_le_one_left ht.1 hs.2⟩
  have hvc : ContinuousOn (fun s => (p s).2) (Icc 0 t) := fun s hs =>
    (hvel s hs).continuousWithinAt
  let Q : ChartCurve m.domain x y :=
    { pos := fun s => (p (s*t)).1
      vel := fun s => t • (p (s*t)).2
      start := by simp [x]
      finish := by simp [y]
      mem := fun s hs => hm (hmaps hs)
      deriv := fun s hs => by
        have hh : HasDerivWithinAt (fun u : ℝ => u*t) t J s := by
          simpa using ((hasDerivAt_id s).mul_const t).hasDerivWithinAt
        exact (hpos (s*t) (hmaps hs)).scomp s hh hmaps
      vel_cont := continuousOn_const.smul
        (hvc.comp (continuous_id.mul continuous_const).continuousOn hmaps) }
  have hQ : Q.length m.g = t*B := by
    unfold ChartCurve.length
    rw [intervalIntegral.integral_congr (g := fun _ => t*B) ?_,intervalIntegral.integral_const]
    · simp
    · intro s hs
      have hh := hmaps (by rwa [uIcc_of_le zero_le_one] at hs)
      change √(m.g (p (s*t)).1 (t • (p (s*t)).2) (t • (p (s*t)).2)) = t*B
      simp only [map_smul,smul_apply,smul_eq_mul,hsquare _ hh]
      rw [← mul_assoc,Real.sqrt_mul (mul_nonneg ht.1 ht.1),← sq,Real.sqrt_sq ht.1]
  have hB := (show 0 ≤ B from Real.sqrt_nonneg _)
  have H := le_curveLength (a := a) (δ := δ) Q
  change lengthDist a δ x y ≤ Q.length m.g at H
  refine ⟨H.trans (hQ.trans_le (mul_le_of_le_one_left hB ht.2)),?_⟩
  have hh := speed_lower_global ha hδ y.2 (p t).2
  change ‖(p t).2‖ / (4*ycoord (p t).1) ≤ √(m.g (p t).1 (p t).2 (p t).2) at hh
  rw [hsquare _ ⟨ht.1,le_rfl⟩] at hh
  exact ((div_le_iff₀ (mul_pos (by norm_num) y.2)).mp hh).trans_eq (mul_comm _ _)

private def phaseBox (lo R S : ℝ) : Set Phase :=
  ({x : XE | lo ≤ ycoord x} ∩ closedBall 0 R) ×ˢ closedBall 0 S

private theorem phaseBox_compact (lo R S : ℝ) : IsCompact (phaseBox lo R S) :=
  ((isCompact_closedBall _ _).of_isClosed_subset
    ((isClosed_le continuous_const ((continuous_apply 1).comp toCoordinates.continuous)).inter
      isClosed_closedBall) inter_subset_right).prod (isCompact_closedBall _ _)

private theorem phaseBox_convex (lo R S : ℝ) : Convex ℝ (phaseBox lo R S) := by
  let l := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp
    toCoordinates.toContinuousLinearMap
  exact ((convex_halfSpace_ge l.toLinearMap.isLinear lo).inter (convex_closedBall _ _)).prod
    (convex_closedBall _ _)

private theorem phaseBox_subset (a δ lo R S : ℝ) (hl : 0 < lo) :
    phaseBox lo R S ⊆ phaseDomain a δ := fun _ hx => hl.trans_le hx.1.1

private theorem phaseBox_interior {lo R S : ℝ} {z : Phase}
    (hlo : lo < ycoord z.1) (hR : ‖z.1‖ < R) (hS : ‖z.2‖ < S) :
    z ∈ interior (phaseBox lo R S) := by
  let U : Set Phase := ({x : XE | lo < ycoord x} ∩ ball 0 R) ×ˢ ball 0 S
  have hu : IsOpen U := ((isOpen_lt continuous_const
    ((continuous_apply 1).comp toCoordinates.continuous)).inter isOpen_ball).prod isOpen_ball
  exact (interior_maximal (show U ⊆ phaseBox lo R S from fun _ hx =>
    ⟨⟨(show lo < ycoord _ from hx.1.1).le,ball_subset_closedBall hx.1.2⟩,ball_subset_closedBall hx.2⟩) hu)
    ⟨⟨hlo,mem_ball_zero_iff.mpr hR⟩,mem_ball_zero_iff.mpr hS⟩

/-- Bounded initial phases bounded away from the zero-height boundary
have a common compact convex trap through time one. -/
theorem oscillatory_phase_trap {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    {c P B : ℝ} (hc : 0 < c) (hP : 0 < P) (hB : 0 ≤ B) :
    ∃ K : Set Phase, IsCompact K ∧ Convex ℝ K ∧ K ⊆ phaseDomain a δ ∧
      ∀ z : Phase, c ≤ ycoord z.1 → ‖z.1‖ ≤ P →
        √((lengthConnection a δ).g z.1 z.2 z.2) ≤ B →
        ∃ p : ℝ → Phase, p 0 = z ∧ MapsTo p J K ∧
          ∀ t ∈ J, HasDerivWithinAt p (field a δ (p t)) J t := by
  let R := P+4*Real.exp (Real.log P+(B+1))*(B+1)
  let d := Real.exp (Real.log c-(B+1))
  let S := 4*R*B
  let K := phaseBox (d/2) (R+1) (S+1)
  have hd : 0 < d := Real.exp_pos _
  have hK := phaseBox_compact (d/2) (R+1) (S+1)
  have hKO := phaseBox_subset a δ (d/2) (R+1) (S+1) (half_pos hd)
  refine ⟨K,hK,phaseBox_convex _ _ _,hKO,?_⟩
  intro z hz₁ hz₂ hz₃
  have hzpos : 0 < ycoord z.1 := hc.trans_le hz₁
  have hbound (p : ℝ → Phase) (t : ℝ) (ht : t ∈ J) (hp : p 0 = z)
      (hm : MapsTo p (Icc 0 t) (phaseDomain a δ))
      (hs : ∀ r ∈ Icc 0 t, HasDerivWithinAt p (field a δ (p r)) (Icc 0 t) r) :
      p t ∈ interior K := by
    obtain ⟨hL,hv⟩ := phase_prefix_bound ha hδ ht hm hs
    let x : Domain := ⟨(p 0).1,hm ⟨le_rfl,ht.1⟩⟩
    let y : Domain := ⟨(p t).1,hm ⟨ht.1,le_rfl⟩⟩
    have hL' : lengthDist a δ x y ≤ B := by
      refine hL.trans ?_
      rwa [hp]
    obtain ⟨hu,hy⟩ := coordinate_bounds ha hδ hL'
    have hnormx : ‖(p 0).1‖ ≤ P := hp ▸ hz₂
    have hyx : ycoord (p 0).1 ≤ P :=
      (le_abs_self _).trans ((coord_abs (p 0).1 1).trans hnormx)
    have hcy : c ≤ ycoord (p 0).1 := hp ▸ hz₁
    have hlogu := Real.log_le_log (hm ⟨le_rfl,ht.1⟩) hyx
    have hlogl := Real.log_le_log hc hcy
    have hD : dist (p 0).1 (p t).1 ≤ 4*Real.exp (Real.log P+(B+1))*(B+1) := by
      refine hu.trans ?_
      gcongr
    have hR : ‖(p t).1‖ ≤ R := by
      have H := norm_sub_le (p t).1 (p 0).1
      have H' := norm_le_insert' (p t).1 (p 0).1
      rw [dist_comm,dist_eq_norm] at hD
      dsimp [R]
      linarith only [H',hD,hnormx]
    have hlow : d ≤ ycoord (p t).1 := (Real.exp_le_exp.mpr (sub_le_sub_right hlogl _)).trans hy
    have hupper : ycoord (p t).1 ≤ R := (le_abs_self _).trans ((coord_abs (p t).1 1).trans hR)
    have hvel : ‖(p t).2‖ ≤ S := by
      refine hv.trans ?_
      rw [hp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hupper (by norm_num)) hz₃
        (Real.sqrt_nonneg _) (by dsimp [R]; positivity)
    exact phaseBox_interior ((half_lt_self hd).trans_le hlow)
      (hR.trans_lt (lt_add_one R)) (hvel.trans_lt (lt_add_one S))
  have hzK := hbound (fun _ => z) 0 ⟨le_rfl,zero_le_one⟩ rfl (fun _ _ => hzpos)
    (fun s hs => by
      rw [Icc_self,mem_singleton_iff] at hs
      subst s
      rw [Icc_self]
      have hh := ((hasDerivAt_id (0 : ℝ)).smul_const (field a δ z)).add_const z
      exact (by simpa only [one_smul] using hh.hasDerivWithinAt :
        HasDerivWithinAt (fun u : ℝ => u • field a δ z+z) (field a δ z) {0} 0).congr
          (fun s hs => by simp only [mem_singleton_iff] at hs; simp [hs]) (by simp))
  exact exists_trapped_solution hK (open_phaseDomain a δ) hKO
    (fun _ hz => field_smooth a δ hz) hzK
    (fun p t ht h₀ hm hd => hbound p t ht h₀ (hm.mono_right hKO) hd)

private theorem phase_unique {a δ : ℝ} {f g : ℝ → Phase}
    (hf : MapsTo f J (phaseDomain a δ)) (hg : MapsTo g J (phaseDomain a δ))
    (hf' : ∀ t ∈ J, HasDerivWithinAt f (field a δ (f t)) J t)
    (hg' : ∀ t ∈ J, HasDerivWithinAt g (field a δ (g t)) J t)
    (h₀ : f 0 = g 0) : EqOn f g J :=
  smooth_field_solution_unique (open_phaseDomain a δ) (fun _ hz => field_smooth a δ hz)
    hf hg hf' hg' h₀

private theorem local_phase_trap {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    {z : Phase} (hz : z ∈ phaseDomain a δ) :
    ∃ (U K : Set Phase), IsOpen U ∧ z ∈ U ∧ IsCompact K ∧ Convex ℝ K ∧
      K ⊆ phaseDomain a δ ∧
      ∀ w ∈ U, ∃ p : ℝ → Phase, p 0 = w ∧ MapsTo p J K ∧
        ∀ t ∈ J, HasDerivWithinAt p (field a δ (p t)) J t := by
  let m := lengthConnection a δ
  let G (w : Phase) := √(m.g w.1 w.2 w.2)
  let c := ycoord z.1 / 2
  let P := ‖z.1‖+1
  let B := G z+1
  have hy : 0 < ycoord z.1 := hz
  have hc : 0 < c := half_pos hy
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : 0 ≤ B := by dsimp [B,G]; positivity
  have hG : ContinuousAt G z := by
    have hg := (pairing_contDiffAt a δ hz).comp z (contDiffAt_fst : ContDiffAt ℝ 2 Prod.fst z)
    exact Real.continuous_sqrt.continuousAt.comp
      (((hg.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).continuousAt)
  have hc' : c < ycoord z.1 := half_lt_self hy
  have hnear : ∀ᶠ w : Phase in 𝓝 z, c ≤ ycoord w.1 ∧ ‖w.1‖ ≤ P ∧ G w ≤ B := by
    have hyc : ContinuousAt (fun w : Phase => ycoord w.1) z :=
      ((continuous_apply 1).comp (toCoordinates.continuous.comp continuous_fst)).continuousAt
    filter_upwards [hyc (Ioi_mem_nhds hc'),
      continuous_fst.norm.continuousAt (Iio_mem_nhds (lt_add_one ‖z.1‖)),
      hG (Iio_mem_nhds (lt_add_one (G z)))] with w hw₁ hw₂ hw₃
    exact ⟨(show c < ycoord w.1 from hw₁).le,(show ‖w.1‖ < P from hw₂).le,(show G w < B from hw₃).le⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨K,hK,hcv,hKO,hpath⟩ := oscillatory_phase_trap ha hδ hc hP hB
  exact ⟨ball z r,K,isOpen_ball,mem_ball_self hr,hK,hcv,hKO,
    fun w hw => hpath w (hball hw).1 (hball hw).2.1 (hball hw).2.2⟩

private theorem phase_exists {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    {z : Phase} (hz : z ∈ phaseDomain a δ) :
    ∃ p : ℝ → Phase, p 0 = z ∧ MapsTo p J (phaseDomain a δ) ∧
      ∀ t ∈ J, HasDerivWithinAt p (field a δ (p t)) J t := by
  obtain ⟨U,K,_,hzU,_,_,hKO,h⟩ := local_phase_trap ha hδ hz
  obtain ⟨p,hp,hm,hd⟩ := h z hzU
  exact ⟨p,hp,hm.mono_right hKO,hd⟩

/-- The time-one flow of the geodesic spray, defined at every phase in the half-space. -/
def globalPhase {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J) (z : Phase) : ℝ → Phase := by
  classical
  exact if hz : z ∈ phaseDomain a δ then (phase_exists ha hδ hz).choose else fun _ => z

theorem globalPhase_spec {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    {z : Phase} (hz : z ∈ phaseDomain a δ) :
    globalPhase ha hδ z 0 = z ∧ MapsTo (globalPhase ha hδ z) J (phaseDomain a δ) ∧
      ∀ t ∈ J, HasDerivWithinAt (globalPhase ha hδ z)
        (field a δ (globalPhase ha hδ z t)) J t := by
  simpa only [globalPhase,dif_pos hz] using (phase_exists ha hδ hz).choose_spec

theorem globalPhase_eq_of_solution {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    {z : Phase} (hz : z ∈ phaseDomain a δ) {p : ℝ → Phase} (h₀ : p 0 = z)
    (hm : MapsTo p J (phaseDomain a δ))
    (hd : ∀ t ∈ J, HasDerivWithinAt p (field a δ (p t)) J t) :
    EqOn (globalPhase ha hδ z) p J := by
  obtain ⟨h₁,hf,hf'⟩ := globalPhase_spec ha hδ hz
  exact phase_unique hf hm hf' hd (h₁.trans h₀.symm)

theorem globalPhase_variation {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    {z : Phase} (hz : z ∈ phaseDomain a δ) :
    (∀ t ∈ J, ContDiffAt ℝ ∞ (fun w => globalPhase ha hδ w t) z) ∧
    ∃ D : ℝ → Phase →L[ℝ] Phase, D 0 = ContinuousLinearMap.id ℝ Phase ∧
      ∀ t ∈ J, HasFDerivAt (fun w => globalPhase ha hδ w t) (D t) z ∧
        HasDerivWithinAt D ((fderiv ℝ (field a δ) (globalPhase ha hδ z t)).comp (D t)) J t := by
  obtain ⟨U,K,ho,hzU,hK,hcv,hKO,h⟩ := local_phase_trap ha hδ hz
  have hz' (w : Phase) (hw : w ∈ U) : w ∈ phaseDomain a δ := by
    obtain ⟨p,hp,hm,_⟩ := h w hw
    exact hp ▸ hKO (hm ⟨le_rfl,zero_le_one⟩)
  have hin (w : Phase) (hw : w ∈ U) (t : ℝ) (ht : t ∈ J) : globalPhase ha hδ w t ∈ K := by
    obtain ⟨p,hp,hm,hd⟩ := h w hw
    rw [globalPhase_eq_of_solution ha hδ (hz' w hw) hp (hm.mono_right hKO) hd ht]
    exact hm ht
  have h₀ (w : Phase) (hw : w ∈ U) := (globalPhase_spec ha hδ (hz' w hw)).1
  have hD (w : Phase) (hw : w ∈ U) := (globalPhase_spec ha hδ (hz' w hw)).2.2
  have hf (w : Phase) (hw : w ∈ phaseDomain a δ) := field_smooth a δ hw
  obtain ⟨_,D,_,hvar⟩ := compact_variation zero_le_one hK hcv ho hKO hf hin h₀ hD
  exact ⟨fun t ht => (smooth_flow zero_le_one hK hcv ho hKO hf hin h₀ hD ht).contDiffAt (ho.mem_nhds hzU),
    D z,(hvar z hzU).1,fun t ht => ⟨(hvar z hzU).2 t ht |>.2.1,(hvar z hzU).2 t ht |>.1⟩⟩

abbrev radialExp {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J) (b : Domain) (v : XE) : XE :=
  (globalPhase ha hδ (b,v) 1).1

private theorem radialExp_mem {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (b : Domain) (v : XE) : radialExp ha hδ b v ∈ (lengthConnection a δ).domain :=
  (globalPhase_spec ha hδ (z := ((b : XE),v)) b.2).2.1 ⟨zero_le_one,le_rfl⟩

private theorem radialExp_zero {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J) (b : Domain) :
    radialExp ha hδ b 0 = (b : XE) := by
  have H := globalPhase_eq_of_solution ha hδ (z := ((b : XE),0)) b.2
    (p := fun _ => ((b : XE),0)) rfl (fun _ _ => b.2)
    (fun t _ => by simpa [spray,christoffelAcceleration] using
      (hasDerivWithinAt_const t J ((b : XE),(0 : XE))))
  exact congrArg Prod.fst (H ⟨zero_le_one,le_rfl⟩)

private theorem radialExp_smooth {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J) (b : Domain) :
    ContDiff ℝ ∞ (radialExp ha hδ b) := contDiff_iff_contDiffAt.mpr fun v =>
  contDiffAt_fst.comp v (((globalPhase_variation ha hδ (z := ((b : XE),v)) b.2).1 1
    ⟨zero_le_one,le_rfl⟩).comp v (contDiffAt_const.prodMk contDiffAt_id))

abbrev NonpositiveMetric (a δ : ℝ) : Prop :=
  ∀ (z : Domain) (v w : XE),
    let m := lengthConnection a δ
    m.g z (curvature m.Γ z v w) w ≤ 0

/-- The differential of the exponential map expands metric tangent norms. -/
theorem radialExp_derivative {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) (v : XE) :
    ∃ L : XE ≃L[ℝ] XE,
      HasFDerivAt (radialExp ha hδ b) (L : XE →L[ℝ] XE) v ∧
      ∀ w : XE, √((lengthConnection a δ).g b w w) ≤
        √((lengthConnection a δ).g (radialExp ha hδ b v) (L w) (L w)) := by
  let m := lengthConnection a δ
  let z : Phase := (b,v)
  let p := globalPhase ha hδ z
  have hz : z ∈ phaseDomain a δ := b.2
  obtain ⟨h₀,hm,hp⟩ := globalPhase_spec ha hδ hz
  obtain ⟨_,D,hD₀,hD⟩ := globalPhase_variation ha hδ hz
  let L : XE →L[ℝ] XE := (ContinuousLinearMap.fst ℝ XE XE).comp ((D 1).comp (ContinuousLinearMap.inr ℝ XE XE))
  have hL : HasFDerivAt (radialExp ha hδ b) L v := by
    have H₀ : HasFDerivAt (fun w : XE => ((b : XE),w)) (ContinuousLinearMap.inr ℝ XE XE) v := by
      simpa only [ContinuousLinearMap.inr] using
        (hasFDerivAt_const (𝕜 := ℝ) (b : XE) v).prodMk (hasFDerivAt_id v)
    have H := ((hD 1 ⟨zero_le_one,le_rfl⟩).1).comp v H₀
    have H' : HasFDerivAt (fun w : XE => globalPhase ha hδ ((b : XE),w) 1)
        ((D 1).comp (ContinuousLinearMap.inr ℝ XE XE)) v := H
    exact (ContinuousLinearMap.fst ℝ XE XE).hasFDerivAt.comp v H'
  have he (w : XE) : √(m.g b w w) ≤ √(m.g (radialExp ha hδ b v) (L w) (L w)) := by
    let Y₀ (t : ℝ) := D t (0,w)
    let Y := toCovariant m.Γ p Y₀
    let ev : (Phase →L[ℝ] Phase) →L[ℝ] Phase := ContinuousLinearMap.apply ℝ Phase (0,w)
    have hY := (phaseJacobi_iff_covariant_on hp
      (fun t ht => (connection_contDiffAt a δ (hm ht)).differentiableAt (by simp))
      (fun t ht => eventually_of_mem ((halfSpace_open.preimage toCoordinates.continuous).mem_nhds (hm ht))
        (fun u hu => m.torsion_free u hu)) Y₀).mp (fun t ht =>
          ev.hasFDerivAt.comp_hasDerivWithinAt t (hD t ht).2)
    have hnon (t : ℝ) (ht : t ∈ J) (u : XE) : 0 ≤ m.g (p t).1 u u := by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · exact (Real.sqrt_pos.mp ((div_pos (norm_pos_iff.mpr hu)
          (mul_pos (by norm_num) (hm ht))).trans_le (speed_lower_global ha hδ (hm ht) u))).le
    have hY0 : (Y 0).1 = 0 := by simp [Y,Y₀,toCovariant,hD₀]
    have H := jacobi_norm_lower m (γ := p) (Y := Y) hp (fun t ht => hm ht) hnon
      (fun t ht u => hsec ⟨(p t).1,hm ht⟩ (p t).2 u) hY hY0
      (t := 1) ⟨zero_le_one,le_rfl⟩
    have hstart : (p 0).1 = b := congrArg Prod.fst h₀
    have hY₀ : (Y 0).2 = w := by simp [Y,Y₀,toCovariant,hD₀]
    have hend : (Y 1).1 = L w := rfl
    rw [one_mul,hstart,hY₀,hend] at H
    exact H
  have hinj : Injective L := by
    intro x y heq
    apply sub_eq_zero.mp
    have H := he (x-y)
    have hLxy : L (x-y) = 0 := by rw [map_sub,heq,sub_self]
    rw [hLxy,map_zero,Real.sqrt_zero] at H
    have hspeed := speed_lower_global ha hδ b.2 (x-y)
    have H' := (show ‖x-y‖ / (4*ycoord b) ≤ √(m.g b (x-y) (x-y)) from hspeed).trans H
    exact norm_le_zero_iff.mp ((div_le_iff₀ (mul_pos (by norm_num) b.2)).mp H' |>.trans_eq (zero_mul _))
  let L' := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj,LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  exact ⟨L',hL,he⟩

private abbrev inverseField (f : XE → XE) (b : XE) (z : Phase) : Phase :=
  (0,(fderiv ℝ f z.2).inverse (z.1-b))

private theorem inverseField_smooth {f : XE → XE} (hf : ContDiff ℝ ∞ f)
    (hi : ∀ v, ∃ E : XE ≃L[ℝ] XE, fderiv ℝ f v = E) (b : XE) :
    ContDiff ℝ ∞ (inverseField f b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨E,hE⟩ := hi z.2
  have H : ContDiffAt ℝ ∞ (fun w : Phase => fderiv ℝ f w.2) z :=
    (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt.comp z
    (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd z)
  have HI₀ : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (XE →L[ℝ] XE) → XE →L[ℝ] XE)
      (fderiv ℝ f z.2) := hE.symm ▸ contDiffAt_map_inverse E
  have HI : ContDiffAt ℝ ∞ (fun w : Phase => (fderiv ℝ f w.2).inverse) z :=
    ContDiffAt.comp (f := fun w : Phase => fderiv ℝ f w.2)
      (g := (ContinuousLinearMap.inverse : (XE →L[ℝ] XE) → XE →L[ℝ] XE)) z HI₀ H
  exact contDiffAt_const.prodMk (HI.clm_apply (contDiffAt_fst.sub contDiffAt_const))

private theorem inverseField_projects {f : XE → XE} (hf : ContDiff ℝ ∞ f)
    (hi : ∀ v, ∃ E : XE ≃L[ℝ] XE, fderiv ℝ f v = E) {b : XE}
    {p : ℝ → Phase} {T : ℝ} (hd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt p (inverseField f b (p t)) (Icc 0 T) t) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (p s).1 = (p 0).1 ∧ f (p s).2 = f (p 0).2 + s • ((p 0).1-b) := by
  have hfirst (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun u => (p u).1) 0 (Icc 0 T) t :=
    (ContinuousLinearMap.fst ℝ XE XE).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  have hq (t : ℝ) (ht : t ∈ Icc 0 T) : (p t).1 = (p 0).1 := by
    simpa only [norm_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' hfirst (fun _ _ => norm_zero.le) t ht
  have hf' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun u => f (p u).2)
      ((p 0).1-b) (Icc 0 T) t := by
    obtain ⟨E,hE⟩ := hi (p t).2
    have H := ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivWithinAt t
      ((ContinuousLinearMap.snd ℝ XE XE).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht))
    change HasDerivWithinAt (fun u => f (p u).2)
      (fderiv ℝ f (p t).2 ((fderiv ℝ f (p t).2).inverse ((p t).1-b))) (Icc 0 T) t at H
    simpa only [hE,ContinuousLinearMap.inverse_equiv,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,hq t ht] using H
  have hsub (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt
      (fun u => f (p u).2 - u • ((p 0).1-b)) 0 (Icc 0 T) t := by
    simpa only [one_smul,sub_self] using
      (hf' t ht).sub (((hasDerivAt_id t).smul_const ((p 0).1-b)).hasDerivWithinAt)
  have hzero := norm_image_sub_le_of_norm_deriv_le_segment' hsub (fun _ _ => norm_zero.le) s hs
  have H : f (p s).2 - s • ((p 0).1-b) = f (p 0).2 := by
    simpa only [norm_zero,zero_mul,norm_le_zero_iff,sub_eq_zero,zero_smul,sub_zero] using hzero
  exact ⟨hq s hs,sub_eq_iff_eq_add.mp H⟩

private theorem inverseField_unique {f : XE → XE} (hf : ContDiff ℝ ∞ f)
    (hi : ∀ v, ∃ E : XE ≃L[ℝ] XE, fderiv ℝ f v = E) (b : XE)
    {p q : ℝ → Phase} (hp : ∀ t ∈ J, HasDerivWithinAt p (inverseField f b (p t)) J t)
    (hq : ∀ t ∈ J, HasDerivWithinAt q (inverseField f b (q t)) J t) (h₀ : p 0 = q 0) :
    EqOn p q J := by
  exact smooth_field_solution_unique isOpen_univ
    (fun z _ => (inverseField_smooth hf hi b).contDiffAt (x := z))
    (mapsTo_univ _ _) (mapsTo_univ _ _) hp hq h₀

private theorem radialExp_inverse_bound {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) (v w : XE) :
    ‖(fderiv ℝ (radialExp ha hδ b) v).inverse w‖ ≤
      (16*ycoord b)*‖w‖/ycoord (radialExp ha hδ b v) := by
  obtain ⟨E,hE,hbound⟩ := radialExp_derivative ha hδ hsec b v
  have hx := speed_lower_global ha hδ b.2 (E.symm w)
  have hp : 0 < ycoord (radialExp ha hδ b v) := radialExp_mem ha hδ b v
  have hy := speed_upper_global ha hδ hp w
  have H := hbound (E.symm w)
  rw [E.apply_symm_apply] at H
  rw [hE.fderiv,ContinuousLinearMap.inverse_equiv]
  have HH := (div_le_iff₀ (mul_pos (by norm_num) b.2)).mp (hx.trans (H.trans hy))
  exact HH.trans_eq (by ring)

private theorem local_lift_trap {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) {q : XE}
    (hq : q ∈ (lengthConnection a δ).domain) :
    let V := inverseField (radialExp ha hδ b) b
    ∃ (U K : Set Phase), IsOpen U ∧ (q,0) ∈ U ∧ IsCompact K ∧ Convex ℝ K ∧
      ∀ z ∈ U, ∃ p : ℝ → Phase, p 0 = z ∧ MapsTo p J K ∧
        ∀ t ∈ J, HasDerivWithinAt p (V (p t)) J t := by
  let f := radialExp ha hδ b
  let V := inverseField f b
  have hf := radialExp_smooth ha hδ b
  have hi (v : XE) : ∃ E : XE ≃L[ℝ] XE, fderiv ℝ f v = E := by
    obtain ⟨E,hE,_⟩ := radialExp_derivative ha hδ hsec b v
    exact ⟨E,hE.fderiv⟩
  let c := min (ycoord b) (ycoord q)/2
  have hc : 0 < c := half_pos (lt_min b.2 hq)
  have hc₁ : c < ycoord b := (half_lt_self (lt_min b.2 hq)).trans_le (min_le_left _ _)
  have hc₂ : c < ycoord q := (half_lt_self (lt_min b.2 hq)).trans_le (min_le_right _ _)
  let M := ‖q-(b : XE)‖+1
  let C := (16*ycoord b)*M/c
  have hb : 0 < ycoord b := b.2
  have hC : 0 ≤ C := by dsimp [C,M]; positivity
  let R := C+2
  let K := closedBall ((q,0) : Phase) R
  have h₁ : Continuous (fun z : Phase => ycoord (f z.2)) :=
    (continuous_apply 1).comp (toCoordinates.continuous.comp (hf.continuous.comp continuous_snd))
  have h₂ : Continuous (fun z : Phase => ycoord (f z.2+(z.1-(b : XE)))) :=
    (continuous_apply 1).comp (toCoordinates.continuous.comp
      ((hf.continuous.comp continuous_snd).add (continuous_fst.sub continuous_const)))
  have hb₀ : f 0 = b := radialExp_zero ha hδ b
  have hnear : ∀ᶠ z : Phase in 𝓝 (q,0), c ≤ ycoord (f z.2) ∧ c ≤ ycoord (f z.2+(z.1-(b : XE))) ∧
      ‖z.1-(b : XE)‖ ≤ M ∧ ‖z.1-q‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 := by
    have H₁ : c < ycoord (f (0 : XE)) := hb₀ ▸ hc₁
    have H₂ : c < ycoord (f (0 : XE)+(q-(b : XE))) := by simpa [hb₀,add_sub_cancel] using hc₂
    filter_upwards [h₁.continuousAt (Ioi_mem_nhds H₁),h₂.continuousAt (Ioi_mem_nhds H₂),
      (continuous_fst.sub (continuous_const (y := (b : XE)))).norm.continuousAt
        (Iio_mem_nhds (lt_add_one ‖q-(b : XE)‖)),
      (continuous_fst.sub (continuous_const (y := q))).norm.continuousAt
        (Iio_mem_nhds (show ‖q-q‖ < (1 : ℝ) by simp)),
      continuous_snd.norm.continuousAt (Iio_mem_nhds (show ‖(0 : XE)‖ < (1 : ℝ) by simp))] with z h₁ h₂ h₃ h₄ h₅
    exact ⟨(show c < ycoord (f z.2) from h₁).le,
      (show c < ycoord (f z.2+(z.1-(b : XE))) from h₂).le,
      (show ‖z.1-(b : XE)‖ < M from h₃).le,(show ‖z.1-q‖ < 1 from h₄).le,
      (show ‖z.2‖ < 1 from h₅).le⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ball (q,0) r,K,isOpen_ball,mem_ball_self hr,isCompact_closedBall _ _,convex_closedBall _ _,?_⟩
  intro z hz
  obtain ⟨hz₁,hz₂,hz₃,hz₄,hz₅⟩ := hball hz
  have inside (p : Phase) (h₁ : ‖p.1-q‖ ≤ 1) (h₂ : ‖p.2‖ ≤ C+1) : p ∈ interior K := by
    have hball : p ∈ ball ((q,0) : Phase) R := by
      change max ‖p.1-q‖ ‖p.2-0‖ < R
      rw [sub_zero,max_lt_iff]
      exact ⟨h₁.trans_lt (by dsimp [R]; linarith),h₂.trans_lt (by dsimp [R]; linarith)⟩
    exact (interior_maximal ball_subset_closedBall isOpen_ball) hball
  refine exists_trapped_solution (isCompact_closedBall _ _) isOpen_univ (subset_univ _)
    (fun z _ => (inverseField_smooth hf hi b).contDiffAt (x := z))
    (inside z hz₄ (hz₅.trans (by linarith))) ?_
  intro p t ht h₀ _ hp
  have hproj (s : ℝ) (hs : s ∈ Icc 0 t) :
      (p s).1 = z.1 ∧ f (p s).2 = f z.2 + s • (z.1-(b : XE)) := by
    simpa only [h₀] using inverseField_projects hf hi hp hs
  have hlow (s : ℝ) (hs : s ∈ Icc 0 t) : c ≤ ycoord (f (p s).2) := by
    rw [(hproj s hs).2]
    have H : ycoord (f z.2 + s • (z.1-(b : XE))) =
        (1-s)*ycoord (f z.2)+s*ycoord (f z.2+(z.1-(b : XE))) := by
      simp only [ycoord,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [H]
    have HH := add_le_add (mul_le_mul_of_nonneg_left hz₁ (sub_nonneg.mpr (hs.2.trans ht.2)))
      (mul_le_mul_of_nonneg_left hz₂ hs.1)
    linarith only [HH]
  have hv (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt (fun u => (p u).2)
      ((fderiv ℝ f (p s).2).inverse (z.1-(b : XE))) (Icc 0 t) s := by
    have H := (ContinuousLinearMap.snd ℝ XE XE).hasFDerivAt.comp_hasDerivWithinAt s (hp s hs)
    change HasDerivWithinAt (fun u => (p u).2)
      ((fderiv ℝ f (p s).2).inverse ((p s).1-(b : XE))) (Icc 0 t) s at H
    rwa [(hproj s hs).1] at H
  have hbound (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖(fderiv ℝ f (p s).2).inverse (z.1-(b : XE))‖ ≤ C := by
    refine (radialExp_inverse_bound ha hδ hsec b (p s).2 (z.1-(b : XE))).trans ?_
    dsimp [C]
    exact (div_le_div_of_nonneg_left (by positivity) hc (hlow s hs)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz₃ (by positivity)) hc.le)
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hv
    (fun s hs => hbound s (Ico_subset_Icc_self hs)) t ⟨ht.1,le_rfl⟩
  rw [h₀,sub_zero] at H
  have H₂ := H.trans (mul_le_of_le_one_right hC ht.2)
  have Hv : ‖(p t).2‖ ≤ C+1 := by
    rw [← sub_add_cancel (p t).2 z.2]
    exact (norm_add_le _ _).trans (add_le_add H₂ hz₅)
  exact inside (p t) (by rwa [(hproj t ⟨ht.1,le_rfl⟩).1]) Hv

private theorem radialLift_exists {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) {q : XE}
    (hq : q ∈ (lengthConnection a δ).domain) :
    ∃ p : ℝ → Phase, p 0 = (q,0) ∧
      ∀ t ∈ J, HasDerivWithinAt p (inverseField (radialExp ha hδ b) b (p t)) J t := by
  obtain ⟨U,_,_,hqU,_,_,h⟩ := local_lift_trap ha hδ hsec b hq
  obtain ⟨p,h₀,_,hp⟩ := h (q,0) hqU
  exact ⟨p,h₀,hp⟩

private def radialLift {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) (q : XE) : ℝ → Phase := by
  classical
  exact if hq : q ∈ (lengthConnection a δ).domain then (radialLift_exists ha hδ hsec b hq).choose
    else fun _ => (q,0)

private theorem radialLift_spec {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) {q : XE}
    (hq : q ∈ (lengthConnection a δ).domain) :
    radialLift ha hδ hsec b q 0 = (q,0) ∧
      ∀ t ∈ J, HasDerivWithinAt (radialLift ha hδ hsec b q)
        (inverseField (radialExp ha hδ b) b (radialLift ha hδ hsec b q t)) J t := by
  simpa only [radialLift,dif_pos hq] using (radialLift_exists ha hδ hsec b hq).choose_spec

/-- The inverse is constructed by integrating the inverse differential
over the straight segment in the coordinate half-space. -/
def radialLog {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) (q : XE) : XE :=
  (radialLift ha hδ hsec b q 1).2

theorem radialLog_smooth {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) {q : XE} (hq : q ∈ (lengthConnection a δ).domain) :
    ContDiffAt ℝ ∞ (radialLog ha hδ hsec b) q := by
  classical
  let f := radialExp ha hδ b
  let V := inverseField f b
  have hf := radialExp_smooth ha hδ b
  have hi (v : XE) : ∃ E : XE ≃L[ℝ] XE, fderiv ℝ f v = E := by
    obtain ⟨E,hE,_⟩ := radialExp_derivative ha hδ hsec b v
    exact ⟨E,hE.fderiv⟩
  have hV := inverseField_smooth hf hi b
  obtain ⟨U,K,ho,hqU,hK,hcv,h⟩ := local_lift_trap ha hδ hsec b hq
  let p (z : Phase) := if hz : z ∈ U then (h z hz).choose else fun _ => z
  have hp (z : Phase) (hz : z ∈ U) :
      p z 0 = z ∧ MapsTo (p z) J K ∧
        ∀ t ∈ J, HasDerivWithinAt (p z) (V (p z t)) J t := by
    simpa only [p,dif_pos hz] using (h z hz).choose_spec
  have H := smooth_flow zero_le_one hK hcv ho (subset_univ K)
    (fun z _ => hV.contDiffAt (x := z)) (fun z hz t ht => (hp z hz).2.1 ht)
    (fun z hz => (hp z hz).1) (fun z hz => (hp z hz).2.2)
    (t := 1) ⟨zero_le_one,le_rfl⟩
  have hS : ContDiffAt ℝ ∞ (fun w : XE => (p (w,0) 1).2) q :=
    contDiffAt_snd.comp q ((H.contDiffAt (ho.mem_nhds hqU)).comp q (contDiffAt_id.prodMk contDiffAt_const))
  apply hS.congr_of_eventuallyEq
  have hqo : IsOpen (lengthConnection a δ).domain := halfSpace_open.preimage toCoordinates.continuous
  have hne : ∀ᶠ w : XE in 𝓝 q, (w,(0 : XE)) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually (ho.mem_nhds hqU)
  filter_upwards [hne,hqo.mem_nhds hq] with w hw hw'
  have hl := radialLift_spec ha hδ hsec b hw'
  exact congrArg Prod.snd
    (inverseField_unique hf hi b hl.2 (hp (w,0) hw).2.2 (hl.1.trans (hp (w,0) hw).1.symm)
      ⟨zero_le_one,le_rfl⟩)

theorem radialExp_log {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) {q : XE} (hq : q ∈ (lengthConnection a δ).domain) :
    radialExp ha hδ b (radialLog ha hδ hsec b q) = q := by
  have hi (v : XE) : ∃ E : XE ≃L[ℝ] XE, fderiv ℝ (radialExp ha hδ b) v = E := by
    obtain ⟨E,hE,_⟩ := radialExp_derivative ha hδ hsec b v
    exact ⟨E,hE.fderiv⟩
  obtain ⟨h₀,hD⟩ := radialLift_spec ha hδ hsec b hq
  have H := (inverseField_projects (radialExp_smooth ha hδ b) hi hD (s := 1) ⟨zero_le_one,le_rfl⟩).2
  simpa only [radialLog,h₀,one_smul,radialExp_zero,add_sub_cancel] using H

theorem radialLog_exp {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) (v : XE) :
    radialLog ha hδ hsec b (radialExp ha hδ b v) = v := by
  let f := radialExp ha hδ b
  let g := radialLog ha hδ hsec b
  have hc : Continuous (g ∘ f) := continuous_iff_continuousAt.mpr fun w =>
    (radialLog_smooth ha hδ hsec b (radialExp_mem ha hδ b w)).continuousAt.comp
      (radialExp_smooth ha hδ b).continuous.continuousAt
  have hi : IsLocallyInjective f := by
    intro w
    obtain ⟨E,hE,_⟩ := radialExp_derivative ha hδ hsec b w
    have hs := (radialExp_smooth ha hδ b).contDiffAt (x := w)
    let e := hs.toPartialHomeomorph f hE (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    refine ⟨e.source,e.open_source,hs.mem_toPartialHomeomorph_source hE (by simp),?_⟩
    simpa only [e,hs.toPartialHomeomorph_coe hE (by simp)] using e.injOn
  have he : f ∘ (g ∘ f) = f ∘ id := funext fun w => radialExp_log ha hδ hsec b (radialExp_mem ha hδ b w)
  have h₀ : (g ∘ f) 0 = id 0 := by
    change g (f 0) = 0
    rw [show f 0 = (b : XE) from radialExp_zero ha hδ b]
    have hspec := radialLift_spec ha hδ hsec b b.2
    have hj (w : XE) : ∃ E : XE ≃L[ℝ] XE, fderiv ℝ f w = E := by
      obtain ⟨E,hE,_⟩ := radialExp_derivative ha hδ hsec b w
      exact ⟨E,hE.fderiv⟩
    have hp (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt (fun _ => ((b : XE),(0 : XE)))
        (inverseField f b (b,0)) J t := by
      simpa only [inverseField,sub_self,map_zero] using hasDerivWithinAt_const t J ((b : XE),(0 : XE))
    exact congrArg Prod.snd (inverseField_unique (radialExp_smooth ha hδ b) hj b hspec.2 hp hspec.1
      ⟨zero_le_one,le_rfl⟩)
  exact congrFun ((T2Space.isSeparatedMap f).eq_of_comp_eq hi hc continuous_id he 0 h₀) v

/-- At each time the radial phase depends smoothly on the terminal point. -/
theorem radial_phase_smooth {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b : Domain) {q : XE} (hq : q ∈ (lengthConnection a δ).domain)
    {t : ℝ} (ht : t ∈ J) : ContDiffAt ℝ ∞
      (fun r : XE => globalPhase ha hδ (b,radialLog ha hδ hsec b r) t) q := by
  have h : ContDiffAt ℝ ∞ (fun r : XE => ((b : XE),radialLog ha hδ hsec b r)) q :=
    contDiffAt_const.prodMk (radialLog_smooth ha hδ hsec b hq)
  have H := (globalPhase_variation ha hδ (z := ((b : XE),radialLog ha hδ hsec b q)) b.2).1 t ht
  exact ContDiffAt.comp (f := fun r : XE => ((b : XE),radialLog ha hδ hsec b r))
    (g := fun w : Phase => globalPhase ha hδ w t) q H h

/-- The radial phase represents the minimizing length-metric chord. -/
theorem radial_phase_minimizes {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) (b q : Domain) :
    ∃ C : ChartCurve (lengthConnection a δ).domain b q,
      EqOn (fun t => (C.pos t,C.vel t))
        (globalPhase ha hδ (b,radialLog ha hδ hsec b q)) J ∧
      (∀ t ∈ J, HasDerivWithinAt C.vel
        (-(lengthConnection a δ).Γ (C.pos t) (C.vel t) (C.vel t)) J t) ∧
      C.length (lengthConnection a δ).g = lengthDist a δ b q := by
  obtain ⟨γ,hx,hy,hγ⟩ := exists_metric_segment ha hδ b q
  obtain ⟨C,_,hC,hL,_⟩ := affine_representation ha hδ γ hx hy hγ
  have H := globalPhase_eq_of_solution ha hδ (z := ((b : XE),C.vel 0)) b.2
    (p := fun t => (C.pos t,C.vel t)) (Prod.ext C.start rfl)
    (fun t ht => C.mem ht) (fun t ht => (C.deriv t ht).prodMk (hC t ht))
  have hend : radialExp ha hδ b (C.vel 0) = (q : XE) :=
    (congrArg Prod.fst (H ⟨zero_le_one,le_rfl⟩)).trans C.finish
  have hvel : radialLog ha hδ hsec b q = C.vel 0 := by
    exact (congrArg (radialLog ha hδ hsec b) hend).symm.trans (radialLog_exp ha hδ hsec b _)
  exact ⟨C,by rw [hvel]; exact H.symm,hC,hL⟩

/-- Smooth radial minimizing variations for every side in the actual half-space metric. -/
theorem oscillatory_radial_variations {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (hsec : NonpositiveMetric a δ) : HasRadialVariations a δ := by
  intro b x y P _ _ _
  let m := lengthConnection a δ
  let G (t : ℝ) (q : XE) := globalPhase ha hδ (b,radialLog ha hδ hsec b q) t
  let W (s : ℝ) := (G 1 (P.pos s)).2
  refine ⟨W,?_⟩
  intro s hs
  have hsJ := Ioo_subset_Icc_self hs
  let q : Domain := ⟨P.pos s,P.mem hsJ⟩
  let z : Phase := (b,radialLog ha hδ hsec b q)
  let p := globalPhase ha hδ z
  have hz : z ∈ phaseDomain a δ := b.2
  obtain ⟨_,hm,hp⟩ := globalPhase_spec ha hδ hz
  obtain ⟨_,D,hD₀,hD⟩ := globalPhase_variation ha hδ hz
  obtain ⟨C,hC,hv,hL⟩ := radial_phase_minimizes ha hδ hsec b q
  let X := fderiv ℝ (radialLog ha hδ hsec b) (q : XE) (P.vel s)
  let Y₀ (t : ℝ) := D t (0,X)
  let Y := toCovariant m.Γ p Y₀
  let ev : (Phase →L[ℝ] Phase) →L[ℝ] Phase := ContinuousLinearMap.apply ℝ Phase (0,X)
  have hY := (phaseJacobi_iff_covariant_on (γ := p) hp
    (fun t ht => (connection_contDiffAt a δ (hm ht)).differentiableAt (by simp))
    (fun t ht => eventually_of_mem ((halfSpace_open.preimage toCoordinates.continuous).mem_nhds (hm ht))
      (fun u hu => m.torsion_free u hu)) Y₀).mp (fun t ht =>
        ev.hasFDerivAt.comp_hasDerivWithinAt t (hD t ht).2)
  have hY' : IsCovariantJacobi m.Γ (fun t => (C.pos t,C.vel t)) Y := by
    intro t ht
    rw [hC ht]
    exact hY t ht
  have E := (radialLog_smooth ha hδ hsec b q.2).differentiableAt (by simp)
  have h₁ (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun r : ℝ => G t (P.pos r)) (Y₀ t) s := by
    have H₀ : HasDerivAt (fun r : ℝ => P.pos r) (P.vel s) s :=
      (P.deriv s hsJ).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have H₁ : HasDerivAt (fun r : ℝ => radialLog ha hδ hsec b (P.pos r)) X s :=
      E.hasFDerivAt.comp_hasDerivAt s H₀
    have H₂ := (hasDerivAt_const s (b : XE)).prodMk H₁
    exact (hD t ht).1.comp_hasDerivAt s H₂
  have htime : (1 : ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have hY₁ : (Y₀ 1).1 = P.vel s := by
    have H := (ContinuousLinearMap.fst ℝ XE XE).hasFDerivAt.comp_hasDerivAt s (h₁ 1 htime)
    have heq : (fun r : ℝ => (G 1 (P.pos r)).1) =ᶠ[𝓝 s] P.pos := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact radialExp_log ha hδ hsec b (P.mem (Ioo_subset_Icc_self hr))
    exact (H.congr_of_eventuallyEq heq.symm).unique
      ((P.deriv s hsJ).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hW : HasDerivAt W (Y₀ 1).2 s :=
    (ContinuousLinearMap.snd ℝ XE XE).hasFDerivAt.comp_hasDerivAt s (h₁ 1 htime)
  have hV : W s = C.vel 1 := (congrArg Prod.snd (hC htime)).symm
  have he : (Y 1).2-m.Γ (P.pos s) (P.vel s) (W s) = (Y₀ 1).2 := by
    have he₁ : (p 1).1 = P.pos s := (congrArg Prod.fst (hC htime)).symm.trans C.finish
    change (Y₀ 1).2+m.Γ (p 1).1 (W s) (Y₀ 1).1-m.Γ (P.pos s) (P.vel s) (W s) = _
    rw [he₁,hY₁,m.torsion_free _ (P.mem hsJ),add_sub_cancel_right]
  exact ⟨C,Y,hv,hL,hY',by simp [Y,Y₀,toCovariant,hD₀],hY₁,hV,hW.congr_deriv he.symm⟩

open InterpolationTreeClipping OscillatoryChordHeight

/-- Global upper and lower vertex comparison for the oscillatory metric,
with the same affine chords used by the depth witness. -/
theorem oscillatory_global_comparisons :
    ∃ a₀ > (0 : ℝ), ∀ (a δ : ℝ) (ha : a ∈ J) (hδ : δ ∈ J), a ≤ a₀ → 0 < δ →
      letI : MetricSpace Domain := lengthMetric ha hδ
      ∃ g : Interpolation Domain, HasMinimizingChartChords a δ (Equiv.refl Domain) g ∧
        EndpointSpeed g ∧ CatZeroVertexComparison g ∧ CbbVertexComparison g 2 ∧ SquareComparison g 2 := by
  obtain ⟨a₁,ha₁,hpin⟩ := oscillatory_jacobi_bounds
  obtain ⟨a₂,ha₂,hcomp⟩ := oscillatory_vertex_comparisons_of_radial_variations
  refine ⟨min a₁ a₂,lt_min ha₁ ha₂,?_⟩
  intro a δ ha hδ ha' hδ'
  apply hcomp a δ ha hδ (ha'.trans (min_le_right _ _)) hδ'
  apply oscillatory_radial_variations ha hδ
  intro p v w
  let m := lengthConnection a δ
  have hn (u : XE) : 0 ≤ m.g p u u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hden : 0 < 4*ycoord p := mul_pos (by norm_num) p.2
      exact (Real.sqrt_pos.mp ((div_pos (norm_pos_iff.mpr hu) hden).trans_le
        (speed_lower_global ha hδ p.2 u))).le
  have H := pairing_sq_le (m.g p) (m.symmetric _ p.2) hn v w
  exact (hpin a δ ha.1 (ha'.trans (min_le_left _ _)) hδ' hδ.2 p v w).2.trans
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr H))

end
end KKM.OscillatoryHadamard
