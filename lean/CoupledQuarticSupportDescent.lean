import CoupledQuarticLocalization
import EinsteinRankOneDescent
import SprayFiveArcDescent

/-! Support pullbacks and finite-stage descent for the actual coupled quartic. -/

open Set Filter ContinuousLinearMap
open scoped Topology unitInterval NNReal

namespace KKM.CoupledQuarticSpray

open KKM.ShortGeodesicChart KKM.HullInterpolation KKM.EndpointJacobi
open KKM.TangentChord KKM.AffineSubchord KKM.GaussLemma KKM.ShortSegmentMinimization
open private HasAffine PairAffine Brackets affine_between affine_reverse brackets_reverse
  bracket_glue new_stage_bracket shortInterp nonzero_velocity from EinsteinRankOneDescent

noncomputable section

private abbrev interval := Icc (0 : ℝ) 1
private theorem zero_interval : (0 : ℝ) ∈ interval := by norm_num [interval]
private theorem one_interval : (1 : ℝ) ∈ interval := by norm_num [interval]

private theorem endpoint_ode_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Y W B : ℝ → E} {w : E} {ε : ℝ}
    (he : 0 ≤ ε) (hes : ε ≤ 1/4)
    (hY : ∀ t ∈ interval, HasDerivWithinAt Y (W t) interval t)
    (hW : ∀ t ∈ interval, HasDerivWithinAt W (B t) interval t)
    (hB : ∀ t ∈ interval, ‖B t‖ ≤ ε * max ‖Y t‖ ‖W t‖)
    (h0 : Y 0 = 0) (h1 : Y 1 = w) :
    (∀ t ∈ interval, ‖Y t - t • w‖ ≤ 4*ε*‖w‖*t) ∧
      (∀ t ∈ interval, ‖W t-w‖ ≤ 4*ε*‖w‖) := by
  have hcY : ContinuousOn Y interval := fun t ht => (hY t ht).continuousWithinAt
  have hcW : ContinuousOn W interval := fun t ht => (hW t ht).continuousWithinAt
  have hc := continuous_max.comp_continuousOn (hcY.norm.prodMk hcW.norm)
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,zero_interval⟩ hc
  let M := max ‖Y s‖ ‖W s‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hmax t (ht : t ∈ interval) : max ‖Y t‖ ‖W t‖ ≤ M := hm ht
  have hb t (ht : t ∈ Ico (0 : ℝ) 1) : ‖B t‖ ≤ ε*M :=
    (hB t (Ico_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left (hmax t (Ico_subset_Icc_self ht)) he)
  have hWerr t (ht : t ∈ interval) : ‖W t-W 0‖ ≤ ε*M := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hW hb t ht
    rw [sub_zero] at H
    exact H.trans (mul_le_of_le_one_right (mul_nonneg he hM) ht.2)
  have integ (v : E) (b : ℝ) (hb : ∀ t ∈ interval, ‖W t-v‖ ≤ b) :
      ∀ t ∈ interval, ‖Y t-t • v‖ ≤ b*t := by
    intro t ht
    have H := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hY s hs).sub (((hasDerivAt_id s).smul_const v).hasDerivWithinAt (s := interval)))
      (fun s hs => by simpa only [one_smul] using hb s (Ico_subset_Icc_self hs)) t ht
    simpa [_root_.id,h0] using H
  have hW0 : ‖W 0-w‖ ≤ ε*M := by
    have H := integ (W 0) (ε*M) hWerr 1 one_interval
    simpa [h1,norm_sub_rev] using H
  have hWw t (ht : t ∈ interval) : ‖W t-w‖ ≤ 2*ε*M := by
    have h := norm_sub_le_norm_sub_add_norm_sub (W t) (W 0) w
    calc
      _ ≤ ‖W t-W 0‖+‖W 0-w‖ := h
      _ ≤ ε*M+ε*M := add_le_add (hWerr t ht) hW0
      _ = _ := by ring
  have hWt t (ht : t ∈ interval) : ‖W t‖ ≤ ‖w‖+2*ε*M := by
    have h := norm_add_le (W t-w) w
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add_right (hWw t ht) _).trans_eq (add_comm _ _))
  have hYt t (ht : t ∈ interval) : ‖Y t‖ ≤ ‖w‖+2*ε*M := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hY
      (fun s hs => hWt s (Ico_subset_Icc_self hs)) t ht
    rw [h0,sub_zero,sub_zero] at H
    exact H.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hMs : M ≤ ‖w‖+2*ε*M := max_le_iff.mpr ⟨hYt s hs,hWt s hs⟩
  have hMul := mul_le_mul_of_nonneg_right hes hM
  have hMs' : M ≤ 2*‖w‖ := by nlinarith only [hMs,hMul]
  have hW' t (ht : t ∈ interval) : ‖W t-w‖ ≤ 4*ε*‖w‖ := by
    exact (hWw t ht).trans ((mul_le_mul_of_nonneg_left hMs' (by positivity)).trans_eq (by ring))
  exact ⟨integ w _ hW',hW'⟩

/-- The endpoint derivative divided by its affine weight approaches the
identity uniformly over all times on all sufficiently short actual chords. -/
theorem short_normalized_endpoint_and_log_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E}
    (g : ShortExponential F 0) (hreg : LocalC11 F) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ab : E × E in 𝓝 (0,0), ab ∈ g.segmentDomain ∧
      ∃ (D : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E),
        (∀ t ∈ interval, HasFDerivAt (fun y => g.segment (ab.1,y) t) (D t) ab.2 ∧
          ‖D t - t • ContinuousLinearMap.id ℝ E‖ ≤ ε*t) ∧
        HasFDerivAt (pairLog g ab.1) B ab.2 ∧ ‖B - ContinuousLinearMap.id ℝ E‖ ≤ ε := by
  obtain ⟨ρ,hρ,L,hd,hsmooth,hrest,hLipD,hLipF⟩ := hreg
  let U := Metric.ball ((0 : E),(0 : E)) ρ
  have hU : U ∈ 𝓝 ((0 : E),(0 : E)) := Metric.ball_mem_nhds _ hρ
  obtain ⟨hLD,hLV,hD⟩ := phase_lipschitz_of_c11 hd hLipD hLipF
  obtain ⟨A,hAo,hA₀,hAdom,hA⟩ := endpoint_variation_of_lipschitz g ⟨L,U,hU,hLD⟩
    ⟨_,U,hU,hLV⟩ ((show ∀ᶠ z in 𝓝 ((0 : E),(0 : E)), z ∈ U from hU).mono
      fun z hz => hD z hz)
  let δ := min (ε/4) (1/4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ 1/4 := min_le_right _ _
  have hδ₂ : 4*δ ≤ ε := by linarith [min_le_left (ε/4) (1/4 : ℝ)]
  have hcont : ContinuousAt (fderiv ℝ F) (0,0) :=
    (hLipD.continuousOn _ (mem_of_mem_nhds hU)).continuousAt hU
  have hcoef : ∀ᶠ z in 𝓝 ((0 : E),(0 : E)),
      ‖fderiv ℝ F z‖ ≤ δ ∧ z ∈ U := by
    have hD₀ := (hrest 0 (mem_of_mem_nhds hU)).fderiv
    have hN := hcont.norm.tendsto
    rw [hD₀,norm_zero] at hN
    filter_upwards [hN.eventually_lt_const hδ,hU] with z hz hmem
    exact ⟨hz.le,hmem⟩
  have hinv₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hinv₀
  have hinv : Tendsto g.endpointChart.symm (𝓝 ((0 : E),(0 : E)))
      (𝓝 ((0 : E),(0 : E))) := by
    have H := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    have HH := H.tendsto
    rw [show g.endpointChart.symm ((0 : E),(0 : E)) = (0,0) from hinv₀] at HH
    exact HH
  filter_upwards [hAo.mem_nhds hA₀, hinv.eventually (shortExponential_phase_stays_near g hcoef)]
    with ab hab hstay
  obtain ⟨J,hJ,hfields⟩ := hA ab hab
  let D := fun t => (fst ℝ E E).comp ((J t).comp (inr ℝ E E))
  let B := (snd ℝ E E).comp ((J 0).comp (inr ℝ E E))
  have hseed : HasFDerivAt (fun y : E => (ab.1,y)) (inr ℝ E E) ab.2 := by
    convert (hasFDerivAt_const ab.1 ab.2).prodMk (hasFDerivAt_id ab.2) using 1
  have he' (w : E) :
      (∀ t ∈ interval, ‖D t w-t • w‖ ≤ 4*δ*‖w‖*t) ∧
      (∀ t ∈ interval, ‖(J t (0,w)).2-w‖ ≤ 4*δ*‖w‖) := by
    obtain ⟨hY,h0,h1,_⟩ := hfields (0,w)
    let y := fun s => (J s (0,w)).1
    let v := fun s => (J s (0,w)).2
    let A := fun s => fderiv ℝ F (g.path (g.endpointChart.symm ab) s)
    have hb s (hs : s ∈ interval) : ‖A s (J s (0,w))‖ ≤ δ*max ‖y s‖ ‖v s‖ :=
      ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hstay s hs).1 (norm_nonneg _))
    have hvar s (hs : s ∈ interval) :
        HasDerivWithinAt (fun s => J s (0,w)) (v s,A s (J s (0,w))) interval s := by
      have heq : fderiv ℝ (spray F) (g.path (g.endpointChart.symm ab) s) =
          (snd ℝ E E).prod (A s) := fderiv_phase (hd _ (hstay s hs).2)
      have H := hY s hs
      rwa [heq] at H
    exact endpoint_ode_error hδ.le hδ₁
      (fun s hs => (hvar s hs).fst) (fun s hs => (hvar s hs).snd) hb h0 h1
  refine ⟨hAdom hab, D, B, ?_, ?_, ?_⟩
  · intro t ht
    have hSeedPath := (hJ t ht).comp ab.2 hseed
    refine ⟨(fst ℝ E E).hasFDerivAt.comp ab.2 hSeedPath,?_⟩
    apply opNorm_le_bound _ (mul_nonneg he.le ht.1)
    intro w
    change ‖D t w-t • w‖ ≤ ε*t*‖w‖
    exact ((he' w).1 t ht).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ₂ (norm_nonneg w)) ht.1).trans_eq (by ring))
  · have hSeedPath := (hJ 0 zero_interval).comp ab.2 hseed
    have hDer := (snd ℝ E E).hasFDerivAt.comp ab.2 hSeedPath
    apply hDer.congr_of_eventuallyEq
    filter_upwards [hseed.continuousAt.preimage_mem_nhds (hAo.mem_nhds hab)] with v hv
    have hDom := hAdom hv
    change (g.endpointChart.symm (ab.1,v)).2 = (g.path (g.endpointChart.symm (ab.1,v)) 0).2
    exact (congrArg Prod.snd (g.initial _ hDom.1.2)).symm
  · apply opNorm_le_bound _ he.le
    intro w
    change ‖(J 0 (0,w)).2-w‖ ≤ ε*‖w‖
    exact ((he' w).2 0 zero_interval).trans (mul_le_mul_of_nonneg_right hδ₂ (norm_nonneg w))

theorem short_normalized_endpoint_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E}
    (g : ShortExponential F 0) (hreg : LocalC11 F) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ab : E × E in 𝓝 (0,0), ab ∈ g.segmentDomain ∧
      ∃ D : ℝ → E →L[ℝ] E,
        ∀ t ∈ interval, HasFDerivAt (fun y => g.segment (ab.1,y) t) (D t) ab.2 ∧
          ‖D t - t • ContinuousLinearMap.id ℝ E‖ ≤ ε*t :=
  (short_normalized_endpoint_and_log_variation g hreg ε he).mono
    fun _ ⟨hd,D,_,hD,_,_⟩ => ⟨hd,D,hD⟩

theorem quartic_normalized_endpoint_variation (a : ℝ)
    (g : ShortExponential (acceleration a) 0) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ab : Phase in 𝓝 (0,0), ab ∈ g.segmentDomain ∧
      ∃ D : ℝ → Point →L[ℝ] Point,
        ∀ t ∈ interval, HasFDerivAt (fun y => g.segment (ab.1,y) t) (D t) ab.2 ∧
          ‖D t - t • ContinuousLinearMap.id ℝ Point‖ ≤ ε*t :=
  short_normalized_endpoint_variation g (acceleration_c11 a) ε he

/-- Interior weights turn one-sided generator tests into two-sided tests. -/
theorem support_test_lower_bound {b d η E : ℝ} (hη : 0 < η)
    (hb : η ≤ b) (hE : 0 ≤ E) (h : -E ≤ b*d) : -E/η ≤ d := by
  by_cases hd : 0 ≤ d
  · exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hE) hη.le).trans hd
  · push_neg at hd
    exact (div_le_iff₀ hη).mpr (by
      rw [mul_comm]
      exact h.trans (mul_le_mul_of_nonpos_right hb hd.le))

private theorem initial_velocity_mem_arcVelocities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {X : ℝ → E} {v : E}
    (hD : HasDerivWithinAt X v interval 0) (hX : ∀ t ∈ interval, X t ∈ Q) :
    v ∈ arcVelocities Q (X 0) := by
  let f := fun s : ℝ => if s ≤ 0 then X 0+s • v else X s
  have hf0 : f 0 = X 0 := by simp [f]
  have hfL : HasDerivWithinAt f v (Iic 0) 0 := by
    have H : HasDerivWithinAt (fun s : ℝ => X 0+s • v) v (Iic 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (X 0)).hasDerivWithinAt
    exact H.congr (fun s hs => if_pos hs) (by simp [f])
  have hfR : HasDerivWithinAt f v interval 0 := by
    apply hD.congr _ hf0
    intro s hs
    by_cases h : s ≤ 0
    · have he : s = 0 := le_antisymm h hs.1
      simp [he,f]
    · simp [f,h]
  have hfull : HasDerivAt f v 0 := by
    apply (hfL.union hfR).hasDerivAt
    apply mem_of_superset (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    intro s hs
    by_cases h : s ≤ 0
    · exact Or.inl h
    · exact Or.inr ⟨(lt_of_not_ge h).le,hs.le⟩
  refine ⟨f,hf0,hfull,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hs₁
  have hs' : 0 < s := hs
  simpa [f,not_le.mpr hs'] using hX s ⟨hs'.le,hs₁.le⟩

/-- The actual generator logarithm is an allowed tangent direction. -/
theorem short_log_mem_arcVelocities {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E} {p₀ : E} (g : ShortExponential F p₀)
    {Q : Set E} {p q : E} (hab : (p,q) ∈ g.segmentDomain)
    (hQ : ∀ t ∈ interval, g.segment (p,q) t ∈ Q) :
    pairLog g p q ∈ arcVelocities Q p := by
  let z := g.endpointChart.symm (p,q)
  let X := fun t => (g.path z t).1
  have H := (g.follows z hab.1.2 0 zero_interval).fst
  rw [g.initial _ hab.1.2] at H
  have hv := initial_velocity_mem_arcVelocities (X := X) H hQ
  change pairLog g p q ∈ arcVelocities Q (g.segment (p,q) 0) at hv
  rwa [g.segment_zero hab] at hv

theorem short_log_mem_tangentCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E} {p₀ : E} (g : ShortExponential F p₀)
    {Q : Set E} {p q : E} (hab : (p,q) ∈ g.segmentDomain)
    (hQ : ∀ t ∈ interval, g.segment (p,q) t ∈ Q) :
    pairLog g p q ∈ tangentCone Q p :=
  subset_closure (short_log_mem_arcVelocities g hab hQ)

theorem quartic_log_mem_tangentCone {a : ℝ} (g : ShortExponential (acceleration a) 0)
    {Q : Set Point} {p q : Point} (hab : (p,q) ∈ g.segmentDomain)
    (hQ : ∀ t ∈ interval, g.segment (p,q) t ∈ Q) :
    pairLog g p q ∈ tangentCone Q p := short_log_mem_tangentCone g hab hQ

private theorem horizontal_part_decomp (p : Point) :
    horizontal (p 0) (p 1) + normal (p 2) (p 3) = p := by
  ext i
  fin_cases i <;> simp [horizontal,normal]

/-- The interior margin turns the three actual generator tests into a bound
on each horizontal component in the generator basis. -/
theorem quartic_support_horizontal_tests (a : ℝ)
    (g : ShortExponential (acceleration a) 0) (B C : Point)
    (hB : B 2 = 0 ∧ B 3 = 0) (hC : C 2 = 0 ∧ C 3 = 0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      let G : Set Point := {0,r • B,r • C}
      let Q := closure (shortHull g G)
      ∀ p ∈ Q, ∀ β γ : ℝ, ρ ≤ β → ρ ≤ γ → ρ ≤ 1-β-γ →
        horizontal (p 0) (p 1) = r • (β • B+γ • C) →
        ∀ m : Point →L[ℝ] ℝ, ‖m‖ ≤ 1 → ArcSupport Q p m →
          |m B| ≤ K*r ∧ |m C| ≤ K*r := by
  let S : Set Point := {0,B,C}
  have hS : S.Finite := by simp [S]
  have hhor : ∀ p ∈ S, p 2 = 0 ∧ p 3 = 0 := by
    intro p hp
    simp only [S,mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact hB
    · exact hC
  obtain ⟨N,hN,R,hR,htrap⟩ := quartic_trap_normal_slab_and_chords a g hS.isBounded hhor
  obtain ⟨E,hE,hvel⟩ := quartic_chord_uniform_velocity a g
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp hvel
  have hRsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, R*r < d := by
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply (show Tendsto (fun r : ℝ => R*r) (𝓝[>] 0) (𝓝 0) by simpa using hr.const_mul R)
      |>.eventually_lt_const hd
  let J := E*(2*R)^2+N
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let K := (J/ρ+J)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,htrap,hRsmall] with r hr ht hs
  have hrp : 0 < r := hr
  have heq : (r • ·) '' S = ({0,r • B,r • C} : Set Point) := by
    simp [S,Set.image_insert_eq,Set.image_singleton]
  rw [heq] at ht
  let G : Set Point := {0,r • B,r • C}
  let Q := closure (shortHull g G)
  change ∀ p ∈ Q, ∀ β γ : ℝ, ρ ≤ β → ρ ≤ γ → ρ ≤ 1-β-γ →
    horizontal (p 0) (p 1) = r • (β • B+γ • C) →
    ∀ m : Point →L[ℝ] ℝ, ‖m‖ ≤ 1 → ArcSupport Q p m → |m B| ≤ K*r ∧ |m C| ≤ K*r
  intro p hp β γ hβ hγ hα hh m hm hsupp
  let d₀ := m (horizontal (p 0) (p 1))/r
  let α := 1-β-γ
  let X₀ := -d₀
  let X₁ := m B-d₀
  let X₂ := m C-d₀
  have H₀ : α*X₀+β*X₁+γ*X₂ = 0 := by
    have he := congrArg m hh
    simp only [map_smul,map_add,smul_eq_mul] at he
    have hd₀ : d₀ = β*m B+γ*m C := (div_eq_iff hrp.ne').mpr (by
      rw [mul_comm]
      exact he)
    dsimp [α,X₀,X₁,X₂]
    rw [hd₀]
    ring
  have hnormal : ‖normal (p 2) (p 3)‖ ≤ N*r^2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    obtain ⟨h2,h3,_⟩ := ht.2.2 p hp
    fin_cases i <;> simp [normal,Real.norm_eq_abs,h2,h3] <;> positivity
  have Htest (v : Point) (hv : r • v ∈ G) : m v-d₀ ≤ J*r := by
    have hvQ := subset_closure (subset_shortHull g G hv)
    have Hpair := ht.2.1 (p,r • v) hp hvQ
    have hnorm (y : Point) (hy : y ∈ Q) := (ht.2.2 y hy).2.2
    have hdom : (p,r • v) ∈ Metric.ball ((0 : Point),(0 : Point)) d := by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      simpa [dist_zero_right] using And.intro ((hnorm p hp).trans_lt hs) ((hnorm _ hvQ).trans_lt hs)
    obtain ⟨hpair,hv'⟩ := hD hdom
    have hvelocity : ‖pairLog g p (r • v)-(r • v-p)‖ ≤ E*(2*R*r)^2 := by
      have H := (hv' 0 zero_interval).2.1
      rw [g.initial _ hpair.1.2] at H
      refine H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hE.le)
      have Hd := norm_sub_le (r • v) p
      nlinarith only [Hd,hnorm _ hvQ,hnorm p hp]
    have hlog : m (pairLog g p (r • v)) ≤ 0 :=
      hsupp _ (quartic_log_mem_tangentCone g hpair Hpair.2)
    have hU (w : Point) : |m w| ≤ ‖w‖ := by
      simpa [Real.norm_eq_abs] using (m.le_opNorm w).trans
        (mul_le_of_le_one_left (norm_nonneg w) hm)
    have hlogerr := (hU (pairLog g p (r • v)-(r • v-p))).trans hvelocity
    rw [map_sub,map_sub,map_smul,smul_eq_mul] at hlogerr
    have hMN := (hU (normal (p 2) (p 3))).trans hnormal
    have hd := congrArg m (horizontal_part_decomp p)
    rw [map_add] at hd
    have hphysical : r*m v-m (horizontal (p 0) (p 1)) ≤ J*r^2 := by
      dsimp only [J]
      nlinarith only [(abs_le.mp hlogerr).1,(abs_le.mp hMN).2,hd,hlog]
    have hE' := (div_le_div_of_nonneg_right hphysical hrp.le)
    convert hE' using 1 <;> dsimp [d₀] <;> field_simp [hrp.ne'] <;> ring
  have h0 : X₀ ≤ J*r := by simpa [X₀] using Htest 0 (by simp [G])
  have h1 : X₁ ≤ J*r := Htest B (by simp [G])
  have h2 : X₂ ≤ J*r := Htest C (by simp [G])
  have hn₀ : 0 ≤ α := hρ.le.trans hα
  have hn₁ : 0 ≤ β := hρ.le.trans hβ
  have hn₂ : 0 ≤ γ := hρ.le.trans hγ
  have s0 := mul_le_mul_of_nonneg_left h0 hn₀
  have s1 := mul_le_mul_of_nonneg_left h1 hn₁
  have s2 := mul_le_mul_of_nonneg_left h2 hn₂
  have hn : 0 ≤ J*r := by positivity
  have hlo₀ : -(J*r) ≤ α*X₀ := by
    have H := mul_nonneg hn₀ hn
    dsimp only [α] at H H₀ s1 s2 ⊢
    nlinarith only [H₀,s1,s2,H]
  have hlo₁ : -(J*r) ≤ β*X₁ := by
    have H := mul_nonneg hn₁ hn
    dsimp only [α] at H₀ s0 s2
    nlinarith only [H₀,s0,s2,H]
  have hlo₂ : -(J*r) ≤ γ*X₂ := by
    have H := mul_nonneg hn₂ hn
    dsimp only [α] at H₀ s0 s1
    nlinarith only [H₀,s0,s1,H]
  have lo0 := support_test_lower_bound hρ hα hn hlo₀
  have lo1 := support_test_lower_bound hρ hβ hn hlo₁
  have lo2 := support_test_lower_bound hρ hγ hn hlo₂
  have hf : K*r = J*r/ρ+J*r := by dsimp [K]; ring
  rw [hf]
  dsimp only [X₀,X₁,X₂] at lo0 lo1 lo2 h0 h1 h2
  rw [neg_div] at lo0 lo1 lo2
  have bound (z : ℝ) (hlo : -(J*r/ρ) ≤ z-d₀) (hhi : z-d₀ ≤ J*r) :
      |z| ≤ J*r/ρ+J*r := by
    apply abs_le.mpr
    constructor
    · convert add_le_add hlo (neg_le_neg h0) using 1 <;> ring
    · convert add_le_add hhi (neg_le_neg lo0) using 1 <;> ring
  exact ⟨bound _ lo1 h1,bound _ lo2 h2⟩

private theorem horizontal_span_coefficients {B C : Point}
    (hB : B 2 = 0 ∧ B 3 = 0) (hC : C 2 = 0 ∧ C 3 = 0)
    (hdet : B 0*C 1-B 1*C 0 ≠ 0) (x y : ℝ) :
    ∃ β γ : ℝ, horizontal x y = β • B+γ • C := by
  let D := B 0*C 1-B 1*C 0
  refine ⟨(x*C 1-y*C 0)/D,(B 0*y-B 1*x)/D,?_⟩
  ext i
  fin_cases i <;> simp [horizontal,hB.1,hB.2,hC.1,hC.2,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  all_goals dsimp [D]; field_simp [hdet]; ring

/-- Read the normalized barycentric weights of a point from the three
affine slacks of a noncollinear horizontal triangle. -/
theorem physical_slack_weights {B C p : Point} {r : ℝ} (hr : 0 < r)
    (hB : B 2 = 0 ∧ B 3 = 0) (hC : C 2 = 0 ∧ C 3 = 0)
    (hdet : B 0*C 1-B 1*C 0 ≠ 0)
    (L : Fin 3 → Point →L[ℝ] ℝ) (c : Fin 3 → ℝ)
    (hproj : ∀ i p, L i p = L i (horizontal (p 0) (p 1)))
    (hc : ∀ i, c i = if i = 0 then 1 else 0)
    (hb : ∀ i, L i B+c i = if i = 1 then 1 else 0)
    (hq : ∀ i, L i C+c i = if i = 2 then 1 else 0) :
    ∃ β γ : ℝ, horizontal (p 0) (p 1) = r • (β • B+γ • C) ∧
      physicalSlack (L 0) r (c 0) p/r = 1-β-γ ∧
      physicalSlack (L 1) r (c 1) p/r = β ∧ physicalSlack (L 2) r (c 2) p/r = γ := by
  obtain ⟨u,v,huv⟩ := horizontal_span_coefficients hB hC hdet (p 0) (p 1)
  let β := u/r
  let γ := v/r
  have hxy : horizontal (p 0) (p 1) = r • (β • B+γ • C) := by
    rw [smul_add,smul_smul,smul_smul]
    have he (z : ℝ) : r*(z/r) = z := by field_simp [hr.ne']
    rw [he,he,← huv]
  have hsl (i : Fin 3) : physicalSlack (L i) r (c i) p/r =
      β*L i B+γ*L i C+c i := by
    rw [physicalSlack,hproj i p,hxy,map_smul,map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    field_simp [hr.ne']
    ring
  refine ⟨β,γ,hxy,?_⟩
  have cb₀ : c 0 = 1 := by simpa using hc 0
  have cb₁ : c 1 = 0 := by simpa using hc 1
  have cb₂ : c 2 = 0 := by simpa using hc 2
  have hb₀ : L 0 B = -1 := by have H := hb 0; rw [cb₀] at H; norm_num at H; linarith
  have hq₀ : L 0 C = -1 := by
    have H := hq 0
    rw [cb₀,if_neg (by decide : (0 : Fin 3) ≠ 2)] at H
    linarith
  have hb₁ : L 1 B = 1 := by simpa [cb₁] using hb 1
  have hq₁ : L 1 C = 0 := by simpa [cb₁] using hq 1
  have hb₂ : L 2 B = 0 := by simpa [cb₂] using hb 2
  have hq₂ : L 2 C = 1 := by simpa [cb₂] using hq 2
  rw [hsl,hsl,hsl,hb₀,hq₀,hb₁,hq₁,hb₂,hq₂,cb₀,cb₁,cb₂]
  constructor
  · ring
  · simp

/-- The actual chord differs uniformly from its affine interpolant by a
constant times the square of the endpoint displacement. -/
theorem quartic_chord_affine_error (a : ℝ) (g : ShortExponential (acceleration a) 0) :
    ∃ C > (0 : ℝ), ∀ᶠ ab : Phase in 𝓝 (0,0), ab ∈ g.segmentDomain ∧
      ∀ t ∈ interval, ‖g.segment ab t-(ab.1+t • (ab.2-ab.1))‖ ≤ C*‖ab.2-ab.1‖^2 := by
  obtain ⟨C,hC,hvel⟩ := quartic_chord_uniform_velocity a g
  refine ⟨C,hC,?_⟩
  filter_upwards [hvel] with ab hab
  obtain ⟨hd,hb⟩ := hab
  let z := g.endpointChart.symm ab
  let X := fun s => (g.path z s).1
  let V := fun s => (g.path z s).2
  let F := fun s : ℝ => X s-(ab.1+s • (ab.2-ab.1))
  have hF s (hs : s ∈ interval) :
      HasDerivWithinAt F (V s-(ab.2-ab.1)) interval s := by
    have H : HasDerivWithinAt X (V s) interval s := (g.follows z hd.1.2 s hs).fst
    simpa [F] using H.sub
      (((hasDerivAt_id s).smul_const (ab.2-ab.1)).const_add ab.1).hasDerivWithinAt
  refine ⟨hd, fun t ht => ?_⟩
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hF
    (fun s hs => (hb s (Ico_subset_Icc_self hs)).2.1) t ht
  have h₀ : X 0 = ab.1 := g.segment_zero hd
  have hF₀ : F 0 = 0 := by simp [F,h₀]
  rw [hF₀,sub_zero,sub_zero] at H
  exact H.trans (mul_le_of_le_one_right (by positivity) ht.2)

/-- A fixed positive lower margin on all three slacks excludes all
generator chords at sufficiently small scale. -/
theorem quartic_margin_excludes_generator_segments
    (a : ℝ) (g : ShortExponential (acceleration a) 0) (B C : Point)
    (L : Fin 3 → Point →L[ℝ] ℝ) (c : Fin 3 → ℝ)
    (hc : ∀ i, c i = if i = 0 then 1 else 0)
    (hb : ∀ i, L i B+c i = if i = 1 then 1 else 0)
    (hq : ∀ i, L i C+c i = if i = 2 then 1 else 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ p : Point, (∀ i, η ≤ physicalSlack (L i) r (c i) p/r) →
        p ∉ KKM.EinsteinRankOneDescent.generatorSegments g ({0,r • B,r • C} : Set Point) := by
  classical
  obtain ⟨K,hK,he⟩ := quartic_chord_affine_error a g
  let V : Fin 3 → Point := ![0,B,C]
  have hv (i j : Fin 3) : L i (V j)+c i = if i = j then 1 else 0 := by
    fin_cases j
    · simpa [V,Fin.reduceFinMk] using hc i
    · simpa [V,Fin.reduceFinMk] using hb i
    · simpa [V,Fin.reduceFinMk] using hq i
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j k : Fin 3,
      ∀ t ∈ interval, ‖g.segment (r • V j,r • V k) t -
        (r • V j+t • (r • V k-r • V j))‖ ≤ K*‖r • V k-r • V j‖^2 := by
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hj := hr.smul (tendsto_const_nhds (x := V j))
    have hk := hr.smul (tendsto_const_nhds (x := V k))
    have H : Tendsto (fun r : ℝ => (r • V j,r • V k)) (𝓝[>] 0) (𝓝 (0,0)) := by
      simpa using hj.prodMk_nhds hk
    exact (H.eventually he).mono (fun _ hx => hx.2)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j k : Fin 3,
      ‖L i‖*K*‖V k-V j‖^2*r < η := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact (show Tendsto (fun r : ℝ => ‖L i‖*K*‖V k-V j‖^2*r) (𝓝[>] 0) (𝓝 0) by
      simpa using hr.const_mul (‖L i‖*K*‖V k-V j‖^2)).eventually_lt_const hη
  filter_upwards [self_mem_nhdsWithin,hnear,hsmall] with r hr hR hE
  have hrp : 0 < r := hr
  intro p hp ⟨q,hqG,w,hwG,t,ht,hp'⟩
  have hrepr (x : Point) (hx : x ∈ ({0,r • B,r • C} : Set Point)) :
      ∃ i : Fin 3, r • V i = x := by
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,by simp [V]⟩
    · exact ⟨1,by simp [V]⟩
    · exact ⟨2,by simp [V]⟩
  obtain ⟨j,rfl⟩ := hrepr q hqG
  obtain ⟨k,rfl⟩ := hrepr w hwG
  have hex : ∃ i : Fin 3, i ≠ j ∧ i ≠ k := by
    fin_cases j <;> fin_cases k <;> decide
  obtain ⟨i,hij,hik⟩ := hex
  let A := r • V j+t • (r • V k-r • V j)
  have hj := hv i j
  have hk := hv i k
  rw [if_neg hij] at hj
  rw [if_neg hik] at hk
  have hA : L i A+r*c i = 0 := by
    simp only [A,map_add,map_sub,map_smul,smul_eq_mul]
    rw [show L i (V j) = -c i by linarith only [hj],
      show L i (V k) = -c i by linarith only [hk]]
    ring
  have H : physicalSlack (L i) r (c i) p = L i (p-A) := by
    unfold physicalSlack
    rw [map_sub]
    linarith only [hA]
  have Hnorm := (L i).le_opNorm (p-A)
  rw [← H,Real.norm_eq_abs] at Hnorm
  have hdiff : ‖p-A‖ ≤ K*(r*‖V k-V j‖)^2 := by
    have HH := hR j k t ht
    rw [hp',← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hrp] at HH
    simpa only [A,smul_sub] using HH
  have hq := (le_div_iff₀ hrp).mp (hp i)
  have Hbd : ‖L i‖*(K*(r*‖V k-V j‖)^2) < η*r := by
    have hh := mul_lt_mul_of_pos_right (hE i j k) hrp
    convert hh using 1
    ring
  exact (not_lt_of_ge hq) ((le_abs_self _).trans_lt
    (Hnorm.trans_lt ((mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)).trans_lt Hbd)))

/-- The support bounds at every actual maximizing contact, for the fixed
triangle selected by the interior-margin theorem. -/
theorem quartic_maximizer_horizontal_support_bound
    {a : ℝ} (ha : 0 < a) (g : ShortExponential (acceleration a) 0) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ K ω : ℝ), 0 ≤ K ∧ 0 < ω ∧
      (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧
      (B 0*C 1-B 1*C 0 ≠ 0) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set Point := {0,r • B,r • C}
        let Q := closure (shortHull g G)
        (∃ W ∈ shortHull g G, ω*r^2 ≤ quarticObjective a r ℓ₀ ℓ₁ W) ∧
        (∃ p ∈ Q, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q p) ∧
        ∀ p ∈ Q, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q p →
          p ∉ KKM.EinsteinRankOneDescent.generatorSegments g G ∧
          ∀ m : Point →L[ℝ] ℝ, ‖m‖ ≤ 1 → ArcSupport Q p m →
            |m B| ≤ K*r ∧ |m C| ≤ K*r := by
  obtain ⟨B,C,ℓ₀,ℓ₁,L,c,ω,η,hω,hη,hBC,hdet,hproj,hc,hb,hq,hint⟩ :=
    quartic_maximizers_in_triangle_interior ha g
  obtain ⟨K,hK,hbound⟩ := quartic_support_horizontal_tests a g B C
    ⟨hBC.1,hBC.2.1⟩ ⟨hBC.2.2.1,hBC.2.2.2⟩ η hη
  refine ⟨B,C,ℓ₀,ℓ₁,K,ω,hK,hω,hBC,hdet,?_⟩
  filter_upwards [self_mem_nhdsWithin,hint,hbound,
    quartic_margin_excludes_generator_segments a g B C L c hc hb hq hη]
    with r hr hi hz he
  have hrp : 0 < r := hr
  let G : Set Point := {0,r • B,r • C}
  let Q := closure (shortHull g G)
  obtain ⟨⟨W,hW,hvalue⟩,hmax₀,hmarg⟩ := hi
  refine ⟨⟨W,mem_iUnion.mpr ⟨2,hW⟩,hvalue⟩,hmax₀,?_⟩
  intro p hp hmax
  refine ⟨he p (hmarg p hp hmax),?_⟩
  intro m hm hsup
  obtain ⟨β,γ,hp',h₀,h₁,h₂⟩ := physical_slack_weights hrp
    ⟨hBC.1,hBC.2.1⟩ ⟨hBC.2.2.1,hBC.2.2.2⟩ hdet L c hproj hc hb hq
  exact hz p hp β γ (h₁ ▸ hmarg p hp hmax 1) (h₂ ▸ hmarg p hp hmax 2)
    (h₀ ▸ hmarg p hp hmax 0) hp' m hm hsup

section ContactEquation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The quadratic Jensen defect at a one-sided and a two-sided arc implies
the signed contact equation by differentiation. -/
theorem signed_majorant_of_jensen_defect {P : X → ℝ} {u v : X}
    (hP : ∀ c : ℝ, ∀ x : X, P (c • x) = c^2 * P x)
    (hu : DifferentiableAt ℝ P u) (hv : DifferentiableAt ℝ P v)
    (hs : ∀ lam : ℝ, ∀ t ∈ interval,
      P ((1-t) • u+t • (lam • v))-(1-t)*P u-t*P (lam • v) +
        t*(1-t)*P (u-lam • v) ≤ 0) :
    (∀ a b : ℝ, P (a • u+b • v) ≤ a^2*P u+a*b*(fderiv ℝ P u v)+b^2*P v) ∧
       KKM.SprayFiveArcDescent.contactResidual P u v = 0 := by
  have hspan : ∀ a b : ℝ, P (a • u+b • v) ≤
      a^2*P u+a*b*(fderiv ℝ P u v)+b^2*P v := by
    apply KKM.SprayFiveArcDescent.signed_test_on_span hP
    intro lam
    let F := fun t : ℝ => P ((1-t) • u+t • (lam • v))-(1-t)*P u-t*P (lam • v) +
      t*(1-t)*P (u-lam • v)
    have harg : HasDerivAt (fun t : ℝ => (1-t) • u+t • (lam • v)) (-u+lam • v) 0 := by
      simpa using (((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).smul_const u).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (lam • v))
    have hFd := hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 harg (by simp)
    have ht := hasDerivAt_id (0 : ℝ)
    have h1t := (hasDerivAt_const 0 (1 : ℝ)).sub ht
    have h := (((hFd.sub (h1t.mul_const (P u))).sub (ht.mul_const (P (lam • v)))).add
      ((ht.mul h1t).mul_const (P (u-lam • v))))
    have hEuler : fderiv ℝ P u u = 2*P u := by
      have H := hu.hasFDerivAt.comp_hasDerivAt_of_eq 1
        ((hasDerivAt_id (1 : ℝ)).smul_const u) (by simp)
      have H' : HasDerivAt (fun t : ℝ => P (t • u)) (2*P u) 1 := by
        simp_rw [hP]
        simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (P u))
      simpa using H.unique H'
    have hfd : HasDerivAt F
        (lam*fderiv ℝ P u v-P u-lam^2*P v+P (u-lam • v)) 0 := by
      convert h using 1
      simp only [_root_.id,hP,map_add,map_neg,map_smul,smul_eq_mul,hEuler]
      ring
    have hm : IsLocalMaxOn F interval 0 := by
      apply IsMaxOn.localize
      intro t ht
      simpa [F] using hs lam t ht
    have htcone : (1 : ℝ) ∈ posTangentConeAt interval (0 : ℝ) := by
      apply mem_posTangentConeAt_of_segment_subset
      rw [zero_add,segment_eq_Icc zero_le_one]
    have H := hm.hasFDerivWithinAt_nonpos hfd.hasFDerivAt.hasFDerivWithinAt htcone
    change (1 : ℝ) • (lam * (fderiv ℝ P u) v - P u - lam^2*P v + P (u-lam • v)) ≤ 0 at H
    simp only [one_smul] at H
    linarith only [H]
  refine ⟨hspan,?_⟩
  let H := fun s : ℝ => s^2*P u+s*(fderiv ℝ P u v)+P v-P (s • u+v)
  have hz : H 0 = 0 := by simp [H]
  have hmin : IsLocalMin H 0 := Filter.Eventually.of_forall (fun s => by
    rw [hz]
    have h := hspan s 1
    simpa [H,sub_nonneg] using h)
  have harg : HasDerivAt (fun s : ℝ => s • u+v) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).add_const v
  have hPv := hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 harg (by simp)
  have hderiv : HasDerivAt H (fderiv ℝ P u v-fderiv ℝ P v u) 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (P u)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ P u v))).add_const (P v)
        |>.sub hPv using 1
    simp
  exact hmin.hasDerivAt_eq_zero hderiv

theorem signed_contact_of_jensen_defect {P : X → ℝ} {u v : X}
    (hP : ∀ c : ℝ, ∀ x : X, P (c • x) = c^2 * P x)
    (hu : DifferentiableAt ℝ P u) (hv : DifferentiableAt ℝ P v)
    (hs : ∀ lam : ℝ, ∀ t ∈ interval,
      P ((1-t) • u+t • (lam • v))-(1-t)*P u-t*P (lam • v) +
        t*(1-t)*P (u-lam • v) ≤ 0) :
    KKM.SprayFiveArcDescent.contactResidual P u v = 0 :=
  (signed_majorant_of_jensen_defect hP hu hv hs).2

end ContactEquation

/-- Both signs of the velocity are tangent directions at an interior point
of a chord in the closed hull. -/
theorem short_arc_support_vanishes_on_chord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E}
    (g : ShortExponential F 0) {Q : Set E} {z : E × E}
    (hz : z ∈ g.source) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hQ : ∀ s ∈ interval, (g.path z s).1 ∈ Q) {m : E →L[ℝ] ℝ}
    (hm : ArcSupport Q (g.path z t).1 m) : m (g.path z t).2 = 0 := by
  have ha₀ : HasDerivWithinAt (fun s => (g.path z s).1) (g.path z t).2 interval t :=
    (g.follows z hz t (Ioo_subset_Icc_self ht)).fst
  have ha := ha₀.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have hcurve (k : ℝ) : k • (g.path z t).2 ∈ tangentCone Q (g.path z t).1 := by
    let f := fun s : ℝ => t+s*k
    have h0 : f 0 = t := by simp [f]
    have hD : HasDerivAt f k 0 := by
      simpa [f] using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add t
    refine subset_closure ⟨(fun s => (g.path z (f s)).1),
      by change (g.path z (f 0)).1 = _; rw [h0],ha.scomp_of_eq 0 hD h0.symm,?_⟩
    have H := (hD.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    rw [h0] at H
    filter_upwards [H.eventually (isOpen_Ioo.mem_nhds ht)] with s hs
    exact hQ _ (Ioo_subset_Icc_self hs)
  have h1 := hm _ (hcurve 1)
  have h2 := hm _ (hcurve (-1))
  simp only [one_smul,neg_one_smul,map_neg] at h1 h2
  linarith only [h1,h2]

theorem quartic_arc_support_vanishes_on_chord {a : ℝ}
    (g : ShortExponential (acceleration a) 0) {Q : Set Point} {z : Phase}
    (hz : z ∈ g.source) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hQ : ∀ s ∈ interval, (g.path z s).1 ∈ Q) {m : Point →L[ℝ] ℝ}
    (hm : ArcSupport Q (g.path z t).1 m) : m (g.path z t).2 = 0 := short_arc_support_vanishes_on_chord g hz ht hQ hm

theorem short_pair_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E × E → E} (g : ShortExponential F 0)
    (hhom : ∀ (x v : E) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    (hLip : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 ((0 : E),(0 : E)),
      LipschitzOnWith K (spray F) U) :
    ∀ᶠ ab : E × E in 𝓝 (0,0), PairAffine g ab.1 ab.2 := by
  have hAff : ∀ᶠ z in 𝓝 ((0 : E),(0 : E)), HasAffine g z :=
    short_geodesic_affine_data g hhom hLip
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (hAff.and (g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem))
  have hinv : g.endpointChart.symm ((0 : E),0) = (0,0) := by
    have h := g.endpointChart.left_inv g.endpointChart_rest_mem
    rwa [g.endpointChart_apply,g.endpoint_at_rest] at h
  have hlim : Tendsto g.endpointChart.symm (𝓝 ((0 : E),0)) (𝓝 ((0 : E),0)) := by
    have H := ((g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)).tendsto
    rwa [hinv] at H
  filter_upwards [g.segmentDomain_open.mem_nhds g.segmentDomain_base,hlim.eventually hAff,
    hlim.eventually (Metric.ball_mem_nhds _ (half_pos hr))] with ab hD hA hn
  refine ⟨hD,hA,?_⟩
  intro k hk
  apply hball
  change dist (g.endpointChart.symm ab) (0,0) < r/2 at hn
  change dist ((g.endpointChart.symm ab).1,k • (g.endpointChart.symm ab).2) (0,0) < r
  simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff,dist_zero_right] at hn
  simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff,dist_zero_right,
    norm_smul,Real.norm_eq_abs]
  exact ⟨hn.1.trans (half_lt_self hr),
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans_lt (by linarith only [hn.2])⟩

private theorem quartic_pair_affine (a : ℝ) (g : ShortExponential (acceleration a) 0) :
    ∀ᶠ ab : Phase in 𝓝 (0,0), PairAffine g ab.1 ab.2 := by
  obtain ⟨ρ,hρ,L,hd,_,_,hLipD,hLipF⟩ := acceleration_c11 a
  let U := Metric.ball ((0 : Point),(0 : Point)) ρ
  have hU : U ∈ 𝓝 ((0 : Point),(0 : Point)) := Metric.ball_mem_nhds _ hρ
  obtain ⟨_,hLV,_⟩ := phase_lipschitz_of_c11 hd hLipD hLipF
  exact short_pair_affine g (acceleration_velocity_smul a) ⟨_,U,hU,hLV⟩

/-- Direct transport from an interior support produces a support at the
terminal endpoint which still annihilates the bracket tangent. -/
theorem short_terminal_support_with_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E × E → E} (g : ShortExponential A 0) (hreg : LocalC11 A)
    (hhom : ∀ (x v : E) (c : ℝ), A (x,c • v) = c^2 • A (x,v))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ab : E × E in 𝓝 (0,0), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (Q : Set E),
      ab.1 ∈ Q → ab.2 ∈ Q →
      (∀ cd : E × E, cd.1 ∈ Q → cd.2 ∈ Q → cd ∈ g.segmentDomain ∧
        ∀ s ∈ interval, g.segment cd s ∈ Q) →
      ∀ m : E →L[ℝ] ℝ, ArcSupport Q (g.segment ab t) m →
        ∃ n : E →L[ℝ] ℝ, ArcSupport Q ab.2 n ∧ ‖n-m‖ ≤ ε*‖m‖ ∧
          n (g.path (g.endpointChart.symm ab) 1).2 = 0 ∧
          n = m.comp (t⁻¹ • fderiv ℝ (fun y => g.segment (ab.1,y) t) ab.2) := by
  have hreg' := hreg
  obtain ⟨ρ,hρ,L,hd,_,_,hLipD,hLipF⟩ := hreg
  have hU := Metric.ball_mem_nhds ((0 : E),(0 : E)) hρ
  obtain ⟨_,hLV,_⟩ := phase_lipschitz_of_c11 hd hLipD hLipF
  filter_upwards [short_pair_affine g hhom ⟨_,_,hU,hLV⟩,
    short_normalized_endpoint_variation g hreg' ε he]
    with ab hAff hvariation
  obtain ⟨hdom,D,hD⟩ := hvariation
  intro t ht Q h₀ h₁ hQ m hm
  have ht' := Ioo_subset_Icc_self ht
  let N := t⁻¹ • D t
  let n := m.comp N
  have hN : ‖N-ContinuousLinearMap.id ℝ E‖ ≤ ε := by
    have H : N-ContinuousLinearMap.id ℝ E =
        t⁻¹ • (D t-t • ContinuousLinearMap.id ℝ E) := by
      simp [N,smul_sub,smul_smul,ht.1.ne']
    rw [H]
    refine (norm_smul_le (t⁻¹) (D t-t • ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left (hD t ht').2 (inv_nonneg.mpr ht.1.le)).trans_eq
      (by rw [mul_comm ε t,← mul_assoc,inv_mul_cancel₀ ht.1.ne',one_mul])
  have hdif : ‖n-m‖ ≤ ε*‖m‖ := by
    have He : n-m = m.comp (N-ContinuousLinearMap.id ℝ E) := by ext w; simp [n]
    rw [He]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hN (norm_nonneg m)).trans_eq
      (mul_comm _ _))
  refine ⟨n, ?_, hdif, ?_, ?_⟩
  · intro w hw
    let F := fun cd : E × E => g.segment (ab.1,cd.2) t
    have hdiff : HasFDerivAt F ((D t).comp (snd ℝ E E)) ab :=
      ((hD t ht').1).comp ab (snd ℝ E E).hasFDerivAt
    have hv := endpoint_derivative_mem_tangentCone hdiff
      (Eventually.of_forall (fun cd _ hq => (hQ (ab.1,cd.2) h₀ hq).2 t ht'))
      (zero_mem_tangentCone h₀) hw
    have h : m (D t w) ≤ 0 := hm _ (by simpa [F] using hv)
    simp only [n,N,comp_apply,smul_apply,map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) h
  · let z := g.endpointChart.symm ab
    let X := fun s => (g.path z s).1
    let V := fun s => (g.path z s).2
    have hX s (hs : s ∈ interval) : HasDerivWithinAt X (V s) interval s :=
      (g.follows z hdom.1.2 s hs).fst
    have hstay s (hs : s ∈ interval) : X s ∈ Q := (hQ ab h₀ h₁).2 s hs
    have hX₀ : X 0 = ab.1 := g.segment_zero hdom
    have hX₁ : X 1 = ab.2 := g.segment_one hdom
    have hturn : MapsTo (fun s : ℝ => 1-s) interval interval := fun s hs =>
      ⟨sub_nonneg.mpr hs.2,sub_le_self 1 hs.1⟩
    have hscale : MapsTo (fun s : ℝ => (1-s)*t) interval interval := fun s hs =>
      ⟨mul_nonneg (sub_nonneg.mpr hs.2) ht'.1,
        (mul_le_of_le_one_left ht'.1 (sub_le_self 1 hs.1)).trans ht'.2⟩
    have harg : HasDerivWithinAt (fun s : ℝ => 1-s) (-1) interval 0 := by
      simpa using ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).hasDerivWithinAt
    have harg' := harg.mul_const t
    have CH := (hX 1 one_interval).scomp_of_eq 0 harg hturn (by norm_num)
    have DH := (hX t ht').scomp_of_eq 0 harg' hscale (by norm_num)
    have CH' : HasDerivWithinAt (fun s => X (1-s)) (-(V 1)) interval 0 := by
      simpa only [neg_one_smul] using CH
    have DH' : HasDerivWithinAt (fun s => X ((1-s)*t)) (-(t • V t)) interval 0 := by
      simpa only [neg_mul,one_mul,neg_smul] using DH
    have HA : HasDerivWithinAt (fun s => g.segment (ab.1,X (1-s)) t)
        (D t (-(V 1))) interval 0 :=
      ((hD t ht').1).comp_hasDerivWithinAt_of_eq 0 CH' (by simpa using hX₁.symm)
    have heq s (hs : s ∈ interval) :
        g.segment (ab.1,X (1-s)) t = X ((1-s)*t) := by
      have H := (hAff.2.1.2 0 zero_interval (1-s) (hturn hs)).2.1 ht'
      simpa [X,z,ShortExponential.segment,affinePhase,hX₀] using congrArg Prod.fst H
    have HA' := HA.congr (fun s hs => (heq s hs).symm) (heq 0 zero_interval).symm
    have hun := uniqueDiffOn_Icc_zero_one 0 zero_interval
    have hd := (HA'.derivWithin hun).symm.trans (DH'.derivWithin hun)
    have hv : D t (V 1) = t • V t := by simpa only [map_neg,neg_inj] using hd
    have hz := short_arc_support_vanishes_on_chord g hdom.1.2 ht hstay hm
    change m (V t) = 0 at hz
    change n (V 1) = 0
    simp [n,N,hv,map_smul,hz]
  · rw [((hD t ht').1).fderiv]

theorem short_terminal_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E × E → E} (g : ShortExponential A 0) (hreg : LocalC11 A)
    (hhom : ∀ (x v : E) (c : ℝ), A (x,c • v) = c^2 • A (x,v))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ab : E × E in 𝓝 (0,0), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (Q : Set E),
      ab.1 ∈ Q → ab.2 ∈ Q →
      (∀ cd : E × E, cd.1 ∈ Q → cd.2 ∈ Q → cd ∈ g.segmentDomain ∧
        ∀ s ∈ interval, g.segment cd s ∈ Q) →
      ∀ m : E →L[ℝ] ℝ, ArcSupport Q (g.segment ab t) m →
        ∃ n : E →L[ℝ] ℝ, ArcSupport Q ab.2 n ∧ ‖n-m‖ ≤ ε*‖m‖ ∧
          n (g.path (g.endpointChart.symm ab) 1).2 = 0 := by
  filter_upwards [short_terminal_support_with_pullback g hreg hhom ε he] with ab h
  intro t ht Q ha hb hQ m hm
  obtain ⟨n,hn,hclose,hzero,_⟩ := h t ht Q ha hb hQ m hm
  exact ⟨n,hn,hclose,hzero⟩

theorem quartic_terminal_support (a : ℝ) (g : ShortExponential (acceleration a) 0)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ab : Phase in 𝓝 (0,0), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (Q : Set Point),
      ab.1 ∈ Q → ab.2 ∈ Q →
      (∀ cd : Phase, cd.1 ∈ Q → cd.2 ∈ Q → cd ∈ g.segmentDomain ∧
        ∀ s ∈ interval, g.segment cd s ∈ Q) →
      ∀ m : Point →L[ℝ] ℝ, ArcSupport Q (g.segment ab t) m →
        ∃ n : Point →L[ℝ] ℝ, ArcSupport Q ab.2 n ∧ ‖n-m‖ ≤ ε*‖m‖ ∧
          n (g.path (g.endpointChart.symm ab) 1).2 = 0 :=
  short_terminal_support g (acceleration_c11 a) (acceleration_velocity_smul a) ε he

/-- Determinant of the two normal components in the original normal basis. -/
def normalSupportDet (m n : Point →L[ℝ] ℝ) : ℝ :=
  m (normal 1 0)*n (normal 0 1)-m (normal 0 1)*n (normal 1 0)

private theorem norm_apply_le {w : Point} (hw : ‖w‖ ≤ 1) (m : Point →L[ℝ] ℝ) :
    |m w| ≤ ‖m‖ := by
  exact (by simpa only [Real.norm_eq_abs] using m.le_opNorm w : |m w| ≤ ‖m‖*‖w‖).trans
    (mul_le_of_le_one_right (norm_nonneg _) hw)

private theorem normal_basis_norm : ‖normal 1 0‖ ≤ 1 ∧ ‖normal 0 1‖ ≤ 1 := by
  constructor <;> apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr <;>
    intro i <;> fin_cases i <;> norm_num [normal,Real.norm_eq_abs]

/-- A direct pullback of both unit covectors changes the normal determinant
by at most six times the operator norm error. -/
theorem normalSupportDet_perturbation
    {m₁ m₂ n₁ n₂ : Point →L[ℝ] ℝ} {ε : ℝ}
    (he : 0 ≤ ε) (hε : ε ≤ 1)
    (hm₁ : ‖m₁‖ ≤ 1) (hm₂ : ‖m₂‖ ≤ 1)
    (hn₁ : ‖n₁-m₁‖ ≤ ε) (hn₂ : ‖n₂-m₂‖ ≤ ε) :
    |normalSupportDet n₁ n₂-normalSupportDet m₁ m₂| ≤ 6*ε := by
  have hnorm₁ : ‖n₁‖ ≤ 1+ε := by
    have h := norm_add_le (n₁-m₁) m₁
    rw [sub_add_cancel] at h
    linarith only [h,hn₁,hm₁]
  have hnorm₂ : ‖n₂‖ ≤ 1+ε := by
    have h := norm_add_le (n₂-m₂) m₂
    rw [sub_add_cancel] at h
    linarith only [h,hn₂,hm₂]
  have step {u v : Point} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      |n₁ u*n₂ v-m₁ u*m₂ v| ≤ 3*ε := by
    have h1 : |n₁ u-m₁ u| ≤ ε := (norm_apply_le hu (n₁-m₁)).trans hn₁
    have h2 : |n₂ v-m₂ v| ≤ ε := (norm_apply_le hv (n₂-m₂)).trans hn₂
    have h3 := (norm_apply_le hv n₂).trans hnorm₂
    have h4 := (norm_apply_le hu m₁).trans hm₁
    rw [show n₁ u*n₂ v-m₁ u*m₂ v =
      (n₁ u-m₁ u)*n₂ v + m₁ u*(n₂ v-m₂ v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have t1 := mul_le_mul h1 h3 (abs_nonneg _) he
    have t2 := mul_le_mul h4 h2 (abs_nonneg _) zero_le_one
    have hh := mul_le_mul_of_nonneg_left hε he
    nlinarith only [t1,t2,hh]
  have h3 := step normal_basis_norm.1 normal_basis_norm.2
  have h4 := step normal_basis_norm.2 normal_basis_norm.1
  unfold normalSupportDet
  rw [show n₁ (normal 1 0)*n₂ (normal 0 1)-n₁ (normal 0 1)*n₂ (normal 1 0) -
      (m₁ (normal 1 0)*m₂ (normal 0 1)-m₁ (normal 0 1)*m₂ (normal 1 0)) =
      (n₁ (normal 1 0)*n₂ (normal 0 1)-m₁ (normal 1 0)*m₂ (normal 0 1)) -
      (n₁ (normal 0 1)*n₂ (normal 1 0)-m₁ (normal 0 1)*m₂ (normal 1 0)) by ring]
  exact (abs_sub _ _).trans ((add_le_add h3 h4).trans_eq (by ring))

/-- Two independent normal components and small horizontal tests give a
uniform graph estimate for every vector in the common kernel. -/
theorem normalSupportDet_kernel_slope
    {m n : Point →L[ℝ] ℝ} {u : Point} {d ε : ℝ}
    (hd : 0 < d) (hdet : d ≤ |normalSupportDet m n|)
    (hm : ‖m‖ ≤ 2) (hn : ‖n‖ ≤ 2)
    (h₁ : |m (horizontal (u 0) (u 1))| ≤ ε*(|u 0|+|u 1|))
    (h₂ : |n (horizontal (u 0) (u 1))| ≤ ε*(|u 0|+|u 1|))
    (hm0 : m u = 0) (hn0 : n u = 0) :
    |u 2| ≤ 4*ε*(|u 0|+|u 1|)/d ∧
      |u 3| ≤ 4*ε*(|u 0|+|u 1|)/d := by
  let m' := (1/2 : ℝ) • m
  let n' := (1/2 : ℝ) • n
  have hM : ‖m'‖ ≤ 1 := by
    refine (norm_smul_le (1/2 : ℝ) m).trans ?_
    norm_num
    linarith only [hm]
  have hN : ‖n'‖ ≤ 1 := by
    refine (norm_smul_le (1/2 : ℝ) n).trans ?_
    norm_num
    linarith only [hn]
  have hD' : d/4 ≤ |normalSupportDet m' n'| := by
    have H : normalSupportDet m' n' = (1/4)*normalSupportDet m n := by
      simp only [normalSupportDet,m',n',smul_apply,smul_eq_mul]
      ring
    rw [H,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4)]
    linarith only [hdet]
  have hs : u = horizontal (u 0) (u 1) + u 2 • normal 1 0 + u 3 • normal 0 1 := by
    ext i
    fin_cases i <;> simp [horizontal,normal,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have eq1 : m' (horizontal (u 0) (u 1)) + m' (normal 1 0)*u 2 +
      m' (normal 0 1)*u 3 = 0 := by
    have H := congrArg m' hs
    simp only [map_add,map_smul,smul_eq_mul,smul_apply,m',hm0,mul_zero] at H ⊢
    linarith only [H]
  have eq2 : n' (horizontal (u 0) (u 1)) + n' (normal 1 0)*u 2 +
      n' (normal 0 1)*u 3 = 0 := by
    have H := congrArg n' hs
    simp only [map_add,map_smul,smul_eq_mul,smul_apply,n',hn0,mul_zero] at H ⊢
    linarith only [H]
  have hp : |m' (horizontal (u 0) (u 1))| ≤ (1/2)*ε*(|u 0|+|u 1|) := by
    simp only [m',smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans_eq (by ring)
  have hq : |n' (horizontal (u 0) (u 1))| ≤ (1/2)*ε*(|u 0|+|u 1|) := by
    simp only [n',smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact (mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans_eq (by ring)
  have H := KKM.CoupledQuarticDescent.kernel_coordinate_bounds (div_pos hd (by norm_num)) hD'
    ((norm_apply_le normal_basis_norm.1 m').trans hM) ((norm_apply_le normal_basis_norm.2 m').trans hM)
    ((norm_apply_le normal_basis_norm.1 n').trans hN) ((norm_apply_le normal_basis_norm.2 n').trans hN)
    eq1 eq2 hp hq
  convert H using 2 <;> field_simp [hd.ne'] <;> ring

/-- Extend the terminal end of an actual selected bracket once the two
velocities at its join are collinear. Starting with the longer parameter
interval makes the factor-two bound in the endpoint chart sufficient. -/
theorem quartic_extend_collinear_bracket {a : ℝ} (g : ShortExponential (acceleration a) 0)
    {Q : Set Point} (hAff : ∀ p ∈ Q, ∀ q ∈ Q, PairAffine g p q)
    {p y x b c : Point} (hp : p ∈ Q) (hy : y ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hbc : b ≠ c)
    (hx : Brackets g p y x) {s : ℝ} (hs : s ∈ Ioo 0 1) (hsy : g.segment (b,c) s = y)
    (hcol : ∃ k : ℝ, (g.path (g.endpointChart.symm (b,c)) s).2 =
      k • (g.path (g.endpointChart.symm (p,y)) 1).2) :
    Brackets g p b x ∨ Brackets g p c x := by
  let z := g.endpointChart.symm (p,y)
  let w := g.endpointChart.symm (b,c)
  have hay := hAff p hp y hy
  have hbc' := hAff b hb c hc
  have hwv : (g.path w s).2 ≠ 0 :=
    nonzero_velocity g hbc'.2.1 (by
      change g.segment (b,c) 0 ≠ g.segment (b,c) 1
      rwa [g.segment_zero hbc'.1,g.segment_one hbc'.1]) (Ioo_subset_Icc_self hs)
  obtain ⟨k,hk⟩ := hcol
  have hkn : k ≠ 0 := by
    intro h
    apply hwv
    change (g.path (g.endpointChart.symm (b,c)) s).2 = 0
    rw [hk,h,zero_smul]
  have hstep (e : ℝ) (he : e ∈ interval) (d : Point) (hd : d ∈ Q)
      (hed : (g.path w e).1 = d) (hsign : 0 < (e-s)*k) : Brackets g p d x := by
    have hout := affine_between g hbc'.2.1 (Ioo_subset_Icc_self hs) he hsy hed
    have hvel : (g.path (g.endpointChart.symm (y,d)) 0).2 =
        ((e-s)*k) • (g.path z 1).2 := by
      have H := congrArg Prod.snd (hout zero_interval)
      simpa only [affinePhase,mul_zero,add_zero,hk,smul_smul,w,z] using H
    exact bracket_glue g hay (hAff y hy d hd) (hAff y hy p hp) (hAff d hd y hy)
      (hAff d hd p hp) hsign hvel hx
  rcases lt_or_gt_of_ne hkn with hneg | hpos
  · exact Or.inl (hstep 0 zero_interval b hb (g.segment_zero hbc'.1)
      (mul_pos_of_neg_of_neg (by linarith [hs.1]) hneg))
  · exact Or.inr (hstep 1 one_interval c hc (g.segment_one hbc'.1)
      (mul_pos (sub_pos.mpr hs.2) hpos))

/-- The remaining local transverse contact test. Any pair of supports
annihilating the outgoing and older tangents must either have zero normal
determinant or force collinearity, uniformly for almost parallel tangents. -/
def QuarticTransverseJoinTest (a : ℝ) (g : ShortExponential (acceleration a) 0) : Prop :=
  ∃ d > (0 : ℝ), ∃ κ > (0 : ℝ),
    ∀ (Q : Set Point) (p y b c : Point),
      ‖p‖ < d → ‖y‖ < d → ‖b‖ < d → ‖c‖ < d →
      (p,y) ∈ g.segmentDomain → (b,c) ∈ g.segmentDomain → p ≠ y → b ≠ c →
      (∀ t ∈ interval, g.segment (p,y) t ∈ Q) →
      (∀ t ∈ interval, g.segment (b,c) t ∈ Q) →
      (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ interval, g.segment ab t ∈ Q) →
      ∀ s ∈ Ioo (0 : ℝ) 1, g.segment (b,c) s = y →
      let U := (g.path (g.endpointChart.symm (p,y)) 1).2
      let V := (g.path (g.endpointChart.symm (b,c)) s).2
      ∀ n₁ n₂ : Point →L[ℝ] ℝ,
        ArcSupport Q y n₁ → ArcSupport Q y n₂ → normalSupportDet n₁ n₂ ≠ 0 →
        n₁ U = 0 → n₂ U = 0 → n₁ V = 0 → n₂ V = 0 →
        (∀ w, n₁ w = 0 → n₂ w = 0 →
          |w 2| ≤ κ*(|w 0|+|w 1|) ∧ |w 3| ≤ κ*(|w 0|+|w 1|)) →
        ∃ k : ℝ, V = k • U

/-- With the local transverse join test, two supports with a fixed normal
determinant force an attained maximizing point back to a generator chord.
Consequently their determinant is uniformly small at all attained maxima. -/
theorem quartic_maximizer_separated_from_generators_and_det
    {a : ℝ} (ha : 0 < a) (g : ShortExponential (acceleration a) 0)
    (hJoin : QuarticTransverseJoinTest a g) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ : ℝ), (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧
      (B 0*C 1-B 1*C 0 ≠ 0) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set Point := {0,r • B,r • C}
        let Q := closure (shortHull g G)
        ∀ x ∈ Q, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q x →
          x ∉ KKM.EinsteinRankOneDescent.generatorSegments g G) ∧
      (∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set Point := {0,r • B,r • C}
        let H := shortHull g G
        let Q := closure H
        ∀ x ∈ H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q x →
          ∀ m₁ m₂ : Point →L[ℝ] ℝ, ‖m₁‖ = 1 → ‖m₂‖ = 1 →
            ArcSupport Q x m₁ → ArcSupport Q x m₂ →
            |normalSupportDet m₁ m₂| < δ) := by
  classical
  obtain ⟨d,hd,κ,hκ,hcontact⟩ := hJoin
  obtain ⟨B,C,ℓ₀,ℓ₁,K,ω,hK,hω,hBC,hdet,hmax⟩ :=
    quartic_maximizer_horizontal_support_bound ha g
  obtain ⟨u₀,v₀,hctr₀⟩ := horizontal_span_coefficients
    ⟨hBC.1,hBC.2.1⟩ ⟨hBC.2.2.1,hBC.2.2.2⟩ hdet 1 0
  obtain ⟨u₁,v₁,hctr₁⟩ := horizontal_span_coefficients
    ⟨hBC.1,hBC.2.1⟩ ⟨hBC.2.2.1,hBC.2.2.2⟩ hdet 0 1
  let E := K*(|u₀|+|v₀|+|u₁|+|v₁|)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let S : Set Point := {0,B,C}
  have hS : S.Finite := by simp [S]
  have hhor : ∀ p ∈ S, p 2 = 0 ∧ p 3 = 0 := by
    intro p hp
    simp only [S,mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact ⟨hBC.1,hBC.2.1⟩
    · exact ⟨hBC.2.2.1,hBC.2.2.2⟩
  obtain ⟨N,hN,R,hR,htrap⟩ := quartic_trap_normal_slab_and_chords a g hS.isBounded hhor
  refine ⟨B,C,ℓ₀,ℓ₁,hBC,hdet,hmax.mono ?_,?_⟩
  · intro _ hr
    dsimp only
    intro x hx hm
    exact (hr.2.2 x hx hm).1
  intro δ hδ
  let ε := min 1 (min (δ/12) (κ*δ/16))
  have he : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have he₁ : ε ≤ 1 := min_le_left _ _
  have he₂ : ε ≤ δ/12 := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : ε ≤ κ*δ/16 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d',hd',hball⟩ := Metric.mem_nhds_iff.mp
    ((quartic_pair_affine a g).and (quartic_terminal_support a g ε he))
  have hr₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsm : ∀ᶠ r : ℝ in 𝓝[>] 0, R*r < min d d' :=
    (show Tendsto (fun r : ℝ => R*r) (𝓝[>] 0) (𝓝 0) by
      simpa using hr₀.const_mul R).eventually_lt_const (lt_min hd hd')
  have hEsm : ∀ᶠ r : ℝ in 𝓝[>] 0, E*r < ε :=
    (show Tendsto (fun r : ℝ => E*r) (𝓝[>] 0) (𝓝 0) by
      simpa using hr₀.const_mul E).eventually_lt_const he
  filter_upwards [self_mem_nhdsWithin,hmax,htrap,hsm,hEsm] with r hr hxbase hrt hrs her
  have hrp : 0 < r := hr
  let G : Set Point := {0,r • B,r • C}
  let H := shortHull g G
  let Q := closure H
  have hG : (r • ·) '' S = G := by simp [S,G,Set.image_insert_eq,Set.image_singleton]
  rw [hG] at hrt
  change ∀ x ∈ H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q x →
    ∀ m₁ m₂ : Point →L[ℝ] ℝ, ‖m₁‖ = 1 → ‖m₂‖ = 1 →
      ArcSupport Q x m₁ → ArcSupport Q x m₂ → |normalSupportDet m₁ m₂| < δ
  intro x hx hmaxₓ m₁ m₂ hm₁ hm₂ hs₁ hs₂
  by_contra! hd₁
  have hsub : H ⊆ Q := subset_closure
  have hn p (hp : p ∈ Q) := (hrt.2.2 p hp).2.2
  have hnear p (hp : p ∈ Q) : ‖p‖ < min d d' := (hn p hp).trans_lt hrs
  have hbox p (hp : p ∈ Q) q (hq : q ∈ Q) : (p,q) ∈ Metric.ball ((0 : Point),0) d' := by
    simp only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,dist_zero_right,max_lt_iff]
    exact ⟨(hnear p hp).trans_le (min_le_right _ _),(hnear q hq).trans_le (min_le_right _ _)⟩
  have hAff p (hp : p ∈ Q) q (hq : q ∈ Q) := (hball (hbox p hp q hq)).1
  have hcoeff (m : Point →L[ℝ] ℝ) (hm : ‖m‖ ≤ 1) (hsup : ArcSupport Q x m) :
      |m (horizontal 1 0)| ≤ ε ∧ |m (horizontal 0 1)| ≤ ε := by
    obtain ⟨hb,hc⟩ := (hxbase.2.2 x (hsub hx) hmaxₓ).2 m hm hsup
    have hco u v (w : Point) (hw : w = u • B+v • C) :
        |m w| ≤ (|u|+|v|)*(K*r) := by
      rw [hw,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg u))
        (mul_le_mul_of_nonneg_left hc (abs_nonneg v))
    constructor
    · refine (hco u₀ v₀ _ hctr₀).trans (le_trans ?_ her.le)
      dsimp [E]
      nlinarith only [mul_nonneg (mul_nonneg hK hrp.le)
        (show 0 ≤ |u₁|+|v₁| by positivity)]
    · refine (hco u₁ v₁ _ hctr₁).trans (le_trans ?_ her.le)
      dsimp [E]
      nlinarith only [mul_nonneg (mul_nonneg hK hrp.le)
        (show 0 ≤ |u₀|+|v₀| by positivity)]
  have hbasis : ‖horizontal 1 0‖ ≤ 1 ∧ ‖horizontal 0 1‖ ≤ 1 := by
    constructor <;> apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr <;>
      intro i <;> fin_cases i <;> norm_num [horizontal,Real.norm_eq_abs]
  have horBound (m n : Point →L[ℝ] ℝ)
      (hm : ‖m‖ = 1) (hsup : ArcSupport Q x m) (hclose : ‖n-m‖ ≤ ε*‖m‖) (w : Point) :
      |n (horizontal (w 0) (w 1))| ≤ 2*ε*(|w 0|+|w 1|) := by
    rw [hm,mul_one] at hclose
    have hB := hcoeff m hm.le hsup
    have hb (e : Point) (he' : ‖e‖ ≤ 1) (hh : |m e| ≤ ε) : |n e| ≤ 2*ε := by
      have hz : |n e-m e| ≤ ε := (norm_apply_le he' (n-m)).trans hclose
      rw [show n e = (n e-m e)+m e by ring]
      exact (abs_add_le _ _).trans ((add_le_add hz hh).trans_eq (by ring))
    have hw : horizontal (w 0) (w 1) = w 0 • horizontal 1 0+w 1 • horizontal 0 1 := by
      ext i
      fin_cases i <;> simp [horizontal,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [hw,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have H₀ := mul_le_mul_of_nonneg_left (hb _ hbasis.1 hB.1) (abs_nonneg (w 0))
    have H₁ := mul_le_mul_of_nonneg_left (hb _ hbasis.2 hB.2) (abs_nonneg (w 1))
    exact (add_le_add H₀ H₁).trans_eq (by ring)
  have hCol (p y b c : Point) (hp : p ∈ Q) (hy : y ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
      (hbc : b ≠ c) {s : ℝ} (hs : s ∈ Ioo 0 1) (hsy : g.segment (b,c) s = y)
      (hpx : p ≠ x) (hxB : Brackets g p y x) :
      ∃ k : ℝ, (g.path (g.endpointChart.symm (b,c)) s).2 =
        k • (g.path (g.endpointChart.symm (p,y)) 1).2 := by
    obtain ⟨t,ht,htx⟩ := hxB
    have hpne : p ≠ y := by
      rintro rfl
      exact hpx ((g.segment_constant (hAff p hp p hp).1 (Ioo_subset_Icc_self ht)).symm.trans htx)
    have hpy := (hball (hbox p hp y hy)).2 t ht Q hp hy hrt.2.1
    obtain ⟨n₁,hn₁,hN₁,hU₁⟩ := hpy m₁ (htx ▸ hs₁)
    obtain ⟨n₂,hn₂,hN₂,hU₂⟩ := hpy m₂ (htx ▸ hs₂)
    have hold := hrt.2.1 (b,c) hb hc
    have old (n : Point →L[ℝ] ℝ) (hn : ArcSupport Q y n) :
        n (g.path (g.endpointChart.symm (b,c)) s).2 = 0 := by
      apply quartic_arc_support_vanishes_on_chord g hold.1.1.2 hs hold.2
      change ArcSupport Q (g.segment (b,c) s) n
      rwa [hsy]
    have hpair := normalSupportDet_perturbation he.le he₁ hm₁.le hm₂.le
      (by simpa [hm₁] using hN₁) (by simpa [hm₂] using hN₂)
    have hnorm (m n : Point →L[ℝ] ℝ) (hm : ‖m‖ = 1) (h : ‖n-m‖ ≤ ε*‖m‖) : ‖n‖ ≤ 2 := by
      have H := norm_add_le (n-m) m
      rw [sub_add_cancel,hm] at H
      rw [hm,mul_one] at h
      linarith only [H,h,he₁]
    have hdet' : δ/2 ≤ |normalSupportDet n₁ n₂| := by
      have HH := abs_sub_le (normalSupportDet m₁ m₂) (normalSupportDet n₁ n₂) 0
      rw [sub_zero,sub_zero,abs_sub_comm (normalSupportDet m₁ m₂)] at HH
      linarith only [HH,hpair,hd₁,he₂]
    have hnz : normalSupportDet n₁ n₂ ≠ 0 := by
      intro h
      rw [h,abs_zero] at hdet'
      linarith only [hdet',hδ]
    have hcoef : 4*(2*ε)/(δ/2) ≤ κ := by
      apply (div_le_iff₀ (by positivity : 0 < δ/2)).mpr
      nlinarith only [he₃]
    have hker w (hw₁ : n₁ w = 0) (hw₂ : n₂ w = 0) :
        |w 2| ≤ κ*(|w 0|+|w 1|) ∧ |w 3| ≤ κ*(|w 0|+|w 1|) := by
      have HS := normalSupportDet_kernel_slope (by positivity : 0 < δ/2) hdet'
        (hnorm m₁ n₁ hm₁ hN₁) (hnorm m₂ n₂ hm₂ hN₂)
        (horBound m₁ n₁ hm₁ hs₁ hN₁ w) (horBound m₂ n₂ hm₂ hs₂ hN₂ w) hw₁ hw₂
      have hh := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ |w 0|+|w 1| by positivity)
      rw [div_mul_eq_mul_div] at hh
      exact ⟨HS.1.trans hh,HS.2.trans hh⟩
    exact hcontact Q p y b c ((hnear p hp).trans_le (min_le_left _ _))
      ((hnear y hy).trans_le (min_le_left _ _)) ((hnear b hb).trans_le (min_le_left _ _))
      ((hnear c hc).trans_le (min_le_left _ _)) (hrt.2.1 (p,y) hp hy).1 hold.1 hpne hbc
      (hrt.2.1 (p,y) hp hy).2 hold.2 hrt.2.1 s hs hsy n₁ n₂ hn₁ hn₂ hnz hU₁ hU₂
      (old n₁ hn₁) (old n₂ hn₂) hker
  have step (p y b c : Point) (hp : p ∈ Q) (hy : y ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
      (hbc : b ≠ c) (hpx : p ≠ x) (hbr : Brackets g p y x) (hold : Brackets g b c y) :
      Brackets g p b x ∨ Brackets g p c x := by
    obtain ⟨s,hs,hsy⟩ := hold
    exact quartic_extend_collinear_bracket g hAff hp hy hb hc hbc hbr hs hsy
      (hCol p y b c hp hy hb hc hbc hs hsy hpx hbr)
  have down (p : Point) (hp : p ∈ Q) (hpx : p ≠ x) (y : Point) (hy : y ∈ H) (hb : Brackets g p y x) :
      ∃ q ∈ G, Brackets g p q x := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    clear hy
    induction j generalizing y with
    | zero => exact ⟨y,hj,hb⟩
    | succ j ih =>
      by_cases hold : y ∈ KKM.HullStageDescent.stage (shortInterp g) G j
      · exact ih y hb hold
      · obtain ⟨b,hb',c,hc',hne,_,_,ho⟩ := new_stage_bracket g hsub hAff hj hold
        rcases step p y b c hp (hsub (mem_iUnion.mpr ⟨j+1,hj⟩))
          (hsub (mem_iUnion.mpr ⟨j,hb'⟩)) (hsub (mem_iUnion.mpr ⟨j,hc'⟩)) hne hpx hb ho with h|h
        · exact ih b h hb'
        · exact ih c h hc'
  have hxedge := (hxbase.2.2 x (hsub hx) hmaxₓ).1
  have hnot : x ∉ G := fun h => hxedge
    ⟨x,h,x,h,0,zero_interval,g.segment_zero (hAff x (hsub hx) x (hsub hx)).1⟩
  have first (j : ℕ) (hj : x ∈ KKM.HullStageDescent.stage (shortInterp g) G j) :
      ∃ p ∈ H, ∃ y ∈ H, p ≠ x ∧ Brackets g p y x := by
    induction j with
    | zero => exact (hnot hj).elim
    | succ j ih =>
      by_cases hold : x ∈ KKM.HullStageDescent.stage (shortInterp g) G j
      · exact ih hold
      · obtain ⟨b,hb,c,hc,_,hbx,_,hbr⟩ := new_stage_bracket g hsub hAff hj hold
        exact ⟨b,mem_iUnion.mpr ⟨j,hb⟩,c,mem_iUnion.mpr ⟨j,hc⟩,hbx,hbr⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨p,hp,y,hy,hpx,hb⟩ := first j hj
  obtain ⟨c,hc,hbr⟩ := down p (hsub hp) hpx y hy hb
  have hcQ := hsub (subset_shortHull g G hc)
  have hcx : c ≠ x := fun he => hnot (he ▸ hc)
  obtain ⟨b,hb',hrev⟩ := down c hcQ hcx p hp (brackets_reverse g (hAff p (hsub hp) c hcQ) hbr)
  obtain ⟨s,hs,heq⟩ := hrev
  exact hxedge ⟨c,hc,b,hb',s,Ioo_subset_Icc_self hs,heq⟩

theorem quartic_maximizer_normal_det_tends_to_zero
    {a : ℝ} (ha : 0 < a) (g : ShortExponential (acceleration a) 0)
    (hJoin : QuarticTransverseJoinTest a g) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ : ℝ), (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧
      (B 0*C 1-B 1*C 0 ≠ 0) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set Point := {0,r • B,r • C}
        let H := shortHull g G
        let Q := closure H
        ∀ x ∈ H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q x →
          ∀ m₁ m₂ : Point →L[ℝ] ℝ, ‖m₁‖ = 1 → ‖m₂‖ = 1 →
            ArcSupport Q x m₁ → ArcSupport Q x m₂ →
            |normalSupportDet m₁ m₂| < δ := by
  obtain ⟨B,C,ℓ₀,ℓ₁,hBC,hdet,_,hdecay⟩ :=
    quartic_maximizer_separated_from_generators_and_det ha g hJoin
  exact ⟨B,C,ℓ₀,ℓ₁,hBC,hdet,hdecay⟩

section CenteredContact

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem homogeneous_euler {P : X → ℝ} {u : X}
    (hP : ∀ c : ℝ, ∀ x : X, P (c • x) = c^2 * P x)
    (hu : DifferentiableAt ℝ P u) : fderiv ℝ P u u = 2*P u := by
  have H := hu.hasFDerivAt.comp_hasDerivAt_of_eq 1
    ((hasDerivAt_id (1 : ℝ)).smul_const u) (by simp)
  have H' : HasDerivAt (fun t : ℝ => P (t • u)) (2*P u) 1 := by
    simp_rw [hP]
    simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (P u))
  simpa using H.unique H'

/-- In bisector coordinates the signed contact residual is exactly the
centered divided difference, even when the slopes nearly coincide. -/
theorem contactResidual_eq_centered {P : X → ℝ} {u v : X} {t : ℝ}
    (hP : ∀ c : ℝ, ∀ x : X, P (c • x) = c^2 * P x)
    (hleft : DifferentiableAt ℝ P (u+(-t) • v))
    (hright : DifferentiableAt ℝ P (u+t • v)) :
    KKM.SprayFiveArcDescent.contactResidual P (u+(-t) • v) (u+t • v) =
      KKM.CoupledQuarticContact.centeredResidual
        (fun s => P (u+s • v)) (deriv (fun s => P (u+s • v))) t := by
  let L := u+(-t) • v
  let R := u+t • v
  have hp (s : ℝ) (hs : DifferentiableAt ℝ P (u+s • v)) :
      deriv (fun q => P (u+q • v)) s = fderiv ℝ P (u+s • v) v := by
    have H : HasDerivAt (fun q => u+q • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add u
    exact (hs.hasFDerivAt.comp_hasDerivAt s H).deriv
  have hLR : L+(2*t) • v = R := by dsimp [L,R]; module
  have hRL : R+(-2*t) • v = L := by dsimp [L,R]; module
  have eL := homogeneous_euler hP hleft
  have eR := homogeneous_euler hP hright
  have hL : fderiv ℝ P L R = 2*P L+(2*t)*fderiv ℝ P L v := by
    conv_lhs => rw [← hLR]
    rw [map_add,map_smul,smul_eq_mul,eL]
  have hR : fderiv ℝ P R L = 2*P R+(-2*t)*fderiv ℝ P R v := by
    conv_lhs => rw [← hRL]
    rw [map_add,map_smul,smul_eq_mul,eR]
  rw [KKM.SprayFiveArcDescent.contactResidual,KKM.CoupledQuarticContact.centeredResidual,
    hp _ hleft,hp _ hright]
  change fderiv ℝ P L R-fderiv ℝ P R L =
    2*(P L-P R)+2*t*(fderiv ℝ P L v+fderiv ℝ P R v)
  rw [hL,hR]
  ring

/-- A cubic-size error in the centered difference preserves the obstruction
for arbitrarily close independent directions. -/
theorem quartic_centered_contact_exclusion {P : X → ℝ} {u v : X} {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hP : ∀ c : ℝ, ∀ x : X, P (c • x) = c^2 * P x)
    (hleft : DifferentiableAt ℝ P (u+(-t) • v))
    (hright : DifferentiableAt ℝ P (u+t • v))
    {e e₁ e₂ e₃ : ℝ → ℝ}
    (hval : ∀ s, P (u+s • v) = a*KKM.CoupledQuarticContact.imagSlope s+e s)
    (h₁ : ∀ s, HasDerivAt e (e₁ s) s) (h₂ : ∀ s, HasDerivAt e₁ (e₂ s) s)
    (h₃ : ∀ s, HasDerivAt e₂ (e₃ s) s) (hc : Continuous e₃)
    (hb : ∀ s ∈ Icc (-t) t, |e₃ s| ≤ 6*a) :
    KKM.SprayFiveArcDescent.contactResidual P (u+(-t) • v) (u+t • v) ≠ 0 := by
  rw [contactResidual_eq_centered hP hleft hright]
  have hv : (fun s => P (u+s • v)) =
      (fun s => a*KKM.CoupledQuarticContact.imagSlope s+e s) := funext hval
  rw [hv]
  have hder :
      deriv (fun s => a*KKM.CoupledQuarticContact.imagSlope s+e s) =
      (fun s => a*deriv KKM.CoupledQuarticContact.imagSlope s+e₁ s) := by
    funext s
    have h := KKM.CoupledQuarticContact.imagSlope_derivative s
    simpa only [h.deriv] using ((h.const_mul a).add (h₁ s)).deriv
  rw [hder]
  exact KKM.CoupledQuarticContact.perturbed_imag_ne_zero ha ht ht₁ le_rfl h₁ h₂ h₃ hc hb

end CenteredContact

private theorem chord_quadratic_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X V B : ℝ → E} {b : E} {ε : ℝ}
    (he : 0 ≤ ε) (hX : ∀ t ∈ interval, HasDerivWithinAt X (V t) interval t)
    (hV : ∀ t ∈ interval, HasDerivWithinAt V (B t) interval t)
    (hB : ∀ t ∈ interval, ‖B t-b‖ ≤ ε) :
    ∀ t ∈ interval, ‖X t-X 0-t • V 0-(t^2/2) • b‖ ≤ ε := by
  have h₁ : ∀ t ∈ interval, ‖V t-V 0-t • b‖ ≤ ε := by
    intro t ht
    let F := fun s : ℝ => V s-V 0-s • b
    have hF s (hs : s ∈ interval) : HasDerivWithinAt F (B s-b) interval s := by
      simpa [F] using ((hV s hs).sub_const (V 0)).sub
        (((hasDerivAt_id s).smul_const b).hasDerivWithinAt (s := interval))
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hF
      (fun s hs => hB s (Ico_subset_Icc_self hs)) t ht
    have ht' : t-0 ≤ 1 := by simpa using ht.2
    simpa [F] using h.trans (mul_le_of_le_one_right he ht')
  intro t ht
  let F := fun s : ℝ => X s-X 0-s • V 0-(s^2/2) • b
  have hF s (hs : s ∈ interval) : HasDerivWithinAt F (V s-V 0-s • b) interval s := by
    have H := (((hasDerivAt_id s).pow 2).div_const 2).smul_const b
    have h₂ : HasDerivAt (fun s : ℝ => (s^2/2) • b) (s • b) s := by
      convert H using 1
      simp
    simpa [F] using (((hX s hs).sub_const (X 0)).sub
      (((hasDerivAt_id s).smul_const (V 0)).hasDerivWithinAt (s := interval))).sub
      (h₂.hasDerivWithinAt (s := interval))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hF
    (fun s hs => h₁ s (Ico_subset_Icc_self hs)) t ht
  have ht' : t-0 ≤ 1 := by simpa using ht.2
  simpa [F] using h.trans (mul_le_of_le_one_right he ht')

/-- Second-order interpolation and logarithm limits for actual selected
chords based anywhere in a fixed smaller ball. The endpoint difference
is allowed to have zero limiting normalized velocity. -/
theorem short_chord_second_order_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E} (g : ShortExponential F 0) {R : ℝ} (hR : 0 < R)
    (hcont₀ : ∀ y w : E, ‖y‖ < R → ContinuousAt F (y,w))
    (hhom : ∀ (x v : E) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    (hbound : ∃ L > (0 : ℝ), ∀ᶠ ab : E × E in 𝓝 (0,0),
      ab ∈ g.segmentDomain ∧ ∀ t ∈ interval,
        let z := g.path (g.endpointChart.symm ab) t
        ‖z.2‖ ≤ 2*‖ab.2-ab.1‖ ∧
        ‖z.2-(ab.2-ab.1)‖ ≤ L*‖ab.2-ab.1‖^2 ∧
        ‖z.1‖ ≤ ‖ab.1‖+2*‖ab.2-ab.1‖) :
    ∃ d > (0 : ℝ), ∀ (y w : E), ‖y‖ < d →
      ∀ (P Q : ℝ → E), Tendsto P (𝓝[>] 0) (𝓝 y) → Tendsto Q (𝓝[>] 0) (𝓝 y) →
      Tendsto (fun h => h⁻¹ • (Q h-P h)) (𝓝[>] 0) (𝓝 w) →
      let A := F (y,w)
      Tendsto (fun h => (h^2)⁻¹ • (pairLog g (P h) (Q h)-(Q h-P h))) (𝓝[>] 0)
        (𝓝 ((-1/2 : ℝ) • A)) ∧
      ∀ t ∈ interval, Tendsto (fun h => (h^2)⁻¹ •
        (g.segment (P h,Q h) t-(P h+t • (Q h-P h)))) (𝓝[>] 0)
        (𝓝 ((-(t*(1-t)/2)) • A)) := by
  obtain ⟨L,hL,hbound⟩ := hbound
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hbound
  let d := min ρ R
  refine ⟨d,lt_min hρ hR,?_⟩
  intro y w hy P Q hP hQ hW
  let A := F (y,w)
  have hcont := hcont₀ y w (hy.trans_le (min_le_right _ _))
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, (P r,Q r) ∈ Metric.ball ((0 : E),(0 : E)) ρ := by
    apply (hP.prodMk_nhds hQ).eventually
    apply Metric.isOpen_ball.mem_nhds
    simp only [Metric.mem_ball,Prod.dist_eq,dist_zero_right,Prod.fst_zero,Prod.snd_zero,max_lt_iff]
    exact ⟨hy.trans_le (min_le_left _ _),hy.trans_le (min_le_left _ _)⟩
  have hD₀ : Tendsto (fun h => ‖Q h-P h‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hQ.sub hP).norm
  let v := fun h => h⁻¹ • (Q h-P h)
  have herr : Tendsto (fun h => L*‖Q h-P h‖*‖v h‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hD₀.const_mul L).mul hW.norm
  have hprep (ε : ℝ) (hε : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ interval,
      let Z := g.path (g.endpointChart.symm (P h,Q h)) t
      ‖F Z-h^2 • A‖ ≤ ε*h^2 := by
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨e,he,heB⟩ := hcont ε hε
    have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖P h-y‖+2*‖Q h-P h‖ < e := by
      have H := (tendsto_iff_norm_sub_tendsto_zero.mp hP).add (hD₀.const_mul 2)
      exact (show Tendsto (fun h => ‖P h-y‖+2*‖Q h-P h‖) (𝓝[>] 0) (𝓝 0) by
        simpa using H).eventually_lt_const he
    filter_upwards [hnear,hpos,hp,hW.eventually (Metric.ball_mem_nhds _ (half_pos he)),
      herr.eventually_lt_const (half_pos he)] with h hh hp₀ hDist hw H
    let z := g.endpointChart.symm (P h,Q h)
    obtain ⟨hab,hv⟩ := hball hh
    intro t ht
    let Z := g.path z t
    have hne : h ≠ 0 := ne_of_gt hp₀
    have hvel' : ‖h⁻¹ • Z.2-v h‖ ≤ L*‖Q h-P h‖*‖v h‖ := by
      change ‖h⁻¹ • Z.2-h⁻¹ • (Q h-P h)‖ ≤ L*‖Q h-P h‖*‖h⁻¹ • (Q h-P h)‖
      rw [← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp₀)]
      exact ((mul_le_mul_of_nonneg_left (hv t ht).2.1 (inv_nonneg.mpr hp₀.le)).trans_eq
        (by ring))
    have hx₀ : (g.path z 0).1 = P h := g.segment_zero hab
    have hx (s : ℝ) (hs : s ∈ interval) :
        HasDerivWithinAt (fun t => (g.path z t).1) (g.path z s).2 interval s :=
      (g.follows z hab.1.2 s hs).fst
    have hdx := norm_image_sub_le_of_norm_deriv_le_segment' hx
      (fun s hs => (hv s (Ico_subset_Icc_self hs)).1) t ht
    rw [hx₀,sub_zero] at hdx
    have hpt : ‖Z.1-y‖ < e := by
      have h := norm_sub_le_norm_sub_add_norm_sub Z.1 (P h) y
      have H' := hdx.trans (mul_le_of_le_one_right (by positivity) ht.2)
      linarith only [H',h,hDist]
    have hvt : ‖h⁻¹ • Z.2-w‖ < e := by
      have htriangle := norm_sub_le_norm_sub_add_norm_sub (h⁻¹ • Z.2) (v h) w
      have hw' : ‖v h-w‖ < e/2 := by simpa [Metric.mem_ball,dist_eq_norm] using hw
      exact htriangle.trans_lt ((add_lt_add (hvel'.trans_lt H) hw').trans_eq (by ring))
    have hz : dist (Z.1,h⁻¹ • Z.2) (y,w) < e := by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨by simpa only [dist_eq_norm] using hpt,by simpa only [dist_eq_norm] using hvt⟩
    have hA := (heB hz).le
    rw [dist_eq_norm] at hA
    have He : F Z-h^2 • A =
        h^2 • (F (Z.1,h⁻¹ • Z.2)-A) := by
      rw [smul_sub,hhom,smul_smul]
      rw [← mul_pow,mul_inv_cancel₀ hne,one_pow,one_smul]
    change ‖F Z-h^2 • A‖ ≤ ε*h^2
    rw [He,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_comm ε]
    exact mul_le_mul_of_nonneg_left hA (sq_nonneg _)
  have hquadratic (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ h : ℝ in 𝓝[>] 0, (P h,Q h) ∈ g.segmentDomain ∧ ∀ t ∈ interval,
        ‖g.segment (P h,Q h) t-P h-t • pairLog g (P h) (Q h)-(t^2/2) • (h^2 • A)‖ ≤
          ε*h^2 := by
    filter_upwards [hnear,hprep ε hε] with h hh hB
    obtain ⟨hab,hv⟩ := hball hh
    let z := g.endpointChart.symm (P h,Q h)
    have h₀ : (g.path z 0).1 = P h := g.segment_zero hab
    have h₁ : (g.path z 0).2 = pairLog g (P h) (Q h) := congrArg Prod.snd (g.initial z hab.1.2)
    refine ⟨hab,fun t ht => ?_⟩
    have H := chord_quadratic_error (b := h^2 • A) (mul_nonneg hε.le (sq_nonneg h))
      (fun s hs => (g.follows z hab.1.2 s hs).fst)
      (fun s hs => (g.follows z hab.1.2 s hs).snd) hB t ht
    change ‖g.segment (P h,Q h) t-(g.path z 0).1-t • (g.path z 0).2-
      (t^2/2) • (h^2 • A)‖ ≤ ε*h^2 at H
    rwa [h₀,h₁] at H
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hpos,hquadratic (ε/2) (half_pos he)] with h hhp hh
    have hne := ne_of_gt (show 0 < h from hhp)
    have H := hh.2 1 one_interval
    rw [g.segment_one hh.1] at H
    norm_num only [one_pow,one_smul] at H
    let v := pairLog g (P h) (Q h)
    have hE : (h^2)⁻¹ • (v-(Q h-P h))-(-1/2 : ℝ) • A =
        -((h^2)⁻¹ • (Q h-P h-v-(1/2 : ℝ) • (h^2 • A))) := by
      have hc : (h^2)⁻¹*((1/2 : ℝ)*h^2) = 1/2 := by field_simp [hne]
      have hn : (-1/2 : ℝ) = -(1/2) := by ring
      simp only [smul_sub,smul_smul,hc,hn,neg_smul]
      abel
    rw [dist_eq_norm]
    change ‖(h^2)⁻¹ • (v-(Q h-P h))-(-1/2 : ℝ) • A‖ < ε
    rw [hE,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine ((mul_le_mul_of_nonneg_left H (by positivity)).trans_eq ?_).trans_lt (half_lt_self he)
    field_simp [hne]
  · intro t ht
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hpos,hquadratic (ε/4) (by positivity)] with h hhp hh
    have hne := ne_of_gt (show 0 < h from hhp)
    let v := pairLog g (P h) (Q h)
    let D := fun s => g.segment (P h,Q h) s-P h-s • v-(s^2/2) • (h^2 • A)
    have htD : ‖D t‖ ≤ (ε/4)*h^2 := hh.2 t ht
    have h1D : ‖D 1‖ ≤ (ε/4)*h^2 := hh.2 1 one_interval
    have H : g.segment (P h,Q h) t-(P h+t • (Q h-P h)) =
        (D t-t • D 1)+(-(t*(1-t)/2)) • (h^2 • A) := by
      dsimp [D]
      rw [g.segment_one hh.1]
      module
    rw [dist_eq_norm,H,smul_add,smul_smul]
    have heq : (h^2)⁻¹*(-(t*(1-t)/2))*h^2 = -(t*(1-t)/2) := by field_simp [hne]; ring
    rw [smul_smul,heq,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hsum : ‖D t-t • D 1‖ ≤ (ε/2)*h^2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      have H' := (mul_le_of_le_one_left (norm_nonneg (D 1)) ht.2).trans h1D
      linarith only [htD,H']
    refine ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_).trans_lt (half_lt_self he)
    field_simp [hne]

theorem quartic_short_chord_second_order (a : ℝ) (g : ShortExponential (acceleration a) 0) :
    ∃ d > (0 : ℝ), ∀ (y w : Point), ‖y‖ < d →
      ∀ (P Q : ℝ → Point), Tendsto P (𝓝[>] 0) (𝓝 y) → Tendsto Q (𝓝[>] 0) (𝓝 y) →
      Tendsto (fun h => h⁻¹ • (Q h-P h)) (𝓝[>] 0) (𝓝 w) →
      let A := acceleration a (y,w)
      Tendsto (fun h => (h^2)⁻¹ • (pairLog g (P h) (Q h)-(Q h-P h))) (𝓝[>] 0)
        (𝓝 ((-1/2 : ℝ) • A)) ∧
      ∀ t ∈ interval, Tendsto (fun h => (h^2)⁻¹ •
        (g.segment (P h,Q h) t-(P h+t • (Q h-P h)))) (𝓝[>] 0)
        (𝓝 ((-(t*(1-t)/2)) • A)) := by
  obtain ⟨R,hR,_,_,hC,hvel,_,_⟩ := acceleration_c11 a
  apply short_chord_second_order_of_bound g hR ?_ (acceleration_velocity_smul a)
    (quartic_chord_uniform_velocity a g)
  intro y w hy
  by_cases hw : w = 0
  · subst w
    apply (hvel y _).continuousAt
    simp only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,dist_zero_right,
      norm_zero,max_lt_iff]
    exact ⟨hy,hR⟩
  · -- Scale velocity into the neighborhood where the acceleration is C².
    let c : ℝ := R/(2*(‖w‖+1))
    have hc : 0 < c := by dsimp [c]; positivity
    have hx : (y,c • w) ∈ Metric.ball ((0 : Point),(0 : Point)) R := by
      simp only [Metric.mem_ball,Prod.dist_eq,dist_zero_right,Prod.fst_zero,Prod.snd_zero,
        max_lt_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      refine ⟨hy,?_⟩
      dsimp [c]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith only [mul_nonneg hR.le (norm_nonneg w),hR]
    let T := fun z : Phase => (z.1,c • z.2)
    have hb : ContinuousAt (acceleration a) (T (y,w)) :=
      (hC (y,c • w) hx (smul_ne_zero hc.ne' hw)).continuousAt
    have hT : Continuous T := continuous_fst.prodMk (continuous_snd.const_smul c)
    have heq : (fun z : Phase => (c^2)⁻¹ • (acceleration a) (T z)) = acceleration a := by
      funext z
      change (c^2)⁻¹ • acceleration a (z.1,c • z.2) = acceleration a z
      rw [acceleration_velocity_smul,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_smul]
    rw [← heq]
    exact (hb.comp' hT.continuousAt).const_smul (c^2)⁻¹

private theorem scaled_first_of_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → E} {v : E}
    (h : Tendsto (fun r => (r^2)⁻¹ • P r) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun r => r⁻¹ • P r) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply (show Tendsto (fun r => r • ((r^2)⁻¹ • P r)) (𝓝[>] 0) (𝓝 0) by
    simpa only [zero_smul] using hr.smul h).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with r hrp
  have hn : r ≠ 0 := ne_of_gt (show 0 < r from hrp)
  rw [smul_smul,show r*(r^2)⁻¹ = r⁻¹ by field_simp [hn]; ring]

/-- The signed Jensen defect at a supported join. The two endpoint families
are radial arcs from the join in the short-chart logarithm. One family
may run along either direction of the older chord. -/
theorem short_signed_jensen_at_radial_join {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E} (g : ShortExponential F 0) {d : ℝ}
    (hhom : ∀ (x v : E) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    (hlog :  ∀ (y w : E), ‖y‖ < d →
      ∀ (P Q : ℝ → E), Tendsto P (𝓝[>] 0) (𝓝 y) → Tendsto Q (𝓝[>] 0) (𝓝 y) →
      Tendsto (fun h => h⁻¹ • (Q h-P h)) (𝓝[>] 0) (𝓝 w) →
      let A := F (y,w)
      Tendsto (fun h => (h^2)⁻¹ • (pairLog g (P h) (Q h)-(Q h-P h))) (𝓝[>] 0)
        (𝓝 ((-1/2 : ℝ) • A)) ∧
      ∀ t ∈ interval, Tendsto (fun h => (h^2)⁻¹ •
        (g.segment (P h,Q h) t-(P h+t • (Q h-P h)))) (𝓝[>] 0)
        (𝓝 ((-(t*(1-t)/2)) • A))) : ∀ y : E, ‖y‖ < d → ∀ (Q : Set E), y ∈ Q →
      (∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ interval, g.segment ab t ∈ Q) →
      ∀ m : E →L[ℝ] ℝ, ArcSupport Q y m → ∀ u v : E, m u = 0 → m v = 0 →
      ∀ (P R : ℝ → E), Tendsto P (𝓝[>] 0) (𝓝 y) → Tendsto R (𝓝[>] 0) (𝓝 y) →
        Tendsto (fun h => h⁻¹ • (P h-y)) (𝓝[>] 0) (𝓝 u) →
        Tendsto (fun h => h⁻¹ • (R h-y)) (𝓝[>] 0) (𝓝 v) →
        (∀ᶠ h : ℝ in 𝓝[>] 0, P h ∈ Q ∧ R h ∈ Q ∧ pairLog g y (P h) = h • u ∧
          pairLog g y (R h) = h • v) →
        ∀ t ∈ interval,
        let G := fun w => m ((-1/2 : ℝ) • F (y,w))
        G ((1-t) • u+t • v)-(1-t)*G u-t*G v+t*(1-t)*G (u-v) ≤ 0 := by
  intro y hy Q hyQ hQ m hm u v hu hv P R hP hR hPu hRv hp t ht
  let C := fun h => g.segment (P h,R h) t
  let B := fun h => P h+t • (R h-P h)
  let w := u+t • (v-u)
  let A := fun z => F (y,z)
  let G := fun z => m ((-1/2 : ℝ) • A z)
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ => y) (𝓝[>] 0) (𝓝 y) := tendsto_const_nhds
  have hδ : Tendsto (fun h => h⁻¹ • (R h-P h)) (𝓝[>] 0) (𝓝 (v-u)) := by
    have HH := hRv.sub hPu
    simpa only [← smul_sub,sub_sub_sub_cancel_right] using HH
  have hC := (hlog y (v-u) hy P R hP hR hδ).2 t ht
  have hD : Tendsto (fun h => h⁻¹ • (C h-B h)) (𝓝[>] 0) (𝓝 0) :=
    scaled_first_of_second hC
  have hB : Tendsto (fun h => h⁻¹ • (B h-y)) (𝓝[>] 0) (𝓝 w) := by
    apply (hPu.add (hδ.const_smul t)).congr'
    filter_upwards with h
    dsimp [B]
    rw [show P h+t • (R h-P h)-y = (P h-y)+t • (R h-P h) by abel,smul_add,smul_comm t h⁻¹]
  have hC' : Tendsto (fun h => h⁻¹ • (C h-y)) (𝓝[>] 0) (𝓝 w) := by
    have H := hD.add hB
    rw [zero_add] at H
    apply H.congr'
    filter_upwards with h
    rw [← smul_add,sub_add_sub_cancel]
  have hC₀ : Tendsto C (𝓝[>] 0) (𝓝 y) := by
    apply (show Tendsto (fun h => h • (h⁻¹ • (C h-y))+y) (𝓝[>] 0) (𝓝 y) by
      simpa only [zero_smul,zero_add] using (hr.smul hC').add_const y).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with h hpos
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt (show 0 < h from hpos)),one_smul,sub_add_cancel]
  have hlogP := (hlog y u hy (fun _ => y) P hconst hP hPu).1
  have hlogR := (hlog y v hy (fun _ => y) R hconst hR hRv).1
  have hlogC := (hlog y w hy (fun _ => y) C hconst hC₀ hC').1
  let Pu := fun h => (h^2)⁻¹ • (P h-y-h • u)
  let Rv := fun h => (h^2)⁻¹ • (R h-y-h • v)
  have hPu' : Tendsto Pu (𝓝[>] 0) (𝓝 ((1/2 : ℝ) • A u)) := by
    have H := hlogP.neg
    change Tendsto _ _ (𝓝 (-((-1/2 : ℝ) • A u))) at H
    rw [show -((-1/2 : ℝ) • A u) = (1/2 : ℝ) • A u by module] at H
    apply H.congr'
    filter_upwards [hp] with h hh
    simp [Pu,hh.2.2.1,← smul_neg,neg_sub]
  have hRv' : Tendsto Rv (𝓝[>] 0) (𝓝 ((1/2 : ℝ) • A v)) := by
    have H := hlogR.neg
    change Tendsto _ _ (𝓝 (-((-1/2 : ℝ) • A v))) at H
    rw [show -((-1/2 : ℝ) • A v) = (1/2 : ℝ) • A v by module] at H
    apply H.congr'
    filter_upwards [hp] with h hh
    simp [Rv,hh.2.2.2,← smul_neg,neg_sub]
  have hB' : Tendsto (fun h => (h^2)⁻¹ • (B h-y-h • w)) (𝓝[>] 0)
      (𝓝 ((1-t) • ((1/2 : ℝ) • A u)+t • ((1/2 : ℝ) • A v))) := by
    apply ((hPu'.const_smul (1-t)).add (hRv'.const_smul t)).congr'
    filter_upwards with h
    dsimp [Pu,Rv,B,w]
    module
  have htotal : Tendsto (fun h => (h^2)⁻¹ • (pairLog g y (C h)-h • w)) (𝓝[>] 0)
      (𝓝 ((-1/2 : ℝ) • A w+(-(t*(1-t)/2)) • A (v-u)+
          ((1-t) • ((1/2 : ℝ) • A u)+t • ((1/2 : ℝ) • A v)))) := by
    apply ((hlogC.add hC).add hB').congr'
    filter_upwards with h
    dsimp [C,B,w]
    rw [← smul_add,← smul_add]
    congr 1
    abel
  have hmw : m w = 0 := by simp [w,hu,hv]
  have htest : ∀ᶠ h in 𝓝[>] (0 : ℝ), m ((h^2)⁻¹ • (pairLog g y (C h)-h • w)) ≤ 0 := by
    filter_upwards [hp] with h hh
    have hch := hQ (P h,R h) hh.1 hh.2.1
    have hyc := hQ (y,C h) hyQ (hch.2 t ht)
    have hv := short_log_mem_tangentCone g hyc.1 hyc.2
    have he := hm _ hv
    rw [map_smul,map_sub,map_smul,hmw,smul_zero,sub_zero,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) he
  have H := le_of_tendsto ((m.continuous.tendsto _).comp htotal) htest
  have hev : A (v-u) = A (u-v) := by
    have H := hhom y (u-v) (-1)
    simpa [A,neg_one_smul,neg_sub] using H
  change G ((1-t) • u+t • v)-(1-t)*G u-t*G v+t*(1-t)*G (u-v) ≤ 0
  have hw' : w = (1-t) • u+t • v := by dsimp [w]; module
  rw [hev,hw'] at H
  simp only [map_add,map_smul,smul_eq_mul] at H
  dsimp [G]
  simp only [map_smul,smul_eq_mul]
  convert H using 1
  ring

theorem quartic_signed_jensen_at_radial_join (a : ℝ)
    (g : ShortExponential (acceleration a) 0) :
    ∃ d > (0 : ℝ), ∀ y : Point, ‖y‖ < d → ∀ (Q : Set Point), y ∈ Q →
      (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ interval, g.segment ab t ∈ Q) →
      ∀ m : Point →L[ℝ] ℝ, ArcSupport Q y m → ∀ u v : Point, m u = 0 → m v = 0 →
      ∀ (P R : ℝ → Point), Tendsto P (𝓝[>] 0) (𝓝 y) → Tendsto R (𝓝[>] 0) (𝓝 y) →
        Tendsto (fun h => h⁻¹ • (P h-y)) (𝓝[>] 0) (𝓝 u) →
        Tendsto (fun h => h⁻¹ • (R h-y)) (𝓝[>] 0) (𝓝 v) →
        (∀ᶠ h : ℝ in 𝓝[>] 0, P h ∈ Q ∧ R h ∈ Q ∧ pairLog g y (P h) = h • u ∧
          pairLog g y (R h) = h • v) →
        ∀ t ∈ interval,
        let G := fun w => m ((-1/2 : ℝ) • acceleration a (y,w))
        G ((1-t) • u+t • v)-(1-t)*G u-t*G v+t*(1-t)*G (u-v) ≤ 0 := by
  obtain ⟨d,hd,hlog⟩ := quartic_short_chord_second_order a g
  exact ⟨d,hd,short_signed_jensen_at_radial_join g (acceleration_velocity_smul a) hlog⟩

/-- Radial endpoints cut from an actual short chord have their affine
velocity as exact logarithm, including signed cuts of an older chord. -/
private theorem short_radial_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E} {o : E} (g : ShortExponential F o)
    {Q : Set E} (hQ : ∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
      ∀ t ∈ interval, g.segment ab t ∈ Q)
    {z : E × E} (hz : HasAffine g z) (hpath : ∀ s ∈ interval, (g.path z s).1 ∈ Q)
    {s : ℝ} (hs : s ∈ interval) (k : ℝ)
    (hnear : ∀ᶠ h : ℝ in 𝓝[>] 0, s+k*h ∈ interval) :
    let y := (g.path z s).1
    let P := fun h : ℝ => (g.path z (s+k*h)).1
    let v := k • (g.path z s).2
    Tendsto P (𝓝[>] 0) (𝓝 y) ∧ Tendsto (fun h => h⁻¹ • (P h-y)) (𝓝[>] 0) (𝓝 v) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, P h ∈ Q ∧ pairLog g y (P h) = h • v := by
  let y := (g.path z s).1
  let P := fun h : ℝ => (g.path z (s+k*h)).1
  let v := k • (g.path z s).2
  let J := {h : ℝ | s+k*h ∈ interval}
  have hPJ : HasDerivWithinAt P v J 0 := by
    have hX : HasDerivWithinAt (fun t => (g.path z t).1) (g.path z s).2 interval s :=
      (g.follows z hz.1 s hs).fst
    have hlin : HasDerivWithinAt (fun h : ℝ => s+k*h) k J 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul k).const_add s).hasDerivWithinAt
    exact hX.scomp_of_eq 0 hlin (fun _ h => h) (by simp)
  have hPJ₀ : P 0 = y := by simp [P,y]
  have hJ : (𝓝[>] (0 : ℝ)) ≤ 𝓝[J] 0 := by
    rw [nhdsWithin]
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnear)
  have hJ' : (𝓝[>] (0 : ℝ)) ≤ 𝓝[J \ {0}] 0 := by
    rw [nhdsWithin]
    apply le_inf nhdsWithin_le_nhds (le_principal_iff.mpr _)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),hnear] with h hp hJ
    exact ⟨hJ,ne_of_gt (show 0 < h from hp)⟩
  change Tendsto P _ (𝓝 y) ∧ Tendsto (fun h => h⁻¹ • (P h-y)) _ (𝓝 v) ∧ _
  refine ⟨?_,?_,?_⟩
  · simpa only [hPJ₀] using hPJ.continuousWithinAt.tendsto.mono_left hJ
  · have H := (hasDerivWithinAt_iff_tendsto_slope.mp hPJ).mono_left hJ'
    change Tendsto (fun h => slope P 0 h) _ _ at H
    simpa only [slope_def_module,hPJ₀,sub_zero] using H
  · filter_upwards [hnear] with h hh
    have hhQ := hpath _ hh
    have hd := (hQ (y,P h) (hpath s hs) hhQ).1
    have HA := affine_between g hz hs hh (show (g.path z s).1 = y by rfl)
      (show (g.path z (s+k*h)).1 = P h by rfl)
    have H := congrArg Prod.snd (HA zero_interval)
    rw [g.initial _ hd.1.2] at H
    refine ⟨hhQ,?_⟩
    change (g.endpointChart.symm (y,P h)).2 = h • v
    rw [H]
    dsimp [affinePhase,v]
    simp only [mul_zero,add_zero,smul_smul]
    congr 1
    ring

/-- Signed residual at an actual terminal join, uniform in the length and
angle of the two chords. The outgoing direction is the reverse of the
terminal velocity, which has the same zero test by homogeneity. -/
theorem short_actual_join_signed_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × E → E} (g : ShortExponential F 0) {d : ℝ}
    (hhom : ∀ (x v : E) (c : ℝ), F (x,c • v) = c^2 • F (x,v))
    (hDiff : ∀ y : E, ‖y‖ < d → ∀ v : E, ∀ m : E →L[ℝ] ℝ,
      DifferentiableAt ℝ (fun w => m ((-1/2 : ℝ) • F (y,w))) v)
    (hBox : ∀ {x j : E}, ‖x‖ < d → ‖j‖ < d → PairAffine g x j)
    (hlog :  ∀ (y w : E), ‖y‖ < d →
      ∀ (P Q : ℝ → E), Tendsto P (𝓝[>] 0) (𝓝 y) → Tendsto Q (𝓝[>] 0) (𝓝 y) →
      Tendsto (fun h => h⁻¹ • (Q h-P h)) (𝓝[>] 0) (𝓝 w) →
      let A := F (y,w)
      Tendsto (fun h => (h^2)⁻¹ • (pairLog g (P h) (Q h)-(Q h-P h))) (𝓝[>] 0)
        (𝓝 ((-1/2 : ℝ) • A)) ∧
      ∀ t ∈ interval, Tendsto (fun h => (h^2)⁻¹ •
        (g.segment (P h,Q h) t-(P h+t • (Q h-P h)))) (𝓝[>] 0)
        (𝓝 ((-(t*(1-t)/2)) • A))) : ∀ (Q : Set E) (p y b c : E),
      ‖p‖ < d → ‖y‖ < d → ‖b‖ < d → ‖c‖ < d →
      p ∈ Q → y ∈ Q → b ∈ Q → c ∈ Q →
      (∀ ab : E × E, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ interval, g.segment ab t ∈ Q) →
      ∀ s ∈ Ioo (0 : ℝ) 1, g.segment (b,c) s = y →
      let U := -(g.path (g.endpointChart.symm (p,y)) 1).2
      let V := (g.path (g.endpointChart.symm (b,c)) s).2
      ∀ m : E →L[ℝ] ℝ, ArcSupport Q y m → m U = 0 → m V = 0 →
      let P := fun w => m ((-1/2 : ℝ) • F (y,w))
      (∀ a b : ℝ, P (a • U+b • V) ≤ a^2*P U+a*b*(fderiv ℝ P U V)+b^2*P V) ∧
        KKM.SprayFiveArcDescent.contactResidual P U V = 0 := by
  intro Q p y b c hp hy hb hc hpQ hyQ hbQ hcQ hQ s hs hsy
  let z := g.endpointChart.symm (p,y)
  let w := g.endpointChart.symm (b,c)
  let U := -(g.path z 1).2
  let V := (g.path w s).2
  change ∀ m : E →L[ℝ] ℝ, ArcSupport Q y m → m U = 0 → m V = 0 →
    let P := fun w => m ((-1/2 : ℝ) • F (y,w))
    (∀ a b : ℝ, P (a • U+b • V) ≤ a^2*P U+a*b*(fderiv ℝ P U V)+b^2*P V) ∧
      KKM.SprayFiveArcDescent.contactResidual P U V = 0
  intro m hm hmU hmV
  have hAff₁ := hBox hp hy
  have hAff₂ := hBox hb hc
  have hstay₁ := (hQ (p,y) hpQ hyQ).2
  have hstay₂ := (hQ (b,c) hbQ hcQ).2
  have hy₁ : (g.path z 1).1 = y := g.segment_one hAff₁.1
  have hnearP : ∀ᶠ h : ℝ in 𝓝[>] 0, 1+(-1)*h ∈ interval := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with h hh hl
    have hh' : 0 < h := hh
    have hl' : h < 1 := hl
    exact ⟨by linarith only [hl'],by linarith only [hh']⟩
  obtain ⟨hP,hP',hPlog⟩ := short_radial_family g hQ hAff₁.2.1 hstay₁ one_interval (-1) hnearP
  apply signed_majorant_of_jensen_defect (P := fun w => m ((-1/2 : ℝ) • F (y,w)))
    (fun k v => by dsimp only; rw [hhom,smul_comm (-1/2 : ℝ) (k^2),map_smul,smul_eq_mul])
    (hDiff y hy U m) (hDiff y hy V m)
  intro lam t ht
  have hnearR : ∀ᶠ h : ℝ in 𝓝[>] 0, s+lam*h ∈ interval := by
    have H : ContinuousAt (fun h : ℝ => s+lam*h) 0 := by fun_prop
    have HH := H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [mul_zero,add_zero] at HH
    exact (HH.eventually (isOpen_Ioo.mem_nhds hs)).mono fun _ h => Ioo_subset_Icc_self h
  obtain ⟨hR,hR',hRlog⟩ := short_radial_family g hQ hAff₂.2.1 hstay₂
    (Ioo_subset_Icc_self hs) lam hnearR
  have htendP : Tendsto (fun h : ℝ => (g.path z (1+(-1)*h)).1) (𝓝[>] 0) (𝓝 y) := by
    change Tendsto (fun h : ℝ => (g.path z (1+(-1)*h)).1) (𝓝[>] 0) (𝓝 ((g.path z 1).1)) at hP
    rwa [hy₁] at hP
  have htendR : Tendsto (fun h : ℝ => (g.path w (s+lam*h)).1) (𝓝[>] 0) (𝓝 y) := by
    simpa only [← hsy] using hR
  have hDp : Tendsto (fun h : ℝ => h⁻¹ • ((g.path z (1+(-1)*h)).1-y))
      (𝓝[>] 0) (𝓝 U) := by
    change Tendsto (fun h : ℝ => h⁻¹ • ((g.path z (1+(-1)*h)).1-(g.path z 1).1))
      (𝓝[>] 0) (𝓝 ((-1 : ℝ) • (g.path z 1).2)) at hP'
    simpa only [hy₁,neg_one_smul,U] using hP' 
  have hDr : Tendsto (fun h : ℝ => h⁻¹ • ((g.path w (s+lam*h)).1-y))
      (𝓝[>] 0) (𝓝 (lam • V)) := by simpa only [← hsy] using hR'
  have hEnds : ∀ᶠ h : ℝ in 𝓝[>] 0, (g.path z (1+(-1)*h)).1 ∈ Q ∧
      (g.path w (s+lam*h)).1 ∈ Q ∧ pairLog g y (g.path z (1+(-1)*h)).1 = h • U ∧
      pairLog g y (g.path w (s+lam*h)).1 = h • (lam • V) := by
    filter_upwards [hPlog,hRlog] with h h1 h2
    refine ⟨h1.1,h2.1,?_,by simpa only [← hsy] using h2.2⟩
    rw [← hy₁]
    simpa only [neg_one_smul,U] using h1.2
  exact short_signed_jensen_at_radial_join g hhom hlog y hy Q hyQ hQ
    m hm U (lam • V) hmU (by simp [hmV])
    _ _ htendP htendR hDp hDr hEnds t ht

theorem quartic_actual_join_signed_contact (a : ℝ)
    (g : ShortExponential (acceleration a) 0) :
    ∃ d > (0 : ℝ), ∀ (Q : Set Point) (p y b c : Point),
      ‖p‖ < d → ‖y‖ < d → ‖b‖ < d → ‖c‖ < d →
      p ∈ Q → y ∈ Q → b ∈ Q → c ∈ Q →
      (∀ ab : Phase, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
        ∀ t ∈ interval, g.segment ab t ∈ Q) →
      ∀ s ∈ Ioo (0 : ℝ) 1, g.segment (b,c) s = y →
      let U := -(g.path (g.endpointChart.symm (p,y)) 1).2
      let V := (g.path (g.endpointChart.symm (b,c)) s).2
      ∀ m : Point →L[ℝ] ℝ, ArcSupport Q y m → m U = 0 → m V = 0 →
      KKM.SprayFiveArcDescent.contactResidual (fun w => m ((-1/2 : ℝ) • acceleration a (y,w))) U V = 0 := by
  obtain ⟨d₀,hd₀,hJ⟩ := quartic_signed_jensen_at_radial_join a g
  obtain ⟨d₁,hd₁,hA⟩ := Metric.mem_nhds_iff.mp (quartic_pair_affine a g)
  obtain ⟨R,hR,_,hDiff,_,_,_,_⟩ := acceleration_c11 a
  obtain ⟨C,hC,hv⟩ := quartic_chord_uniform_velocity a g
  obtain ⟨d₂,hd₂,hvB⟩ := Metric.mem_nhds_iff.mp hv
  let d := min (R/4) (min d₀ (min d₁ d₂))
  have hd : 0 < d := lt_min (by positivity) (lt_min hd₀ (lt_min hd₁ hd₂))
  refine ⟨d,hd,?_⟩
  intro Q p y b c hp hy hb hc hpQ hyQ hbQ hcQ hQ s hs hsy
  let z := g.endpointChart.symm (p,y)
  let w := g.endpointChart.symm (b,c)
  let U := -(g.path z 1).2
  let V := (g.path w s).2
  change ∀ m : Point →L[ℝ] ℝ, ArcSupport Q y m → m U = 0 → m V = 0 →
      KKM.SprayFiveArcDescent.contactResidual
        (fun v => m ((-1/2 : ℝ) • acceleration a (y,v))) U V = 0
  intro m hm hmU hmV
  have hbox {x j : Point} (hx : ‖x‖ < d) (hj : ‖j‖ < d) :
      PairAffine g x j ∧ ∀ t ∈ interval, ‖(g.path (g.endpointChart.symm (x,j)) t).2‖ < R := by
    have hh (e : ℝ) (he : d ≤ e) : (x,j) ∈ Metric.ball ((0 : Point),0) e := by
      simpa only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,dist_zero_right,
        max_lt_iff] using And.intro (hx.trans_le he) (hj.trans_le he)
    have hbase : d ≤ min d₁ d₂ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨hA (hh _ (hbase.trans (min_le_left _ _))),fun t ht => ?_⟩
    have H := (hvB (hh _ (hbase.trans (min_le_right _ _)))).2 t ht
    have hn := norm_sub_le j x
    have hdR : d ≤ R/4 := min_le_left _ _
    exact H.1.trans_lt (by linarith only [hn,hj,hx,hdR])
  have hAff₁ := (hbox hp hy).1
  have hAff₂ := (hbox hb hc).1
  have hstay₁ := (hQ (p,y) hpQ hyQ).2
  have hstay₂ := (hQ (b,c) hbQ hcQ).2
  have hy₁ : (g.path z 1).1 = y := g.segment_one hAff₁.1
  have hnearP : ∀ᶠ h : ℝ in 𝓝[>] 0, 1+(-1)*h ∈ interval := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with h hh hl
    have hh' : 0 < h := hh
    have hl' : h < 1 := hl
    exact ⟨by linarith only [hl'],by linarith only [hh']⟩
  obtain ⟨hP,hP',hPlog⟩ := short_radial_family g hQ hAff₁.2.1 hstay₁ one_interval (-1) hnearP
  have hdiff (v : Point) (hv : ‖v‖ < R) :
      DifferentiableAt ℝ (fun w => m ((-1/2 : ℝ) • acceleration a (y,w))) v := by
    have hh : (y,v) ∈ Metric.ball ((0 : Point),0) R := by
      have hyr : ‖y‖ < R := hy.trans_le ((min_le_left _ _).trans (by linarith only [hR]))
      simpa only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,dist_zero_right,
        max_lt_iff] using And.intro hyr hv
    have hf : DifferentiableAt ℝ (acceleration a) (y,v) := hDiff _ hh
    have hd' : DifferentiableAt ℝ (fun w : Point => acceleration a (y,w)) v :=
      hf.comp v ((differentiableAt_const y).prodMk differentiableAt_id)
    exact m.differentiableAt.comp v (hd'.const_smul (-1/2 : ℝ))
  have hU : ‖U‖ < R := by simpa [U,z] using (hbox hp hy).2 1 one_interval
  have hV : ‖V‖ < R := (hbox hb hc).2 s (Ioo_subset_Icc_self hs)
  apply signed_contact_of_jensen_defect (fun k v => by
    rw [acceleration_velocity_smul,smul_comm (-1/2 : ℝ) (k^2),map_smul,smul_eq_mul])
    (hdiff U hU) (hdiff V hV)
  intro lam t ht
  have hnearR : ∀ᶠ h : ℝ in 𝓝[>] 0, s+lam*h ∈ interval := by
    have H : ContinuousAt (fun h : ℝ => s+lam*h) 0 := by fun_prop
    have HH := H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [mul_zero,add_zero] at HH
    exact (HH.eventually (isOpen_Ioo.mem_nhds hs)).mono fun _ h => Ioo_subset_Icc_self h
  obtain ⟨hR,hR',hRlog⟩ := short_radial_family g hQ hAff₂.2.1 hstay₂
    (Ioo_subset_Icc_self hs) lam hnearR
  have htendP : Tendsto (fun h : ℝ => (g.path z (1+(-1)*h)).1) (𝓝[>] 0) (𝓝 y) := by
    change Tendsto (fun h : ℝ => (g.path z (1+(-1)*h)).1) (𝓝[>] 0) (𝓝 ((g.path z 1).1)) at hP
    rwa [hy₁] at hP
  have htendR : Tendsto (fun h : ℝ => (g.path w (s+lam*h)).1) (𝓝[>] 0) (𝓝 y) := by
    simpa only [← hsy] using hR
  have hDp : Tendsto (fun h : ℝ => h⁻¹ • ((g.path z (1+(-1)*h)).1-y))
      (𝓝[>] 0) (𝓝 U) := by
    change Tendsto (fun h : ℝ => h⁻¹ • ((g.path z (1+(-1)*h)).1-(g.path z 1).1))
      (𝓝[>] 0) (𝓝 ((-1 : ℝ) • (g.path z 1).2)) at hP'
    simpa only [hy₁,neg_one_smul,U] using hP' 
  have hDr : Tendsto (fun h : ℝ => h⁻¹ • ((g.path w (s+lam*h)).1-y))
      (𝓝[>] 0) (𝓝 (lam • V)) := by simpa only [← hsy] using hR'
  have hEnds : ∀ᶠ h : ℝ in 𝓝[>] 0, (g.path z (1+(-1)*h)).1 ∈ Q ∧
      (g.path w (s+lam*h)).1 ∈ Q ∧ pairLog g y (g.path z (1+(-1)*h)).1 = h • U ∧
      pairLog g y (g.path w (s+lam*h)).1 = h • (lam • V) := by
    filter_upwards [hPlog,hRlog] with h h1 h2
    refine ⟨h1.1,h2.1,?_,by simpa only [← hsy] using h2.2⟩
    rw [← hy₁]
    simpa only [neg_one_smul,U] using h1.2
  exact hJ y (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))) Q hyQ hQ
    m hm U (lam • V) hmU (by simp [hmV])
    _ _ htendP htendR hDp hDr hEnds t ht


/-- Uniform fixed-position signed separation on all sufficiently horizontal
planes. This test has no hull or endpoint-chart hypotheses. -/
def QuarticUniformProfileSeparation (a : ℝ) : Prop :=
  ∃ d > (0 : ℝ), ∃ κ > (0 : ℝ),
    ∀ (y U V : Point), ‖y‖ < d → U ≠ 0 →
      ∀ n₁ n₂ : Point →L[ℝ] ℝ, normalSupportDet n₁ n₂ ≠ 0 →
        n₁ U = 0 → n₂ U = 0 → n₁ V = 0 → n₂ V = 0 →
        (∀ w, n₁ w = 0 → n₂ w = 0 →
          |w 2| ≤ κ*(|w 0|+|w 1|) ∧ |w 3| ≤ κ*(|w 0|+|w 1|)) →
        KKM.SprayFiveArcDescent.contactResidual
          (fun w => n₁ ((-1/2 : ℝ) • acceleration a (y,w))) U V = 0 →
        KKM.SprayFiveArcDescent.contactResidual
          (fun w => n₂ ((-1/2 : ℝ) • acceleration a (y,w))) U V = 0 →
        ∃ k : ℝ, V = k • U

theorem quartic_transverse_join_test_of_profile_separation {a : ℝ}
    (g : ShortExponential (acceleration a) 0) (hsep : QuarticUniformProfileSeparation a) :
    QuarticTransverseJoinTest a g := by
  obtain ⟨d,hd,κ,hκ,hsep⟩ := hsep
  obtain ⟨ρ,hρ,hcontact⟩ := quartic_actual_join_signed_contact a g
  obtain ⟨η,hη,hAff⟩ := Metric.mem_nhds_iff.mp (quartic_pair_affine a g)
  refine ⟨min d (min ρ η),lt_min hd (lt_min hρ hη),κ,hκ,?_⟩
  intro Q p y b c hp hy hb hc hpy hbc hpne _ hstay₁ hstay₂ hQ s hs hsy
  let U := (g.path (g.endpointChart.symm (p,y)) 1).2
  let V := (g.path (g.endpointChart.symm (b,c)) s).2
  change ∀ n₁ n₂ : Point →L[ℝ] ℝ,
    ArcSupport Q y n₁ → ArcSupport Q y n₂ → normalSupportDet n₁ n₂ ≠ 0 →
    n₁ U = 0 → n₂ U = 0 → n₁ V = 0 → n₂ V = 0 →
    (∀ w, n₁ w = 0 → n₂ w = 0 →
      |w 2| ≤ κ*(|w 0|+|w 1|) ∧ |w 3| ≤ κ*(|w 0|+|w 1|)) →
    ∃ k : ℝ, V = k • U
  intro n₁ n₂ hs₁ hs₂ hdet hu₁ hu₂ hv₁ hv₂ hker
  have hpQ : p ∈ Q := by simpa only [g.segment_zero hpy] using hstay₁ 0 zero_interval
  have hyQ : y ∈ Q := by simpa only [g.segment_one hpy] using hstay₁ 1 one_interval
  have hbQ : b ∈ Q := by simpa only [g.segment_zero hbc] using hstay₂ 0 zero_interval
  have hcQ : c ∈ Q := by simpa only [g.segment_one hbc] using hstay₂ 1 one_interval
  have hre (w : ℝ) (hw : w < min d (min ρ η)) : w < ρ :=
    hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hle : min d (min ρ η) ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : (p,y) ∈ Metric.ball ((0 : Point),0) η := by
    simpa only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,dist_zero_right,
      max_lt_iff] using And.intro (hp.trans_le hle) (hy.trans_le hle)
  have hu : U ≠ 0 := nonzero_velocity g (hAff hsmall).2.1 (by
    change g.segment (p,y) 0 ≠ g.segment (p,y) 1
    rwa [g.segment_zero hpy,g.segment_one hpy]) one_interval
  have H := hcontact Q p y b c (hre _ hp) (hre _ hy) (hre _ hb) (hre _ hc)
    hpQ hyQ hbQ hcQ hQ s hs hsy
  have hu₁' : n₁ (-U) = 0 := by simp [hu₁]
  have hu₂' : n₂ (-U) = 0 := by simp [hu₂]
  obtain ⟨k,hk⟩ := hsep y (-U) V (hy.trans_le (min_le_left _ _)) (neg_ne_zero.mpr hu)
    n₁ n₂ hdet hu₁' hu₂' hv₁ hv₂ hker (H n₁ hs₁ hu₁' hv₁) (H n₂ hs₂ hu₂' hv₂)
  exact ⟨-k,by simpa only [smul_neg,neg_smul] using hk⟩

theorem quartic_maximizer_normal_det_of_profile_separation
    {a : ℝ} (ha : 0 < a) (g : ShortExponential (acceleration a) 0)
    (hsep : QuarticUniformProfileSeparation a) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ : ℝ), (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧
      (B 0*C 1-B 1*C 0 ≠ 0) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
        let G : Set Point := {0,r • B,r • C}
        let H := shortHull g G
        let Q := closure H
        ∀ x ∈ H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) Q x →
          ∀ m₁ m₂ : Point →L[ℝ] ℝ, ‖m₁‖ = 1 → ‖m₂‖ = 1 →
            ArcSupport Q x m₁ → ArcSupport Q x m₂ →
            |normalSupportDet m₁ m₂| < δ :=
  quartic_maximizer_normal_det_tends_to_zero ha g
    (quartic_transverse_join_test_of_profile_separation g hsep)

end
end KKM.CoupledQuarticSpray
