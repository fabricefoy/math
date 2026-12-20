import CoupledQuarticSeparation

/-! Nonattainment of the maximizing contact in the coupled quartic hull. -/

open Set Filter Metric
open scoped Topology

namespace KKM.CoupledQuarticSpray

open KKM.ShortGeodesicChart KKM.HullInterpolation
open KKM.EinsteinRankOneDescent
open private quartic_pair_affine from CoupledQuarticSupportDescent
open private Brackets PairAffine shortInterp new_stage_bracket nonzero_velocity from EinsteinRankOneDescent

noncomputable section

private theorem short_start_tendsto (a : ℝ) (g : ShortExponential (acceleration a) 0) :
    Tendsto g.endpointChart.symm (𝓝 ((0 : Point),(0 : Point))) (𝓝 ((0 : Point),(0 : Point))) := by
  have H := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have he := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at he
  simpa only [he] using H.tendsto

private theorem speed_normalized (v : Point) (hv : v ≠ 0) :
    0 < Real.sqrt (speedSq v) ∧ speedSq ((Real.sqrt (speedSq v))⁻¹ • v)=1 := by
  have hp := speedSq_pos hv
  refine ⟨Real.sqrt_pos.2 hp,?_⟩
  change (∑ i : Fin 4, (((Real.sqrt (speedSq v))⁻¹ • v) i)^2) = 1
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow,Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

private theorem open_chord_at_nongenerator {a : ℝ} (g : ShortExponential (acceleration a) 0)
    {G : Set Point} {d : ℝ} {x : Point}
    (hAff : ∀ p ∈ closure (shortHull g G), ∀ q ∈ closure (shortHull g G),
      (p,q) ∈ ball ((0 : Point),(0 : Point)) d)
    (hball : ball ((0 : Point),(0 : Point)) d ⊆ {ab | PairAffine g ab.1 ab.2})
    (hx : x ∈ shortHull g G) (hxG : x ∉ G) :
    ∃ p ∈ shortHull g G, ∃ q ∈ shortHull g G, p ≠ q ∧ Brackets g p q x := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  induction j with
  | zero => exact (hxG hj).elim
  | succ j ih =>
    by_cases hp : x ∈ KKM.HullStageDescent.stage (shortInterp g) G j
    · exact ih hp
    · obtain ⟨p,hp',q,hq,hn,_,_,hb⟩ := new_stage_bracket g subset_closure
        (fun p hp q hq => hball (hAff p hp q hq)) hj hp
      exact ⟨p,mem_iUnion.mpr ⟨j,hp'⟩,q,mem_iUnion.mpr ⟨j,hq⟩,hn,hb⟩

theorem quartic_short_hulls_unattained {a : ℝ} (ha : 0 < a)
    (g : ShortExponential (acceleration a) 0) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ : ℝ), (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧
      B 0*C 1-B 1*C 0 ≠ 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, let H := shortHull g {0,r • B,r • C}
        IsCompact (closure H) ∧
        (∃ x ∈ closure H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (closure H) x) ∧
        ∀ x ∈ closure H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (closure H) x → x ∉ H := by
  classical
  obtain ⟨B,C,ℓ₀,ℓ₁,hBC,hind,hedge,hdet⟩ :=
    quartic_maximizer_separated_from_generators_and_det ha g
      (quartic_transverse_join_test_of_profile_separation g (quartic_uniform_profile_separation ha))
  let S : Set Point := {0,B,C}
  let G (r : ℝ) : Set Point := (r • ·) '' S
  let H (r : ℝ) := shortHull g (G r)
  let Q (r : ℝ) := closure (H r)
  have hG (r : ℝ) : G r = {0,r • B,r • C} := by
    simp [G,S,Set.image_insert_eq,Set.image_singleton]
  have hS : S.Finite := by simp [S]
  have hhor : ∀ p ∈ S, p 2 = 0 ∧ p 3 = 0 := by
    intro p hp
    simp only [S,mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact ⟨hBC.1,hBC.2.1⟩
    · exact ⟨hBC.2.2.1,hBC.2.2.2⟩
  obtain ⟨N,hN,R,hR,htrap⟩ := quartic_trap_normal_slab_and_chords a g hS.isBounded hhor
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (quartic_pair_affine a g)
  have hxnear : ∀ᶠ r : ℝ in 𝓝[>] 0, R*r < d := by
    have ht : Tendsto (fun r : ℝ => R*r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul R
    exact ht.eventually_lt_const hd
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ¬ ∃ p ∈ H r, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (Q r) p := by
    apply quartic_hulls_unattained_of_contact_limits ha ℓ₀ ℓ₁ g S hS.isBounded hhor
    intro r p hr hp
    have hchoose : ∀ᶠ i in atTop, ∃ (ab : Phase) (b : ℝ),
        ab.1 ∈ Q (r i) ∧ ab.2 ∈ Q (r i) ∧ ab.1 ≠ ab.2 ∧
        b ∈ Ioo 0 1 ∧ g.segment ab b = p i := by
      filter_upwards [hp,hr.eventually htrap,hr.eventually hxnear,hr.eventually hedge] with i hpi hti hri hei
      have hnear (x y : Point) (hx : x ∈ Q (r i)) (hy : y ∈ Q (r i)) :
          (x,y) ∈ ball ((0 : Point),(0 : Point)) d := by
        simp only [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff]
        exact ⟨((hti.2.2 x hx).2.2).trans_lt hri,((hti.2.2 y hy).2.2).trans_lt hri⟩
      have hiG : p i ∉ G (r i) := by
        intro hi
        change ∀ x ∈ closure (shortHull g {0,r i • B,r i • C}), _ at hei
        rw [← hG] at hei
        have he := hei (p i) (subset_closure hpi.1) hpi.2
        have hz := (hti.2.1 (p i,p i) (subset_closure hpi.1) (subset_closure hpi.1)).1
        exact he ⟨p i,hi,p i,hi,0,by norm_num,g.segment_zero hz⟩
      obtain ⟨x,hx,y,hy,hxy,b,hb,he⟩ := open_chord_at_nongenerator g (fun x hx y hy => hnear x y hx hy) hball hpi.1 hiG
      exact ⟨(x,y),b,subset_closure hx,subset_closure hy,hxy,hb,he⟩
    let witnesses (i : ℕ) := if h : ∃ (ab : Phase) (b : ℝ),
        ab.1 ∈ Q (r i) ∧ ab.2 ∈ Q (r i) ∧ ab.1 ≠ ab.2 ∧
        b ∈ Ioo 0 1 ∧ g.segment ab b = p i
      then (Classical.choose h,Classical.choose (Classical.choose_spec h)) else ((0,0),0)
    let ab (i : ℕ) := (witnesses i).1
    let b (i : ℕ) := (witnesses i).2
    have hb : ∀ᶠ i in atTop, (ab i).1 ∈ Q (r i) ∧ (ab i).2 ∈ Q (r i) ∧
        (ab i).1 ≠ (ab i).2 ∧ b i ∈ Ioo 0 1 ∧ g.segment (ab i) (b i) = p i :=
      hchoose.mono fun i hi => by
        simpa only [ab,b,witnesses,dif_pos hi] using Classical.choose_spec (Classical.choose_spec hi)
    have hr₀ := hr.mono_right nhdsWithin_le_nhds
    have hab₀ : Tendsto ab atTop (𝓝 ((0 : Point),(0 : Point))) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have HT : Tendsto (fun i => R*r i) atTop (𝓝 0) := by simpa using hr₀.const_mul R
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ HT
      filter_upwards [hb,hr.eventually htrap] with i hi hti
      exact max_le ((hti.2.2 _ hi.1).2.2) ((hti.2.2 _ hi.2.1).2.2)
    let z (i : ℕ) := g.endpointChart.symm (ab i)
    have hz := (short_start_tendsto a g).comp hab₀
    let vel (i : ℕ) := (g.path (z i) (b i)).2
    let c (i : ℕ) := Real.sqrt (speedSq (vel i))
    let w (i : ℕ) := (c i)⁻¹ • vel i
    have hfamily : ∀ᶠ i in atTop, 0 < c i ∧ speedSq (w i)=1 ∧ (z i).2 ≠ 0 ∧
        b i ∈ Ioo 0 1 ∧ (g.path (z i) (b i)).1 = p i ∧
        ∀ s ∈ Icc 0 (1 : ℝ), (g.path (z i) s).1 ∈ Q (r i) := by
      filter_upwards [hb,hr.eventually htrap,hab₀.eventually (ball_mem_nhds _ hd)] with i hi hti haff
      have H := hball haff
      have hne : (g.path (z i) 0).1 ≠ (g.path (z i) 1).1 := by
        change g.segment (ab i) 0 ≠ g.segment (ab i) 1
        rw [g.segment_zero H.1,g.segment_one H.1]
        exact hi.2.2.1
      have hnv := nonzero_velocity g H.2.1 hne (Ioo_subset_Icc_self hi.2.2.2.1)
      obtain ⟨hc,hw⟩ := speed_normalized _ hnv
      have hinit := nonzero_velocity g H.2.1 hne (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      rw [g.initial _ H.2.1.1] at hinit
      exact ⟨hc,hw,hinit,hi.2.2.2.1,hi.2.2.2.2,(hti.2.1 _ hi.1 hi.2.1).2⟩
    let sphereSq : Set Point := {v | speedSq v = 1}
    have hcomp : IsCompact sphereSq := by
      have hcont : Continuous speedSq := by unfold speedSq; fun_prop
      apply (isCompact_closedBall (0 : Point) 1).of_isClosed_subset
        (isClosed_eq hcont continuous_const)
      intro v (hv : speedSq v = 1)
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have H := Finset.single_le_sum (f := fun j => v j^2)
        (fun j (_ : j ∈ Finset.univ) => sq_nonneg (v j)) (Finset.mem_univ j)
      change v j^2 ≤ speedSq v at H
      rw [hv] at H
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> nlinarith
    let w' (i : ℕ) := if w i ∈ sphereSq then w i else horizontal 1 0
    have hw' : ∀ i, w' i ∈ sphereSq := by
      intro i
      unfold w'
      split
      · assumption
      · rw [show sphereSq = {v | speedSq v=1} by rfl]
        norm_num [speedSq,horizontal,Fin.sum_univ_four,Matrix.cons_val_zero,
          Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]

    have hw : w =ᶠ[atTop] w' := hfamily.mono fun i hi => by
      have he : w i ∈ sphereSq := hi.2.1
      simp only [w',if_pos he]
    obtain ⟨U,hU,σ,hσ,hlim⟩ := hcomp.tendsto_subseq hw'
    have hlim' : Tendsto (w ∘ σ) atTop (𝓝 U) :=
      hlim.congr' (hσ.tendsto_atTop.eventually hw.symm)
    have hp₀ : Tendsto p atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have HT : Tendsto (fun i => R*r i) atTop (𝓝 0) := by simpa using hr₀.const_mul R
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ HT
      filter_upwards [hp,hr.eventually htrap] with i hi hti
      exact (hti.2.2 _ (subset_closure hi.1)).2.2
    refine ⟨σ,hσ,z ∘ σ,fun i => (p (σ i),w (σ i)),b ∘ σ,c ∘ σ,U,hU,
      hz.comp hσ.tendsto_atTop,(hp₀.comp hσ.tendsto_atTop).prodMk_nhds hlim',?_,?_⟩
    · filter_upwards [hσ.tendsto_atTop.eventually hfamily] with i hi
      refine ⟨hi.1,?_,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2⟩
      exact Prod.ext hi.2.2.2.2.1 (by
        simp [w,vel,velocityDilation_apply,smul_smul,(ne_of_gt hi.1),Function.comp_apply])
    · intro δ hδ
      filter_upwards [hσ.tendsto_atTop.eventually hp,hσ.tendsto_atTop.eventually hfamily,
        (hr.comp hσ.tendsto_atTop).eventually (hdet δ hδ)] with i hi hf ht
      simp only [Function.comp_apply,← hG] at ht
      dsimp only [Function.comp_apply]
      rw [hf.2.2.2.2.1]
      exact ht _ hi.1 hi.2
  refine ⟨B,C,ℓ₀,ℓ₁,hBC,hind,?_⟩
  filter_upwards [hn,htrap] with r hr ht
  rw [← hG]
  have Hc : Continuous (quarticObjective a r ℓ₀ ℓ₁) := by
    unfold quarticObjective horizontalQuadratic
    simp only [div_eq_mul_inv]
    fun_prop
  have Hne : (Q r).Nonempty :=
    ⟨r • (0 : Point),subset_closure (subset_shortHull g _ ⟨0,by simp [S],rfl⟩)⟩
  exact ⟨ht.1,ht.1.exists_isMaxOn Hne Hc.continuousOn,fun x _ hm hx => hr ⟨x,hx,hm⟩⟩

end
end KKM.CoupledQuarticSpray
