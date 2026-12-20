import SprayQuadraticLocalization

/-! The curvature test at actual maximizing contacts of a four-dimensional spray. -/

open Set Filter ContinuousLinearMap Metric
open scoped Topology unitInterval ContDiff

namespace KKM.SprayQuadraticLocalization

open KKM.CoupledQuarticSpray KKM.ShortGeodesicChart KKM.HullInterpolation
open KKM.SixthHarmonicContact
open KKM.SprayMidpointSemigroup KKM.AffineMidpointExpansion KKM.ParallelJacobi
open private ev from CoupledQuarticCurvature
open private curvature_dilation curvature_continuousAt from CoupledQuarticEndpoint
open private shortInterp from EinsteinRankOneDescent
open private lift lift_scale Bvec Cvec vertices edgeL edgeOffset slack weightB weightC
  tilted_decomposition vertices_image vertex_zero_slack horizontalSq_pos slab_ratio
  from SixthHarmonicHull
open private exponential_moves_support from SixthHarmonicContact
open private quad regularSecond regularSecond_center regularSecond_scale
  regularSecond_continuousAt firstHeight secondHeight height_first height_second
  triangle_trap chord_velocity from SprayQuadraticLocalization

noncomputable section

local notation "segI" => Set.Icc (0 : ℝ) 1

variable {F : Phase → Point}
variable (hhom : ∀ (p v : Point) (k : ℝ), F (p,k • v) = k^2 • F (p,v))
variable (hsmooth : ∀ v ≠ 0, ContDiffAt ℝ 2 F (0,v))

private def contactCovector (a b c r l₀ l₁ : ℝ) (p : Point) : Point →L[ℝ] ℝ :=
  (2*a*p 0+b*p 1-r*l₀) • ev 0 + (2*c*p 1+b*p 0-r*l₁) • ev 1 +
    (1+2*(p 2/r)) • ev 2 + (2*(p 3/r)) • ev 3

private theorem height_covector (a b c r l₀ l₁ : ℝ) (p : Point) :
    HasFDerivAt (height a b c r l₀ l₁ r⁻¹) (contactCovector a b c r l₀ l₁ p) p := by
  have D (i : Fin 4) : HasFDerivAt (fun w : Point => w i) (ev i) p := (ev i).hasFDerivAt
  have Hq := ((((D 0).mul (D 0)).const_mul a).add (((D 0).mul (D 1)).const_mul b)).add
    (((D 1).mul (D 1)).const_mul c)
  have Hl := (((D 0).const_mul l₀).add ((D 1).const_mul l₁)).const_mul r
  have Hz := ((((D 2).mul (D 2)).add ((D 3).mul (D 3)))).const_mul r⁻¹
  convert ((((D 2).add Hq).sub Hl).add Hz) using 1
  · funext u
    unfold height quad
    ring
  · ext u
    norm_num [contactCovector,ev,div_eq_mul_inv]
    ring

private theorem height_support {a b c r ℓ₀ ℓ₁ : ℝ} {p : Point} {Q : Set Point}
    (hmax : IsMaxOn (height a b c r ℓ₀ ℓ₁ r⁻¹) Q p) :
    ArcSupport Q p (contactCovector a b c r ℓ₀ ℓ₁ p) := by
  let m := contactCovector a b c r ℓ₀ ℓ₁ p
  apply closure_minimal (s := KKM.TangentChord.arcVelocities Q p)
    (t := {w : Point | m w ≤ 0}) _ (isClosed_le m.continuous continuous_const)
  rintro w ⟨f,hf₀,hf,hfQ⟩
  have hd := (height_covector a b c r ℓ₀ ℓ₁ p).comp_hasDerivAt_of_eq 0 hf hf₀.symm
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hfQ,self_mem_nhdsWithin] with t ht hpos
  simp only [slope_def_field,zero_add,Function.comp_apply,hf₀,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr (hmax ht))

private theorem height_covector_tends {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} {p : ι → Point} (a b c ℓ₀ ℓ₁ : ℝ)
    (hr : Tendsto r l (𝓝 0)) (hp : Tendsto p l (𝓝 0))
    (hz₂ : Tendsto (fun i => p i 2/r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => p i 3/r i) l (𝓝 0)) :
    Tendsto (fun i => contactCovector a b c (r i) ℓ₀ ℓ₁ (p i)) l (𝓝 e3star) := by
  have H (j : Fin 4) : Tendsto (fun i => p i j) l (𝓝 0) := by
    simpa using tendsto_pi_nhds.mp hp j
  have ha := (((H 0).const_mul (2*a)).add ((H 1).const_mul b)).sub (hr.mul_const ℓ₀)
  have hb := (((H 1).const_mul (2*c)).add ((H 0).const_mul b)).sub (hr.mul_const ℓ₁)
  have hc := (hz₂.const_mul 2).const_add 1
  have hd := hz₃.const_mul 2
  have ec (j : Fin 4) : Tendsto (fun _ : ι => ev j) l (𝓝 (ev j)) := tendsto_const_nhds
  simpa [contactCovector,e3star,ev] using
    ((((ha.smul (ec 0)).add (hb.smul (ec 1))).add (hc.smul (ec 2))).add (hd.smul (ec 3)))


include hhom in
private theorem second_on_chord {a b c r l₀ l₁ t speed : ℝ} {z P : Phase}
    {Q : Set Point} (g : ShortExponential F 0)
    (hz : z ∈ g.source) (ht : t ∈ Ioo 0 1) (hk : 0 < speed)
    (hP : g.path z t = velocityDilation speed P)
    (hstay : ∀ u ∈ segI, (g.path z u).1 ∈ Q)
    (hmax : IsMaxOn (height a b c r l₀ l₁ r⁻¹) Q (g.path z t).1) :
    secondHeight F a b c r l₀ l₁ r⁻¹ P ≤ 0 := by
  let X (u : ℝ) := (g.path z u).1
  let V (u : ℝ) := (g.path z u).2
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt X (V u) u ∧ HasDerivAt V (F (X u,V u)) u := by
    have h := (g.follows z hz u (Ioo_subset_Icc_self hu)).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Icc_self)
    exact ⟨h.fst,h.snd⟩
  have hn : ∀ᶠ u in 𝓝 t, u ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
  have hfirst : ∀ᶠ u in 𝓝 t, HasDerivAt (fun u => height a b c r l₀ l₁ r⁻¹ (X u))
      (firstHeight a b c r l₀ l₁ r⁻¹ (X u) (V u)) u := by
    filter_upwards [hn] with u hu
    exact (height_first ((hd u hu).1.hasDerivWithinAt (s := univ))).hasDerivAt Filter.univ_mem
  have hsecond : HasDerivAt (fun u => firstHeight a b c r l₀ l₁ r⁻¹ (X u) (V u))
      (secondHeight F a b c r l₀ l₁ r⁻¹ (X t,V t)) t :=
    (height_second ((hd t ht).1.hasDerivWithinAt (s := univ))
      (hd t ht).2.hasDerivWithinAt).hasDerivAt Filter.univ_mem
  have hM : IsLocalMax (fun u => height a b c r l₀ l₁ r⁻¹ (X u)) t :=
    hn.mono fun u hu => hmax (hstay u (Ioo_subset_Icc_self hu))
  have H := KKM.MaximizingHullContact.second_nonpos_of_max hfirst hsecond hM
  change secondHeight F a b c r l₀ l₁ r⁻¹ (g.path z t) ≤ 0 at H
  rw [hP] at H
  have hscale : secondHeight F a b c r l₀ l₁ r⁻¹ (velocityDilation speed P) =
      speed^2*secondHeight F a b c r l₀ l₁ r⁻¹ P := by
    rcases P with ⟨p,v⟩
    rw [velocityDilation_apply]
    simp only [secondHeight,regularSecond_scale hhom,Prod.fst,Prod.snd,hhom,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hscale] at H
  exact nonpos_of_mul_nonpos_right H (sq_pos_of_pos hk)

include hsmooth in
private theorem contact_direction_limit {s a b c l₀ l₁ ε : ℝ} (hε : 0 < ε)
    (hcone : ∀ x y, quad a b c x y < profile F (x,y) → |y| < s*|x|)
    {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → Phase} {r : ι → ℝ} {U : Point}
    (hU : U ≠ 0) (hr : Tendsto r l (𝓝[>] (0 : ℝ)))
    (hP : Tendsto P l (𝓝 ((0 : Point),U)))
    (hz₂ : Tendsto (fun i => (P i).1 2 / r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => (P i).1 3 / r i) l (𝓝 0))
    (hSecond : ∀ᶠ i in l, secondHeight F (a+ε) b (c+ε) (r i) l₀ l₁ (r i)⁻¹ (P i) ≤ 0) :
    U 2 = 0 ∧ U 3 = 0 ∧ |U 1| < s*|U 0| := by
  let A (i : ι) := F (P i)
  let n (v : Point) := 2*((v 2)^2+(v 3)^2)
  let D (i : ι) := regularSecond F (a+ε) b (c+ε) (r i) l₀ l₁ (P i) +
    2*(((P i).1 2/r i)*A i 2+((P i).1 3/r i)*A i 3)
  let q := regularSecond F (a+ε) b (c+ε) 0 l₀ l₁ (0,U)
  have hA := (hsmooth U hU).continuousAt.tendsto.comp hP
  have hAi (j : Fin 4) := tendsto_pi_nhds.mp hA j
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  have hreg := (regularSecond_continuousAt (a+ε) b (c+ε) l₀ l₁
    (hsmooth U hU).continuousAt).tendsto.comp (hr₀.prodMk_nhds hP)
  have hD : Tendsto D l (𝓝 q) := by
    simpa only [zero_mul,mul_zero,add_zero] using
      hreg.add (((hz₂.mul (hAi 2)).add (hz₃.mul (hAi 3))).const_mul 2)
  have hn : Continuous n := by unfold n; fun_prop
  have hN := (hn.tendsto _).comp hP.snd_nhds
  have hpos : ∀ᶠ i in l, 0 < r i := hr.eventually self_mem_nhdsWithin
  have hbound : ∀ᶠ i in l, D i+n (P i).2/r i ≤ 0 := hSecond.mono fun i hi => by
    convert hi using 1
    dsimp [D,n,A,secondHeight]
    ring
  have hmul : ∀ᶠ i in l, r i*D i+n (P i).2 ≤ 0 := by
    filter_upwards [hbound,hpos] with i hi hp
    have h := mul_nonpos_of_nonneg_of_nonpos hp.le hi
    rwa [mul_add,mul_div_cancel₀ _ hp.ne'] at h
  have hnU : n U ≤ 0 := by
    apply le_of_tendsto _ hmul
    simpa only [zero_mul,zero_add] using (hr₀.mul hD).add hN
  have h₂ : U 2 = 0 := by dsimp [n] at hnU; nlinarith [sq_nonneg (U 3)]
  have h₃ : U 3 = 0 := by dsimp [n] at hnU; nlinarith [sq_nonneg (U 2)]
  have hq : q ≤ 0 := by
    apply le_of_tendsto hD
    filter_upwards [hbound,hpos] with i hi hp
    exact (le_add_of_nonneg_right (div_nonneg (show 0 ≤ n (P i).2 by dsimp [n]; positivity) hp.le)).trans hi
  have he : U = lift 0 (U 0) (U 1) := by ext j; fin_cases j <;> simp [lift,h₂,h₃]
  have hq' : q = 2*(quad a b c (U 0) (U 1)-profile F (U 0,U 1)+ε*horizontalSq U) := by
    dsimp only [q]
    conv_lhs => rw [he,regularSecond_center]
    unfold horizontalSq quad
    ring
  have hstrict := mul_pos hε (horizontalSq_pos hU h₂ (by simp [h₃] : U 3 = 0*U 1))
  exact ⟨h₂,h₃,hcone _ _ (by linarith only [hq,hq',hstrict])⟩

include hhom hsmooth in
private theorem actual_support_semigroup
    (g : ShortExponential F 0) :
    ∀ᶠ z in 𝓝 ((0 : Point),(0 : Point)), z ∈ g.source ∧
      let γ := g.path z
      ∀ (K : Set Point) (b : ℝ), z.2 ≠ 0 → b ∈ Ioo 0 1 →
        (∀ᶠ s in 𝓝 b, (γ s).1 ∈ K) → (γ b).1 ∈ K →
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ K → ab.2 ∈ K → midpoint g ab.1 ab.2 ∈ K) →
        ∀ t : ℝ, 0 ≤ t → ∀ m : Point →L[ℝ] ℝ,
        (∀ w ∈ KKM.TangentChord.tangentCone K (γ b).1, m w ≤ 0) →
        ∀ w ∈ KKM.TangentChord.tangentCone K (γ b).1,
          (m.comp (NormedSpace.exp ℝ (t • curvature F (γ b)))) w ≤ 0 := by
  filter_upwards [midpointFields_of_c11 hhom (homogeneous_c11 hhom hsmooth) g]
    with z hz
  refine ⟨hz.1, ?_⟩
  dsimp only
  intro K b hv hb hγ hq hmid t ht m hm
  obtain ⟨_,hdom,P,hA,hfields⟩ := hz.2 hv
  have hnh : Icc 0 (1 : ℝ) ∈ 𝓝 b :=
    mem_of_superset (isOpen_Ioo.mem_nhds hb) Ioo_subset_Icc_self
  exact support_semigroup_of_endpoint_fields g (g.path z) P.P P.Q _ hnh
    ((hA b (Ioo_subset_Icc_self hb)).continuousAt hnh) rfl P.PQ hfields (fun s hs t hT => hdom s t hs hT) hγ hq hmid ht m hm

include hhom hsmooth in
private theorem no_maximizing_chord_limit {U w : Point}
    (hu : U ≠ 0) (hJw : e3star (curvature F (0,U) w) ≠ 0)
    (g : ShortExponential F 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {z P : ι → Phase} {b c : ι → ℝ} {Q : ι → Set Point} {m : ι → Point →L[ℝ] ℝ}
    (hz : Tendsto z l (𝓝 ((0 : Point),(0 : Point))))
    (hP : Tendsto P l (𝓝 ((0 : Point),U)))
    (hm : Tendsto m l (𝓝 e3star))
    (hfamily : ∀ᶠ i in l, let γ := g.path (z i)
      0 < c i ∧ γ (b i) = velocityDilation (c i) (P i) ∧ (z i).2 ≠ 0 ∧ b i ∈ Ioo 0 1 ∧
      (∀ s ∈ Icc 0 (1 : ℝ), (γ s).1 ∈ Q i) ∧
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q i → ab.2 ∈ Q i → midpoint g ab.1 ab.2 ∈ Q i) ∧
      ArcSupport (Q i) ((γ (b i)).1) (m i))
    (hline : ∀ (M : ι → Point →L[ℝ] ℝ) (M₀ : Point →L[ℝ] ℝ),
      Tendsto M l (𝓝 M₀) →
      (∀ᶠ i in l, ArcSupport (Q i) (g.path (z i) (b i)).1 (M i)) →
      M₀ w = 0) : False := by
  let J (i : ι) := curvature F (P i)
  let J₀ := curvature F (0,U)
  have hs := hsmooth U hu
  have hJ : Tendsto J l (𝓝 J₀) := (curvature_continuousAt hs).tendsto.comp hP
  obtain ⟨t,ht,hmove⟩ := exponential_moves_support hJw
  let E (i : ι) := NormedSpace.exp ℝ (t • J i)
  let E₀ := NormedSpace.exp ℝ (t • J₀)
  let M (i : ι) := (m i).comp (E i)
  have hE : Tendsto E l (𝓝 E₀) := ((tendsto_const_nhds (x := t)).smul hJ).exp
  have hM : Tendsto M l (𝓝 (e3star.comp E₀)) :=
    (compL ℝ Point Point ℝ).continuous₂.continuousAt.tendsto.comp (hm.prodMk_nhds hE)
  have hMS : ∀ᶠ i in l, ArcSupport (Q i) (g.path (z i) (b i)).1 (M i) := by
    filter_upwards [hz.eventually (actual_support_semigroup hhom hsmooth g),
      hP.eventually (hs.eventually (by norm_num)),hfamily] with i hi hPi hf
    obtain ⟨hci,he,hnz,hbi,hstay,hmid,hmi⟩ := hf
    have hbI := Ioo_subset_Icc_self hbi
    have hn : ∀ᶠ s in 𝓝 (b i), (g.path (z i) s).1 ∈ Q i :=
      (show ∀ᶠ s in 𝓝 (b i), s ∈ Ioo 0 1 from isOpen_Ioo.mem_nhds hbi).mono
        fun s h => hstay s (Ioo_subset_Icc_self h)
    have hsem := hi.2 (Q i) (b i) hnz hbi hn (hstay _ hbI) hmid (t/(c i)^2) (by positivity) (m i) hmi
    have hinv (w : Phase) : velocityDilation (c i)⁻¹ (velocityDilation (c i) w) = w := by
      simp [smul_smul,hci.ne']
    have hcF : ContDiffAt ℝ 2 F (velocityDilation (c i) (P i)) := by
      have hl : ContDiffAt ℝ 2 (velocityDilation (c i)⁻¹) (velocityDilation (c i) (P i)) :=
        (velocityDilation (E := Point) (c i)⁻¹).contDiff.contDiffAt
      have hd : ContDiffAt ℝ 2 F (velocityDilation (c i)⁻¹ (velocityDilation (c i) (P i))) := by
        rwa [hinv]
      have H := (hd.comp _ hl).const_smul ((c i)^2)
      have heq : (fun w : Phase => (c i)^2 • F (velocityDilation (c i)⁻¹ w)) = F := by
        funext w
        symm
        simpa [smul_smul,hci.ne'] using hhom w.1 ((c i)⁻¹ • w.2) (c i)
      change ContDiffAt ℝ 2 (fun w => (c i)^2 • F (velocityDilation (c i)⁻¹ w)) _ at H
      rwa [heq] at H
    have hR := curvature_dilation (hhom) hci.ne' hPi hcF
    rw [he,hR,KKM.SprayMidpointSemigroup.unscaled_time hci.ne'] at hsem
    unfold ArcSupport
    rw [he]
    exact hsem
  exact hmove (hline M _ hM hMS)

private theorem open_chord_of_nongenerator (g : ShortExponential F 0)
    {G : Set Point} {p : Point} (hp : p ∈ shortHull g G) (hG : p ∉ G)
    (hclose : ∀ ab : Phase, ab.1 ∈ closure (shortHull g G) → ab.2 ∈ closure (shortHull g G) →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ segI, g.segment ab t ∈ closure (shortHull g G)) :
    ∃ ab : Phase, ∃ b ∈ Ioo (0 : ℝ) 1,
      ab.1 ∈ closure (shortHull g G) ∧ ab.2 ∈ closure (shortHull g G) ∧ ab.1 ≠ ab.2 ∧
      g.segment ab b = p := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hp
  induction n with
  | zero => exact (hG hn).elim
  | succ n ih =>
    by_cases h : p ∈ KKM.HullStageDescent.stage (shortInterp g) G n
    · exact ih h
    · have hn' : p ∈ KKM.HullStageDescent.stage (shortInterp g) G (n+1) := hn
      rcases hn' with h'|⟨a,ha,b,hb,t,ht⟩
      · exact (h h').elim
      have hQa : a ∈ closure (shortHull g G) := subset_closure (mem_iUnion.mpr ⟨n,ha⟩)
      have hQb : b ∈ closure (shortHull g G) := subset_closure (mem_iUnion.mpr ⟨n,hb⟩)
      have hab := (hclose (a,b) hQa hQb).1
      have he : g.segment (a,b) t = p := by
        simpa [shortInterp,hab] using ht
      have hne : a ≠ b := by
        intro hh
        subst b
        rw [g.segment_constant hab t.property] at he
        exact h (he ▸ ha)
      have ht0 : 0 < (t : ℝ) := by
        rcases t.property.1.eq_or_lt with h0|h0
        · rw [← h0,g.segment_zero hab] at he
          exact (h (he ▸ ha)).elim
        · exact h0
      have ht1 : (t : ℝ) < 1 := by
        rcases t.property.2.eq_or_lt with h1|h1
        · rw [h1,g.segment_one hab] at he
          exact (h (he ▸ hb)).elim
        · exact h1
      exact ⟨(a,b),t,⟨ht0,ht1⟩,hQa,hQb,hne,he⟩

include hhom hsmooth in
private theorem short_chord_nonzero (g : ShortExponential F 0) :
    ∀ᶠ ab : Phase in 𝓝 (0,0), ab.1 ≠ ab.2 → ∀ t ∈ segI,
      (g.path (g.endpointChart.symm ab) t).2 ≠ 0 := by
  obtain ⟨D,hD,hv⟩ := chord_velocity hhom hsmooth g
  have hvel : ∀ᶠ ab : Phase in 𝓝 (0,0), D*‖ab.2-ab.1‖ < 1 := by
    have H : Continuous (fun ab : Phase => D*‖ab.2-ab.1‖) := by fun_prop
    exact H.continuousAt.tendsto (Iio_mem_nhds (by simp))
  filter_upwards [hv,hvel] with ab hv hsize hab t ht
  intro hh
  have H := (hv.2 t ht).1
  rw [hh,zero_sub,norm_neg,pow_two,← mul_assoc] at H
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hlt := mul_lt_mul_of_pos_right hsize hn
  rw [one_mul] at hlt
  exact (not_lt_of_ge H) hlt

private theorem endpoint_inverse_at_rest (g : ShortExponential F 0) :
    Tendsto g.endpointChart.symm (𝓝 ((0 : Point),(0 : Point))) (𝓝 ((0 : Point),(0 : Point))) := by
  have H := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have he := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at he
  simpa only [he] using H.tendsto


include hhom hsmooth in
private theorem no_attained_maximizer_limit {s a d c ε : ℝ} (hε : 0 < ε)
    (hcone : ∀ x y, quad a d c x y < profile F (x,y) → |y| < s * |x|)
    (hJac : ∀ U : Point, U 2 = 0 → U 3 = 0 → |U 1| < s * |U 0| →
      e3star (curvature F (0,U) (tiltedDirection 0)) ≠ 0)
    (ℓ₀ ℓ₁ : ℝ) (g : ShortExponential F 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {z P : ι → Phase} {b k r : ι → ℝ} {Q : ι → Set Point} {U : Point}
    (hU : U ≠ 0)
    (hr : Tendsto r l (𝓝[>] (0 : ℝ)))
    (hz : Tendsto z l (𝓝 ((0 : Point),(0 : Point))))
    (hP : Tendsto P l (𝓝 ((0 : Point),U)))
    (hz₂ : Tendsto (fun i => (P i).1 2 / r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => (P i).1 3 / r i) l (𝓝 0))
    (hfamily : ∀ᶠ i in l, let γ := g.path (z i)
      0 < k i ∧ γ (b i) = velocityDilation (k i) (P i) ∧ (z i).2 ≠ 0 ∧ b i ∈ Ioo 0 1 ∧
      (∀ t ∈ Icc 0 (1 : ℝ), (γ t).1 ∈ Q i) ∧
      (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q i → ab.2 ∈ Q i → midpoint g ab.1 ab.2 ∈ Q i) ∧
      IsMaxOn (height (a+ε) d (c+ε) (r i) ℓ₀ ℓ₁ (r i)⁻¹) (Q i) (γ (b i)).1)
    (hline : ∀ (M : ι → Point →L[ℝ] ℝ) (M₀ : Point →L[ℝ] ℝ),
      Tendsto M l (𝓝 M₀) →
      (∀ᶠ i in l, ArcSupport (Q i) (g.path (z i) (b i)).1 (M i)) →
      M₀ (tiltedDirection 0) = 0) : False := by
  have hSecond : ∀ᶠ i in l, secondHeight F (a+ε) d (c+ε) (r i) ℓ₀ ℓ₁ (r i)⁻¹ (P i) ≤ 0 := by
    filter_upwards [hfamily,hz.eventually (g.source_open.mem_nhds g.rest_mem)] with i hf hsrc
    obtain ⟨hk,hpi,_,hb,hstay,_,hm⟩ := hf
    exact second_on_chord hhom g hsrc hb hk hpi hstay hm
  obtain ⟨h₂,h₃,hsl⟩ := contact_direction_limit hsmooth hε hcone hU hr hP hz₂ hz₃ hSecond
  let m (i : ι) := contactCovector (a+ε) d (c+ε) (r i) ℓ₀ ℓ₁ (P i).1
  have hm : Tendsto m l (𝓝 e3star) :=
    height_covector_tends (a+ε) d (c+ε) ℓ₀ ℓ₁ (hr.mono_right nhdsWithin_le_nhds) hP.fst_nhds hz₂ hz₃
  apply no_maximizing_chord_limit hhom hsmooth hU (hJac U h₂ h₃ hsl) g (c := k) hz hP hm _ hline
  filter_upwards [hfamily] with i hf
  obtain ⟨hk,hpi,hnz,hb,hstay,hmid,hmax⟩ := hf
  refine ⟨hk,hpi,hnz,hb,hstay,hmid,?_⟩
  have hs := height_support hmax
  have hpp : (g.path (z i) (b i)).1 = (P i).1 := by
    simpa only [velocityDilation_apply] using congrArg Prod.fst hpi
  simpa only [m,hpp] using hs

include hhom hsmooth in
private theorem no_interior_maximizer_limit {s a d c ε : ℝ} (hε : 0 < ε)
    (hcone : ∀ x y, quad a d c x y < profile F (x,y) → |y| < s * |x|)
    (hJac : ∀ U : Point, U 2 = 0 → U 3 = 0 → |U 1| < s * |U 0| →
      e3star (curvature F (0,U) (tiltedDirection 0)) ≠ 0)
    (ℓ₀ ℓ₁ : ℝ) (g : ShortExponential F 0)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {z P : ι → Phase} {b k r : ι → ℝ} {Q : ι → Set Point}
    {U B C q : Point} {x y α β : ℝ}
    (hspan : tiltedDirection 0 = α • B + β • C)
    (hx : 0 < x) (hy : 0 < y) (hsum : 0 < 1-x-y) (hq : q = x • B + y • C)
    (hU : U ≠ 0)
    (hr : Tendsto r l (𝓝[>] (0 : ℝ)))
    (hz : Tendsto z l (𝓝 ((0 : Point),(0 : Point))))
    (hP : Tendsto P l (𝓝 ((0 : Point),U)))
    (hpos : Tendsto (fun i => (r i)⁻¹ • (P i).1) l (𝓝 q))
    (hz₂ : Tendsto (fun i => (P i).1 2 / r i) l (𝓝 0))
    (hz₃ : Tendsto (fun i => (P i).1 3 / r i) l (𝓝 0))
    (hgen : ∀ A ∈ ({0,B,C} : Set Point), ∀ᶠ i in l, r i • A ∈ Q i)
    (hfamily : ∀ᶠ i in l, let γ := g.path (z i)
      0 < k i ∧ γ (b i) = velocityDilation (k i) (P i) ∧ (z i).2 ≠ 0 ∧ b i ∈ Ioo 0 1 ∧
      (∀ t ∈ Icc 0 (1 : ℝ), (γ t).1 ∈ Q i) ∧
      (∀ ab : Phase, ab.1 ∈ Q i → ab.2 ∈ Q i → ab ∈ g.segmentDomain ∧
        ∀ t ∈ Icc 0 1, g.segment ab t ∈ Q i) ∧
      IsMaxOn (height (a+ε) d (c+ε) (r i) ℓ₀ ℓ₁ (r i)⁻¹) (Q i) (γ (b i)).1) : False := by
  apply no_attained_maximizer_limit hhom hsmooth hε hcone hJac ℓ₀ ℓ₁ g hU hr hz hP hz₂ hz₃
  · filter_upwards [hfamily] with i hi
    obtain ⟨hk,hpi,hnz,hb,hstay,hclose,hmax⟩ := hi
    refine ⟨hk,hpi,hnz,hb,hstay,fun ab _ hab₁ hab₂ => ?_,hmax⟩
    exact (hclose ab hab₁ hab₂).2 _ (by norm_num)
  · intro M M₀ hM hMS
    let p (i : ι) := (P i).1
    have he : ∀ᶠ i in l, (g.path (z i) (b i)).1 = p i := by
      filter_upwards [hfamily] with i hi
      simpa only [p,velocityDilation_apply] using congrArg Prod.fst hi.2.1
    have hMS' : ∀ᶠ i in l, ArcSupport (Q i) (p i) (M i) := by
      filter_upwards [he,hMS] with i hi hs
      exact hi ▸ hs
    have hR (A : Point) (hA : A ∈ ({0,B,C} : Set Point)) :
        ∃ V : ι → Point, Tendsto V l (𝓝 (A-q)) ∧
          ∀ᶠ i in l, V i ∈ KKM.TangentChord.tangentCone (Q i) (p i) := by
      refine ⟨_,scaled_generator_ray_limit g (A := A) hr hpos,?_⟩
      filter_upwards [hfamily,he,hr.eventually self_mem_nhdsWithin,hgen A hA]
        with i ⟨_,_,_,hb,hstay,hclose,_⟩ hpi hrp hAi
      have hpiQ : p i ∈ Q i := hpi ▸ hstay _ (Ioo_subset_Icc_self hb)
      obtain ⟨hab,hseg⟩ := hclose (p i,r i • A) hpiQ hAi
      exact KKM.TangentChord.smul_mem_tangentCone hpiQ (inv_nonneg.mpr (le_of_lt hrp))
        (segment_ray g hab hseg)
    obtain ⟨hB,hC⟩ := annihilates_of_interior_generator_rays hx hy hsum hq hM hMS' hR
    rw [hspan,map_add,map_smul,map_smul,hB,hC,smul_zero,smul_zero,add_zero]

include hhom hsmooth in
private theorem unattained_of_margin (g : ShortExponential F 0)
    {s a d c k ε μ l₀ l₁ : ℝ} (hs : 0 < s) (hk : 0 < k)
    (hε : 0 < ε) (hμ : 0 < μ)
    (hcone : ∀ x y, quad a d c x y < profile F (x,y) → |y| < s*|x|)
    (hJac : ∀ U : Point, U 2 = 0 → U 3 = 0 → |U 1| < s*|U 0| →
      e3star (curvature F (0,U) (tiltedDirection 0)) ≠ 0)
    (hmarg : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let Q := closure (shortHull g (triangle s k r))
      ∀ p ∈ Q, IsMaxOn (height (a+ε) d (c+ε) r l₀ l₁ r⁻¹) Q p →
        ∀ i, μ ≤ slack s k r i p/r) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let H := shortHull g (triangle s k r)
      ¬ ∃ p ∈ H, IsMaxOn (height (a+ε) d (c+ε) r l₀ l₁ r⁻¹) (closure H) p := by
  classical
  let H (r : ℝ) := shortHull g (triangle s k r)
  let Q (r : ℝ) := closure (H r)
  let Ht (r : ℝ) := height (a+ε) d (c+ε) r l₀ l₁ r⁻¹
  obtain ⟨N,hN,htrap⟩ := triangle_trap hhom hsmooth g s k
  by_contra hbad
  let S := {r : ℝ | ∃ p ∈ H r, IsMaxOn (Ht r) (Q r) p}
  have hf : ∃ᶠ r in 𝓝[>] (0 : ℝ), r ∈ S := hbad
  haveI : ((𝓝[>] (0 : ℝ)) ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.mp hf
  obtain ⟨r,hr⟩ := exists_seq_tendsto ((𝓝[>] (0 : ℝ)) ⊓ 𝓟 S)
  obtain ⟨hr,hrS⟩ := tendsto_inf.mp hr
  have hchoose : ∀ᶠ i in atTop, ∃ w : Point × Phase × ℝ,
      w.1 ∈ H (r i) ∧ IsMaxOn (Ht (r i)) (Q (r i)) w.1 ∧
      w.2.1.1 ∈ Q (r i) ∧ w.2.1.2 ∈ Q (r i) ∧ w.2.1.1 ≠ w.2.1.2 ∧
      w.2.2 ∈ Ioo 0 1 ∧ g.segment w.2.1 w.2.2 = w.1 := by
    filter_upwards [tendsto_principal.mp hrS,hr.eventually htrap,hr.eventually hmarg] with i h ht hm
    obtain ⟨p,hp,hmax⟩ := h
    have hpG : p ∉ triangle s k (r i) := by
      intro hpG
      obtain ⟨j,hj⟩ := vertex_zero_slack hs.ne' hpG
      have H := hm p (subset_closure hp) hmax j
      rw [hj,zero_div] at H
      exact (not_le_of_gt hμ) H
    obtain ⟨ab,b,hb,ha,hb',hne,hp'⟩ := open_chord_of_nongenerator g hp hpG ht.2.1
    exact ⟨(p,ab,b),hp,hmax,ha,hb',hne,hb,hp'⟩
  let W (i : ℕ) := Classical.epsilon (fun w : Point × Phase × ℝ =>
      w.1 ∈ H (r i) ∧ IsMaxOn (Ht (r i)) (Q (r i)) w.1 ∧
      w.2.1.1 ∈ Q (r i) ∧ w.2.1.2 ∈ Q (r i) ∧ w.2.1.1 ≠ w.2.1.2 ∧
      w.2.2 ∈ Ioo 0 1 ∧ g.segment w.2.1 w.2.2 = w.1)
  let p (i : ℕ) := (W i).1
  let ab (i : ℕ) := (W i).2.1
  let b (i : ℕ) := (W i).2.2
  have hW : ∀ᶠ i in atTop,
      p i ∈ Q (r i) ∧ IsMaxOn (Ht (r i)) (Q (r i)) (p i) ∧
      (ab i).1 ∈ Q (r i) ∧ (ab i).2 ∈ Q (r i) ∧ (ab i).1 ≠ (ab i).2 ∧
      b i ∈ Ioo 0 1 ∧ g.segment (ab i) (b i) = p i := by
    filter_upwards [hchoose] with i hi
    have H := Classical.epsilon_spec hi
    exact ⟨subset_closure H.1,H.2⟩
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  have hR : Tendsto (fun i => N*r i) atTop (𝓝 0) := by simpa using hr₀.const_mul N
  have hab₀ : Tendsto ab atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hR
    filter_upwards [hW,hr.eventually htrap] with i ⟨_,_,ha,hb,_,_,_⟩ ht
    exact max_le (ht.2.2 _ ha).1 (ht.2.2 _ hb).1
  have hp₀ : Tendsto p atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hR
    filter_upwards [hW,hr.eventually htrap] with i hi ht
    exact (ht.2.2 _ hi.1).1
  let z (i : ℕ) := g.endpointChart.symm (ab i)
  let vel (i : ℕ) := (g.path (z i) (b i)).2
  let speed (i : ℕ) := ‖vel i‖
  let v (i : ℕ) := (speed i)⁻¹ • vel i
  have hZ := (endpoint_inverse_at_rest g).comp hab₀
  have hvel : ∀ᶠ i in atTop, 0 < speed i ∧ ‖v i‖ = 1 ∧ (z i).2 ≠ 0 := by
    filter_upwards [hW,hab₀.eventually (short_chord_nonzero hhom hsmooth g),hr.eventually htrap] with i hi hne ht
    have HV := hne hi.2.2.2.2.1
    have hn : 0 < speed i := norm_pos_iff.mpr (HV _ (Ioo_subset_Icc_self hi.2.2.2.2.2.1))
    have hdom := (ht.2.1 _ hi.2.2.1 hi.2.2.2.1).1
    have hz := HV 0 (by simp)
    change (g.path (z i) 0).2 ≠ 0 at hz
    rw [g.initial _ hdom.1.2] at hz
    refine ⟨hn,?_,hz⟩
    change ‖(speed i)⁻¹ • vel i‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),show ‖vel i‖ = speed i from rfl,
      inv_mul_cancel₀ hn.ne']
  let pv (i : ℕ) : Phase := ((r i)⁻¹ • p i,v i)
  let K : Set Phase := closedBall (0 : Point) N ×ˢ sphere (0 : Point) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : Point) N).prod (isCompact_sphere (0 : Point) 1)
  have hpv : ∀ᶠ i in atTop, pv i ∈ K := by
    filter_upwards [hr.eventually htrap,hW,hvel,hr.eventually self_mem_nhdsWithin] with i ht hi hv hri
    have hrp : 0 < r i := hri
    change (r i)⁻¹ • p i ∈ closedBall (0 : Point) N ∧ v i ∈ sphere (0 : Point) 1
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hrp.le),
      ← div_eq_inv_mul,div_le_iff₀ hrp]
    exact ⟨(ht.2.2 _ hi.1).1,by simpa [mem_sphere] using hv.2.1⟩
  let pv' (i : ℕ) := if pv i ∈ K then pv i else (0,lift 0 1 0)
  have hmem : ∀ i, pv' i ∈ K := by
    intro i
    dsimp only [pv']
    split
    · assumption
    · refine ⟨by simpa only [mem_closedBall,dist_self] using hN,?_⟩
      rw [mem_sphere,dist_zero_right]
      have H : ‖lift 0 1 0‖ = 1 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro j
          fin_cases j <;> norm_num [lift,Matrix.cons_val_three]
        · simpa [lift] using norm_le_pi_norm (lift 0 1 0) (0 : Fin 4)
      exact H
  obtain ⟨⟨q,U⟩,hqu,f,hf,hlim⟩ := hK.tendsto_subseq hmem
  have hlim' : Tendsto (pv ∘ f) atTop (𝓝 (q,U)) := by
    apply hlim.congr'
    filter_upwards [hf.tendsto_atTop.eventually hpv] with i hi
    exact if_pos hi
  have hU : U ≠ 0 := by intro he; have H := hqu.2; simp [he,mem_sphere] at H
  let rr (i : ℕ) := r (f i)
  let P (i : ℕ) : Phase := (p (f i),v (f i))
  have hrr := hr.comp hf.tendsto_atTop
  have hz₂ := (slab_ratio hr (x := fun i => p i 2) (R := N) (by
    filter_upwards [hW,hr.eventually htrap] with i hi ht
    exact (ht.2.2 _ hi.1).2.1)).comp hf.tendsto_atTop
  have hz₃ := (slab_ratio hr (x := fun i => p i 3) (R := N) (by
    filter_upwards [hW,hr.eventually htrap] with i hi ht
    exact (ht.2.2 _ hi.1).2.2)).comp hf.tendsto_atTop
  have hpos : Tendsto (fun i => (rr i)⁻¹ • (P i).1) atTop (𝓝 q) := hlim'.fst_nhds
  have hq₂ : q 2 = 0 := by
    have H := tendsto_pi_nhds.mp hpos 2
    exact tendsto_nhds_unique H (by simpa [rr,P,div_eq_inv_mul] using hz₂)
  have hq₃ : q 3 = 0 := by
    have H := tendsto_pi_nhds.mp hpos 3
    exact tendsto_nhds_unique H (by simpa [rr,P,div_eq_inv_mul] using hz₃)
  have hμ' (i : Fin 3) : μ ≤ slack s k 1 i q := by
    have hcont : Continuous (fun p => slack s k 1 i p) := by unfold slack; fun_prop
    apply ge_of_tendsto ((hcont.tendsto q).comp hpos)
    filter_upwards [hf.tendsto_atTop.eventually hW,hrr.eventually hmarg,hrr.eventually self_mem_nhdsWithin]
      with j hj hm hrp
    have hrrp : 0 < rr j := hrp
    have H := hm _ hj.1 hj.2.1 i
    have he : slack s k 1 i ((rr j)⁻¹ • (P j).1) = slack s k (rr j) i (p (f j))/rr j := by
      simp only [slack,map_smul,smul_eq_mul,P]
      field_simp [hrrp.ne']
      ring
    change μ ≤ slack s k 1 i ((rr j)⁻¹ • (P j).1)
    rw [he]
    exact H
  have xPos : 0 < weightB s q := by
    have H := hμ' 1
    simpa [slack,edgeL,edgeOffset] using hμ.trans_le H
  have yPos : 0 < weightC s k q := by
    have H := hμ' 2
    simpa [slack,edgeL,edgeOffset] using hμ.trans_le H
  have sumPos : 0 < 1-weightB s q-weightC s k q := by
    have H := hμ' 0
    simp only [slack,edgeL,edgeOffset,Matrix.cons_val_zero,sub_apply,neg_apply,mul_one] at H
    linarith only [hμ,H]
  have hspan : tiltedDirection 0 =
      weightB s (tiltedDirection 0) • Bvec s 0+
        weightC s k (tiltedDirection 0) • Cvec s k 0 :=
    tilted_decomposition hs.ne' hk.ne' rfl (by simp [tiltedDirection,Matrix.cons_val_three])
  apply no_interior_maximizer_limit hhom hsmooth (z := z ∘ f) (b := b ∘ f) (k := speed ∘ f)
    (Q := Q ∘ rr) hε hcone hJac l₀ l₁ g hspan
    xPos yPos sumPos (tilted_decomposition hs.ne' hk.ne' hq₂ (by simp [hq₃])) hU hrr
    (hZ.comp hf.tendsto_atTop) ((hp₀.comp hf.tendsto_atTop).prodMk_nhds hlim'.snd_nhds)
      hpos hz₂ hz₃
  · intro A hA
    exact .of_forall fun i => subset_closure (subset_shortHull g _ (by
      change r (f i) • A ∈ vertices s k 0 (r (f i))
      rw [← vertices_image s k 0]
      exact ⟨A,hA,rfl⟩))
  · filter_upwards [hf.tendsto_atTop.eventually hW,hf.tendsto_atTop.eventually hvel,hrr.eventually htrap]
      with i hi hv ht
    obtain ⟨_,hmax,ha,hb,_,hb',he⟩ := hi
    obtain ⟨hsp,_,hz⟩ := hv
    have Hpath := (ht.2.1 _ ha hb).2
    have hEq : g.path (z (f i)) (b (f i)) = velocityDilation (speed (f i)) (P i) := by
      apply Prod.ext
      · exact he
      · change vel (f i) = speed (f i) • v (f i)
        change vel (f i) = speed (f i) • ((speed (f i))⁻¹ • vel (f i))
        rw [smul_smul,mul_inv_cancel₀ hsp.ne',one_smul]
    refine ⟨hsp,hEq,hz,hb',Hpath,ht.2.1,?_⟩
    simpa only [← he] using hmax

include hhom hsmooth in
/-- If maxima for a corrected triangle are attained at arbitrarily small
scales, the transverse Jacobi test vanishes in some direction in its band. -/
theorem frequent_attainment_forces_zero_pairing (g : ShortExponential F 0)
    {s a b c k ε μ l₀ l₁ : ℝ} (hs : 0 < s) (hk : 0 < k) (hε : 0 < ε) (hμ : 0 < μ)
    (hcone : ∀ x y, quad a b c x y < profile F (x,y) → |y| < s*|x|)
    (hmarg : ∀ᶠ r : ℝ in 𝓝[>] 0,
      let Q := closure (shortHull g (triangle s k r))
      ∀ p ∈ Q, IsMaxOn (height (a+ε) b (c+ε) r l₀ l₁ r⁻¹) Q p →
        ∀ i, μ ≤ edgeSlack s k r i p/r)
    (hattain : ∃ᶠ r : ℝ in 𝓝[>] 0,
      let H := shortHull g (triangle s k r)
      ∃ p ∈ H, IsMaxOn (height (a+ε) b (c+ε) r l₀ l₁ r⁻¹) (closure H) p) :
    ∃ U : Point, U 2 = 0 ∧ U 3 = 0 ∧ |U 1| < s*|U 0| ∧
      e3star (curvature F (0,U) (tiltedDirection 0)) = 0 := by
  by_contra! hj
  exact hattain (unattained_of_margin hhom hsmooth g hs hk hε hμ hcone hj hmarg)

/-- The transverse component of the Jacobi operator at the axis on the
second generator direction. -/
def axisJacobi (F : Phase → Point) : ℝ :=
  e3star (curvature F (0,lift 0 1 0) (tiltedDirection 0))

include hhom hsmooth in
private theorem jacobi_near_axis (haxis : axisJacobi F ≠ 0) :
    ∃ ρ > (0 : ℝ), ∀ U : Point, U 2 = 0 → U 3 = 0 → |U 1| < ρ*|U 0| →
      e3star (curvature F (0,U) (tiltedDirection 0)) ≠ 0 := by
  let J (t : ℝ) := e3star (curvature F (0,lift 0 1 t) (tiltedDirection 0))
  have hn (t : ℝ) : lift 0 1 t ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin 4)
    norm_num [lift] at he
  have hl : Continuous (fun t : ℝ => ((0 : Point),lift 0 1 t)) := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · change Continuous (fun t : ℝ => (0 : ℝ)*t)
      fun_prop
  have hEval : Continuous (fun L : Point →L[ℝ] Point => L (tiltedDirection 0)) :=
    continuous_id.clm_apply continuous_const
  have hK : ContinuousAt (curvature F) ((0 : Point),lift 0 1 0) :=
    curvature_continuousAt (hsmooth (lift 0 1 0) (hn 0))
  have hCurv := hK.comp (x := (0 : ℝ)) hl.continuousAt
  have hEv := hEval.continuousAt.comp (x := (0 : ℝ)) hCurv
  have hc : ContinuousAt J 0 :=
    e3star.continuous.continuousAt.comp (x := (0 : ℝ)) hEv
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), J t ≠ 0 :=
    hc.tendsto (isOpen_ne.mem_nhds (show J 0 ≠ 0 from haxis))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ρ,hρ,fun U h₂ h₃ hband => ?_⟩
  have hu : U 0 ≠ 0 := by
    intro h
    have := abs_nonneg (U 1)
    simp only [h,abs_zero,mul_zero] at hband
    linarith
  set t := U 1/U 0
  have ht : t ∈ ball 0 ρ := by
    rw [mem_ball,Real.dist_eq,sub_zero]
    dsimp only [t]
    rw [abs_div,div_lt_iff₀ (abs_pos.mpr hu)]
    exact hband
  have hv : U = U 0 • lift 0 1 t := by
    rw [lift_scale]
    ext j
    fin_cases j
    · simp [lift]
    · change U 1 = U 0*(U 1/U 0)
      field_simp
    · exact h₂
    · simpa [lift,Matrix.cons_val_three] using h₃
  have hU : U ≠ 0 := fun h => hu (congrFun h 0)
  have hscale : velocityDilation (U 0) (0,lift 0 1 t) = ((0 : Point),U) := by
    simpa only [velocityDilation_apply] using Prod.ext (rfl : (0 : Point) = 0) hv.symm
  have h := curvature_dilation hhom hu (hsmooth _ (hn t)) (by rw [hscale]; exact hsmooth _ hU)
  rw [hscale] at h
  rw [h,smul_apply,map_smul,smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ hu) (hball ht)

include hhom hsmooth in
/-- A nonquadratic slope profile and a nonzero transverse Jacobi component
at the same axis give an unattained maximum for the actual small hulls. -/
theorem actual_hulls_nonclosed_of_axisJacobi (g : ShortExponential F 0)
    (hslope : ContDiff ℝ 3 (fun t => profile F (1,t)))
    (hthird : iteratedDeriv 3 (fun t => profile F (1,t)) 0 ≠ 0)
    (haxis : axisJacobi F ≠ 0) :
    ∃ s > (0 : ℝ), ∃ k > (0 : ℝ), ∃ a b c l₀ l₁ : ℝ,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := shortHull g (triangle s k r)
        IsCompact (closure H) ∧
        (¬ ∃ p ∈ H, IsMaxOn (height a b c r l₀ l₁ r⁻¹) (closure H) p) ∧ ¬ IsClosed H := by
  obtain ⟨ρ,hρ,hLoc⟩ := actual_height_and_edge_barriers_with_sign hhom hsmooth g hslope hthird
  obtain ⟨τ,hτ,hJac⟩ := jacobi_near_axis hhom hsmooth haxis
  let s := min (ρ/2) τ
  have hs : 0 < s := lt_min (half_pos hρ) hτ
  have hsρ : s < ρ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨k,a,b,c,l₀,l₁,ε,w,μ,M,hk,hε,hw,hμ,hM,hcone,hLoc⟩ := hLoc s hs hsρ
  have hJ (U : Point) (h₂ : U 2 = 0) (h₃ : U 3 = 0) (hband : |U 1| < s*|U 0|) :=
    hJac U h₂ h₃ (hband.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)))
  have hm : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ p ∈ closure (shortHull g (triangle s k r)),
      IsMaxOn (height (a+ε) b (c+ε) r l₀ l₁ r⁻¹) (closure (shortHull g (triangle s k r))) p →
        ∀ i, μ ≤ slack s k r i p/r := by
    filter_upwards [hLoc] with r hr p hp hmax i
    exact hr.2.2.2 p hp (fun _ hq => hmax hq) i
  have hn := unattained_of_margin hhom hsmooth g hs hk hε hμ (fun x y => (hcone x y).mp) hJ hm
  refine ⟨s,hs,k,hk,a+ε,b,c+ε,l₀,l₁,?_⟩
  filter_upwards [hLoc,hn] with r hr hn
  refine ⟨hr.1,hn,fun hclosed => ?_⟩
  let H := shortHull g (triangle s k r)
  have h0 : 0 ∈ H := subset_shortHull g _ (by simp [triangle,vertices])
  have hcF : Continuous (height (a+ε) b (c+ε) r l₀ l₁ r⁻¹) := by
    unfold height quad
    fun_prop
  obtain ⟨p,hp,hmax⟩ := hr.1.exists_isMaxOn ⟨0,subset_closure h0⟩ hcF.continuousOn
  exact hn ⟨p,by simpa only [hclosed.closure_eq] using hp,hmax⟩

#print axioms frequent_attainment_forces_zero_pairing
#print axioms actual_hulls_nonclosed_of_axisJacobi

section ZeroJacobiControl

open private cutoff cut_ratio_smooth speedSq_scale curvature_congr line_fderiv
  from SixthHarmonicContact
open private velocityCoeff_differentiable from CoupledQuarticSpray

private def planeProjection : Point →L[ℝ] (ℝ × ℝ) := (ev 0).prod (ev 1)
private def normalInclusion : ℝ →L[ℝ] Point :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (normal 1 0)
private def phaseProjection : Phase →L[ℝ] (ℝ × ℝ) :=
  planeProjection.comp (ContinuousLinearMap.snd ℝ Point Point)

private theorem projected_normal (t : ℝ) : planeProjection (normalInclusion t) = 0 := by
  change (t*0,t*0) = (0,0)
  simp

private def controlProfile (u : ℝ × ℝ) : ℝ := u.1*u.2^3/(u.1^2+u.2^2)

private def rawControl (z : Phase) : Point :=
  (-2 : ℝ) • normalInclusion (controlProfile (phaseProjection z))

/-- A reversible smooth slit spray with a nonzero third slope derivative
whose Jacobi operator vanishes on the entire horizontal cone near the axis. -/
def zeroJacobiControl (z : Phase) : Point := cutoff z.2 • rawControl z

private theorem controlProfile_smooth {u : ℝ × ℝ} (hu : u.1^2+u.2^2 ≠ 0) :
    ContDiffAt ℝ ∞ controlProfile u := by
  have h₁ : ContDiff ℝ ∞ (fun u : ℝ × ℝ => u.1*u.2^3) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun u : ℝ × ℝ => u.1^2+u.2^2) := by fun_prop
  exact h₁.contDiffAt.div h₂.contDiffAt hu

private theorem rawControl_smooth {z : Phase} (hz : horizontalSq z.2 ≠ 0) :
    ContDiffAt ℝ ∞ rawControl z :=
  (normalInclusion.contDiff.contDiffAt.comp z
    ((controlProfile_smooth (u := phaseProjection z) hz).comp z phaseProjection.contDiff.contDiffAt)).const_smul _

theorem zeroJacobiControl_smooth {z : Phase} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ zeroJacobiControl z := by
  by_cases hh : horizontalSq z.2 = 0
  · have H : ContinuousAt (fun w : Phase => 4*(horizontalSq w.2/speedSq w.2)-1) z :=
      (cut_ratio_smooth hz).continuousAt.comp (x := z) continuous_snd.continuousAt
    have h₀ : ∀ᶠ w : Phase in 𝓝 z, 4*(horizontalSq w.2/speedSq w.2)-1 ≤ 0 :=
      H.tendsto (Iic_mem_nhds (show 4*(horizontalSq z.2/speedSq z.2)-1 < 0 by simp [hh]))
    exact (contDiffAt_const (c := (0 : Point))).congr_of_eventuallyEq
      (h₀.mono fun w hw => by simp [zeroJacobiControl,cutoff,Real.smoothTransition.zero_of_nonpos hw])
  · have hc : ContDiffAt ℝ ∞ (fun w : Phase => cutoff w.2) z :=
      (Real.smoothTransition.contDiffAt.comp _ (cut_ratio_smooth hz)).comp z contDiffAt_snd
    exact hc.smul (rawControl_smooth hh)

theorem zeroJacobiControl_homogeneous (p v : Point) (k : ℝ) :
    zeroJacobiControl (p,k • v) = k^2 • zeroJacobiControl (p,v) := by
  by_cases hk : k = 0
  · simp [hk,zeroJacobiControl,rawControl,phaseProjection,controlProfile]
  have hhor : horizontalSq (k • v) = k^2*horizontalSq v := by
    simp only [horizontalSq,Pi.smul_apply,smul_eq_mul,mul_pow]
    ring
  have hcut : cutoff (k • v) = cutoff v := by
    unfold cutoff
    rw [speedSq_scale,hhor,mul_div_mul_left _ _ (pow_ne_zero _ hk)]
  have hRaw : controlProfile (phaseProjection (p,k • v)) =
      k^2*controlProfile (phaseProjection (p,v)) := by
    change (k*v 0)*(k*v 1)^3/((k*v 0)^2+(k*v 1)^2) =
      k^2*(v 0*(v 1)^3/((v 0)^2+(v 1)^2))
    rw [show (k*v 0)*(k*v 1)^3 = k^2*(k^2*(v 0*(v 1)^3)) by ring,
      show (k*v 0)^2+(k*v 1)^2 = k^2*((v 0)^2+(v 1)^2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hk),mul_div_assoc]
  simp only [zeroJacobiControl,Prod.snd,hcut,rawControl,hRaw,← smul_eq_mul (k^2),
    map_smul,smul_smul]
  simp only [smul_eq_mul]
  congr 1
  ring

private theorem rawControl_fderiv {z : Phase} (hz : horizontalSq z.2 ≠ 0) :
    fderiv ℝ rawControl z = (-2 : ℝ) • (normalInclusion.comp
      ((fderiv ℝ controlProfile (phaseProjection z)).comp phaseProjection)) := by
  have h := (controlProfile_smooth (u := phaseProjection z) hz).differentiableAt (by simp)
  exact (((normalInclusion.hasFDerivAt.comp z
    (h.hasFDerivAt.comp z phaseProjection.hasFDerivAt))).const_smul (-2 : ℝ)).fderiv

private theorem rawControl_velocity {z : Phase} (hz : horizontalSq z.2 ≠ 0) (w : Point) :
    velocityCoeff rawControl z w =
      normalInclusion (fderiv ℝ controlProfile (phaseProjection z) (planeProjection w)) := by
  rw [velocityCoeff,rawControl_fderiv hz]
  simp only [smul_apply,comp_apply]
  change (-1/2 : ℝ) • ((-2 : ℝ) •
    normalInclusion (fderiv ℝ controlProfile (phaseProjection z) (planeProjection w))) = _
  rw [smul_smul,show (-1/2 : ℝ)*(-2) = 1 by norm_num,one_smul]

private theorem rawControl_curvature_zero {z : Phase} (hz : horizontalSq z.2 ≠ 0) :
    curvature rawControl z = 0 := by
  have hPos : positionCoeff rawControl z = 0 := by
    rw [positionCoeff,rawControl_fderiv hz]
    apply ContinuousLinearMap.ext
    intro w
    change -((-2 : ℝ) • normalInclusion (fderiv ℝ controlProfile (phaseProjection z) 0)) = 0
    simp
  have hSq : velocityCoeff rawControl z ^ 2 = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change velocityCoeff rawControl z (velocityCoeff rawControl z w) = 0
    rw [rawControl_velocity hz,rawControl_velocity hz,projected_normal,map_zero,map_zero]
  let W := spray rawControl z
  have hInv (t : ℝ) : phaseProjection (z+t • W) = phaseProjection z := by
    have h0 : phaseProjection W = 0 := by
      change planeProjection ((-2 : ℝ) • normalInclusion (controlProfile (phaseProjection z))) = 0
      rw [map_smul,projected_normal,smul_zero]
    simp [h0]
  have hz' (t : ℝ) : horizontalSq (z+t • W).2 ≠ 0 := by
    change (phaseProjection (z+t • W)).1^2+(phaseProjection (z+t • W)).2^2 ≠ 0
    rwa [hInv]
  have hl (t : ℝ) : velocityCoeff rawControl (z+t • W) = velocityCoeff rawControl z := by
    ext w
    rw [rawControl_velocity (hz' t),rawControl_velocity hz,hInv]
  have hVel : fderiv ℝ (velocityCoeff rawControl) z W = 0 := by
    have hd := line_fderiv
      (velocityCoeff_differentiable ((rawControl_smooth hz).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))) W
    simp_rw [hl] at hd
    exact hd.unique (hasDerivAt_const _ _)
  simp [curvature,hPos,hSq,hVel,W]

/-- On the open cone where the cutoff is one, the entire Jacobi
endomorphism vanishes, including at nearby nonhorizontal velocities. -/
theorem zeroJacobiControl_curvature_on_cone {z : Phase} (hz : z.2 ≠ 0)
    (ho : 1 < 4*(horizontalSq z.2/speedSq z.2)-1) :
    curvature zeroJacobiControl z = 0 := by
  have h : ∀ᶠ w : Phase in 𝓝 z, 1 < 4*(horizontalSq w.2/speedSq w.2)-1 :=
    ((cut_ratio_smooth hz).continuousAt.comp (x := z) continuous_snd.continuousAt).tendsto
      (Ioi_mem_nhds ho)
  have hEq : zeroJacobiControl =ᶠ[𝓝 z] rawControl := h.mono fun w hw => by
    simp [zeroJacobiControl,cutoff,Real.smoothTransition.one_of_one_le hw.le]
  rw [curvature_congr hEq]
  apply rawControl_curvature_zero
  intro hzero
  norm_num [hzero] at ho

theorem zeroJacobiControl_curvature {z : Phase}
    (hz : z.2 ≠ 0) (h₂ : z.2 2 = 0) (h₃ : z.2 3 = 0) :
    curvature zeroJacobiControl z = 0 := by
  apply zeroJacobiControl_curvature_on_cone hz
  have he : speedSq z.2 = horizontalSq z.2 := by
    simp [speedSq,horizontalSq,Fin.sum_univ_four,h₂,h₃]
  rw [← he,div_self (speedSq_pos hz).ne']
  norm_num

private theorem control_slope (t : ℝ) :
    profile zeroJacobiControl (1,t) = t^3/(1+t^2) := by
  have he : speedSq (lift 0 1 t) = horizontalSq (lift 0 1 t) := by
    simp [speedSq,horizontalSq,Fin.sum_univ_four,lift,Matrix.cons_val_three]
  have hd : horizontalSq (lift 0 1 t) = 1+t^2 := by simp [horizontalSq,lift]
  have hn : horizontalSq (lift 0 1 t) ≠ 0 := by rw [hd]; positivity
  have hc : cutoff (lift 0 1 t) = 1 := by
    unfold cutoff
    rw [he,div_self hn,Real.smoothTransition.one_of_one_le (by norm_num)]
  unfold profile zeroJacobiControl
  rw [hc,one_smul]
  simp [rawControl,normalInclusion,controlProfile,phaseProjection,planeProjection,ev,normal,lift,smul_eq_mul]

theorem zeroJacobiControl_slope_smooth : ContDiff ℝ 3 (fun t => profile zeroJacobiControl (1,t)) := by
  simp_rw [control_slope]
  apply ContDiff.div (by fun_prop) (by fun_prop)
  intro t
  positivity

theorem zeroJacobiControl_third :
    iteratedDeriv 3 (fun t => profile zeroJacobiControl (1,t)) 0 = 6 := by
  simp_rw [control_slope]
  let f₁ (t : ℝ) := (3*t^2+t^4)/(1+t^2)^2
  let f₂ (t : ℝ) := (6*t-2*t^3)/(1+t^2)^3
  have hd (t : ℝ) : 0 < 1+t^2 := by positivity
  have ht (t : ℝ) : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h₁ (t : ℝ) : HasDerivAt (fun x : ℝ => x^3/(1+x^2)) (f₁ t) t := by
    convert ((ht t).pow 3).div (((ht t).pow 2).const_add 1) (hd t).ne' using 1
    dsimp [f₁]
    field_simp [(hd t).ne']
    ring
  have h₂ (t : ℝ) : HasDerivAt f₁ (f₂ t) t := by
    convert ((((ht t).pow 2).const_mul 3).add ((ht t).pow 4)).div
      ((((ht t).pow 2).const_add 1).pow 2) (pow_ne_zero _ (hd t).ne') using 1
    dsimp [f₂]
    field_simp [(hd t).ne']
    ring
  have h₃ : HasDerivAt f₂ 6 0 := by
    convert (((ht 0).const_mul 6).sub (((ht 0).pow 3).const_mul 2)).div
      ((((ht 0).pow 2).const_add 1).pow 3) (by norm_num) using 1
    norm_num
  rw [show (3 : ℕ) = 2+1 by decide,iteratedDeriv_succ,show (2 : ℕ) = 1+1 by decide,
    iteratedDeriv_succ,iteratedDeriv_one,funext (fun t => (h₁ t).deriv),
    funext (fun t => (h₂ t).deriv),h₃.deriv]

#print axioms zeroJacobiControl_curvature_on_cone
#print axioms zeroJacobiControl_curvature
#print axioms zeroJacobiControl_third

end ZeroJacobiControl


end

end KKM.SprayQuadraticLocalization
