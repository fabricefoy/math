import SprayScaledEndpoints

/-! Uniform signed contacts on the moving base and at a reversed foot. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff

namespace KKM.SpraySignedPartners

open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization KKM.SprayScaledEndpoints
open KKM.CoupledQuarticSpray KKM.SprayFiveArcDescent KKM.AffineSubchord
open private homogeneous_bounds from CoupledQuarticRegularity
open private differentiableOn_position_cylinder from SprayJoinExclusions

noncomputable section

private abbrev I := Icc (0 : ℝ) 1
private theorem zero_I : (0 : ℝ) ∈ I := ⟨le_rfl,by norm_num⟩

section Chord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : E × E → E}

/-- Read all phases from the same selected physical chord. -/
theorem scaledBase_of_domain (g : ShortExponential A 0) (a b : E) {r : ℝ}
    (hr : r ≠ 0) (hd : (r • a,r • b) ∈ g.segmentDomain) (t : ℝ) :
    let z := g.path (g.endpointChart.symm (r • a,r • b)) t
    scaledBase g a b (r,t) = (r⁻¹ • z.1,r⁻¹ • z.2) := by
  have h₁ : physical (r,a,scaledLog g (r,a,b)) = g.endpointChart.symm (r • a,r • b) := by
    have hf := g.inverse_initial_position hd.1.1
    simpa only [physical,scaledLog,if_neg hr,smul_smul,mul_inv_cancel₀ hr,one_smul,pairLog] using
      (Prod.ext hf.symm rfl : (r • a,(g.endpointChart.symm (r • a,r • b)).2) = _)
  simp only [scaledBase,scaledPath,if_neg hr,h₁]

private theorem actual_flat_error (g : ShortExponential A 0) {a b : E} {r C : ℝ}
    (hr : r ≠ 0) (hd : (r • a,r • b) ∈ g.segmentDomain)
    (hv : ∀ t ∈ I, ‖(g.path (g.endpointChart.symm (r • a,r • b)) t).2-(r • b-r • a)‖ ≤
      C*‖r • b-r • a‖^2) (hC : 0 ≤ C) {t : ℝ} (ht : t ∈ I) :
    ‖(scaledBase g a b (r,t)).1-(a+t • (b-a))‖ ≤ |r| * C*‖b-a‖^2 ∧
    ‖(scaledBase g a b (r,t)).2-(b-a)‖ ≤ |r| * C*‖b-a‖^2 := by
  let z := g.endpointChart.symm (r • a,r • b)
  let x := fun t => (g.path z t).1
  let v := fun t => (g.path z t).2
  have hdi (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt
      (fun s => x s-(r • a+s • (r • b-r • a))) (v t-(r • b-r • a)) I t := by
    have hx : HasDerivWithinAt x (v t) I t := (g.follows _ hd.1.2 t ht).fst
    have ha : HasDerivWithinAt (fun s : ℝ => r • a+s • (r • b-r • a)) (r • b-r • a) I t := by
      simpa using (((hasDerivAt_id t).smul_const (r • b-r • a)).const_add (r • a)).hasDerivWithinAt
    exact hx.sub ha
  have hpos := norm_image_sub_le_of_norm_deriv_le_segment' hdi
    (fun t ht => hv t (Ico_subset_Icc_self ht)) t ht
  have h0 : x 0 = r • a := g.segment_zero hd
  simp only [h0,zero_smul,add_zero,sub_self,sub_zero] at hpos
  have hpos' := hpos.trans (mul_le_of_le_one_right (by positivity : 0 ≤ C*‖r • b-r • a‖^2) ht.2)
  have hs : ∀ {d w : E}, ‖d-r • w‖ ≤ C*‖r • (b-a)‖^2 →
      ‖r⁻¹ • d-w‖ ≤ |r| * C*‖b-a‖^2 := by
    intro d w h
    have he : d-r • w = r • (r⁻¹ • d-w) := by simp [smul_sub,smul_smul,hr]
    rw [he,norm_smul,norm_smul,Real.norm_eq_abs] at h
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hr)
    convert h using 1
    ring
  rw [scaledBase_of_domain g a b hr hd]
  refine ⟨hs ?_,hs ?_⟩
  · have H : r • (a+t • (b-a)) = r • a+t • (r • b-r • a) := by
      rw [smul_add,← smul_sub,smul_comm r t (b-a)]
    rw [H]
    simpa only [smul_sub] using hpos'
  · simpa only [smul_sub] using hv t ht

/-- Uniform scalar errors give the flat limit even when the endpoints and
the affine fraction all vary, including fractions tending to zero or one. -/
theorem scaledBase_tendsto {ι : Type*} {l : Filter ι}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    [ProperSpace E] (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) (hrn : ∀ᶠ i in l, r i ≠ 0)
    {a b : ι → E} {a₀ b₀ : E} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    {t : ι → ℝ} {t₀ : ℝ} (ht : Tendsto t l (𝓝 t₀)) (hti : ∀ᶠ i in l, t i ∈ I) :
    Tendsto (fun i => scaledBase g (a i) (b i) (r i,t i)) l
      (𝓝 (a₀+t₀ • (b₀-a₀),b₀-a₀)) := by
  obtain ⟨ρ,hρ,K,hK,hbound⟩ := homogeneous_bounds hhom hC
  obtain ⟨C,hCp,hv⟩ := short_chord_uniform_velocity_of_bound g hρ hK
    (fun z hz => (hbound z hz).1)
  have hab : Tendsto (fun i => (r i • a i,r i • b i)) l (𝓝 (0,0)) := by
    simpa only [zero_smul] using (hr.smul ha).prodMk_nhds (hr.smul hb)
  have herr : ∀ᶠ i in l,
      ‖(scaledBase g (a i) (b i) (r i,t i)).1-(a i+t i • (b i-a i))‖ ≤ |r i| * C*‖b i-a i‖^2 ∧
      ‖(scaledBase g (a i) (b i) (r i,t i)).2-(b i-a i)‖ ≤ |r i| * C*‖b i-a i‖^2 := by
    filter_upwards [hab.eventually hv,hrn,hti] with i hi hn hti'
    exact actual_flat_error g hn hi.1 (fun t ht => (hi.2 t ht).2.1) hCp.le hti'
  have h0 : Tendsto (fun i => |r i| * C*‖b i-a i‖^2) l (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using (hr.abs.mul tendsto_const_nhds).mul ((hb.sub ha).norm.pow 2)
  have h₁ := squeeze_zero_norm' (herr.mono fun _ h => h.1) h0
  have h₂ := squeeze_zero_norm' (herr.mono fun _ h => h.2) h0
  have H₁ := h₁.add (ha.add (ht.smul (hb.sub ha)))
  have H₂ := h₂.add (hb.sub ha)
  simpa only [sub_add_cancel,zero_add] using H₁.prodMk_nhds H₂

theorem scaledLog_tendsto {ι : Type*} {l : Filter ι}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    [ProperSpace E] (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) (hrn : ∀ᶠ i in l, r i ≠ 0)
    {a b : ι → E} {a₀ b₀ : E} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i => scaledLog g (r i,a i,b i)) l (𝓝 (b₀-a₀)) := by
  have H := Tendsto.snd_nhds (scaledBase_tendsto g hhom hC hr hrn ha hb
    (t := fun _ => 0) (t₀ := 0) tendsto_const_nhds (Eventually.of_forall fun _ => zero_I))
  refine H.congr' ?_
  have ht : Tendsto (fun i => (r i • a i,r i • b i)) l (𝓝 (0,0)) := by
    simpa only [zero_smul] using (hr.smul ha).prodMk_nhds (hr.smul hb)
  filter_upwards [ht.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base),hrn]
    with i hi hn
  simp only [scaledBase_of_domain g _ _ hn hi,g.initial _ hi.1.2,scaledLog,if_neg hn,pairLog]


open KKM.AffineSubchord

/-- A logarithm between two points of the base is its tangent multiplied
by the difference of their affine fractions. The estimate is uniform in
the two fractions, including when they coincide. -/
theorem eventually_scaledLog_subarc (g : ShortExponential A 0) (a b : E)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hreg : LocalC11 A) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ I, ∀ s ∈ I,
      scaledLog g (r,(scaledBase g a b (r,t)).1,(scaledBase g a b (r,s)).1) =
        (s-t) • (scaledBase g a b (r,t)).2 := by
  obtain ⟨ρ,hρ,_,hd,_,_,hLipD,hLipF⟩ := hreg
  obtain ⟨_,hLp,_⟩ := phase_lipschitz_of_c11 hd hLipD hLipF
  have hA := short_geodesic_affine_data g hhom ⟨_,_,ball_mem_nhds _ hρ,hLp⟩
  have hab : Tendsto (fun r : ℝ => (r • a,r • b)) (𝓝[>] 0) (𝓝 (0,0)) := by
    have hc : Continuous (fun r : ℝ => (r • a,r • b)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hinv₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hinv₀
  have hinv := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have htend := hinv.tendsto.comp hab
  rw [hinv₀] at htend
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ I, ∀ s ∈ I,
      ((g.path (g.endpointChart.symm (r • a,r • b)) t).1,
        (g.path (g.endpointChart.symm (r • a,r • b)) s).1) ∈ g.segmentDomain := by
    obtain ⟨d,hpos,hball⟩ := Metric.mem_nhds_iff.mp (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
    let C := ball (0 : E) d
    filter_upwards [htend.eventually (g.stays_near C (ball_mem_nhds _ hpos))] with r hr t ht s hs
    apply hball
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hr t ht,hr s hs⟩
  filter_upwards [scaledBase_actual g a b,htend.eventually hA,hs,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr ha hd hpos t ht s hs
  have hn : r ≠ 0 := ne_of_gt hpos
  let z := g.endpointChart.symm (r • a,r • b)
  let ab := ((g.path z t).1,(g.path z s).1)
  have hdu : ab ∈ g.segmentDomain := hd t ht s hs
  have H := (ha.2 t ht s hs).2.1 zero_I
  change g.path (g.endpointChart.symm ab) 0 = affinePhase (g.path z) t s 0 at H
  rw [g.initial _ hdu.1.2] at H
  have hv := congrArg Prod.snd H
  simp only [affinePhase,mul_zero,add_zero] at hv
  rw [hr.2 t,hr.2 s]
  change scaledLog g (r,r⁻¹ • ab.1,r⁻¹ • ab.2) = (s-t) • (r⁻¹ • (g.path z t).2)
  simp only [scaledLog,if_neg hn,smul_smul,mul_inv_cancel₀ hn,one_smul,pairLog]
  rw [hv]
  rw [smul_smul,mul_comm r⁻¹]

theorem scaledBase_start (g : ShortExponential A 0) (a b : E) {r : ℝ}
    (hr : r ≠ 0) (hd : (r • a,r • b) ∈ g.segmentDomain) :
    scaledBase g a b (r,0) = (a,scaledLog g (r,a,b)) := by
  rw [scaledBase_of_domain g a b hr hd]
  rw [g.initial _ hd.1.2]
  have h₀ := g.inverse_initial_position hd.1.1
  simp [h₀,scaledLog,pairLog,smul_smul,hr]

theorem scaledBase_end_position (g : ShortExponential A 0) (a b : E) {r : ℝ}
    (hr : r ≠ 0) (hd : (r • a,r • b) ∈ g.segmentDomain) :
    (scaledBase g a b (r,1)).1 = b := by
  rw [scaledBase_of_domain g a b hr hd]
  have h₁ := g.segment_one hd
  change r⁻¹ • g.segment (r • a,r • b) 1 = b
  rw [h₁,smul_smul,inv_mul_cancel₀ hr,one_smul]

end Chord


/-- The two contacts prescribe the entire quadratic on their plane. -/
structure TouchingPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → ℝ) (U V : E) : Prop where
  majorant : ∀ a b : ℝ, P (a • U+b • V) ≤ a^2*P U+a*b*fderiv ℝ P U V+b^2*P V
  contact : contactResidual P U V = 0

section Profile

variable {A : Coord3 × Coord3 → Coord3}

def signedProfile (A : Coord3 × Coord3 → Coord3) (x : Coord3)
    (N : Coord3 →L[ℝ] ℝ) (σ : ℝ) (v : Coord3) : ℝ := (-σ/2)*N (A (x,v))

theorem signedProfile_fderiv {x v w : Coord3} {N : Coord3 →L[ℝ] ℝ} {σ : ℝ}
    (h : DifferentiableAt ℝ A (x,v)) :
    fderiv ℝ (signedProfile A x N σ) v w = (-σ/2)*N (fderiv ℝ A (x,v) (0,w)) := by
  have hf : HasFDerivAt (fun w : Coord3 => (x,w)) (inr ℝ Coord3 Coord3) v := by
    convert (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v) using 1
  have h₁ := h.hasFDerivAt.comp v hf
  have h₂ := (N.hasFDerivAt.comp v h₁).const_smul (-σ/2)
  exact congrArg (fun L : Coord3 →L[ℝ] ℝ => L w) h₂.fderiv

theorem profile_at_base_continuous (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) (w : Coord3) : ContinuousAt A (0,w) := by
  by_cases hw : w = 0
  · subst w
    obtain ⟨ρ,hρ,_,hd,_,_,_,_⟩ := homogeneous_c11 hhom hC
    exact (hd (0,0) (mem_ball_self hρ)).continuousAt
  · exact (hC w hw).continuousAt

private theorem clm_tendsto_apply {ι D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}
    {M : ι → D →L[ℝ] F} {w : ι → D} {M₀ : D →L[ℝ] F} {w₀ : D}
    (hM : Tendsto M l (𝓝 M₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun i => M i (w i)) l (𝓝 (M₀ w₀)) := by
  have h : Continuous (fun q : (D →L[ℝ] F) × D => q.1 q.2) := by fun_prop
  exact h.continuousAt.tendsto.comp (hM.prodMk_nhds hw)

/-- Passing to the limit commutes with the signed touching test when both
limiting velocities are nonzero. No slope chart is used here. -/
theorem touchingPair_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) {σ : ℝ}
    {x U V : ι → Coord3} {U₀ V₀ : Coord3} (hx : Tendsto x l (𝓝 0))
    (hu : Tendsto U l (𝓝 U₀)) (hv : Tendsto V l (𝓝 V₀)) (hUn : U₀ ≠ 0) (hVn : V₀ ≠ 0)
    {N : ι → Coord3 →L[ℝ] ℝ} {N₀ : Coord3 →L[ℝ] ℝ} (hn : Tendsto N l (𝓝 N₀))
    (hTouch : ∀ᶠ i in l, TouchingPair (signedProfile A (x i) (N i) σ) (U i) (V i)) :
    TouchingPair (signedProfile A 0 N₀ σ) U₀ V₀ := by
  have hp {W : ι → Coord3} {w : Coord3} (hW : Tendsto W l (𝓝 w)) :
      Tendsto (fun i => signedProfile A (x i) (N i) σ (W i)) l
        (𝓝 (signedProfile A 0 N₀ σ w)) := by
    have h := (profile_at_base_continuous hhom hC w).tendsto.comp (hx.prodMk_nhds hW)
    exact (clm_tendsto_apply hn h).const_mul _
  have hd {W Z : ι → Coord3} {w z : Coord3}
      (hW : Tendsto W l (𝓝 w)) (hZ : Tendsto Z l (𝓝 z)) (hwn : w ≠ 0) :
      Tendsto (fun i => fderiv ℝ (signedProfile A (x i) (N i) σ) (W i) (Z i)) l
        (𝓝 (fderiv ℝ (signedProfile A 0 N₀ σ) w z)) := by
    have hc := hC w hwn
    have hW' := hx.prodMk_nhds hW
    have hD := (hc.fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto.comp hW'
    have hT : Tendsto (fun i => ((0 : Coord3),Z i)) l (𝓝 (0,z)) := tendsto_const_nhds.prodMk_nhds hZ
    rw [signedProfile_fderiv (hc.differentiableAt (by norm_num))]
    refine ((clm_tendsto_apply hn (clm_tendsto_apply hD hT)).const_mul (-σ/2)).congr' ?_
    filter_upwards [hW'.eventually (hc.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with i hi
    exact (signedProfile_fderiv (hi.differentiableAt (by norm_num))).symm
  have huv := hd hu hv hUn
  have hvu := hd hv hu hVn
  refine ⟨fun a b => ?_,?_⟩
  · have hA := hp ((hu.const_smul a).add (hv.const_smul b))
    have hB := (((hp hu).const_mul (a^2)).add (huv.const_mul (a*b))).add ((hp hv).const_mul (b^2))
    exact le_of_tendsto_of_tendsto hA hB (hTouch.mono fun _ h => h.majorant a b)
  · have H := huv.sub hvu
    have H0 : Tendsto (fun i => contactResidual (signedProfile A (x i) (N i) σ) (U i) (V i)) l
        (𝓝 0) := tendsto_const_nhds.congr' (hTouch.mono fun _ h => h.contact.symm)
    exact tendsto_nhds_unique H H0

/-- A local limit criterion gives one radius over any compact parameter set. -/
theorem eventually_on_compact_of_limit {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S O : Set X} (hS : IsCompact S) (hO : IsOpen O) {P : ℝ → X → Prop}
    (hlim : ∀ (r : ℕ → ℝ) (t : ℕ → X) (t₀ : X), Tendsto r atTop (𝓝 0) →
      (∀ n, 0 < r n) → (∀ n, t n ∈ S) → Tendsto t atTop (𝓝 t₀) → t₀ ∈ S →
      (∀ n, P (r n) (t n)) → t₀ ∈ O) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ S, P r t → t ∈ O := by
  classical
  by_contra h
  let B := {r : ℝ | 0 < r ∧ ∃ t ∈ S ∩ Oᶜ, P r t}
  have hB : ∃ᶠ r in 𝓝 (0 : ℝ), r ∈ B := by
    rw [Filter.Frequently]
    intro he
    apply h
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr hp
    intro t ht htP
    by_contra htO
    exact hr ⟨hp, t, ⟨ht,htO⟩, htP⟩
  obtain ⟨r,hrB,hrlim⟩ := mem_closure_iff_seq_limit.mp hB.mem_closure
  choose t ht hP using fun n => (hrB n).2
  obtain ⟨t₀,ht₀,φ,hφ,htlim⟩ := (hS.inter_right hO.isClosed_compl).tendsto_subseq ht
  exact ht₀.2 (hlim (r ∘ φ) (t ∘ φ) t₀ (hrlim.comp hφ.tendsto_atTop)
    (fun n => (hrB (φ n)).1) (fun n => (ht (φ n)).1) htlim ht₀.1 (fun n => hP (φ n)))

def apexTouch {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (a b c : Coord3) (σ r t : ℝ) : Prop :=
  let Y := scaledBase g a b (r,t)
  let U := scaledLog g (r,Y.1,c)
  TouchingPair (signedProfile A (r • Y.1) (volumeNormal Y.2 U) σ) U Y.2 ∧
    apexFootEquation g a b c σ (r,t) = 0

/-- For a separated flat apex, all possible signed contacts on the actual
base are confined to the prescribed interval at sufficiently small scale.
The interval may be arbitrarily small around the unique flat partner. -/
theorem eventually_apexTouch_mem_moving {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {aᵣ bᵣ cᵣ : ℝ → Coord3} {a b c : Coord3}
    (ha : Tendsto aᵣ (𝓝[>] 0) (𝓝 a)) (hb : Tendsto bᵣ (𝓝[>] 0) (𝓝 b))
    (hcᵣ : Tendsto cᵣ (𝓝[>] 0) (𝓝 c)) (hab : b ≠ a) (hc : ∀ t ∈ I, c ≠ a+t • (b-a))
    (σ : ℝ) {t₀ : ℝ} {O : Set ℝ} (hO : IsOpen O) (ht₀ : t₀ ∈ O)
    (hflat : ∀ t ∈ I, TouchingPair (flatProfile A a b c σ) (c-(a+t • (b-a))) (b-a) → t = t₀) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ I, apexTouch g (aᵣ r) (bᵣ r) (cᵣ r) σ r t → t ∈ O := by
  apply eventually_on_compact_of_limit isCompact_Icc hO
  intro r t T hr hrp ht htlim hT hP
  let Y := fun n => scaledBase g (aᵣ (r n)) (bᵣ (r n)) (r n,t n)
  let U := fun n => scaledLog g (r n,(Y n).1,cᵣ (r n))
  let W := b-a
  let X := a+T • W
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall hrp⟩
  have hrn : ∀ᶠ n in atTop, r n ≠ 0 := Eventually.of_forall fun n => (hrp n).ne'
  have hY : Tendsto Y atTop (𝓝 (X,W)) :=
    scaledBase_tendsto g hhom hC hr hrn (ha.comp hr') (hb.comp hr') htlim (Eventually.of_forall ht)
  have hU : Tendsto U atTop (𝓝 (c-X)) :=
    scaledLog_tendsto g hhom hC hr hrn hY.fst_nhds (hcᵣ.comp hr')
  have hNx : Continuous (fun q : Coord3 × Coord3 => volumeNormal q.1 q.2) := by
    unfold volumeNormal
    fun_prop
  have hN := hNx.continuousAt.tendsto.comp (hY.snd_nhds.prodMk_nhds hU)
  have hx : Tendsto (fun n => r n • (Y n).1) atTop (𝓝 0) := by
    simpa only [zero_smul] using hr.smul hY.fst_nhds
  have H := touchingPair_tendsto hhom hC hx hU hY.snd_nhds
    (sub_ne_zero.mpr (hc T hT)) (sub_ne_zero.mpr hab) hN (Eventually.of_forall fun n => (hP n).1)
  have hslide : volumeNormal W (c-X) = volumeNormal W (c-a) := by
    apply ContinuousLinearMap.ext
    intro q
    simp only [volumeNormal_apply,W,X,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hslide] at H
  exact (hflat T hT H) ▸ ht₀


theorem eventually_apexTouch_mem {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {a b c : Coord3} (hab : b ≠ a) (hc : ∀ t ∈ I, c ≠ a+t • (b-a))
    (σ : ℝ) {t₀ : ℝ} {O : Set ℝ} (hO : IsOpen O) (ht₀ : t₀ ∈ O)
    (hflat : ∀ t ∈ I, TouchingPair (flatProfile A a b c σ) (c-(a+t • (b-a))) (b-a) → t = t₀) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ I, apexTouch g a b c σ r t → t ∈ O :=
  eventually_apexTouch_mem_moving g hhom hC tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    hab hc σ hO ht₀ hflat

private theorem signedProfile_smul {A : Coord3 × Coord3 → Coord3}
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (x : Coord3) (N : Coord3 →L[ℝ] ℝ) (σ t : ℝ) (u : Coord3) :
    signedProfile A x N σ (t • u) = t^2*signedProfile A x N σ u := by
  simp only [signedProfile,hhom,map_smul,smul_eq_mul]
  ring

theorem signedResidual_subchord_zero {A : Coord3 × Coord3 → Coord3}
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (x U V : Coord3) (σ k : ℝ) (hk : k ≠ 0)
    (hU : DifferentiableAt ℝ A (x,U)) (hV : DifferentiableAt ℝ A (x,V))
    (h : contactResidual (signedProfile A x (volumeNormal V U) σ) U V = 0) :
    contactResidual (signedProfile A x (volumeNormal U (k • V)) σ) (k • V) U = 0 := by
  let P := signedProfile A x (volumeNormal V U) σ
  have hdiff (w : Coord3) (hw : DifferentiableAt ℝ A (x,w)) : DifferentiableAt ℝ P w := by
    have hf : DifferentiableAt ℝ (fun w : Coord3 => (x,w)) w :=
      (differentiableAt_const x).prodMk differentiableAt_id
    exact ((volumeNormal V U).differentiableAt.comp w (hw.comp w hf)).const_mul _
  have hrev := contactResidual_zero_at_reversed_foot
    (signedProfile_smul hhom x (volumeNormal V U) σ) (hdiff U hU) (hdiff V hV) hk one_ne_zero h
  rw [one_smul] at hrev
  have hN : volumeNormal U (k • V) = (-k) • volumeNormal V U := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [volumeNormal_apply,smul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hP : signedProfile A x (volumeNormal U (k • V)) σ = fun w => (-k) * P w := by
    funext w
    rw [hN]
    simp only [signedProfile,smul_apply,smul_eq_mul,P]
    ring
  have hs : DifferentiableAt ℝ P (k • V) := by
    have he : (fun v : Coord3 => (k^2) • P (k⁻¹ • v)) = P := by
      funext v
      have hps := signedProfile_smul hhom x (volumeNormal V U) σ k (k⁻¹ • v)
      change P (k • (k⁻¹ • v)) = k^2*P (k⁻¹ • v) at hps
      simpa [smul_smul,hk,smul_eq_mul] using hps.symm
    rw [← he]
    have hf : DifferentiableAt ℝ (fun v : Coord3 => k⁻¹ • v) (k • V) := differentiableAt_id.const_smul _
    have h₀ : DifferentiableAt ℝ P (k⁻¹ • (k • V)) := by simpa [smul_smul,hk] using hdiff V hV
    exact (h₀.comp (k • V) hf).const_smul _
  rw [hP,contactResidual,(hs.hasFDerivAt.const_mul (-k)).fderiv,
    ((hdiff U hU).hasFDerivAt.const_mul (-k)).fderiv]
  change (-k)*fderiv ℝ P (k • V) U - (-k)*fderiv ℝ P U (k • V) = 0
  have hEq : fderiv ℝ P (k • V) U = fderiv ℝ P U (k • V) := sub_eq_zero.mp hrev
  rw [hEq,sub_self]


open private fderiv_smul_of_homogeneous from SprayFiveArcDescent

theorem TouchingPair.rescale {P : Coord3 → ℝ} {u v : Coord3}
    (h : TouchingPair P u v)
    (hP : ∀ k w, P (k • w) = k^2*P w)
    (hu : DifferentiableAt ℝ P u) (hv : DifferentiableAt ℝ P v)
    {k j : ℝ} (hk : k ≠ 0) (hj : j ≠ 0) :
    TouchingPair P (k • u) (j • v) := by
  refine ⟨fun a b => ?_,?_⟩
  · have hM := h.majorant (a*k) (b*j)
    rw [← smul_smul,← smul_smul] at hM
    rw [hP,hP,fderiv_smul_of_homogeneous hP hk hu,smul_apply,map_smul,
      smul_eq_mul,smul_eq_mul]
    convert hM using 1
    ring
  · rw [contactResidual_rescale hP hu hv hk hj,h.contact,mul_zero]

theorem TouchingPair.mul {P : Coord3 → ℝ} {u v : Coord3}
    (h : TouchingPair P u v) (hu : DifferentiableAt ℝ P u) (hv : DifferentiableAt ℝ P v)
    {q : ℝ} (hq : 0 ≤ q) : TouchingPair (fun w => q*P w) u v := by
  have hu' := (hu.hasFDerivAt.const_mul q).fderiv
  have hv' := (hv.hasFDerivAt.const_mul q).fderiv
  refine ⟨fun a b => ?_,?_⟩
  · have hM := mul_le_mul_of_nonneg_left (h.majorant a b) hq
    rw [hu',smul_apply,smul_eq_mul]
    convert hM using 1
    ring
  · have hE := sub_eq_zero.mp h.contact
    rw [contactResidual,hu',hv',smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,hE,sub_self]

/-- Here the third coordinate of the determinant covector is the horizontal
minor. Every nonzero covector killing the two directions is proportional to it. -/
theorem normal_proportional {u v : Coord3} (N : Coord3 →L[ℝ] ℝ)
    (hU : N u = 0) (hV : N v = 0) (hN : N ≠ 0)
    (hdet : v 0*u 1-v 1*u 0 ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ N = k • volumeNormal v u := by
  let D := v 0*u 1-v 1*u 0
  let e : Coord3 := Pi.single 2 (1 : ℝ)
  have hDecomp (w : Coord3) : D • w =
      (u 1*w 0-u 0*w 1) • v + (v 0*w 1-v 1*w 0) • u + volumeNormal v u w • e := by
    funext i
    fin_cases i <;> simp [volumeNormal_apply,D,e,Pi.single_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul] <;> ring
  have hEq (w : Coord3) : D*N w = volumeNormal v u w*N e := by
    simpa [map_add,map_smul,smul_eq_mul,hU,hV] using congrArg N (hDecomp w)
  have hD : D ≠ 0 := hdet
  have hL : N = (N e/D) • volumeNormal v u := by
    apply ContinuousLinearMap.ext
    intro w
    rw [smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hD]
    linear_combination hEq w
  refine ⟨N e/D,fun he => hN ?_,hL⟩
  simpa [he] using hL

theorem touch_scaled_with_orientation {A : Coord3 × Coord3 → Coord3}
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    {x u v : Coord3} {r : ℝ} (hr : r ≠ 0) {N : Coord3 →L[ℝ] ℝ}
    (hU : N u = 0) (hV : N v = 0) (hN : N ≠ 0) (hdet : v 0*u 1-v 1*u 0 ≠ 0)
    (hDu : DifferentiableAt ℝ A (x,r • u)) (hDv : DifferentiableAt ℝ A (x,r • v))
    (hT : TouchingPair (signedProfile A x N 1) (r • u) (r • v)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ TouchingPair (signedProfile A x (volumeNormal v u) σ) u v := by
  let P := signedProfile A x N 1
  have hP (w : Coord3) (h : DifferentiableAt ℝ A (x,w)) : DifferentiableAt ℝ P w := by
    have H : DifferentiableAt ℝ (fun w : Coord3 => (x,w)) w :=
      (differentiableAt_const x).prodMk differentiableAt_id
    exact (N.differentiableAt.comp w (h.comp w H)).const_mul _
  have hPs (t : ℝ) (w : Coord3) : P (t • w) = t^2*P w := signedProfile_smul hhom x N 1 t w
  have hG := hT.rescale hPs (hP _ hDu) (hP _ hDv) (inv_ne_zero hr) (inv_ne_zero hr)
  simp only [smul_smul,inv_mul_cancel₀ hr,one_smul] at hG
  have hdiff (w : Coord3) (hw : DifferentiableAt ℝ P (r • w)) : DifferentiableAt ℝ P w := by
    have he : (fun w => (r^2)⁻¹ • P (r • w)) = P := by
      funext w
      rw [hPs,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hr),one_mul]
    have H : DifferentiableAt ℝ (fun w : Coord3 => r • w) w := differentiableAt_id.const_smul _
    rw [← he]
    exact (hw.comp w H).const_smul _
  obtain ⟨k,hkn,hk⟩ := normal_proportional N hU hV hN hdet
  by_cases hkp : 0 < k
  · refine ⟨1,Or.inl rfl,?_⟩
    have H := hG.mul (hdiff _ (hP _ hDu)) (hdiff _ (hP _ hDv)) (inv_nonneg.mpr hkp.le)
    have he : (fun w => k⁻¹*signedProfile A x N 1 w) = signedProfile A x (volumeNormal v u) 1 := by
      funext w
      simp only [signedProfile,hk,smul_apply,smul_eq_mul]
      field_simp
      ring
    rwa [he] at H
  · have hkn' : k < 0 := lt_of_le_of_ne (le_of_not_gt hkp) hkn
    refine ⟨-1,Or.inr rfl,?_⟩
    have H := hG.mul (hdiff _ (hP _ hDu)) (hdiff _ (hP _ hDv)) (inv_nonneg.mpr (neg_nonneg.mpr hkn'.le))
    have he : (fun w => (-k)⁻¹*signedProfile A x N 1 w) = signedProfile A x (volumeNormal v u) (-1) := by
      funext w
      simp only [signedProfile,hk,smul_apply,smul_eq_mul]
      field_simp
      try ring
    rwa [he] at H


def ChordClosed {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0) (Q : Set Coord3) : Prop :=
  ∀ ab : Coord3 × Coord3, ab.1 ∈ Q → ab.2 ∈ Q → ab ∈ g.segmentDomain ∧
    ∀ s ∈ I, g.segment ab s ∈ Q

def SupportedApex {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (Q : Set Coord3) (a b c : Coord3) (r t : ℝ) : Prop :=
  t ∈ Ioo 0 1 ∧ ∃ s ∈ Ioo 0 1, ∃ m : Coord3 →L[ℝ] ℝ, m ≠ 0 ∧
    ArcSupport Q (g.segment (r • c,g.segment (r • a,r • b) t) s) m

/-- Reversing a short selected chord changes its terminal velocity into the
logarithm at its other endpoint. -/
private theorem eventually_log_reverse {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v)) (hreg : LocalC11 A) :
    ∀ᶠ ab : Coord3 × Coord3 in 𝓝 (0,0), ab ∈ g.segmentDomain ∧
      (ab.2,ab.1) ∈ g.segmentDomain ∧
      pairLog g ab.2 ab.1 = -(g.path (g.endpointChart.symm ab) 1).2 := by
  obtain ⟨ρ,hρ,_,hd,_,_,hLipD,hLipF⟩ := hreg
  obtain ⟨_,hLip,_⟩ := phase_lipschitz_of_c11 hd hLipD hLipF
  have hA := short_geodesic_affine_data g hhom ⟨_,_,ball_mem_nhds _ hρ,hLip⟩
  have hInv₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hInv₀
  have hInv := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hNear := hInv.tendsto
  rw [hInv₀] at hNear
  have hDom := g.segmentDomain_open.mem_nhds g.segmentDomain_base
  have hswap : Tendsto (fun ab : Coord3 × Coord3 => (ab.2,ab.1)) (𝓝 (0,0)) (𝓝 (0,0)) :=
    continuous_swap.continuousAt
  filter_upwards [hDom,hswap.eventually hDom,hNear.eventually hA] with ab h₁ h₂ hAff
  have ht : (1 : ℝ) ∈ I := ⟨by norm_num,le_rfl⟩
  have H := (hAff.2 1 ht 0 zero_I).2.1 zero_I
  change g.path (g.endpointChart.symm (g.segment ab 1,g.segment ab 0)) 0 =
    affinePhase (g.path (g.endpointChart.symm ab)) 1 0 0 at H
  rw [g.segment_one h₁,g.segment_zero h₁,g.initial _ h₂.1.2] at H
  exact ⟨h₁,h₂,by simpa [affinePhase,pairLog] using congrArg Prod.snd H⟩

/-- All supported apex-to-base joins are in the union of the intervals of
the two selected partners. A single short endpoint chart works for every
chord-closed set containing the three scaled generators. -/
theorem supported_apex_feet_localize {A : Coord3 × Coord3 → Coord3}
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A)
    {a b c : Coord3} (hdet : (b-a) 0*(c-a) 1-(b-a) 1*(c-a) 0 ≠ 0)
    {t₁ t₂ : ℝ}
    (hflat₁ : ∀ t ∈ I, TouchingPair (flatProfile A a b c 1) (c-(a+t • (b-a))) (b-a) → t = t₁)
    (hflat₂ : ∀ t ∈ I, TouchingPair (flatProfile A a b c (-1)) (c-(a+t • (b-a))) (b-a) → t = t₂) :
    ∃ g : ShortExponential A 0, ∀ {O₁ O₂ : Set ℝ},
      IsOpen O₁ → t₁ ∈ O₁ → IsOpen O₂ → t₂ ∈ O₂ → ∀ Q : ℝ → Set Coord3,
      (∀ᶠ r : ℝ in 𝓝[>] 0, ChordClosed g (Q r) ∧ r • a ∈ Q r ∧ r • b ∈ Q r ∧ r • c ∈ Q r) →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, SupportedApex g (Q r) a b c r t →
        (t ∈ O₁ ∧ apexFootEquation g a b c 1 (r,t) = 0) ∨
        (t ∈ O₂ ∧ apexFootEquation g a b c (-1) (r,t) = 0) := by
  have hab : b ≠ a := by
    intro h
    simp [h] at hdet
  have hdet' (t : ℝ) : (b-a) 0*(c-(a+t • (b-a))) 1-(b-a) 1*(c-(a+t • (b-a))) 0 =
      (b-a) 0*(c-a) 1-(b-a) 1*(c-a) 0 := by
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hc (t : ℝ) (_ht : t ∈ I) : c ≠ a+t • (b-a) := by
    intro he
    have Hz : (b-a) 0*(c-(a+t • (b-a))) 1-(b-a) 1*(c-(a+t • (b-a))) 0 = 0 := by
      rw [he,sub_self]
      simp
    exact hdet ((hdet' t).symm.trans Hz)
  obtain ⟨R,hR,hAs⟩ := hsmooth
  have hC (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 A (0,v) :=
    (hAs 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hreg := homogeneous_c11 hhom hC
  obtain ⟨ρ,hρ,hdf⟩ := differentiableOn_position_cylinder hreg hhom
  obtain ⟨g,hg⟩ := reversible_spray_actual_join hhom hC
  obtain ⟨d,hd,hjoin⟩ := hg (1/2) (by norm_num)
  refine ⟨g,fun {O₁ O₂} hO₁ ht₁ hO₂ ht₂ Q hQ => ?_⟩
  let Cert (r t : ℝ) := ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ apexTouch g a b c σ r t
  have hgoal : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ I,
       SupportedApex g (Q r) a b c r t ∧ ¬ Cert r t → t ∈ (∅ : Set ℝ) := by
    apply eventually_on_compact_of_limit isCompact_Icc isOpen_empty
    intro r t T hr hrp ht htlim hT hbad
    have hP (n : ℕ) := (hbad n).1
    have hr' : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall hrp⟩
    let Y := fun n => scaledBase g a b (r n,t n)
    let U := fun n => scaledLog g (r n,(Y n).1,c)
    let W := b-a
    let X := a+T • W
    have hrn : ∀ᶠ n in atTop, r n ≠ 0 := Eventually.of_forall fun n => (hrp n).ne'
    have hY : Tendsto Y atTop (𝓝 (X,W)) :=
      scaledBase_tendsto g hhom hC hr hrn tendsto_const_nhds tendsto_const_nhds htlim (Eventually.of_forall ht)
    have hU : Tendsto U atTop (𝓝 (c-X)) :=
      scaledLog_tendsto g hhom hC hr hrn hY.fst_nhds tendsto_const_nhds
    have hMinor : Continuous (fun z : Coord3 × Coord3 => z.1 0*z.2 1-z.1 1*z.2 0) := by fun_prop
    have hMt := hMinor.continuousAt.tendsto.comp (hY.snd_nhds.prodMk_nhds hU)
    have hMn : ∀ᶠ n in atTop, (Y n).2 0*U n 1-(Y n).2 1*U n 0 ≠ 0 :=
      hMt.eventually (isOpen_ne.mem_nhds (by simpa only [W,X,hdet'] using hdet))
    have hx : Tendsto (fun n => r n • (Y n).1) atTop (𝓝 0) := by
      simpa only [zero_smul] using hr.smul hY.fst_nhds
    have hScale (w : Coord3) : Tendsto (fun n => r n • w) atTop (𝓝 0) := by
      simpa only [zero_smul] using hr.smul (tendsto_const_nhds (x := w))
    have ev {W : ℕ → Coord3} {d : ℝ} (h : Tendsto W atTop (𝓝 0)) (hd : 0 < d) :
        ∀ᶠ n in atTop, ‖W n‖ < d := by
      exact (h.eventually (ball_mem_nhds _ hd)).mono fun n hn => by simpa using hn
    have H : ∀ᶠ n in atTop, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ apexTouch g a b c σ (r n) (t n) := by
      filter_upwards [hr'.eventually hQ,hr'.eventually (scaledBase_actual g a b),
        (hScale c |>.prodMk_nhds hx).eventually (eventually_log_reverse g hhom hreg),hMn,
        ev (hScale a) hd,ev (hScale b) hd,ev (hScale c) hd,ev hx hd,ev hx hρ]
        with n hq hbase hrev hminor ha hb hc' hy hyρ
      let p := r n • c
      let b₁ := r n • a
      let b₂ := r n • b
      let y := g.segment (b₁,b₂) (t n)
      have hY' := hbase.2 (t n)
      change Y n = ((r n)⁻¹ • y,(r n)⁻¹ • (g.path (g.endpointChart.symm (b₁,b₂)) (t n)).2) at hY'
      have hrr := (hrp n).ne'
      have hyy : r n • (Y n).1 = y := by simp [hY',smul_smul,hrr]
      have hV : r n • (Y n).2 = (g.path (g.endpointChart.symm (b₁,b₂)) (t n)).2 := by
        simp [hY',smul_smul,hrr]
      have hU' : r n • U n = -(g.path (g.endpointChart.symm (p,y)) 1).2 := by
        have H := hrev.2.2
        simp only [p,← hyy] at H ⊢
        change r n • scaledLog g (r n,(Y n).1,c) = _
        simpa only [scaledLog,if_neg hrr,smul_smul,mul_inv_cancel₀ hrr,one_smul] using H
      rw [hyy] at hy hyρ
      have hym : y ∈ Q (r n) := (hq.1 (b₁,b₂) hq.2.1 hq.2.2.1).2 _ (ht n)
      obtain ⟨ht',s,hs,m,hm,hSupp⟩ := hP n
      obtain ⟨N,_,hclose,hNU,hNV,hM,hres⟩ := hjoin (Q (r n)) p y b₁ b₂ hc' hy ha hb
        hq.2.2.2 hym hq.2.1 hq.2.2.1 hq.1 (t n) ht' rfl s hs m hSupp
      have hN : N ≠ 0 := by
        intro he
        rw [he,zero_sub,norm_neg] at hclose
        linarith only [hclose,norm_pos_iff.mpr hm]
      simp only [← hU',← hV] at hNU hNV hM hres
      have hNU' : N (U n) = 0 := by
        rw [map_smul,smul_eq_mul] at hNU
        exact (mul_eq_zero.mp hNU).resolve_left hrr
      have hNV' : N ((Y n).2) = 0 := by
        rw [map_smul,smul_eq_mul] at hNV
        exact (mul_eq_zero.mp hNV).resolve_left hrr
      have hT' : TouchingPair (signedProfile A y N 1) (r n • U n) (r n • (Y n).2) := by
        have he : signedProfile A y N 1 = (fun w => N ((-1/2 : ℝ) • A (y,w))) := by
          funext w
          simp [signedProfile,map_smul,smul_eq_mul]
        rw [he]
        exact ⟨hM,hres⟩
      obtain ⟨σ,hσ,hT'⟩ := touch_scaled_with_orientation hhom hrr hNU' hNV' hN hminor
        (hdf _ _ hyρ) (hdf _ _ hyρ) hT'
      have hD (w : Coord3) : DifferentiableAt ℝ A (r n • (Y n).1,w) := by
        rw [hyy]
        exact hdf _ _ hyρ
      have hE := apexFootEquation_eq_residual g a b c σ (r n,t n) (hD (U n)) (hD ((Y n).2))
      change apexFootEquation g a b c σ (r n,t n) =
        contactResidual (signedProfile A (r n • (Y n).1) (volumeNormal (Y n).2 (U n)) σ)
          (U n) (Y n).2 at hE
      rw [hyy] at hE
      have hT'' : TouchingPair (signedProfile A (r n • (Y n).1) (volumeNormal (Y n).2 (U n)) σ)
          (U n) (Y n).2 := by rwa [hyy]
      exact ⟨σ,hσ,hT'',hE.trans hT'.contact⟩
    obtain ⟨n,hn⟩ := H.exists
    exact ((hbad n).2 hn).elim
  filter_upwards [hgoal,eventually_apexTouch_mem g hhom hC hab hc 1 hO₁ ht₁ hflat₁,
    eventually_apexTouch_mem g hhom hC hab hc (-1) hO₂ ht₂ hflat₂] with r hr h₁ h₂ t hP
  have ht : t ∈ I := Ioo_subset_Icc_self hP.1
  obtain ⟨σ,hs,hsup⟩ : Cert r t := by
    by_contra hb
    exact (hr t ht ⟨hP,hb⟩).elim
  rcases hs with rfl | rfl
  · exact Or.inl ⟨h₁ t ht hsup,hsup.2⟩
  · exact Or.inr ⟨h₂ t ht hsup,hsup.2⟩

/-- Reinterpret the original base vertex as the apex and the candidate
segment as the base of the reversed equation. -/
def reversedFootEquation {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (foot : ℝ → Coord3) (c d : Coord3) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  apexFootEquation g (foot p.1) c d σ p

/-- At the actual moving foot the reversed equation vanishes exactly.
The logarithm to either old base vertex is the older tangent times the
signed difference of the affine parameters. -/
theorem eventually_reversedFoot_zero {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    (a b c : Coord3) (σ : ℝ) {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 t₀))
    (hroot : ∀ᶠ r : ℝ in 𝓝[>] 0, f r ∈ Ioo 0 1 ∧ apexFootEquation g a b c σ (r,f r) = 0)
    {j : ℝ} (hj : j = 0 ∨ j = 1) :
    let foot := fun r : ℝ => (scaledBase g a b (r,f r)).1
    let d := a+j • (b-a)
    ∀ᶠ r : ℝ in 𝓝[>] 0, reversedFootEquation g foot c d σ (r,0) = 0 := by
  let foot := fun r : ℝ => (scaledBase g a b (r,f r)).1
  let d := a+j • (b-a)
  have hjI : j ∈ I := by rcases hj with rfl | rfl <;> norm_num [I]
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrn : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≠ 0 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono fun _ h => h.ne'
  have hroot' : ∀ᶠ r in 𝓝[>] 0, f r ∈ I := hroot.mono fun _ h => Ioo_subset_Icc_self h.1
  have hY := scaledBase_tendsto g hhom hC hr hrn
    (a := fun _ => a) (b := fun _ => b) tendsto_const_nhds tendsto_const_nhds hf hroot'
  have hp : Tendsto (fun r => r • foot r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using hr.smul hY.fst_nhds
  have hdom : ∀ᶠ r : ℝ in 𝓝[>] 0, (r • foot r,r • c) ∈ g.segmentDomain := by
    have hc : Tendsto (fun r : ℝ => r • c) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_smul] using hr.smul (tendsto_const_nhds (x := c))
    exact (hp.prodMk_nhds hc).eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  have hreg := homogeneous_c11 hhom hC
  obtain ⟨ρ,hρ,hdiff⟩ := differentiableOn_position_cylinder hreg hhom
  filter_upwards [hrn,hroot,hdom,scaledBase_actual g a b,
    eventually_scaledLog_subarc g a b hhom hreg,hp.eventually (ball_mem_nhds _ hρ)]
    with r hn hf' hdom' hab hsub hpos
  let Y := scaledBase g a b (r,f r)
  let U := scaledLog g (r,foot r,c)
  let V := Y.2
  let x := r • foot r
  have hpos' : ‖x‖ < ρ := by simpa [x] using hpos
  have hj' : (scaledBase g a b (r,j)).1 = d := by
    rcases hj with rfl | rfl
    · simp [d,scaledBase_start g a b hn hab.1]
    · simp [d,scaledBase_end_position g a b hn hab.1,add_comm a]
  have hL := hsub (f r) (Ioo_subset_Icc_self hf'.1) j hjI
  rw [hj'] at hL
  change scaledLog g (r,foot r,d) = (j-f r) • V at hL
  have hStart : scaledBase g (foot r) c (r,0) = (foot r,U) :=
    scaledBase_start g _ _ hn hdom'
  have hJ : j-f r ≠ 0 := by
    rcases hj with rfl | rfl
    · exact sub_ne_zero.mpr hf'.1.1.ne
    · exact sub_ne_zero.mpr hf'.1.2.ne'
  have htest := apexFootEquation_eq_residual g a b c σ (r,f r)
    (hdiff x U hpos') (hdiff x V hpos')
  change apexFootEquation g a b c σ (r,f r) =
    contactResidual (signedProfile A x (volumeNormal V U) σ) U V at htest
  have hZ : contactResidual (signedProfile A x (volumeNormal V U) σ) U V = 0 := by
    rw [← htest]
    exact hf'.2
  have hRe := signedResidual_subchord_zero hhom x U V σ (j-f r) hJ
    (hdiff x U hpos') (hdiff x V hpos') hZ
  have hA₁ : DifferentiableAt ℝ A (r • (scaledBase g (foot r) c (r,0)).1,
      scaledLog g (r,(scaledBase g (foot r) c (r,0)).1,d)) := by
    rw [hStart,hL]
    exact hdiff x _ hpos'
  have hA₂ : DifferentiableAt ℝ A (r • (scaledBase g (foot r) c (r,0)).1,
      (scaledBase g (foot r) c (r,0)).2) := by
    rw [hStart]
    exact hdiff x U hpos'
  have H := apexFootEquation_eq_residual g (foot r) c d σ (r,0) hA₁ hA₂
  dsimp only at H
  rw [hStart,hL] at H
  exact H.trans hRe


/-- The contact equation read from a position and tangent, with the
other end of the tested join held fixed. -/
def stateContactResidual {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (d : Coord3) (σ : ℝ) (z : ScaledPhase Coord3) : ℝ :=
  let u := scaledLog g (z.1,z.2.1,d)
  (-σ/2)*volumeNormal z.2.2 u
    (fderiv ℝ A (z.1 • z.2.1,u) (0,z.2.2)-fderiv ℝ A (z.1 • z.2.1,z.2.2) (0,u))

theorem stateContactResidual_smooth {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) {x v d : Coord3} (hd : d ≠ x) (hv : v ≠ 0) (σ : ℝ) :
    ContDiffAt ℝ ∞ (stateContactResidual g d σ) (0,x,v) := by
  let p : ScaledPhase Coord3 := (0,x,v)
  let L (z : ScaledPhase Coord3) : ScaledPhase Coord3 := (z.1,z.2.1,d)
  let U := fun z => scaledLog g (L z)
  let V := fun z : ScaledPhase Coord3 => z.2.2
  let Xu := fun z : ScaledPhase Coord3 => (z.1 • z.2.1,U z)
  let Xv := fun z : ScaledPhase Coord3 => (z.1 • z.2.1,V z)
  let Z := fun z : ScaledPhase Coord3 => fderiv ℝ A (Xu z) (0,V z)-fderiv ℝ A (Xv z) (0,U z)
  have hu : ContDiffAt ℝ ∞ U p :=
    (show ContDiffAt ℝ ∞ (scaledLog g) (L p) from scaledLog_smooth g hhom hsmooth x d hd).comp p
      (by unfold L; fun_prop)
  have hv' : ContDiffAt ℝ ∞ V p := by unfold V; fun_prop
  have hXu : ContDiffAt ℝ ∞ Xu p := by unfold Xu; fun_prop
  have hXv : ContDiffAt ℝ ∞ Xv p := by unfold Xv; fun_prop
  obtain ⟨R,hR,hsm⟩ := hsmooth
  have hAu : ContDiffAt ℝ ∞ A (Xu p) := by
    simpa [Xu,p,U,L] using hsm 0 _ (by simpa using hR) (sub_ne_zero.mpr hd)
  have hAv : ContDiffAt ℝ ∞ A (Xv p) := by simpa [Xv,p,V] using hsm 0 v (by simpa using hR) hv
  have hDu := (hAu.fderiv_right (m := ∞) (by simp)).comp p hXu
  have hDv := (hAv.fderiv_right (m := ∞) (by simp)).comp p hXv
  have hZ : ContDiffAt ℝ ∞ Z p :=
    (hDu.clm_apply (contDiffAt_const.prodMk hv')).sub (hDv.clm_apply (contDiffAt_const.prodMk hu))
  have hcoord {f : ScaledPhase Coord3 → Coord3} (hf : ContDiffAt ℝ ∞ f p) (i : Fin 3) :
      ContDiffAt ℝ ∞ (fun z => f z i) p :=
    (proj i : Coord3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hf
  change ContDiffAt ℝ ∞ (fun z => (-σ/2)*volumeNormal (V z) (U z) (Z z)) p
  simp only [volumeNormal_apply]
  exact contDiffAt_const.mul
    (((((hcoord hv' 1).mul (hcoord hu 2)).sub ((hcoord hv' 2).mul (hcoord hu 1))).mul (hcoord hZ 0)).add
      ((((hcoord hv' 2).mul (hcoord hu 0)).sub ((hcoord hv' 0).mul (hcoord hu 2))).mul (hcoord hZ 1)) |>.add
      ((((hcoord hv' 0).mul (hcoord hu 1)).sub ((hcoord hv' 1).mul (hcoord hu 0))).mul (hcoord hZ 2)))

open private scaledPath_follows from SprayScaledEndpoints

set_option maxHeartbeats 1000000 in
/-- A nonzero derivative at the flat reversed foot gives uniqueness on one
fixed positive parameter interval. The proof differentiates along the
one-sided actual chord at the moving foot. -/
theorem eventually_reversedFoot_unique_actual {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A)
    {foot : ℝ → Coord3} {x : Coord3} (hfoot : Tendsto foot (𝓝[>] 0) (𝓝 x))
    {c d : Coord3} (hc : c ≠ x) (hd : d ≠ x) {σ : ℝ}
    (htrans : fderiv ℝ (stateContactResidual g d σ) (0,x,c-x) (0,c-x,0) ≠ 0)
    (hzero : ∀ᶠ r : ℝ in 𝓝[>] 0, reversedFootEquation g foot c d σ (r,0) = 0) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ t ∈ Icc (0 : ℝ) δ, reversedFootEquation g foot c d σ (r,t) = 0 → t = 0 := by
  let Φ := stateContactResidual g d σ
  let z₀ : ScaledPhase Coord3 := (0,x,c-x)
  have hΦ := stateContactResidual_smooth g hhom hsmooth hd (sub_ne_zero.mpr hc) σ
  have hΦ₂ : ContDiffAt ℝ 2 Φ z₀ := hΦ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hDF := (hΦ₂.fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨R,hR,hAs⟩ := hsmooth
  have hC (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 A (0,v) :=
    (hAs 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcA : ContinuousAt A (0,c-x) := (hC _ (sub_ne_zero.mpr hc)).continuousAt
  have hfield : ContinuousAt (scaledField A) z₀ := by
    have hs : ContinuousAt (fun z : ScaledPhase Coord3 => (z.1 • z.2.1,z.2.2)) z₀ := by fun_prop
    have hAt : Tendsto A (𝓝 (0,c-x)) (𝓝 (A (0,c-x))) := hcA
    have hS : Tendsto (fun z : ScaledPhase Coord3 => (z.1 • z.2.1,z.2.2))
        (𝓝 z₀) (𝓝 (0,c-x)) := by simpa [z₀] using hs.tendsto
    have hA : ContinuousAt (fun z : ScaledPhase Coord3 => A (z.1 • z.2.1,z.2.2)) z₀ := by
      change Tendsto (fun z : ScaledPhase Coord3 => A (z.1 • z.2.1,z.2.2)) (𝓝 z₀)
        (𝓝 (A (z₀.1 • z₀.2.1,z₀.2.2)))
      simpa only [Function.comp_def,z₀,zero_smul] using hAt.comp hS
    unfold scaledField
    exact continuousAt_const.prodMk (continuous_snd.snd.continuousAt.prodMk (continuous_fst.continuousAt.smul hA))
  have hD : ContinuousAt (fun z => fderiv ℝ Φ z (scaledField A z)) z₀ :=
    clm_tendsto_apply hDF hfield
  have hD₀ : fderiv ℝ Φ z₀ (scaledField A z₀) ≠ 0 := by simpa [Φ,z₀,scaledField] using htrans
  have hNear : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 Φ z ∧ fderiv ℝ Φ z (scaledField A z) ≠ 0 :=
    (hΦ₂.eventually (by decide)).and (hD.eventually (isOpen_ne.mem_nhds hD₀))
  let F := (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[I] (0 : ℝ))
  have hr : Tendsto (fun p : ℝ × ℝ => p.1) F (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have htn : Tendsto (fun p : ℝ × ℝ => p.2) F (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ p : ℝ × ℝ in F, 0 < p.1 :=
    tendsto_fst.eventually (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)
  have htI : ∀ᶠ p : ℝ × ℝ in F, p.2 ∈ I := tendsto_snd.eventually self_mem_nhdsWithin
  have hS : Tendsto (fun p : ℝ × ℝ => scaledBase g (foot p.1) c p) F (𝓝 (x,c-x)) := by
    have H := scaledBase_tendsto g hhom hC hr (hpos.mono fun _ h => h.ne')
      (hfoot.comp tendsto_fst) (tendsto_const_nhds (x := c)) htn htI
    simpa using H
  have hSP := hr.prodMk_nhds hS
  obtain ⟨B,hB,C,hC',hBC⟩ := Filter.mem_prod_iff.mp (hSP.eventually hNear)
  obtain ⟨e,he,heC⟩ := Metric.mem_nhdsWithin_iff.mp hC'
  let δ := min (e/2) 1
  have hδ : 0 < δ := lt_min (half_pos he) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδe : δ < e := (min_le_left _ _).trans_lt (half_lt_self he)
  have hT {t : ℝ} (ht : t ∈ Icc 0 δ) : t ∈ I := ⟨ht.1,ht.2.trans hδ₁⟩
  have hL := scaledLog_tendsto g hhom hC
    (r := fun r : ℝ => r) (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ≠ 0 from
      (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono fun _ h => h.ne')
    hfoot (tendsto_const_nhds (x := c))
  let ζ (r : ℝ) : ScaledPhase Coord3 := (r,foot r,scaledLog g (r,foot r,c))
  have hζ : Tendsto (fun r => physical (ζ r)) (𝓝[>] 0) (𝓝 (0,0)) := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [physical,ζ,zero_smul] using (ht.smul hfoot).prodMk_nhds (ht.smul hL)
  refine ⟨δ,hδ,hδ₁,?_⟩
  filter_upwards [hB,hζ.eventually (g.source_open.mem_nhds g.rest_mem),hzero] with r hr hz hzero'
  have hDer (t : ℝ) (ht : t ∈ Icc 0 δ) :
      HasDerivWithinAt (fun t => reversedFootEquation g foot c d σ (r,t))
        (fderiv ℝ Φ (scaledPath g (ζ r) t) (scaledField A (scaledPath g (ζ r) t))) (Icc 0 δ) t ∧
      fderiv ℝ Φ (scaledPath g (ζ r) t) (scaledField A (scaledPath g (ζ r) t)) ≠ 0 := by
    have hcs : t ∈ C := heC ⟨by
      simpa [mem_ball,Real.dist_eq,abs_of_nonneg ht.1] using ht.2.trans_lt hδe,hT ht⟩
    have hBC' := hBC (show (r,t) ∈ B ×ˢ C from ⟨hr,hcs⟩)
    have hp : (r,scaledBase g (foot r) c (r,t)) = scaledPath g (ζ r) t := by
      dsimp [scaledBase,ζ]
      by_cases h : r = 0 <;> simp [scaledPath,h]
    change ContDiffAt ℝ 2 Φ (r,scaledBase g (foot r) c (r,t)) ∧
      fderiv ℝ Φ (r,scaledBase g (foot r) c (r,t)) (scaledField A (r,scaledBase g (foot r) c (r,t))) ≠ 0 at hBC'
    rw [hp] at hBC'
    refine ⟨?_,hBC'.2⟩
    have he (s : ℝ) : (r,scaledBase g (foot r) c (r,s)) = scaledPath g (ζ r) s := by
      dsimp [scaledBase,ζ]
      by_cases h : r = 0 <;> simp [scaledPath,h]
    have heq : (fun t => reversedFootEquation g foot c d σ (r,t)) =
        (fun t => Φ (scaledPath g (ζ r) t)) := by
      funext s
      change Φ (r,scaledBase g (foot r) c (r,s)) = Φ (scaledPath g (ζ r) s)
      rw [he]
    rw [heq]
    have hh := (hBC'.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t
      (scaledPath_follows g hhom hz (hT ht))
    exact hh.mono (Icc_subset_Icc le_rfl hδ₁)
  intro t ht hz'
  have Z := unique_zero_on_interval
    (fun t ht => (hDer t ht).1.continuousWithinAt)
    (fun t ht => (hDer t (Ioo_subset_Icc_self ht)).1.hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self))
    (fun t ht => (hDer t (Ioo_subset_Icc_self ht)).2)
    ht ⟨le_rfl,hδ.le⟩ hz' hzero'
  exact Z


open private contactResidual_sub_quadratic from SprayScaledEndpoints in
/-- The flat transverse Hessian gives the actual reversed directional
derivative used in the one-sided uniqueness test. -/
theorem reversed_state_derivative_nonzero {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) {x v d : Coord3} (hd : d ≠ x) (hv : v ≠ 0) {σ : ℝ}
    (hflat : SimpleFlatFoot (flatProfile A x (x+v) d σ) (d-x) v) :
    fderiv ℝ (stateContactResidual g d σ) (0,x,v) (0,v,0) ≠ 0 := by
  let P := flatProfile A x (x+v) d σ
  let U (s : ℝ) := d-(x+s • v)
  have hbase : x+v-x = v := by abel
  obtain ⟨R,hR,hAs⟩ := hsmooth
  have hA {w : Coord3} (hw : w ≠ 0) : DifferentiableAt ℝ A (0,w) :=
    (hAs 0 w (by simpa using hR) hw).differentiableAt (by simp)
  have hdP {w : Coord3} (hw : w ≠ 0) : DifferentiableAt ℝ P w := by
    have H := (hA hw).comp w (inr ℝ Coord3 Coord3).differentiableAt
    exact ((volumeNormal (x+v-x) (d-x)).differentiableAt.comp w H).const_mul _
  obtain ⟨B,H,hB,hBV,hH,hHne⟩ := hflat.transverse
  let Q := fun w => P w-B w w
  have hDerivative := flat_foot_residual_derivative hH hBV
  have hHQ : HasDerivAt (fun s : ℝ => contactResidual Q (U s) v) (-(H v v)) 0 := by
    convert hDerivative using 1
    funext s
    change contactResidual Q (d-(x+s • v)) v = contactResidual Q (d-x-s • v) v
    rw [sub_sub]
  have hu : ∀ᶠ s in 𝓝 (0 : ℝ), U s ≠ 0 := by
    have h : Continuous U := by unfold U; fun_prop
    exact h.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa [U] using sub_ne_zero.mpr hd))
  have hEq : (fun s => stateContactResidual g d σ (0,x+s • v,v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => contactResidual Q (U s) v) := by
    filter_upwards [hu] with s hs
    have hzero := apexFootEquation_zero g x (x+v) d σ s
      (show DifferentiableAt ℝ A (0,d-(x+s • (x+v-x))) by simpa [hbase,U] using hA hs)
      (show DifferentiableAt ℝ A (0,x+v-x) by simpa [hbase] using hA hv)
    have he : stateContactResidual g d σ (0,x+s • v,v) = apexFootEquation g x (x+v) d σ (0,s) := by
      simp [stateContactResidual,apexFootEquation,hbase]
    rw [he,hzero]
    simpa only [P,U,hbase] using
      (contactResidual_sub_quadratic B hB (hdP hs) (hdP hv)).symm
  have hS := stateContactResidual_smooth g hhom ⟨R,hR,hAs⟩ hd hv σ
  let path (s : ℝ) : ScaledPhase Coord3 := (0,x+s • v,v)
  have hPath : HasDerivAt path (0,v,0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa [path] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (h.prodMk (hasDerivAt_const (0 : ℝ) v))
  have hD : HasDerivAt (fun s => stateContactResidual g d σ (path s))
      (fderiv ℝ (stateContactResidual g d σ) (0,x,v) (0,v,0)) 0 := by
    have H₀ : DifferentiableAt ℝ (stateContactResidual g d σ) (path 0) := by
      simpa [path] using hS.differentiableAt (by simp)
    simpa [path] using H₀.hasFDerivAt.comp_hasDerivAt 0 hPath
  have he := hD.unique (hHQ.congr_of_eventuallyEq hEq)
  rwa [he,neg_ne_zero]

/-- The actual reversed test at a selected moving foot excludes every
additional root in a fixed one-sided interval, for either old base vertex. -/
theorem eventually_reversedFoot_at_selected_root {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) (a b c : Coord3) (σ : ℝ)
    {f : ℝ → ℝ} {t₀ : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 t₀))
    (hroot : ∀ᶠ r : ℝ in 𝓝[>] 0, f r ∈ Ioo 0 1 ∧ apexFootEquation g a b c σ (r,f r) = 0)
    {j : ℝ} (hj : j = 0 ∨ j = 1)
    (hc : c ≠ a+t₀ • (b-a)) (hd : a+j • (b-a) ≠ a+t₀ • (b-a))
    (hflat : SimpleFlatFoot (flatProfile A (a+t₀ • (b-a)) c (a+j • (b-a)) σ)
      ((a+j • (b-a))-(a+t₀ • (b-a))) (c-(a+t₀ • (b-a)))) :
    let foot := fun r : ℝ => (scaledBase g a b (r,f r)).1
    let d := a+j • (b-a)
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ t ∈ Icc (0 : ℝ) δ, reversedFootEquation g foot c d σ (r,t) = 0 → t = 0 := by
  let x := a+t₀ • (b-a)
  let d := a+j • (b-a)
  obtain ⟨R,hR,hAs⟩ := hsmooth
  have hC (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 A (0,v) :=
    (hAs 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrn : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≠ 0 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono fun _ h => h.ne'
  have hY := scaledBase_tendsto g hhom hC hr hrn
    (a := fun _ => a) (b := fun _ => b) tendsto_const_nhds tendsto_const_nhds hf
    (hroot.mono fun _ h => Ioo_subset_Icc_self h.1)
  have hs : SmoothOffRest A := ⟨R,hR,hAs⟩
  have hmid : x+(c-x) = c := by abel
  have htrans := reversed_state_derivative_nonzero g hhom hs hd (sub_ne_zero.mpr hc)
    (by rwa [hmid])
  exact eventually_reversedFoot_unique_actual g hhom hs hY.fst_nhds hc hd htrans
    (eventually_reversedFoot_zero g hhom hC a b c σ hf hroot hj)


theorem apexFootEquation_zero_change_sign {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0) (a b c : Coord3) {σ : ℝ} (hσ : σ ≠ 0)
    (τ : ℝ) (p : ℝ × ℝ) (h : apexFootEquation g a b c σ p = 0) :
    apexFootEquation g a b c τ p = 0 := by
  have H : apexFootEquation g a b c τ p = (τ/σ)*apexFootEquation g a b c σ p := by
    simp only [apexFootEquation]
    field_simp
    ring
  rw [H,h,mul_zero]

/-- Apply the compact signed-partner rule to the whole reversed arc,
then use exact-zero uniqueness near the common foot. -/
theorem eventually_reversedFoot_excludes_signed_contacts {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) (a b c : Coord3) (σ τ : ℝ) (hσ : σ ≠ 0)
    {f : ℝ → ℝ} {t₀ : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 t₀))
    (hroot : ∀ᶠ r : ℝ in 𝓝[>] 0, f r ∈ Ioo 0 1 ∧ apexFootEquation g a b c σ (r,f r) = 0)
    {j : ℝ} (hj : j = 0 ∨ j = 1) :
    let x := a+t₀ • (b-a)
    let d := a+j • (b-a)
    let foot := fun r : ℝ => (scaledBase g a b (r,f r)).1
    c ≠ x → (∀ t ∈ I, d ≠ x+t • (c-x)) →
    SimpleFlatFoot (flatProfile A x c d τ) (d-x) (c-x) →
    (∀ t ∈ I, TouchingPair (flatProfile A x c d τ) (d-(x+t • (c-x))) (c-x) → t = 0) →
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ I, apexTouch g (foot r) c d τ r t → t = 0 := by
  intro x d foot hc hd hsimple hflat
  have hd₀ : d ≠ x := by simpa only [zero_smul,add_zero] using hd 0 zero_I
  obtain ⟨δ,hδ,_,hunique⟩ :=
    eventually_reversedFoot_at_selected_root g hhom hsmooth a b c τ hf
      (hroot.mono fun r h => ⟨h.1,apexFootEquation_zero_change_sign g a b c hσ τ (r,f r) h.2⟩)
      hj hc hd₀ hsimple
  have hC (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 A (0,v) := by
    obtain ⟨R,hR,hsm⟩ := hsmooth
    exact (hsm 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrn : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≠ 0 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono fun _ h => h.ne'
  have hY := scaledBase_tendsto g hhom hC hr hrn
    (a := fun _ => a) (b := fun _ => b) tendsto_const_nhds tendsto_const_nhds hf
    (hroot.mono fun _ h => Ioo_subset_Icc_self h.1)
  have hfoot : Tendsto foot (𝓝[>] 0) (𝓝 x) := hY.fst_nhds
  have hloc := eventually_apexTouch_mem_moving g hhom hC hfoot tendsto_const_nhds tendsto_const_nhds
    hc hd τ isOpen_Iio (show (0 : ℝ) ∈ Iio δ from hδ) hflat
  filter_upwards [hloc,hunique] with r hr hu t ht hT
  exact hu t ⟨ht.1,(hr t ht hT).le⟩ hT.2


/-- Select the unique local root as a branch tending to its flat foot. -/
private theorem select_simple_root_branch {F : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hF : ContDiffAt ℝ 1 F (0,t₀)) (hz : F (0,t₀) = 0)
    (hD : fderiv ℝ F (0,t₀) (0,1) ≠ 0)
    {S : Set ℝ} (hS : S ∈ 𝓝 t₀) :
    ∃ l u : ℝ, t₀ ∈ Ioo l u ∧ Ioo l u ⊆ S ∧ ∃ f : ℝ → ℝ,
      Tendsto f (𝓝[>] 0) (𝓝 t₀) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, f r ∈ Ioo l u ∧ F (r,f r) = 0 ∧
        ∀ t ∈ Ioo l u, F (r,t) = 0 → t = f r := by
  classical
  obtain ⟨l,u,hl,hu,hsub,hr⟩ := simple_root_persists_of_ne hF hz hD hS
  let P (r t : ℝ) := t ∈ Ioo l u ∧ F (r,t) = 0
  let f (r : ℝ) := if h : ∃ t, P r t then Classical.choose h else t₀
  have hroot : ∀ᶠ r : ℝ in 𝓝[>] 0, P r (f r) ∧ ∀ t, P r t → t = f r := by
    filter_upwards [hr.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with r h
    change ∃! t, P r t at h
    obtain ⟨t,ht,hu'⟩ := h
    have he : ∃ t, P r t := ⟨t,ht⟩
    have hf := Classical.choose_spec he
    rw [show f r = Classical.choose he by simp [f,he]]
    exact ⟨hf,fun s hs => (hu' s hs).trans (hu' _ hf).symm⟩
  refine ⟨l,u,⟨hl,hu⟩,Ioo_subset_Icc_self.trans hsub,f,?_,?_⟩
  · apply _root_.tendsto_nhds.mpr
    intro U hU hU₀
    have hn := inter_mem (hU.mem_nhds hU₀) (isOpen_Ioo.mem_nhds (show t₀ ∈ Ioo l u from ⟨hl,hu⟩))
    obtain ⟨l',u',_,_,hsub',hr'⟩ := simple_root_persists_of_ne hF hz hD hn
    filter_upwards [hroot,hr'.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with r hr hr'
    obtain ⟨s,hs,_⟩ := hr'
    obtain ⟨hU',hint⟩ := hsub' (Ioo_subset_Icc_self hs.1)
    change f r ∈ U
    rwa [← hr.2 s ⟨hint,hs.2⟩]
  · exact hroot.mono fun r h => ⟨h.1.1,h.1.2,fun t ht hz => h.2 t ⟨ht,hz⟩⟩

open private apexFootEquation_simple from SprayScaledEndpoints in
/-- The two simple flat feet give two convergent actual roots. Every
supported apex-to-base join meets the base at one of those roots. -/
theorem supported_apex_feet_eq_selected {A : Coord3 × Coord3 → Coord3}
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A) {a b c : Coord3}
    (hdet : (b-a) 0*(c-a) 1-(b-a) 1*(c-a) 0 ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (0 : ℝ) 1) (ht : t₁ ≠ t₂)
    (hc₁ : c ≠ a+t₁ • (b-a)) (hc₂ : c ≠ a+t₂ • (b-a))
    (hs₁ : SimpleFlatFoot (flatProfile A a b c 1) (c-(a+t₁ • (b-a))) (b-a))
    (hs₂ : SimpleFlatFoot (flatProfile A a b c (-1)) (c-(a+t₂ • (b-a))) (b-a))
    (hp₁ : ∀ t ∈ I, TouchingPair (flatProfile A a b c 1) (c-(a+t • (b-a))) (b-a) → t = t₁)
    (hp₂ : ∀ t ∈ I, TouchingPair (flatProfile A a b c (-1)) (c-(a+t • (b-a))) (b-a) → t = t₂) :
    ∃ (g : ShortExponential A 0) (f₁ f₂ : ℝ → ℝ),
      Tendsto f₁ (𝓝[>] 0) (𝓝 t₁) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 t₂) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 ∧ f₁ r ≠ f₂ r ∧
        apexFootEquation g a b c 1 (r,f₁ r) = 0 ∧ apexFootEquation g a b c (-1) (r,f₂ r) = 0) ∧
      ∀ Q : ℝ → Set Coord3,
        (∀ᶠ r : ℝ in 𝓝[>] 0, ChordClosed g (Q r) ∧ r • a ∈ Q r ∧ r • b ∈ Q r ∧ r • c ∈ Q r) →
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, SupportedApex g (Q r) a b c r t → t = f₁ r ∨ t = f₂ r := by
  obtain ⟨g,hg⟩ := supported_apex_feet_localize hhom hsmooth hdet hp₁ hp₂
  have hab : b ≠ a := by intro he; simp [he] at hdet
  obtain ⟨V,W,hV,hW,hDis⟩ := t2_separation_nhds ht
  obtain ⟨h0₁,hd₁⟩ := apexFootEquation_simple g hhom hsmooth a b c 1 hab ht₁ hc₁ hs₁
  obtain ⟨h0₂,hd₂⟩ := apexFootEquation_simple g hhom hsmooth a b c (-1) hab ht₂ hc₂ hs₂
  have hC₁ := (apexFootEquation_smooth g hhom hsmooth a b c 1 hab ht₁ hc₁).of_le
    (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hC₂ := (apexFootEquation_smooth g hhom hsmooth a b c (-1) hab ht₂ hc₂).of_le
    (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨l₁,u₁,hi₁,hsub₁,f₁,hf₁,hroot₁⟩ := select_simple_root_branch hC₁ h0₁ hd₁
    (inter_mem hV (isOpen_Ioo.mem_nhds ht₁))
  obtain ⟨l₂,u₂,hi₂,hsub₂,f₂,hf₂,hroot₂⟩ := select_simple_root_branch hC₂ h0₂ hd₂
    (inter_mem hW (isOpen_Ioo.mem_nhds ht₂))
  refine ⟨g,f₁,f₂,hf₁,hf₂,?_,fun Q hQ => ?_⟩
  · filter_upwards [hroot₁,hroot₂] with r h₁ h₂
    refine ⟨(hsub₁ h₁.1).2,(hsub₂ h₂.1).2,?_,h₁.2.1,h₂.2.1⟩
    intro he
    exact Set.disjoint_left.mp hDis (hsub₁ h₁.1).1 (he.symm ▸ (hsub₂ h₂.1).1)
  · filter_upwards [hroot₁,hroot₂,hg isOpen_Ioo hi₁ isOpen_Ioo hi₂ Q hQ] with r h₁ h₂ hg'
    intro t hT
    exact (hg' t hT).imp (fun h => h₁.2.2 t h.1 h.2) (fun h => h₂.2.2 t h.1 h.2)

end Profile

end
end KKM.SpraySignedPartners

#print axioms KKM.SpraySignedPartners.scaledBase_tendsto
#print axioms KKM.SpraySignedPartners.touchingPair_tendsto
#print axioms KKM.SpraySignedPartners.supported_apex_feet_eq_selected
#print axioms KKM.SpraySignedPartners.eventually_reversedFoot_zero
#print axioms KKM.SpraySignedPartners.reversed_state_derivative_nonzero
#print axioms KKM.SpraySignedPartners.eventually_reversedFoot_excludes_signed_contacts
