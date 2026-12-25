import SpraySignedPartners

/-! Centered logarithms, limiting normals, and near-diagonal contacts. -/

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff

namespace KKM.SprayMovingPlanes

open KKM.ShortGeodesicChart KKM.ShortSegmentMinimization KKM.SprayScaledEndpoints
open KKM.CoupledQuarticSpray KKM.SprayFiveArcDescent KKM.SpraySignedPartners
open KKM.PlanarContactSelection KKM.AffineSubchord
open private homogeneous_bounds from CoupledQuarticRegularity
open private actual_flat_error from SpraySignedPartners

noncomputable section

private abbrev I := Icc (0 : ℝ) 1
private theorem zero_I : (0 : ℝ) ∈ I := ⟨le_rfl,by norm_num⟩
private theorem one_I : (1 : ℝ) ∈ I := ⟨by norm_num,le_rfl⟩

section Moving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : E × E → E}

/-- A bound on the derivative of a centered logarithm gives a bound for the
signed divided difference, including an endpoint of the parameter interval. -/
theorem centered_log_error (g : ShortExponential A 0) {y : E}
    {arc vel : ℝ → E} {s t : ℝ} (hst : t ≠ s) {V : E} {ε : ℝ}
    (hD : ∀ q ∈ uIcc s t, ∃ B : E →L[ℝ] E,
      HasDerivWithinAt arc (vel q) (uIcc s t) q ∧ HasFDerivAt (pairLog g y) B (arc q) ∧
      ‖B (vel q)-V‖ ≤ ε) :
    ‖(t-s)⁻¹ • (pairLog g y (arc t)-pairLog g y (arc s))-V‖ ≤ ε := by
  classical
  let B (q : ℝ) (hq : q ∈ uIcc s t) := Classical.choose (hD q hq)
  let f := fun q : ℝ => pairLog g y (arc q)-q • V
  have hf (q : ℝ) (hq : q ∈ uIcc s t) :
      HasDerivWithinAt f (B q hq (vel q)-V) (uIcc s t) q := by
    have hh := Classical.choose_spec (hD q hq)
    exact (hh.2.1.comp_hasDerivWithinAt q hh.1).sub
      (show HasDerivWithinAt (fun q : ℝ => q • V) V (uIcc s t) q by
        simpa using ((hasDerivAt_id q).smul_const V).hasDerivWithinAt)
  let df (q : ℝ) := if hq : q ∈ uIcc s t then B q hq (vel q)-V else 0
  have he := (convex_uIcc (𝕜 := ℝ) s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := df) (fun q hq => by simpa [df,hq] using hf q hq)
    (fun q hq => by simpa [df,hq,B] using (Classical.choose_spec (hD q hq)).2.2)
    left_mem_uIcc right_mem_uIcc
  have hn : t-s ≠ 0 := sub_ne_zero.mpr hst
  have hrew : f t-f s = (t-s) • ((t-s)⁻¹ • (pairLog g y (arc t)-pairLog g y (arc s))-V) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hn,one_smul,sub_smul]
    dsimp [f]
    abel
  rw [hrew,norm_smul,Real.norm_eq_abs] at he
  exact le_of_mul_le_mul_left (by simpa [mul_comm] using he) (abs_pos.mpr hn)

/-- Chord arcs and velocities stay close to their affine limits uniformly
over the full closed parameter interval, with moving endpoints allowed. -/
theorem scaled_arc_uniform_error {ι : Type*} {l : Filter ι} [ProperSpace E]
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) (hrn : ∀ᶠ i in l, r i ≠ 0)
    {a b : ι → E} {a₀ b₀ : E} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, (r i • a i,r i • b i) ∈ g.segmentDomain ∧ ∀ t ∈ I,
      ‖(scaledBase g (a i) (b i) (r i,t)).1-(a₀+t • (b₀-a₀))‖ < ε ∧
      ‖(scaledBase g (a i) (b i) (r i,t)).2-(b₀-a₀)‖ < ε := by
  obtain ⟨ρ,hρ,K,hK,hK'⟩ := homogeneous_bounds hhom hC
  obtain ⟨C,hC₀,hbound⟩ := short_chord_uniform_velocity_of_bound g hρ hK
    (fun z hz => (hK' z hz).1)
  have hab := (hr.smul ha).prodMk_nhds (hr.smul hb)
  rw [zero_smul,zero_smul] at hab
  have hErr : Tendsto (fun i => |r i| * C*‖b i-a i‖^2) l (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using (hr.abs.mul tendsto_const_nhds).mul ((hb.sub ha).norm.pow 2)
  have hA := (ha.sub (tendsto_const_nhds (x := a₀))).norm
  have hV := ((hb.sub ha).sub (tendsto_const_nhds (x := b₀-a₀))).norm
  rw [sub_self,norm_zero] at hA hV
  filter_upwards [hab.eventually hbound,hrn,hErr.eventually_lt_const (show 0 < ε/3 by positivity),
    hA.eventually_lt_const (show 0 < ε/3 by positivity),
    hV.eventually_lt_const (show 0 < ε/3 by positivity)] with i hi hn hE hAe hVe
  refine ⟨hi.1,fun t ht => ?_⟩
  have H := actual_flat_error g hn hi.1 (fun s hs => (hi.2 s hs).2.1) hC₀.le ht
  let z := scaledBase g (a i) (b i) (r i,t)
  have hvel := norm_add_le (z.2-(b i-a i)) ((b i-a i)-(b₀-a₀))
  rw [sub_add_sub_cancel] at hvel
  have hd : ‖(a i+t • (b i-a i))-(a₀+t • (b₀-a₀))‖ ≤
      ‖a i-a₀‖+‖(b i-a i)-(b₀-a₀)‖ := by
    have heq : a i+t • (b i-a i)-(a₀+t • (b₀-a₀)) =
        (a i-a₀)+t • ((b i-a i)-(b₀-a₀)) := by module
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) _
  have hpos := norm_add_le (z.1-(a i+t • (b i-a i))) ((a i+t • (b i-a i))-(a₀+t • (b₀-a₀)))
  rw [sub_add_sub_cancel] at hpos
  change ‖z.1-(a i+t • (b i-a i))‖ ≤ |r i| *C*‖b i-a i‖^2 ∧
    ‖z.2-(b i-a i)‖ ≤ |r i| *C*‖b i-a i‖^2 at H
  exact ⟨by change ‖z.1-(a₀+t • (b₀-a₀))‖ < ε; linarith [H.1],
    by change ‖z.2-(b₀-a₀)‖ < ε; linarith [H.2]⟩

/-- With a moving center and a moving crossing parameter, subtract the log
to the crossing before dividing. The divided difference tends to the
second flat tangent without a lower bound on the displacement. -/
theorem centered_arc_log_tendsto {ι : Type*} {l : Filter ι} [ProperSpace E]
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) (hrn : ∀ᶠ i in l, r i ≠ 0)
    {a b : ι → E} {a₀ b₀ : E} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    {y : ι → E} (hy : Tendsto y l (𝓝 0)) {s t : ι → ℝ}
    (hst : ∀ᶠ i in l, s i ∈ I ∧ t i ∈ I ∧ t i ≠ s i) :
    let arc := fun i q => g.segment (r i • a i,r i • b i) q
    Tendsto (fun i => ((t i-s i)*r i)⁻¹ • (pairLog g (y i) (arc i (t i))-
      pairLog g (y i) (arc i (s i)))) l (𝓝 (b₀-a₀)) := by
  let D := b₀-a₀
  let M := ‖D‖+1
  let arc := fun i q => g.segment (r i • a i,r i • b i) q
  let vel := fun i q => (g.path (g.endpointChart.symm (r i • a i,r i • b i)) q).2
  have hreg := homogeneous_c11 hhom hC
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := min (ε/4) 1
  let δ := ε/(4*M)
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp
    (short_normalized_endpoint_and_log_variation g hreg δ hδ)
  let R := ‖a₀‖+‖D‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hrb : ∀ᶠ i in l, |r i| < d/R := hr.abs.eventually_lt_const (by simpa using div_pos hd hR)
  filter_upwards [scaled_arc_uniform_error g hhom hC hr hrn ha hb η hη,
    hrn,hst,hy.eventually (ball_mem_nhds _ hd),hrb] with i hi hn hs hyi hri
  let ab := (r i • a i,r i • b i)
  have hui : uIcc (s i) (t i) ⊆ I := uIcc_subset_Icc hs.1 hs.2.1
  have hv (q : ℝ) (hq : q ∈ I) : ‖(r i)⁻¹ • vel i q-D‖ < η := by
    have H := (hi.2 q hq).2
    rw [scaledBase_of_domain g _ _ hn hi.1] at H
    exact H
  have hball' (q : ℝ) (hq : q ∈ I) : arc i q ∈ ball (0 : E) d := by
    have H := (hi.2 q hq).1
    rw [scaledBase_of_domain g _ _ hn hi.1] at H
    change ‖(r i)⁻¹ • arc i q-(a₀+q • D)‖ < η at H
    have H₀ := norm_add_le a₀ (q • D)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq.1] at H₀
    have H₁ := mul_le_of_le_one_left (norm_nonneg D) hq.2
    have H₂ := norm_add_le ((r i)⁻¹ • arc i q-(a₀+q • D)) (a₀+q • D)
    rw [sub_add_cancel] at H₂
    have H₃ : ‖(r i)⁻¹ • arc i q‖ ≤ R := by dsimp [R]; linarith [min_le_right (ε/4) (1 : ℝ)]
    rw [mem_ball,dist_zero_right]
    rw [show arc i q = r i • ((r i)⁻¹ • arc i q) by simp [smul_smul,hn],norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left H₃ (abs_nonneg _)).trans_lt ((lt_div_iff₀ hR).mp hri)
  have hest := centered_log_error g hs.2.2 (V := r i • D) (ε := |r i| * (δ*M+η)) (by
    intro q hq
    have hq' := hui hq
    have hpair : (y i,arc i q) ∈ ball ((0 : E),0) d := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hyi,hball' q hq'⟩
    obtain ⟨_,_,B,_,hD,hB⟩ := hball hpair
    have hv' : ‖(r i)⁻¹ • vel i q‖ ≤ M := by
      have H := norm_add_le ((r i)⁻¹ • vel i q-D) D
      rw [sub_add_cancel] at H
      dsimp [M]
      linarith [hv q hq',min_le_right (ε/4) (1 : ℝ)]
    have hvel : HasDerivWithinAt (arc i) (vel i q) I q := (g.follows _ hi.1.1.2 q hq').fst
    refine ⟨B,hvel.mono hui,hD,?_⟩
    have heq : B (vel i q)-r i • D = r i • (B ((r i)⁻¹ • vel i q)-D) := by
      simp [smul_sub,map_smul,smul_smul,hn]
    rw [heq,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hb' := ((B-ContinuousLinearMap.id ℝ E).le_opNorm ((r i)⁻¹ • vel i q)).trans
      ((mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hv' hδ.le))
    have H := norm_add_le (B ((r i)⁻¹ • vel i q)-(r i)⁻¹ • vel i q) ((r i)⁻¹ • vel i q-D)
    rw [sub_add_sub_cancel] at H
    exact H.trans (add_le_add hb' (hv q hq').le))
  change ‖(t i-s i)⁻¹ • (pairLog g (y i) (arc i (t i))-pairLog g (y i) (arc i (s i)))-r i • D‖ ≤ _ at hest
  have heq : (t i-s i)⁻¹ • (pairLog g (y i) (arc i (t i))-pairLog g (y i) (arc i (s i)))-r i • D =
      r i • (((t i-s i)*r i)⁻¹ • (pairLog g (y i) (arc i (t i))-pairLog g (y i) (arc i (s i)))-D) := by
    have hh : r i * ((t i-s i)*r i)⁻¹ = (t i-s i)⁻¹ := by
      rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    conv_rhs => rw [smul_sub,smul_smul,hh]
  rw [heq,norm_smul,Real.norm_eq_abs] at hest
  have H := le_of_mul_le_mul_left hest (abs_pos.mpr hn)
  have hslt : δ*M+η < ε := by
    have hd' : δ*M = ε/4 := by dsimp [δ]; field_simp; ring
    have hη' : η ≤ ε/4 := min_le_left _ _
    rw [hd']
    exact (add_le_add_left hη' _).trans_lt (by linarith only [he])
  exact (by simpa only [dist_eq_norm,arc,D] using H.trans_lt hslt)

end Moving


section Support

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : E × E → E}

/-- The two normalized pullbacks of one interior support can be taken
uniformly close to that support, even near either endpoint. -/
theorem short_support_both_endpoints (g : ShortExponential A 0) (hreg : LocalC11 A)
    (hhom : ∀ (x v : E) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ab : E × E in 𝓝 (0,0), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (Q : Set E),
      ab.1 ∈ Q → ab.2 ∈ Q →
      (∀ cd : E × E, cd.1 ∈ Q → cd.2 ∈ Q → cd ∈ g.segmentDomain ∧
        ∀ s ∈ I, g.segment cd s ∈ Q) →
      ∀ m : E →L[ℝ] ℝ, ArcSupport Q (g.segment ab t) m →
        ∃ m₁ m₂ : E →L[ℝ] ℝ, ArcSupport Q ab.1 m₁ ∧ ArcSupport Q ab.2 m₂ ∧
          ‖m₁-m‖ ≤ ε*‖m‖ ∧ ‖m₂-m‖ ≤ ε*‖m‖ ∧
          m₁ (g.path (g.endpointChart.symm (ab.2,ab.1)) 1).2 = 0 ∧
          m₂ (g.path (g.endpointChart.symm ab) 1).2 = 0 := by
  have hreg' := hreg
  obtain ⟨ρ,hρ,_,hd,_,_,hLD,hLF⟩ := hreg'
  obtain ⟨_,hLp,_⟩ := phase_lipschitz_of_c11 hd hLD hLF
  have ha := short_geodesic_affine_data g hhom ⟨_,_,ball_mem_nhds _ hρ,hLp⟩
  have hinv₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hinv₀
  have hinv := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
    (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
  have hNear := hinv.tendsto
  rw [hinv₀] at hNear
  have hswap : Tendsto (fun ab : E × E => (ab.2,ab.1)) (𝓝 (0,0)) (𝓝 (0,0)) :=
    continuous_swap.continuousAt
  have hT := short_terminal_support g hreg hhom ε he
  filter_upwards [hT,hswap.eventually hT,hNear.eventually ha] with ab hm₂ hm₁ hAff
  intro t ht Q hp hq hQ m hm
  have ht' : 1-t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hRel := (hAff.2 1 one_I 0 zero_I).2.1 (Ioo_subset_Icc_self ht')
  have hD := (hQ ab hp hq).1
  change g.path (g.endpointChart.symm (g.segment ab 1,g.segment ab 0)) (1-t) =
    affinePhase (g.path (g.endpointChart.symm ab)) 1 0 (1-t) at hRel
  rw [g.segment_one hD,g.segment_zero hD] at hRel
  have hRel' : g.segment (ab.2,ab.1) (1-t) = g.segment ab t := by
    have hEq : 1+((0 : ℝ)-1)*(1-t) = t := by ring
    simpa only [affinePhase,hEq] using congrArg Prod.fst hRel
  obtain ⟨n₁,hn₁,hc₁,hu₁⟩ := hm₁ (1-t) ht' Q hq hp hQ m (by rwa [hRel'])
  obtain ⟨n₂,hn₂,hc₂,hu₂⟩ := hm₂ t ht Q hp hq hQ m hm
  exact ⟨n₁,n₂,hn₁,hn₂,hc₁,hc₂,hu₁,hu₂⟩

end Support

section Planes

def minor (V W : Coord3) : ℝ := V 0*W 1-V 1*W 0

def vertical : Coord3 →L[ℝ] ℝ := proj 2

def verticalUnit : Coord3 := Pi.single 2 1

@[simp] theorem vertical_apply (x : Coord3) : vertical x = x 2 := rfl

@[simp] theorem vertical_verticalUnit : vertical verticalUnit = 1 := by simp [verticalUnit]

theorem volumeNormal_horizontal (V W : Coord3) (hV : V 2 = 0) (hW : W 2 = 0) :
    volumeNormal V W = minor V W • vertical := by
  ext w
  simp [volumeNormal_apply,minor,hV,hW,smul_eq_mul]

theorem volumeNormal_center (V U W : Coord3) (a r : ℝ) (h : U = a • V+r • W) :
    volumeNormal V U = r • volumeNormal V W := by
  rw [h]
  ext w
  simp only [volumeNormal_apply,Pi.add_apply,Pi.smul_apply,smul_apply,smul_eq_mul]
  ring

/-- Centering leaves the plane of the two chord tangents unchanged, with
the signed scale removed from its determinant normal. -/
theorem centered_plane {V U Z : Coord3} {a s : ℝ} (hs : s ≠ 0) (hZ : Z = a • V) :
    let W := s⁻¹ • (U-Z)
    Submodule.span ℝ {V,U} = Submodule.span ℝ {V,W} ∧
      volumeNormal V U = s • volumeNormal V W := by
  intro W
  refine ⟨centered_join_span hs hZ,volumeNormal_center V U W a s ?_⟩
  dsimp [W]
  rw [smul_smul,mul_inv_cancel₀ hs,one_smul,← hZ]
  abel

private theorem tendsto_eval {ι : Type*} {l : Filter ι}
    {n : ι → Coord3 →L[ℝ] ℝ} {N : Coord3 →L[ℝ] ℝ}
    {v : ι → Coord3} {V : Coord3} (hn : Tendsto n l (𝓝 N)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => n i (v i)) l (𝓝 (N V)) := by
  have h : Continuous (fun z : (Coord3 →L[ℝ] ℝ) × Coord3 => z.1 z.2) := by fun_prop
  exact h.continuousAt.tendsto.comp (hn.prodMk_nhds hv)

/-- A centered spanning pair determines the limiting vertical covector.
Closeness to the same interior support fixes the same sign at both parents. -/
theorem same_vertical_sign {ι : Type*} {l : Filter ι} [NeBot l]
    {V W : Coord3} {v w : ι → Coord3} (hv : Tendsto v l (𝓝 V)) (hw : Tendsto w l (𝓝 W))
    (hv₀ : V 2 = 0) (hw₀ : W 2 = 0) (hdet : minor V W ≠ 0)
    {m n₁ n₂ : ι → Coord3 →L[ℝ] ℝ} {M : Coord3 →L[ℝ] ℝ}
    (hm : Tendsto m l (𝓝 M)) (hm₀ : ‖M‖ = 1)
    (hn₁ : Tendsto (fun i => n₁ i-m i) l (𝓝 0))
    (hn₂ : Tendsto (fun i => n₂ i-m i) l (𝓝 0))
    (hkill : ∀ᶠ i in l, n₁ i (v i) = 0 ∧ n₁ i (w i) = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ M = k • vertical ∧
      Tendsto n₁ l (𝓝 M) ∧ Tendsto n₂ l (𝓝 M) ∧
      ∀ᶠ i in l, 0 < n₁ i verticalUnit * n₂ i verticalUnit := by
  have h₁ : Tendsto n₁ l (𝓝 M) := by simpa only [sub_add_cancel,zero_add] using hn₁.add hm
  have h₂ : Tendsto n₂ l (𝓝 M) := by simpa only [sub_add_cancel,zero_add] using hn₂.add hm
  have hz (u : ι → Coord3) (U : Coord3) (hu : Tendsto u l (𝓝 U))
      (hh : ∀ᶠ i in l, n₁ i (u i) = 0) : M U = 0 :=
    tendsto_nhds_unique (tendsto_eval h₁ hu)
      (tendsto_const_nhds.congr' (hh.mono fun _ h => h.symm))
  have hM : M ≠ 0 := by intro h; simp [h] at hm₀
  obtain ⟨c,hc,heq⟩ := normal_proportional M
    (hz w W hw (hkill.mono fun _ h => h.2)) (hz v V hv (hkill.mono fun _ h => h.1)) hM hdet
  rw [volumeNormal_horizontal V W hv₀ hw₀,smul_smul] at heq
  let k := c*minor V W
  have hk : k ≠ 0 := mul_ne_zero hc hdet
  have hme : M verticalUnit = k := by rw [heq,smul_apply,smul_eq_mul,vertical_verticalUnit,mul_one]
  have hh := (tendsto_eval h₁ (tendsto_const_nhds (x := verticalUnit))).mul
    (tendsto_eval h₂ (tendsto_const_nhds (x := verticalUnit)))
  rw [hme] at hh
  exact ⟨k,hk,heq,h₁,h₂,hh.eventually (Ioi_mem_nhds (mul_self_pos.mpr hk))⟩

/-- A covector annihilating both original tangents also annihilates the
centered frame even when the two original tangents nearly merge. -/
theorem kills_centered {N : Coord3 →L[ℝ] ℝ} {V U Z W : Coord3} {a s : ℝ}
    (hV : N V = 0) (hU : N U = 0) (hZ : Z = a • V)
    (hW : W = s⁻¹ • (U-Z)) : N W = 0 := by
  simp [hW,hZ,hV,hU]


/-- Compare the actual planes at a crossing using the logarithm of the
other parent after subtracting the logarithm of the crossing. The comparison
includes arbitrary rates of approach to the crossing. -/
theorem actual_crossing_frame {ι : Type*} {l : Filter ι}
    {A : Coord3 × Coord3 → Coord3} (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    {a b c d : ι → Coord3} {a₀ b₀ c₀ d₀ : Coord3}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) (hd : Tendsto d l (𝓝 d₀))
    {s t s' t' : ι → ℝ}
    (hParam : ∀ᶠ i in l, s i ∈ I ∧ t i ∈ I ∧ s' i ∈ I ∧ t' i ∈ I ∧ t' i ≠ s' i)
    (hCross : ∀ᶠ i in l, (scaledBase g (a i) (b i) (r i,s i)).1 =
      (scaledBase g (c i) (d i) (r i,s' i)).1)
    (hind : minor (b₀-a₀) (d₀-c₀) ≠ 0) :
    let Y := fun i => scaledBase g (a i) (b i) (r i,t i)
    let Z := fun i => scaledBase g (c i) (d i) (r i,t' i)
    let V := fun i => (Y i).2
    let U := fun i => scaledLog g (r i,(Y i).1,(Z i).1)
    ∃ W : ι → Coord3, Tendsto V l (𝓝 (b₀-a₀)) ∧ Tendsto W l (𝓝 (d₀-c₀)) ∧
      ∀ᶠ i in l, minor (V i) (W i) ≠ 0 ∧
        Submodule.span ℝ {V i,U i} = Submodule.span ℝ {V i,W i} ∧
        U i = (s i-t i) • V i+(t' i-s' i) • W i := by
  dsimp only
  let Y := fun i => scaledBase g (a i) (b i) (r i,t i)
  let Z := fun i => scaledBase g (c i) (d i) (r i,t' i)
  let y := fun i => r i • (Y i).1
  let arc := fun i q => g.segment (r i • c i,r i • d i) q
  let W := fun i => ((t' i-s' i)*r i)⁻¹ •
    (pairLog g (y i) (arc i (t' i))-pairLog g (y i) (arc i (s' i)))
  have hr₀ := hr.mono_right (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hrp := hr.eventually (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)
  have hrn := hrp.mono fun _ h => h.ne'
  have vlim : Tendsto (fun i => (Y i).2) l (𝓝 (b₀-a₀)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [scaled_arc_uniform_error g hhom hC hr₀ hrn ha hb ε he,hParam] with i hi ht
    simpa only [dist_eq_norm,Y] using (hi.2 _ ht.2.1).2
  have hy : Tendsto y l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let B := ‖a₀‖+‖b₀-a₀‖+1
    have hB : 0 < B := by dsimp [B]; positivity
    have hri := hr₀.abs.eventually_lt_const (show |(0 : ℝ)| < ε/B by simpa using div_pos hε hB)
    filter_upwards [hri,scaled_arc_uniform_error g hhom hC hr₀ hrn ha hb 1 zero_lt_one,hParam]
      with i hi hY hPar
    rw [dist_zero_right,show y i = r i • (Y i).1 from rfl,norm_smul,Real.norm_eq_abs]
    have h₁ := norm_add_le a₀ (t i • (b₀-a₀))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hPar.2.1.1] at h₁
    have h₂ := norm_add_le ((Y i).1-(a₀+t i • (b₀-a₀))) (a₀+t i • (b₀-a₀))
    rw [sub_add_cancel] at h₂
    have h₃ := mul_le_of_le_one_left (norm_nonneg (b₀-a₀)) hPar.2.1.2
    have h₄ : ‖(Y i).1-(a₀+t i • (b₀-a₀))‖ < 1 := (hY.2 _ hPar.2.1).1
    have h₅ : ‖(Y i).1‖ ≤ B := by dsimp [B]; linarith only [h₁,h₂,h₃,h₄]
    exact (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _)).trans_lt ((lt_div_iff₀ hB).mp hi)
  have wlim : Tendsto W l (𝓝 (d₀-c₀)) := centered_arc_log_tendsto g hhom hC hr₀ hrn hc hd hy
    (hParam.mono fun _ h => h.2.2)
  have hminor : Continuous (fun q : Coord3 × Coord3 => minor q.1 q.2) := by unfold minor; fun_prop
  have hnz := (hminor.continuousAt.tendsto.comp (vlim.prodMk_nhds wlim)).eventually (isOpen_ne.mem_nhds hind)
  have hp := (hr₀.smul hc).prodMk_nhds (hr₀.smul hd)
  rw [zero_smul,zero_smul] at hp
  have hsmall := hp.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
  have hsub : ∀ᶠ i in l, ∀ u ∈ I, ∀ v ∈ I,
      scaledLog g (r i,(scaledBase g (a i) (b i) (r i,u)).1,(scaledBase g (a i) (b i) (r i,v)).1) =
        (v-u) • (scaledBase g (a i) (b i) (r i,u)).2 := by
    -- The subarc assertion is selected in the physical chart, so its radius
    -- does not depend on either moving endpoint.
    have hreg := homogeneous_c11 hhom hC
    obtain ⟨ρ,hρ,_,hL,_,_,hLD,hLF⟩ := hreg
    obtain ⟨_,hLip,_⟩ := phase_lipschitz_of_c11 hL hLD hLF
    have hp' := (hr₀.smul ha).prodMk_nhds (hr₀.smul hb)
    rw [zero_smul,zero_smul] at hp'
    have hI₀ := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at hI₀
    have hI := ((g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)).tendsto
    rw [hI₀] at hI
    have hAff := short_geodesic_affine_data g hhom ⟨_,_,ball_mem_nhds _ hρ,hLip⟩
    obtain ⟨d',hd',hBd⟩ := Metric.mem_nhds_iff.mp (g.segmentDomain_open.mem_nhds g.segmentDomain_base)
    filter_upwards [hp'.eventually (g.segmentDomain_open.mem_nhds g.segmentDomain_base),
      (hI.comp hp').eventually hAff,hrn,(hI.comp hp').eventually (g.stays_near (ball 0 d') (ball_mem_nhds _ hd'))]
      with i hi hAi hni hpos u hu v hv
    let z := g.endpointChart.symm (r i • a i,r i • b i)
    let X := fun t => (g.path z t).1
    have hDom : (X u,X v) ∈ g.segmentDomain := hBd (by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hpos u hu,hpos v hv⟩)
    have H := (hAi.2 u hu v hv).2.1 zero_I
    change g.path (g.endpointChart.symm (X u,X v)) 0 = affinePhase (g.path z) u v 0 at H
    rw [g.initial _ hDom.1.2] at H
    have he := congrArg Prod.snd H
    simp only [affinePhase,mul_zero,add_zero] at he
    rw [scaledBase_of_domain g _ _ hni hi u,scaledBase_of_domain g _ _ hni hi v]
    change scaledLog g (r i,(r i)⁻¹ • X u,(r i)⁻¹ • X v) =
      (v-u) • ((r i)⁻¹ • (g.path z u).2)
    simp only [scaledLog,if_neg hni,smul_smul,mul_inv_cancel₀ hni,one_smul,pairLog]
    rw [he,smul_smul,mul_comm (r i)⁻¹]
  refine ⟨W,vlim,wlim,?_⟩
  filter_upwards [hParam,hCross,hrn,hnz,hsmall,hsub] with i hi hx hn hdet hh hz
  refine ⟨hdet,?_⟩
  let U := scaledLog g (r i,(Y i).1,(Z i).1)
  let Z₀ := scaledLog g (r i,(Y i).1,(scaledBase g (a i) (b i) (r i,s i)).1)
  have hc' (q : ℝ) :
      r i • (scaledBase g (c i) (d i) (r i,q)).1 = arc i q := by
    simp [scaledBase_of_domain g _ _ hn hh,smul_smul,hn,arc,ShortExponential.segment]
  have hU : U = (r i)⁻¹ • pairLog g (y i) (arc i (t' i)) := by simp [U,Z,scaledLog,hn,y,hc']
  have hZ : Z₀ = (r i)⁻¹ • pairLog g (y i) (arc i (s' i)) := by
    simp [Z₀,scaledLog,hn,y,hx,hc']
  have hW : W i = (t' i-s' i)⁻¹ • (U-Z₀) := by
    change (((t' i-s' i)*r i)⁻¹ • _) = _
    rw [hU,hZ,← smul_sub,smul_smul,mul_inv_rev,mul_comm (r i)⁻¹]
  have hZ' : Z₀ = (s i-t i) • (Y i).2 := hz (t i) hi.2.1 (s i) hi.1
  have H := (centered_plane (U := U) (s := t' i-s' i) (sub_ne_zero.mpr hi.2.2.2.2) hZ').1
  rw [← hW] at H
  refine ⟨H,?_⟩
  change U = (s i-t i) • (Y i).2+(t' i-s' i) • W i
  rw [hW,smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr hi.2.2.2.2),one_smul,← hZ']
  abel


open private eventually_log_reverse from SpraySignedPartners in
/-- Use the same chord length scale for the two endpoint logarithms.
Their sum tends to zero after normalization, even for coalescing endpoints. -/
theorem opposed_endpoint_logs {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) :
    Tendsto (fun ab : Coord3 × Coord3 =>
      ‖ab.2-ab.1‖⁻¹ • (pairLog g ab.1 ab.2+pairLog g ab.2 ab.1)) (𝓝 (0,0)) (𝓝 0) := by
  obtain ⟨ρ,hρ,K,hK,hK'⟩ := homogeneous_bounds hhom hC
  obtain ⟨C,hCp,hbound⟩ := short_chord_uniform_velocity_of_bound g hρ hK
    (fun z hz => (hK' z hz).1)
  have hrev := eventually_log_reverse g hhom (homogeneous_c11 hhom hC)
  have hZ : Tendsto (fun ab : Coord3 × Coord3 => 2*C*‖ab.2-ab.1‖) (𝓝 (0,0)) (𝓝 0) := by
    have hc : Continuous (fun ab : Coord3 × Coord3 => 2*C*‖ab.2-ab.1‖) := by fun_prop
    simpa using hc.continuousAt (x := ((0 : Coord3),(0 : Coord3))).tendsto
  refine squeeze_zero_norm' ?_ hZ
  filter_upwards [hbound,hrev] with ab hb hr
  let D := ab.2-ab.1
  let z := g.endpointChart.symm ab
  have hV₀ : ‖pairLog g ab.1 ab.2-D‖ ≤ C*‖D‖^2 := by
    have H := (hb.2 0 zero_I).2.1
    rw [g.initial _ hb.1.1.2] at H
    exact H
  have hV₁ : ‖(g.path z 1).2-D‖ ≤ C*‖D‖^2 := (hb.2 1 one_I).2.1
  have hbase : ‖pairLog g ab.1 ab.2+pairLog g ab.2 ab.1‖ ≤ 2*C*‖D‖^2 := by
    rw [hr.2.2,← sub_eq_add_neg]
    change ‖pairLog g ab.1 ab.2-(g.path z 1).2‖ ≤ _
    have H := norm_sub_le_norm_sub_add_norm_sub (pairLog g ab.1 ab.2) D (g.path z 1).2
    rw [norm_sub_rev D] at H
    linarith only [H,hV₀,hV₁]
  by_cases hD : ‖D‖ = 0
  · simp [D,hD]
  · change ‖‖D‖⁻¹ • _‖ ≤ 2*C*‖D‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg D))]
    exact (mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr (norm_nonneg D))).trans_eq (by field_simp; ring)

def normalizedLog {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0) (ab : Coord3 × Coord3) : Coord3 :=
  ‖ab.2-ab.1‖⁻¹ • pairLog g ab.1 ab.2

private def normalizedDisplacement (ab : Coord3 × Coord3) : Coord3 :=
  ‖ab.2-ab.1‖⁻¹ • (ab.2-ab.1)

/-- Every sequence of distinct endpoint pairs shrinking to the chart center
has a common nonzero limiting join direction after one subsequence. -/
theorem normalized_log_subsequence {A : Coord3 × Coord3 → Coord3}
    (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {ab : ℕ → Coord3 × Coord3} (hNear : Tendsto ab atTop (𝓝 (0,0)))
    (hneq : ∀ᶠ i in atTop, (ab i).1 ≠ (ab i).2) :
    ∃ u : Coord3, ‖u‖ = 1 ∧ ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun i => normalizedLog g (ab (f i))) atTop (𝓝 u) ∧
      Tendsto (fun i => normalizedLog g ((ab (f i)).2,(ab (f i)).1)) atTop (𝓝 (-u)) := by
  obtain ⟨ρ,hρ,K,hK,hK'⟩ := homogeneous_bounds hhom hC
  obtain ⟨C,_,hbound⟩ := short_chord_uniform_velocity_of_bound g hρ hK
    (fun z hz => (hK' z hz).1)
  have hSmall : Tendsto (fun p : Coord3 × Coord3 => C*‖p.2-p.1‖) (𝓝 (0,0)) (𝓝 0) := by
    have H : Continuous (fun p : Coord3 × Coord3 => C*‖p.2-p.1‖) := by fun_prop
    simpa using H.continuousAt (x := ((0 : Coord3),(0 : Coord3))).tendsto
  have herr : Tendsto (fun i => normalizedLog g (ab i)-normalizedDisplacement (ab i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hSmall.comp hNear)
    filter_upwards [hNear.eventually hbound,hneq] with i hi hni
    let p := ab i
    have hV := (hi.2 0 zero_I).2.1
    rw [g.initial _ hi.1.1.2] at hV
    have hD : ‖p.2-p.1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hni.symm)
    change ‖‖p.2-p.1‖⁻¹ • pairLog g p.1 p.2 - ‖p.2-p.1‖⁻¹ • (p.2-p.1)‖ ≤ C*‖p.2-p.1‖
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by
      change ‖p.2-p.1‖⁻¹ * (C*‖p.2-p.1‖^2) = C*‖p.2-p.1‖
      field_simp [hD]
      ring)
  have hunit : ∀ᶠ i in atTop, normalizedDisplacement (ab i) ∈ sphere 0 1 := by
    filter_upwards [hneq] with i hi
    have hh : ‖(ab i).2-(ab i).1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi.symm)
    rw [mem_sphere,dist_zero_right,normalizedDisplacement,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hh]
  obtain ⟨u,hu,f,hf,hlim⟩ := (isCompact_sphere (0 : Coord3) 1).tendsto_subseq'
    (hunit.frequently)
  have h₁ : Tendsto (fun i => normalizedLog g (ab (f i))) atTop (𝓝 u) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using (herr.comp hf.tendsto_atTop).add hlim
  have hsum := (opposed_endpoint_logs g hhom hC).comp (hNear.comp hf.tendsto_atTop)
  have hsum' : Tendsto (fun i => normalizedLog g (ab (f i)) +
      normalizedLog g ((ab (f i)).2,(ab (f i)).1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,normalizedLog,norm_sub_rev (ab (f _)).1,smul_add] using hsum
  have h₂ := hsum'.sub h₁
  exact ⟨u,by simpa only [mem_sphere,dist_zero_right] using hu,f,hf,h₁,
    by simpa only [add_sub_cancel_left,zero_sub] using h₂⟩

end Planes


section Merging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem euler_two {P : E → ℝ} {V : E}
    (hP : ∀ (t : ℝ) (x : E), P (t • x) = t^2*P x)
    (hV : DifferentiableAt ℝ P V) : fderiv ℝ P V V = 2*P V := by
  have h₁ : HasDerivAt (fun s : ℝ => P (s • V)) (fderiv ℝ P V V) 1 := by
    have h : HasFDerivAt P (fderiv ℝ P V) ((1 : ℝ) • V) := by
      simpa only [one_smul] using hV.hasFDerivAt
    have hx : HasDerivAt (fun s : ℝ => s • V) V 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const V
    exact h.comp_hasDerivAt 1 hx
  have h₂ : HasDerivAt (fun s : ℝ => P (s • V)) (2*P V) 1 := by
    simp only [hP]
    simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (P V))
  exact h₁.unique h₂

/-- In the centered frame the touching majorant has second coefficient
given by the divided difference. This stays meaningful as the slope tends
to zero. -/
theorem touchingPair_slope_majorant {P : E → ℝ} {V W : E} {s : ℝ}
    (hs : s ≠ 0) (hP : ∀ (c : ℝ) (w : E), P (c • w) = c^2*P w)
    (hV : DifferentiableAt ℝ P V)
    (h : TouchingPair P V (V+s • W)) (z : ℝ) :
    let p := fun q : ℝ => P (V+q • W)
    let p₁ := fun q : ℝ => fderiv ℝ P (V+q • W) W
    p z ≤ tangentQuadratic p p₁ 0 (slopeKernel p p₁ 0 s) z := by
  let u : ℝ := z/s
  have he : (1-u) • V+u • (V+s • W) = V+z • W := by
    rw [smul_add,smul_smul,← add_assoc,← add_smul,sub_add_cancel,one_smul]
    rw [show u*s = z by dsimp [u]; field_simp]
  have hm := h.majorant (1-u) u
  rw [he,map_add,map_smul,smul_eq_mul,euler_two hP hV] at hm
  unfold tangentQuadratic slopeKernel
  simp only [zero_smul,add_zero,sub_zero]
  convert hm using 1
  dsimp [u]
  field_simp
  ring

/-- A strict gap at one competitor rules out merging, provided the slope
jets of the profiles converge near the diagonal. The limiting second
derivative determines the only possible limiting majorant at a merging pair. -/
theorem no_merging_contacts {ι : Type*} {l : Filter ι} [NeBot l]
    {P : ι → E → ℝ} {V W : ι → E} {s : ι → ℝ}
    (hs' : ∀ᶠ i in l, s i ≠ 0)
    (hP : ∀ᶠ i in l, ∀ (c : ℝ) (w : E), P i (c • w) = c^2*P i w)
    (hD : ∀ᶠ i in l, DifferentiableAt ℝ (P i) (V i))
    (hT : ∀ᶠ i in l, TouchingPair (P i) (V i) (V i+s i • W i))
    {p₂ : ι → ℝ → ℝ} {c d e M z : ℝ}
    (hc : Tendsto (fun i => P i (V i)) l (𝓝 c))
    (hd : Tendsto (fun i => fderiv ℝ (P i) (V i) (W i)) l (𝓝 d))
    (he : Tendsto (fun i => P i (V i+z • W i)) l (𝓝 e))
    (hjets : ∀ᶠ i in l, ∀ x ∈ uIcc 0 (s i),
      HasDerivAt (fun q : ℝ => P i (V i+q • W i)) (fderiv ℝ (P i) (V i+x • W i) (W i)) x ∧
      HasDerivAt (fun q : ℝ => fderiv ℝ (P i) (V i+q • W i) (W i)) (p₂ i x) x)
    (hM : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ uIcc 0 (s i), |p₂ i x-M| ≤ ε)
    (hgap : c+d*z+(M/2)*z^2 < e) : False := by
  let p (i : ι) (t : ℝ) := P i (V i+t • W i)
  let p₁ (i : ι) (t : ℝ) := fderiv ℝ (P i) (V i+t • W i) (W i)
  have hk : Tendsto (fun i => slopeKernel (p i) (p₁ i) 0 (s i)) l (𝓝 (M/2)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hM (ε/2) (half_pos hε),hjets,hs'] with i hM' hj hn
    let q := fun t : ℝ => (M/2)*t^2
    let q₁ := fun t : ℝ => M*t
    have hq (t : ℝ) (_ht : t ∈ uIcc 0 (s i)) : HasDerivAt q (q₁ t) t := by
      convert (((hasDerivAt_id t).pow 2).const_mul (M/2)) using 1
      simp [q₁]
      ring
    have hq' (t : ℝ) (_ht : t ∈ uIcc 0 (s i)) : HasDerivAt q₁ M t := by
      simpa using (hasDerivAt_id t).const_mul M
    have hqk : slopeKernel q q₁ 0 (s i) = M/2 := by
      unfold slopeKernel q q₁
      simp only [sub_zero,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      field_simp
      ring
    have H := slopeKernel_perturbation hn (fun x hx => (hj x hx).1) hq
      (fun x hx => (hj x hx).2) hq' hM'
    rw [hqk] at H
    exact (by simpa only [Real.dist_eq] using H : dist (slopeKernel (p i) (p₁ i) 0 (s i)) (M/2) ≤ ε/2).trans_lt
      (half_lt_self hε)
  have hR := (hc.add (hd.mul_const z)).add (hk.mul_const (z^2))
  have hI : ∀ᶠ i in l, P i (V i+z • W i) ≤
      P i (V i)+fderiv ℝ (P i) (V i) (W i)*z + slopeKernel (p i) (p₁ i) 0 (s i)*z^2 := by
    filter_upwards [hs',hP,hD,hT] with i hsn hi hvi ht
    simpa only [tangentQuadratic,zero_smul,add_zero,sub_zero,p,p₁] using
      touchingPair_slope_majorant hsn hi hvi ht z
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto he hR hI)) hgap

end Merging

section SprayJets

private abbrev Frame := Coord3 × ((Coord3 →L[ℝ] ℝ) × (Coord3 × Coord3))
private abbrev FrameSlope := Frame × ℝ

private def framePhase (z : FrameSlope) : Coord3 × Coord3 :=
  (z.1.1,z.1.2.2.1+z.2 • z.1.2.2.2)

private def frameProfile (A : Coord3 × Coord3 → Coord3) (z : FrameSlope) : ℝ :=
  (-1/2 : ℝ)*z.1.2.1 (A (framePhase z))

private def slopeD (F : FrameSlope → ℝ) (z : FrameSlope) : ℝ :=
  fderiv ℝ F z (0,1)

/-- Second derivative of the signed slope profile at the flat base direction. -/
def flatSlopeSecond (A : Coord3 × Coord3 → Coord3) (n : Coord3 →L[ℝ] ℝ)
    (v w : Coord3) : ℝ :=
  slopeD (slopeD (frameProfile A)) ((0,(n,(v,w))),0)

private theorem frameProfile_smooth {A : Coord3 × Coord3 → Coord3} {z : FrameSlope}
    (h : ContDiffAt ℝ 2 A (framePhase z)) : ContDiffAt ℝ 2 (frameProfile A) z := by
  have hPhase : ContDiff ℝ 2 framePhase := by unfold framePhase; fun_prop
  have hN : ContDiff ℝ 2 (fun z : FrameSlope => z.1.2.1) := by fun_prop
  exact (contDiffAt_const.mul (hN.contDiffAt.clm_apply (h.comp z hPhase.contDiffAt)))

private theorem slopeD_smooth {F : FrameSlope → ℝ} {z : FrameSlope} {n : ℕ}
    (h : ContDiffAt ℝ (n+1 : ℕ) F z) : ContDiffAt ℝ n (slopeD F) z := by
  have hf := h.fderiv_right (m := n) (by exact_mod_cast (le_refl (n+1)))
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : FrameSlope)).contDiff.contDiffAt).comp z hf

private theorem slope_hasDeriv {F : FrameSlope → ℝ} {p : Frame} {s : ℝ}
    (h : DifferentiableAt ℝ F (p,s)) :
    HasDerivAt (fun t => F (p,t)) (slopeD F (p,s)) s :=
  h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))

private theorem near_slope {ι : Type*} {l : Filter ι} {frame : ι → Frame} {q : Frame}
    {s : ι → ℝ} (hf : Tendsto frame l (𝓝 q)) (hs : Tendsto s l (𝓝 0))
    {B : Set FrameSlope} (hB : B ∈ 𝓝 (q,0)) :
    ∀ᶠ i in l, ∀ t ∈ uIcc 0 (s i), (frame i,t) ∈ B := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hB
  filter_upwards [(Metric.tendsto_nhds.mp hf) ε hε,(Metric.tendsto_nhds.mp hs) ε hε] with i hi hj
  intro t ht
  apply hball
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨hi,?_⟩
  rw [Real.dist_eq,sub_zero] at hj ⊢
  rw [abs_lt] at hj ⊢
  exact ⟨lt_of_lt_of_le (lt_min (by linarith) hj.1) ht.1,
    lt_of_le_of_lt ht.2 (max_lt (by linarith) hj.2)⟩

/-- Smoothness of the actual acceleration off zero supplies the uniform
slope jets on the whole interval between merging tested directions. -/
theorem actual_no_merging_contacts {ι : Type*} {l : Filter ι} [NeBot l]
    {A : Coord3 × Coord3 → Coord3}
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {x V W : ι → Coord3} {N : ι → Coord3 →L[ℝ] ℝ}
    {v w : Coord3} {n : Coord3 →L[ℝ] ℝ} {s : ι → ℝ}
    (hx : Tendsto x l (𝓝 0)) (hV : Tendsto V l (𝓝 v)) (hW : Tendsto W l (𝓝 w))
    (hN : Tendsto N l (𝓝 n)) (hv : v ≠ 0) (hs : Tendsto s l (𝓝 0))
    (hs' : ∀ᶠ i in l, s i ≠ 0)
    (hT : ∀ᶠ i in l, TouchingPair (signedProfile A (x i) (N i) 1) (V i) (V i+s i • W i))
    {z : ℝ}
    (hgap : signedProfile A 0 n 1 v + fderiv ℝ (signedProfile A 0 n 1) v w*z +
      (flatSlopeSecond A n v w/2)*z^2 <
      signedProfile A 0 n 1 (v+z • w)) : False := by
  let frame (i : ι) : Frame := (x i,(N i,(V i,W i)))
  let q : Frame := (0,(n,(v,w)))
  let F := frameProfile A
  have hf : Tendsto frame l (𝓝 q) := hx.prodMk_nhds (hN.prodMk_nhds (hV.prodMk_nhds hW))
  have hd₀ : ∀ᶠ y in 𝓝 (q,0), ContDiffAt ℝ 2 A (framePhase y) := by
    have hp : Continuous framePhase := by unfold framePhase; fun_prop
    have hq : framePhase (q,0) = (0,v) := by simp [framePhase,q]
    exact hp.continuousAt.preimage_mem_nhds (by rw [hq]; exact (hC v hv).eventually (by decide))
  have hd₁ : ContDiffAt ℝ 2 F (q,0) := frameProfile_smooth (by simpa [framePhase,q] using hC v hv)
  have hd2 := (slopeD_smooth (n := 0) (slopeD_smooth (n := 1) hd₁)).continuousAt
  have ha (p : Frame) (t : ℝ) (h : ContDiffAt ℝ 2 A (framePhase (p,t))) :
      slopeD F (p,t) = fderiv ℝ (signedProfile A p.1 p.2.1 1)
        (p.2.2.1+t • p.2.2.2) p.2.2.2 := by
    have hv' : HasDerivAt (fun u : ℝ => p.2.2.1+u • p.2.2.2) p.2.2.2 t := by
      simpa using ((hasDerivAt_id t).smul_const p.2.2.2).const_add p.2.2.1
    have hdiff : DifferentiableAt ℝ (signedProfile A p.1 p.2.1 1) (p.2.2.1+t • p.2.2.2) := by
      change ContDiffAt ℝ 2 A (p.1,p.2.2.1+t • p.2.2.2) at h
      unfold signedProfile
      exact (p.2.1.differentiableAt.comp _
        ((h.differentiableAt (by norm_num)).comp _ ((differentiableAt_const _).prodMk
          differentiableAt_id))).const_mul _
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hv'
    exact (slope_hasDeriv ((frameProfile_smooth h).differentiableAt (by norm_num))).unique
      (by simpa only [Function.comp_def,F,frameProfile,framePhase,signedProfile] using hcomp)
  have hD0 := near_slope hf hs hd₀
  have hc0 : Tendsto (fun i => F (frame i,0)) l (𝓝 (F (q,0))) :=
    hd₁.continuousAt.tendsto.comp (hf.prodMk_nhds tendsto_const_nhds)
  have hd0 : Tendsto (fun i => slopeD F (frame i,0)) l (𝓝 (slopeD F (q,0))) :=
    (slopeD_smooth (n := 1) hd₁).continuousAt.tendsto.comp (hf.prodMk_nhds tendsto_const_nhds)
  have hzero (i : ι) : (0 : ℝ) ∈ uIcc 0 (s i) := left_mem_uIcc
  have hC0 : Tendsto (fun i => signedProfile A (x i) (N i) 1 (V i)) l
      (𝓝 (signedProfile A 0 n 1 v)) := by simpa [F,frameProfile,framePhase,frame,q,signedProfile] using hc0
  have hD0' : Tendsto (fun i => fderiv ℝ (signedProfile A (x i) (N i) 1) (V i) (W i)) l
      (𝓝 (fderiv ℝ (signedProfile A 0 n 1) v w)) := by
    have H : slopeD F (q,0) = fderiv ℝ (signedProfile A 0 n 1) v w := by
      simpa [q] using ha q 0 (by simpa [framePhase,q] using hC v hv)
    rw [H] at hd0
    apply hd0.congr'
    filter_upwards [hD0] with i hi
    simpa [frame] using ha (frame i) 0 (hi 0 (hzero i))
  have he : Tendsto (fun i => signedProfile A (x i) (N i) 1 (V i+z • W i)) l
      (𝓝 (signedProfile A 0 n 1 (v+z • w))) := by
    have hab := (profile_at_base_continuous hhom hC (v+z • w)).tendsto.comp
      (hx.prodMk_nhds (hV.add (tendsto_const_nhds.smul hW)))
    exact ((tendsto_eval hN hab).const_mul (-1/2))
  apply no_merging_contacts hs' ?_ ?_ hT hC0 hD0' he
    (p₂ := fun i t => slopeD (slopeD F) (frame i,t)) ?_ ?_ hgap
  · exact Eventually.of_forall fun i a u => by simp [signedProfile,hhom]; ring
  · filter_upwards [hD0] with i hi
    have H := hi 0 (hzero i)
    have hPhase : framePhase (frame i,0) = (x i,V i) := by simp [framePhase,frame]
    rw [hPhase] at H
    unfold signedProfile
    exact ( (N i).differentiableAt.comp _ ((H.differentiableAt (by norm_num)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id))).const_mul _
  · filter_upwards [hD0] with i hi
    intro t ht
    have h := hi t ht
    have hsm := frameProfile_smooth h
    have hJ := slope_hasDeriv ((slopeD_smooth (n := 1) hsm).differentiableAt (by norm_num))
    refine ⟨ha (frame i) t h ▸ slope_hasDeriv (hsm.differentiableAt (by norm_num)),?_⟩
    apply hJ.congr_of_eventuallyEq
    have hPhase : Continuous (fun u : ℝ => framePhase (frame i,u)) := by unfold framePhase; fun_prop
    filter_upwards [hPhase.continuousAt.preimage_mem_nhds (h.eventually (by decide))] with u hu
    exact (ha (frame i) u hu).symm
  · intro ε hε
    have hmem := hd2.tendsto.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [near_slope hf hs hmem] with i hi
    intro t ht
    exact (by simpa only [Metric.mem_ball,Real.dist_eq] using hi t ht :
        |slopeD (slopeD F) (frame i,t)-slopeD (slopeD F) (q,0)| < ε).le

end SprayJets

section Descent

open KKM.HullStageDescent
open scoped unitInterval

variable {A : Coord3 × Coord3 → Coord3}

def interpolation (g : ShortExponential A 0) (a b : Coord3) (t : unitInterval) : Coord3 :=
  g.segment (a,b) t

def HasSupport (Q : Set Coord3) (x : Coord3) : Prop :=
  ∃ m : Coord3 →L[ℝ] ℝ, m ≠ 0 ∧ ArcSupport Q x m

theorem touchingPair_swap {P : Coord3 → ℝ} {u v : Coord3} (h : TouchingPair P u v) :
    TouchingPair P v u := by
  have hsym := sub_eq_zero.mp h.contact
  refine ⟨fun a b => ?_,?_⟩
  · have hb := h.majorant b a
    rw [add_comm (b • u),hsym] at hb
    convert hb using 1
    ring
  · rw [contactResidual_swap,h.contact,neg_zero]

/-- Normalize the second column of a supported join by its signed first
coefficient. This also handles logarithms originally based at the other end. -/
theorem touchingPair_centered {P : Coord3 → ℝ} {v u w : Coord3} {a b : ℝ}
    (h : TouchingPair P v u) (hu : u = a • v + b • w) (ha : a ≠ 0)
    (hP : ∀ c x, P (c • x) = c^2*P x)
    (hv : DifferentiableAt ℝ P v) (hD : DifferentiableAt ℝ P u) :
    TouchingPair P v (v+(a⁻¹*b) • w) := by
  have H := h.rescale hP hv hD one_ne_zero (inv_ne_zero ha)
  rw [one_smul,hu,smul_add,smul_smul,inv_mul_cancel₀ ha,one_smul,smul_smul] at H
  exact H

/-- A merging join is covered by the finite slope chart centered at the
older tangent, even if its unnormalized logarithm tends to zero. -/
theorem actual_no_merging_in_crossing_frames {ι : Type*} {l : Filter ι} [NeBot l]
    (hhom : ∀ (x v : Coord3) (k : ℝ), A (x,k • v) = k^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {x V W U : ι → Coord3} {N : ι → Coord3 →L[ℝ] ℝ}
    {v w : Coord3} {n : Coord3 →L[ℝ] ℝ} {c : ℝ} (hc : c ≠ 0)
    (hx : Tendsto x l (𝓝 0)) (hV : Tendsto V l (𝓝 v)) (hW : Tendsto W l (𝓝 w))
    (hU : Tendsto U l (𝓝 (c • v))) (hN : Tendsto N l (𝓝 n)) (hd : minor v w ≠ 0)
    {a b : ι → ℝ}
    (hframe : ∀ᶠ i in l, U i = a i • V i+b i • W i ∧ b i ≠ 0)
    (hT : ∀ᶠ i in l, TouchingPair (signedProfile A (x i) (N i) 1) (V i) (U i))
    {z : ℝ}
    (hgap : signedProfile A 0 n 1 v + fderiv ℝ (signedProfile A 0 n 1) v w*z +
      (flatSlopeSecond A n v w/2)*z^2 < signedProfile A 0 n 1 (v+z • w)) : False := by
  let s (i : ι) := (a i)⁻¹*b i
  have hminor : Continuous (fun p : Coord3 × Coord3 => minor p.1 p.2) := by
    unfold minor
    fun_prop
  have hlim₀ := hminor.continuousAt.tendsto.comp (hV.prodMk_nhds hU)
  have hlim₁ := hminor.continuousAt.tendsto.comp (hU.prodMk_nhds hW)
  have hzero : minor v (c • v) = 0 := by
    simp only [minor,Pi.smul_apply,smul_eq_mul]
    ring
  have hnon : minor (c • v) w = c*minor v w := by
    simp only [minor,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hzero] at hlim₀
  rw [hnon] at hlim₁
  have hmul := mul_ne_zero hc hd
  have hlim := (hlim₁.inv₀ hmul).mul hlim₀
  rw [mul_zero] at hlim
  have hdet := hlim₁.eventually (isOpen_ne.mem_nhds hmul)
  have ha' : ∀ᶠ i in l, a i ≠ 0 := by
    filter_upwards [hframe,hdet] with i hi hD he
    apply hD
    change minor (U i) (W i) = 0
    rw [hi.1,he,zero_smul,zero_add]
    simp only [minor,Pi.smul_apply,smul_eq_mul]
    ring
  have hS : Tendsto s l (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [hframe,hdet,ha'] with i hi hD ha
    have h₁ : minor (U i) (W i) = a i*minor (V i) (W i) := by
      rw [hi.1]
      simp only [minor,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have h₂ : minor (V i) (U i) = b i*minor (V i) (W i) := by
      rw [hi.1]
      simp only [minor,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change (minor (U i) (W i))⁻¹*minor (V i) (U i) = s i
    rw [h₁,h₂]
    have hD' : minor (V i) (W i) ≠ 0 := by
      intro H
      apply hD
      change minor (U i) (W i) = 0
      rw [h₁,H,mul_zero]
    dsimp [s]
    field_simp [ha,hD']
    ring
  have hv : v ≠ 0 := fun he => hd (by simp [he,minor])
  have hs' : ∀ᶠ i in l, s i ≠ 0 := by
    filter_upwards [ha',hframe] with i ha hi
    exact mul_ne_zero (inv_ne_zero ha) hi.2
  apply actual_no_merging_contacts hhom hC hx hV hW hN hv hS hs' ?_ hgap
  have hv' := (hx.prodMk_nhds hV).eventually
    ((hC v hv).eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))
  have hcv : c • v ≠ 0 := smul_ne_zero hc hv
  have hu' := (hx.prodMk_nhds hU).eventually
    ((hC (c • v) hcv).eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))
  filter_upwards [hT,hframe,ha',hv',hu'] with i htouch hi ha hiV hiU
  have hdiff (d : Coord3) (h : ContDiffAt ℝ 2 A (x i,d)) :
      DifferentiableAt ℝ (signedProfile A (x i) (N i) 1) d := by
    unfold signedProfile
    exact ((N i).differentiableAt.comp _ ((h.differentiableAt (by norm_num)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id))).const_mul _
  have hp (k : ℝ) (w : Coord3) :
      signedProfile A (x i) (N i) 1 (k • w) = k^2*signedProfile A (x i) (N i) 1 w := by
    simp only [signedProfile,hhom,map_smul,smul_eq_mul]
    ring
  exact touchingPair_centered htouch hi.1 ha hp (hdiff _ hiV) (hdiff _ hiU)

/-- At two separated limiting contacts, the signed profiles are tested against
the same chord direction. Reversing its representative changes neither test. -/
theorem touchingPair_two_endpoint_limits {ι : Type*} {l : Filter ι} [NeBot l]
    (hhom : ∀ (x v : Coord3) (c : ℝ), A (x,c • v) = c^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {x₁ x₂ V₁ V₂ U₁ U₂ : ι → Coord3}
    {N₁ N₂ : ι → Coord3 →L[ℝ] ℝ} {N : Coord3 →L[ℝ] ℝ}
    {v₁ v₂ u : Coord3} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hu : u ≠ 0)
    (hx₁ : Tendsto x₁ l (𝓝 0)) (hx₂ : Tendsto x₂ l (𝓝 0))
    (hV₁ : Tendsto V₁ l (𝓝 v₁)) (hV₂ : Tendsto V₂ l (𝓝 v₂))
    (hU₁ : Tendsto U₁ l (𝓝 u)) (hU : Tendsto (fun i => U₁ i+U₂ i) l (𝓝 0))
    (hN₁ : Tendsto N₁ l (𝓝 N)) (hN₂ : Tendsto N₂ l (𝓝 N))
    (hT₁ : ∀ᶠ i in l, TouchingPair (signedProfile A (x₁ i) (N₁ i) 1) (V₁ i) (U₁ i))
    (hT₂ : ∀ᶠ i in l, TouchingPair (signedProfile A (x₂ i) (N₂ i) 1) (V₂ i) (U₂ i)) :
    TouchingPair (signedProfile A 0 N 1) v₁ u ∧ TouchingPair (signedProfile A 0 N 1) v₂ u := by
  have hU₂ : Tendsto U₂ l (𝓝 (-u)) := by
    simpa only [add_sub_cancel_left,zero_sub] using hU.sub hU₁
  refine ⟨touchingPair_tendsto hhom hC hx₁ hV₁ hU₁ hv₁ hu hN₁ hT₁,?_⟩
  have h := touchingPair_tendsto hhom hC hx₂ hV₂ hU₂ hv₂ (neg_ne_zero.mpr hu) hN₂ hT₂
  have hd (a : Coord3) (ha : a ≠ 0) :
      DifferentiableAt ℝ (signedProfile A 0 N 1) a := by
    unfold signedProfile
    exact (N.differentiableAt.comp _ (((hC a ha).differentiableAt (by norm_num)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id))).const_mul _
  have hp (k : ℝ) (w : Coord3) : signedProfile A 0 N 1 (k • w) = k^2*signedProfile A 0 N 1 w := by
    simp only [signedProfile,hhom,map_smul,smul_eq_mul]
    ring
  simpa only [one_smul,neg_smul,neg_neg] using
    h.rescale hp (hd _ hv₂) (hd _ (neg_ne_zero.mpr hu)) one_ne_zero
      (show (-1 : ℝ) ≠ 0 by norm_num)

/-- Two different edge labels cannot have the same signed partner.
A candidate requires the base direction and fixes the sign at its interior. -/
theorem distinct_arcs_no_common_signed_partner {D : Type*} {β : D}
    {F : Bool → Fin 3 → D}
    (hinj : ∀ s, Function.Injective (F s)) (hbase : ∀ s e, F s e ≠ β)
    {i j : Sum (Fin 3) Bool} (hij : i ≠ j) (s : Bool) (d : D)
    (hi : Sum.elim (fun e => d = F s e) (fun sign => s = sign ∧ d = β) i)
    (hj : Sum.elim (fun e => d = F s e) (fun sign => s = sign ∧ d = β) j) : False := by
  cases i with
  | inl e =>
    cases j with
    | inl f => exact hij (congrArg Sum.inl (hinj s (hi.symm.trans hj)))
    | inr sign => exact hbase s e (hi.symm.trans hj.2)
  | inr sign =>
    cases j with
    | inl e => exact hbase s e (hj.symm.trans hi.2)
    | inr otherSign => exact hij (congrArg Sum.inr (hi.1.symm.trans hj.1))

/-- Passing both actual contact tests to the limit rules out distinct arc
interiors once the two flat partner rules are identified. -/
theorem no_distinct_arc_interior_limits {ι : Type*} {l : Filter ι} [NeBot l]
    (hhom : ∀ (x v : Coord3) (c : ℝ), A (x,c • v) = c^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {x₁ x₂ V₁ V₂ U₁ U₂ : ι → Coord3}
    {N₁ N₂ : ι → Coord3 →L[ℝ] ℝ} {N : Coord3 →L[ℝ] ℝ}
    {v₁ v₂ u : Coord3} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hu : u ≠ 0)
    (hx₁ : Tendsto x₁ l (𝓝 0)) (hx₂ : Tendsto x₂ l (𝓝 0))
    (hV₁ : Tendsto V₁ l (𝓝 v₁)) (hV₂ : Tendsto V₂ l (𝓝 v₂))
    (hU₁ : Tendsto U₁ l (𝓝 u)) (hU : Tendsto (fun i => U₁ i+U₂ i) l (𝓝 0))
    (hN₁ : Tendsto N₁ l (𝓝 N)) (hN₂ : Tendsto N₂ l (𝓝 N))
    (hT₁ : ∀ᶠ i in l, TouchingPair (signedProfile A (x₁ i) (N₁ i) 1) (V₁ i) (U₁ i))
    (hT₂ : ∀ᶠ i in l, TouchingPair (signedProfile A (x₂ i) (N₂ i) 1) (V₂ i) (U₂ i))
    {D : Type*} {β : D} {F : Bool → Fin 3 → D}
    (hinj : ∀ s, Function.Injective (F s)) (hbase : ∀ s e, F s e ≠ β)
    {i j : Sum (Fin 3) Bool} (hij : i ≠ j) (s : Bool) (d : D)
    (hi : TouchingPair (signedProfile A 0 N 1) v₁ u →
      Sum.elim (fun e => d = F s e) (fun sign => s = sign ∧ d = β) i)
    (hj : TouchingPair (signedProfile A 0 N 1) v₂ u →
      Sum.elim (fun e => d = F s e) (fun sign => s = sign ∧ d = β) j) : False := by
  obtain ⟨h₁,h₂⟩ := touchingPair_two_endpoint_limits hhom hC hv₁ hv₂ hu hx₁ hx₂ hV₁ hV₂
    hU₁ hU hN₁ hN₂ hT₁ hT₂
  exact distinct_arcs_no_common_signed_partner hinj hbase hij s d (hi h₁) (hj h₂)

private theorem nonzero_of_close {m n : Coord3 →L[ℝ] ℝ} (hm : m ≠ 0)
    (hc : ‖n-m‖ ≤ (1/2 : ℝ)*‖m‖) : n ≠ 0 := by
  rintro rfl
  rw [zero_sub,norm_neg] at hc
  linarith [norm_pos_iff.mpr hm]

/-- Actual two-ended support transport supplies the parent step in finite-stage
descent in every sufficiently small chord-closed trap. -/
theorem actual_supported_hull_subset (g : ShortExponential A 0) (hreg : LocalC11 A)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v)) :
    ∃ R > 0, ∀ {Q K generators : Set Coord3}, Q ⊆ ball 0 R →
      ChordClosed g Q → generators ⊆ Q → generators ∩ {x | HasSupport Q x} ⊆ K →
      (∀ a ∈ Q ∩ K, ∀ b ∈ Q ∩ K, ∀ t ∈ Ioo (0 : ℝ) 1,
        HasSupport Q (g.segment (a,b) t) → g.segment (a,b) t ∈ K) →
      hull (interpolation g) generators ∩ {x | HasSupport Q x} ⊆ K := by
  have h := short_support_both_endpoints g hreg hhom (1/2) (by norm_num)
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨R,hR,?_⟩
  intro Q K generators hQball hQ hgen hgenK hjoin
  have hH : hull (interpolation g) generators ⊆ Q :=
    hull_minimal _ _ hgen (fun a ha b hb t => (hQ (a,b) ha hb).2 t t.2)
  have hst (n : ℕ) : stage (interpolation g) generators n ⊆ Q :=
    fun _ hx => hH (mem_iUnion.mpr ⟨n,hx⟩)
  have hS (n : ℕ) : stage (interpolation g) generators n ∩ {x | HasSupport Q x} ⊆ K := by
    induction n with
    | zero => exact hgenK
    | succ n ih =>
      intro x hx
      by_cases hp : x ∈ stage (interpolation g) generators n
      · exact ih ⟨hp,hx.2⟩
      obtain ⟨a,ha,b,hb,t,hxEq⟩ := hx.1.resolve_left (fun q => hp q)
      subst x
      have haQ := hst n ha
      have hbQ := hst n hb
      have hab := (hQ (a,b) haQ hbQ).1
      by_cases ht₀ : (t : ℝ) = 0
      · have H : interpolation g a b t = a := by
          rw [interpolation,ht₀,g.segment_zero hab]
        simpa only [H] using ih ⟨ha,by simpa only [H] using hx.2⟩
      by_cases ht₁ : (t : ℝ) = 1
      · have H : interpolation g a b t = b := by
          rw [interpolation,ht₁,g.segment_one hab]
        simpa only [H] using ih ⟨hb,by simpa only [H] using hx.2⟩
      have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht₀),lt_of_le_of_ne t.2.2 ht₁⟩
      have hpair : (a,b) ∈ ball ((0 : Coord3),0) R := by
        rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
        exact ⟨hQball haQ,hQball hbQ⟩
      obtain ⟨m,hm,hms⟩ := hx.2
      obtain ⟨m₁,m₂,h₁,h₂,hc₁,hc₂,_,_⟩ := hball hpair t ht Q haQ hbQ hQ m hms
      exact hjoin a ⟨haQ, ih ⟨ha,⟨m₁,nonzero_of_close hm hc₁,h₁⟩⟩⟩
        b ⟨hbQ, ih ⟨hb,⟨m₂,nonzero_of_close hm hc₂,h₂⟩⟩⟩ t ht ⟨m,hm,hms⟩
  rintro x ⟨hx,hxS⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact hS n ⟨hn,hxS⟩

/-- A supported point in the closure outside the candidate arcs is missing
from the ordinary hull whenever the supported-join exclusions hold. -/
theorem actual_hull_nonclosed_of_missing_supported_point
    (g : ShortExponential A 0) (hreg : LocalC11 A)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v)) :
    ∃ R > 0, ∀ {K generators : Set Coord3},
      let H := hull (interpolation g) generators
      let Q := closure H
      Q ⊆ ball 0 R → ChordClosed g Q → generators ∩ {x | HasSupport Q x} ⊆ K →
      (∀ a ∈ Q ∩ K, ∀ b ∈ Q ∩ K, ∀ t ∈ Ioo (0 : ℝ) 1,
        HasSupport Q (g.segment (a,b) t) → g.segment (a,b) t ∈ K) →
      (∃ q ∈ Q, HasSupport Q q ∧ q ∉ K) → ¬ IsClosed H := by
  obtain ⟨R,hR,hd⟩ := actual_supported_hull_subset g hreg hhom
  refine ⟨R,hR,?_⟩
  intro K generators H Q hball hQ hgen hjoin hmissing hclosed
  have hgenQ : generators ⊆ Q := fun x hx => subset_closure (mem_iUnion.mpr ⟨0,hx⟩ : x ∈ H)
  obtain ⟨q,hq,hS,hnK⟩ := hmissing
  exact hnK (hd hball hQ hgenQ hgen hjoin ⟨(hclosed.closure_eq ▸ hq : q ∈ H),hS⟩)

end Descent

end
end KKM.SprayMovingPlanes

#print axioms KKM.SprayMovingPlanes.actual_crossing_frame
#print axioms KKM.SprayMovingPlanes.same_vertical_sign
#print axioms KKM.SprayMovingPlanes.opposed_endpoint_logs
#print axioms KKM.SprayMovingPlanes.normalized_log_subsequence
#print axioms KKM.SprayMovingPlanes.actual_no_merging_contacts
#print axioms KKM.SprayMovingPlanes.actual_no_merging_in_crossing_frames
#print axioms KKM.SprayMovingPlanes.touchingPair_two_endpoint_limits
#print axioms KKM.SprayMovingPlanes.distinct_arcs_no_common_signed_partner
#print axioms KKM.SprayMovingPlanes.no_distinct_arc_interior_limits
#print axioms KKM.SprayMovingPlanes.actual_hull_nonclosed_of_missing_supported_point
