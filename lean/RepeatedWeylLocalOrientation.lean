import RepeatedWeylCoordinate
import Mathlib.LinearAlgebra.Orientation

open Set Filter
open scoped Topology ContDiff InnerProductSpace Matrix
open KKM KKM.GaussLemma KKM.CoordinateCurvature KKM.EinsteinRepeatedJacobi

namespace KKM.RepeatedWeylLocalOrientation

open GaussLemma EinsteinWeylFrameDerivative EinsteinRepeatedJacobi
open EinsteinRepeatedWeylHull EinsteinHodgeFrameTransport
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth metric has a smoothly varying orthonormal frame extending
any specified orthonormal frame at the marked point. The construction
preserves the frame at the center. -/
theorem exists_smooth_metric_frame (m : MetricConnection E) (p : E)
    (hd : m.domain ∈ 𝓝 p) (hg : ContDiffAt ℝ ∞ m.g p)
    (n : ℕ) (b : Fin n → E)
    (hb : ∀ i j, m.g p (b i) (b j) = if i = j then 1 else 0) :
    ∃ f : E → Fin n → E, (∀ i, f p i = b i) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun x => f x i) p) ∧
      ∀ᶠ x in 𝓝 p, ∀ i j, m.g x (f x i) (f x j) = if i = j then 1 else 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i,fun i => i.elim0,fun i => i.elim0,?_⟩
    exact Filter.Eventually.of_forall fun _ i => i.elim0
  | succ n ih =>
    let c : Fin n → E := fun i => b i.castSucc
    let w := b (Fin.last n)
    obtain ⟨f,hcenter,hf,hortho⟩ := ih c (fun i j => by simpa [c] using hb i.castSucc j.castSucc)
    let a (x : E) := w - ∑ i : Fin n, m.g x (f x i) w • f x i
    have ha₀ : a p = w := by
      have h (i : Fin n) : m.g p (f p i) w = 0 := by
        rw [hcenter]
        exact (hb i.castSucc (Fin.last n)).trans (if_neg (Fin.castSucc_ne_last i))
      simp [a,h]
    have hpair₀ : m.g p (a p) (a p) = 1 := by rw [ha₀]; simp [w,hb]
    have ha : ContDiffAt ℝ ∞ a p := by
      apply contDiffAt_const.sub
      exact ContDiffAt.sum fun i _ => ((hg.clm_apply (hf i)).clm_apply contDiffAt_const).smul (hf i)
    let q (x : E) := m.g x (a x) (a x)
    have hq : ContDiffAt ℝ ∞ q p := (hg.clm_apply ha).clm_apply ha
    have hq₀ : q p = 1 := hpair₀
    have hqpos : ∀ᶠ x in 𝓝 p, 0 < q x :=
      hq.continuousAt.eventually (Ioi_mem_nhds (by rw [hq₀]; norm_num))
    let z (x : E) := (Real.sqrt (q x))⁻¹ • a x
    have hz₀ : z p = w := by simp [z,hq₀,ha₀]
    have hz : ContDiffAt ℝ ∞ z p :=
      ((hq.sqrt (by rw [hq₀]; norm_num)).inv (by rw [hq₀,Real.sqrt_one]; norm_num)).smul ha
    let out (x : E) := Fin.snoc (α := fun _ => E) (f x) (z x)
    refine ⟨out,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [out] using hz₀
      | cast i => simpa [out,c] using hcenter i
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [out] using hz
      | cast i => simpa [out] using hf i
    · filter_upwards [hortho,hqpos,hd] with x horth hq' hdom
      have horth' (i : Fin n) : m.g x (f x i) (a x) = 0 := by
        have hsum :
            (∑ j : Fin n, m.g x (f x j) w * m.g x (f x i) (f x j)) =
              m.g x (f x i) w := by
          simp [horth]
        simp only [a, map_sub,map_sum,map_smul,smul_eq_mul,hsum,sub_self]
      have hcross (i : Fin n) : m.g x (f x i) (z x) = 0 := by
        simp [z,horth' i]
      have hnorm : m.g x (z x) (z x) = 1 := by
        simp only [z,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
        change (Real.sqrt (q x))⁻¹ * ((Real.sqrt (q x))⁻¹ * q x) = 1
        rw [← Real.sq_sqrt hq'.le,pow_two]
        field_simp [(Real.sqrt_pos.mpr hq').ne']
      intro i j
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => simpa [out] using hnorm
        | cast j =>
          simp only [out,Fin.snoc_last,Fin.snoc_castSucc,if_neg (Ne.symm (Fin.castSucc_ne_last j))]
          exact (m.symmetric x hdom _ _).trans (hcross j)
      | cast i =>
        cases j using Fin.lastCases with
        | last => simpa [out,Fin.castSucc_ne_last] using hcross i
        | cast j => simpa [out] using horth i j

/-- The orientation is fixed on the coordinate vector space by `B`.
Only its sign is used; `B` need not be orthonormal. -/
def PositiveFrame (B : Basis I4 ℝ E) (e : I4 → E) : Prop := 0 < B.det e

private theorem frame_det_ne (B : Basis I4 ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (e : I4 → E) (hd : Module.finrank ℝ E = 4)
    (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0) : B.det e ≠ 0 := by
  classical
  obtain ⟨C,hC,_⟩ := SmoothMetricFrames.exists_metric_basis g hd he
  rw [Basis.det_apply, ← show (C : I4 → E) = e from funext hC]
  apply Matrix.det_ne_zero_of_left_inverse (B := C.toMatrix B)
  rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]

private theorem exists_positive_pairing_frame (B : Basis I4 ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hd : Module.finrank ℝ E = 4) (e : I4 → E)
    (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0) :
    ∃ f : I4 → E, (∀ i j, g (f i) (f j) = if i = j then 1 else 0) ∧ PositiveFrame B f := by
  classical
  have hn := frame_det_ne B g e hd he
  by_cases hp : 0 < B.det e
  · exact ⟨e,he,hp⟩
  · refine ⟨e ∘ ⇑(Equiv.swap (0 : I4) 1), ?_, ?_⟩
    · intro i j
      simpa only [Function.comp_apply, Equiv.apply_eq_iff_eq] using he ((Equiv.swap 0 1) i) ((Equiv.swap 0 1) j)
    · change 0 < B.det (e ∘ ⇑(Equiv.swap (0 : I4) 1))
      rw [B.det.map_swap e (by decide : (0 : I4) ≠ 1)]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hn)

private theorem positive_eventually (B : Basis I4 ℝ E) {f : E → I4 → E} {p : E}
    (hf : ∀ i, ContinuousAt (fun x => f x i) p) (hp : PositiveFrame B (f p)) :
    ∀ᶠ x in 𝓝 p, PositiveFrame B (f x) := by
  have hm : ContinuousAt (fun x => B.toMatrix (f x)) p := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact ((B.coord i).continuous_of_finiteDimensional.continuousAt).comp (hf j)
  have hd : ContinuousAt (fun x => (B.toMatrix (f x)).det) p :=
    continuous_id.matrix_det.continuousAt.comp hm
  change ∀ᶠ x in 𝓝 p, 0 < (B.toMatrix (f x)).det
  exact hd (Ioi_mem_nhds (show 0 < (B.toMatrix (f p)).det from hp))

/-- A positive metric and the Einstein equation produce a smooth oriented
Einstein frame locally; the orientation is the fixed coordinate orientation `B`. -/
theorem exists_local_oriented_einstein_frame (m : MetricConnection E)
    (B : Basis I4 ℝ E) (hdim : Module.finrank ℝ E = 4) (p : E) (κ : ℝ)
    (hdom : IsOpen m.domain) (hp : p ∈ m.domain)
    (hg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ m.g x)
    (hΓ : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ m.Γ x)
    (hpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (he : ∀ᶠ x in 𝓝 p, ∀ u v,
      AffineProjectiveRigidity.ricci (AffineProjectiveRigidity.curvature m.Γ x) u v = κ * m.g x u v) :
    ∃ f : E → I4 → E, (∀ i, ContDiffAt ℝ ∞ (fun x => f x i) p) ∧
      ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (f x) ∧ PositiveFrame B (f x) := by
  classical
  obtain ⟨e,hE⟩ := EinsteinPolarPointwise.exists_einstein_frame m hdim (hdom.mem_nhds hp)
    (hg.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)) hΓ.self_of_nhds (hpos p hp) he.self_of_nhds
  obtain ⟨b,hb,hbpos⟩ := exists_positive_pairing_frame B (m.g p) hdim e hE.ortho
  obtain ⟨f,hfp,hfs,hfo⟩ := exists_smooth_metric_frame m p (hdom.mem_nhds hp) hg.self_of_nhds 4 b hb
  have hfp' : f p = b := funext hfp
  have hpos' := positive_eventually B (fun i => (hfs i).continuousAt) (hfp' ▸ hbpos)
  refine ⟨f,hfs,?_⟩
  filter_upwards [hdom.mem_nhds hp,hg,hΓ,he,hfo,hpos'] with x hx hxg hxΓ hxe hxo hxp
  exact ⟨SmoothMetricFrames.einstein_frame_of_pairings m hdim (hdom.mem_nhds hx)
    (hxg.of_le (WithTop.coe_le_coe.mpr le_top)) hxΓ (hpos x hx) hxo hxe,hxp⟩

private theorem frame_change_positive (B : Basis I4 ℝ E) (m : MetricConnection E)
    {x : E} {e f : I4 → E} (he : EinsteinFrameAt m κ x e) (hf : EinsteinFrameAt m κ x f)
    (hbe : PositiveFrame B e) (hbf : PositiveFrame B f)
    (hd : Module.finrank ℝ E = 4) : (frameMatrix (m.g x) e f).det = 1 := by
  classical
  obtain ⟨C,hC,hcoeff⟩ := SmoothMetricFrames.exists_metric_basis (m.g x) hd he.ortho
  have hmat : frameMatrix (m.g x) e f = C.toMatrix f := by
    ext i j
    exact (hcoeff (f j) i).symm
  have hdet : B.det f = B.det e * (frameMatrix (m.g x) e f).det := by
    rw [Basis.det_apply, ← Basis.toMatrix_mul_toMatrix B C f, Matrix.det_mul,
      ← hmat, Basis.det_apply, ← show (C : I4 → E) = e from funext hC]
  have hpos : 0 < (frameMatrix (m.g x) e f).det := by
    have hh : 0 < B.det e * (frameMatrix (m.g x) e f).det := hdet ▸ hbf
    exact (mul_pos_iff.mp hh).resolve_right (fun h => (not_lt_of_ge hbe.le) h.1) |>.2
  have ho := frameMatrix_orthogonal (m.g x) e f he.frame hf.ortho
  have hs : (frameMatrix (m.g x) e f).det ^ 2 = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, pow_two] using congrArg Matrix.det ho
  nlinarith

private theorem transport_test (B : Basis I4 ℝ E) (m : MetricConnection E)
    {κ : ℝ} {x : E} {e f : I4 → E} (he : EinsteinFrameAt m κ x e) (hf : EinsteinFrameAt m κ x f)
    (hbe : PositiveFrame B e) (hbf : PositiveFrame B f) (hdim : Module.finrank ℝ E = 4)
    (hm : ∀ j k, KKM.GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) (-1) (-1) j k = 0)
    (hr : ∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock m (fun _ => e) x = repeatedBlock n (2*d/3) (-d/3)) :
    (∀ j k, KKM.GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x f) (-1) (-1) j k = 0) ∧
    (∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock m (fun _ => f) x = repeatedBlock n (2*d/3) (-d/3)) ∧
    blockNorm (positiveWeylBlock m (fun _ => f) x) =
      blockNorm (positiveWeylBlock m (fun _ => e) x) := by
  obtain ⟨n,d,hn,hd,hR⟩ := hr
  obtain ⟨_,hn',htr⟩ := actual_repeated_frame_transport m κ e f he.frame hf.frame hf.ortho
    (frame_change_positive B m he hf hbe hbf hdim) he.domain he.smooth he.symbols he.einstein
    n hn (2*d/3) (-d/3) hm hR
  let n' := hodgeChange 1 (frameMatrix (m.g x) e f) *ᵥ n
  have hR' : positiveWeylBlock m (fun _ => f) x = repeatedBlock n' (2*d/3) (-d/3) := by
    ext i j
    have ht := htr 1 1 i j
    norm_num at ht
    simpa [positiveWeylBlock,n'] using ht
  exact ⟨fun j k => by simpa using htr (-1) (-1) j k, ⟨n',d,hn',hd,hR'⟩,
    by rw [hR,hR',blockNorm_repeated n hn d,blockNorm_repeated n' hn' d]⟩

/-- The algebraic test in the fixed local orientation. It quantifies over
point frames only; no reference frame field is supplied. -/
def OneSidedRepeated (m : MetricConnection E) (B : Basis I4 ℝ E) (κ : ℝ) (x : E) : Prop :=
  ∀ e : I4 → E, EinsteinFrameAt m κ x e → PositiveFrame B e →
    (∀ j k, KKM.GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x e) (-1) (-1) j k = 0) ∧
    positiveWeylBlock m (fun _ => e) x ≠ 0 ∧
    ¬ EinsteinPolarClassification.SimpleSpectrum (positiveWeylBlock m (fun _ => e) x)

/-- The block norm, evaluated in a point frame of the chosen orientation.
The fallback value is irrelevant on the positive Einstein neighborhood. -/
noncomputable def weylScale (m : MetricConnection E) (B : Basis I4 ℝ E) (κ : ℝ) (x : E) : ℝ := by
  classical
  exact if h : ∃ e, EinsteinFrameAt m κ x e ∧ PositiveFrame B e then
    blockNorm (positiveWeylBlock m (fun _ => h.choose) x) else 0

private theorem repeated_of_test (m : MetricConnection E) {κ : ℝ} {x : E} {e : I4 → E}
    (he : EinsteinFrameAt m κ x e) (hn : positiveWeylBlock m (fun _ => e) x ≠ 0)
    (hs : ¬ EinsteinPolarClassification.SimpleSpectrum (positiveWeylBlock m (fun _ => e) x)) :
    ∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      positiveWeylBlock m (fun _ => e) x = repeatedBlock n (2*d/3) (-d/3) := by
  have hE := EinsteinPolarMetric.actual_einstein m he
  have hW : EinsteinPolarClassification.positiveBlock (EinsteinPolarMetric.frameRiemann m x e) κ =
      positiveWeylBlock m (fun _ => e) x := by
    rw [EinsteinPolarClassification.positiveBlock,EinsteinPolarMetric.actual_weyl m he]
    rfl
  rw [← hW] at hn hs ⊢
  exact EinsteinPolarPaper.positive_repeated_block hE hn hs

theorem weylScale_eq (B : Basis I4 ℝ E) (m : MetricConnection E) {κ : ℝ} {x : E}
    (hdim : Module.finrank ℝ E = 4) (hw : OneSidedRepeated m B κ x)
    {e : I4 → E} (he : EinsteinFrameAt m κ x e) (hbe : PositiveFrame B e) :
    weylScale m B κ x = blockNorm (positiveWeylBlock m (fun _ => e) x) := by
  classical
  have h : ∃ f, EinsteinFrameAt m κ x f ∧ PositiveFrame B f := ⟨e,he,hbe⟩
  let f := h.choose
  have hf : EinsteinFrameAt m κ x f := h.choose_spec.1
  have hbf : PositiveFrame B f := h.choose_spec.2
  obtain ⟨hm,hn,hs⟩ := hw f hf hbf
  have ht := (transport_test B m hf he hbf hbe hdim hm (repeated_of_test m hf hn hs)).2.2
  simpa only [weylScale, dif_pos h] using ht.symm

open ManifoldLength ShortGeodesicChart EinsteinRepeatedAmbientHull MaximizingHullContact

set_option maxHeartbeats 2400000 in
/-- The repeated-Weyl hull theorem with a fixed local coordinate orientation.
The frame field is constructed from the metric; `B` specifies only orientation. -/
theorem ambient_hulls_of_oriented_metric {ι M : Type} [TopologicalSpace M] [T2Space M]
    [CompleteSpace E] (G : SmoothRiemannianAtlas ι E M) (i : ι) (p : M)
    (hp : p ∈ (G.chart i).source) (hdim : Module.finrank ℝ E = 4)
    (B : Basis I4 ℝ E) (κ : ℝ)
    (he : ∀ᶠ x in 𝓝 (G.chart i p), ∀ u v,
      AffineProjectiveRigidity.ricci (AffineProjectiveRigidity.curvature
        (G.toMetricAtlas.metric i).Γ x) u v = κ * (G.toMetricAtlas.metric i).g x u v)
    (hw : ∀ᶠ x in 𝓝 (G.chart i p), OneSidedRepeated (G.toMetricAtlas.metric i) B κ x)
    (hcrit : fderiv ℝ (fun x => Real.log (weylScale (G.toMetricAtlas.metric i) B κ x) / 3)
      (G.chart i p) ≠ 0) :
    ∃ (A : MetricAtlas (ι ⊕ M) E M) (_ : AtlasRefinement G.toMetricAtlas A)
      (q : PartialHomeomorph E E) (L : E ≃L[ℝ] E),
      let j := Sum.inr (α := ι) p
      A.chart j = (G.chart i).trans q.symm ∧ (∀ x, q x = L x + G.chart i p) ∧
      (0 : E) ∈ (A.chart j).target ∧ (A.chart j).symm 0 = p ∧
      (∀ a b, (G.toMetricAtlas.metric i).g (G.chart i p) (L a) (L b) = ⟪a,b⟫_ℝ) ∧
      ∃ (g : ShortExponential (christoffelAcceleration (A.metric j).Γ) (0 : E)) (u v : E),
        OrthonormalPair u v ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
          let H := hull G.toMetricAtlas ((A.chart j).symm '' corner g r u v)
          IsCompact (closure H) ∧ ¬ IsClosed H ∧
            ∃ z ∈ closure H, z ∉ H ∧
            ∀ a ∈ closure H, ∀ b ∈ closure H, a ≠ b →
              ∀ D : AffineChord G.toMetricAtlas a b, D.Minimizing →
                ∀ t ∈ Ioo 0 (1 : ℝ), D.pos t ≠ z := by
  let m := G.toMetricAtlas.metric i
  let z := G.chart i p
  have hz : z ∈ (G.chart i).target := (G.chart i).map_source hp
  have hdom : IsOpen m.domain := by rw [G.toMetricAtlas.domain i]; exact (G.chart i).open_target
  have hp' : z ∈ m.domain := G.toMetricAtlas.domain i ▸ hz
  have hg : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ m.g x :=
    eventually_of_mem ((G.chart i).open_target.mem_nhds hz) (G.g_smooth i)
  have hΓ : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ m.Γ x :=
    eventually_of_mem ((G.chart i).open_target.mem_nhds hz) fun x hx =>
      (CubicHullLocalTrap.smooth_atlas_connection G i x hx).differentiableAt (by simp)
  obtain ⟨f,hfs,hEf⟩ := exists_local_oriented_einstein_frame m B hdim z κ hdom hp' hg hΓ
    (fun x hx => G.toMetricAtlas.positive i x ((G.toMetricAtlas.domain i) ▸ hx)) he
  have hmf : ∀ᶠ x in 𝓝 z, ∀ j k,
      KKM.GibbonsHawkingFamily.chiralBlock (metricWeylTensor m x (f x)) (-1) (-1) j k = 0 := by
    filter_upwards [hEf,hw] with x hx hwx
    exact (hwx (f x) hx.1 hx.2).1
  have hspec : ∀ᶠ x in 𝓝 z, positiveWeylBlock m f x ≠ 0 ∧
      ¬ EinsteinPolarClassification.SimpleSpectrum (positiveWeylBlock m f x) := by
    filter_upwards [hEf,hw] with x hx hwx
    exact (hwx (f x) hx.1 hx.2).2
  have hlog : (fun x => Real.log (blockNorm (positiveWeylBlock m f x)) / 3) =ᶠ[𝓝 z]
      (fun x => Real.log (weylScale m B κ x) / 3) := by
    filter_upwards [hEf,hw] with x hx hwx
    rw [weylScale_eq B m hdim hwx hx.1 hx.2]
    rfl
  have hcrit' : fderiv ℝ (fun x => Real.log (blockNorm (positiveWeylBlock m f x)) / 3) z ≠ 0 := by
    rw [hlog.fderiv_eq]
    exact hcrit
  exact RepeatedWeylCoordinate.ambient_hulls_at_point G i p hp hdim κ f
    (hEf.mono fun _ h => h.1) (fun j => (hfs j).continuousAt) hmf hspec
    hcrit'

#print axioms exists_smooth_metric_frame
#print axioms exists_local_oriented_einstein_frame
#print axioms weylScale_eq
#print axioms ambient_hulls_of_oriented_metric

end KKM.RepeatedWeylLocalOrientation
