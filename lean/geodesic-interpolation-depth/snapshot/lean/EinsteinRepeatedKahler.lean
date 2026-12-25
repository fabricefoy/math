import EinsteinConformalMetric
import EinsteinWeylFrameDerivative
import EinsteinHodgeFrameTransport

/-! Construct the conformal metric and parallel eigenaxis from the
Einstein Weyl blocks in compatible moving frames. -/

open Filter Set ContinuousLinearMap
open scoped Topology Matrix BigOperators

namespace KKM.EinsteinRepeatedKahler

open GaussLemma WeylJacobiCompression EinsteinKahlerAxis EinsteinRepeatedJacobi
  EinsteinConformalMetric EinsteinWeylFrameDerivative EinsteinHarmonicWeylAxis
  EinsteinRepeatedHull GibbonsHawkingFamily ParallelJacobi EinsteinHodgeFrameTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def line (x X : E) (t : ℝ) := x + t • X

private theorem line_deriv (x X : E) : HasDerivAt (line x X) X 0 := by
  simpa only [line,id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add x

/-- The same signed simple Weyl form expressed in a frame on a test
line, with the frame parallel to first order at its base. -/
structure WeylRayFrame (m : MetricConnection E) (κ : ℝ) (x : E) (e : I4 → E)
    (I : E → E →L[ℝ] E) (d : E → ℝ) (n₀ : I3 → ℝ) (a : I4) where
  frame : ℝ → I4 → E
  coeff : ℝ → I3 → ℝ
  base_frame : frame 0 = e
  base_coeff : coeff 0 = n₀
  velocity : ∀ j, HasDerivAt (fun t => frame t j) (-m.Γ x (e a) (frame 0 j)) 0
  differentiable : ∀ j, DifferentiableAt ℝ (fun t => coeff t j) 0
  unit : ∀ᶠ t in 𝓝 0, coeff t ⬝ᵥ coeff t = 1
  blocks : ∀ᶠ t in 𝓝 0,
    let y := line x (e a) t
    EinsteinFrameAt m κ y (frame t) ∧
    (∀ i j, chiralBlock (metricWeylTensor m y (frame t)) (-1) (-1) i j = 0) ∧
    chiralBlock (metricWeylTensor m y (frame t)) 1 1 =
      repeatedBlock (coeff t) (2 * d y / 3) (-d y / 3)
  form : ∀ᶠ t in 𝓝 0, ∀ i j,
    let y := line x (e a) t
    m.g y (I y (frame t i)) (frame t j) = ∑ k, coeff t k * selfDualCoeff k i j

/-- The comparison frame exists along each line. It preserves the
metric pairing on a neighborhood of the base, where it is parallel to
first order and equal to the specified frame at the base. -/
theorem exists_orthonormal_parallel_line [CompleteSpace E] [FiniteDimensional ℝ E]
    (m : MetricConnection E) {x : E} (X : E) (e : I4 → E)
    (hdom : m.domain ∈ 𝓝 x) (hΓ : ∀ᶠ y in 𝓝 x, ContinuousAt m.Γ y)
    (he : MetricFrame (m.g x) e)
    (ho : ∀ i j, m.g x (e i) (e j) = if i = j then 1 else 0) :
    ∃ F : ℝ → I4 → E, F 0 = e ∧
      (∀ i, HasDerivAt (fun t => F t i) (-m.Γ x X (e i)) 0) ∧
      ∀ᶠ t in 𝓝 0, MetricFrame (m.g (line x X t)) (F t) ∧
        ∀ i j, m.g (line x X t) (F t i) (F t j) = if i = j then 1 else 0 := by
  have hline₀ : line x X 0 = x := by simp [line]
  have hline : Tendsto (line x X) (𝓝 0) (𝓝 x) :=
    by simpa only [hline₀] using (line_deriv x X).continuousAt.tendsto
  have hdom' : ∀ᶠ y in 𝓝 x, y ∈ m.domain := hdom
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hline.eventually (hdom'.and hΓ))
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let σ (t : ℝ) := δ * (2 * t - 1)
  let τ (s : ℝ) := 1/2 + s / (2 * δ)
  let q (t : ℝ) := line x X (σ t)
  let V := (2 * δ) • X
  have hq (t : ℝ) : HasDerivAt q V t := by
    have hσ : HasDerivAt σ (2 * δ) t := by
      simpa only [σ,id_eq,mul_one,one_mul,mul_comm] using
        (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1).const_mul δ
    exact (hσ.smul_const X).const_add x
  have hτ (s : ℝ) : HasDerivAt τ (1 / (2 * δ)) s := by
    simpa only [τ,id_eq] using ((hasDerivAt_id s).div_const (2 * δ)).const_add (1/2)
  have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hqmid : q (1/2) = x := by norm_num [q,σ,line]
  have hqd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      q t ∈ m.domain ∧ ContinuousAt m.Γ (q t) := by
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> dsimp [σ,δ] <;> nlinarith only [hε,ht.1,ht.2,
      mul_nonneg hε.le ht.1,mul_nonneg hε.le (sub_nonneg.mpr ht.2)]
  have hC₀ : ContinuousOn (fun t => m.Γ (q t)) (Icc (0 : ℝ) 1) :=
    fun t ht => ((hqd t ht).2.comp (hq t).continuousAt).continuousWithinAt
  have hC : ContinuousOn (fun t => m.Γ (q t) V) (Icc (0 : ℝ) 1) :=
    hC₀.clm_apply continuousOn_const
  obtain ⟨P⟩ := exists_parallelFrame hC
  let J (t : ℝ) (v : E) := P.P t (P.Q (1/2) v)
  have hJ₀ (v : E) : J (1/2) v = v := P.PQ _ hmid _
  have hJ (t : ℝ) (ht : t ∈ Icc 0 1) (v : E) :
      HasDerivWithinAt (fun s => J s v) (-m.Γ (q t) V (J t v)) (Icc 0 1) t := by
    simpa only [J,neg_apply,comp_apply,zero_apply,map_zero,add_zero] using
      (P.Pderiv t ht).clm_apply (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (P.Q (1/2) v))
  have hpair (t : ℝ) (ht : t ∈ Icc 0 1) (v w : E) :
      m.g (q t) (J t v) (J t w) = m.g x v w := by
    let f s := m.g (q s) (J s v) (J s w)
    have hf (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivWithinAt f 0 (Icc 0 1) s := by
      simpa only [f,neg_add_cancel,zero_apply,map_zero,zero_add,add_zero] using
        m.pairing_deriv (hq s).hasDerivWithinAt (hqd s hs).1 (hJ s hs v) (hJ s hs w)
    have heq (s : ℝ) (hs : s ∈ Icc 0 1) : f s = f 0 := sub_eq_zero.mp <| by
      simpa using norm_image_sub_le_of_norm_deriv_le_segment' hf
        (fun _ _ => (show ‖(0 : ℝ)‖ ≤ 0 by simp)) s hs
    have hh := (heq t ht).trans (heq (1/2) hmid).symm
    simpa only [f,hqmid,hJ₀] using hh
  have hF (s : ℝ) : q (τ s) = line x X s := by
    have h : σ (τ s) = s := by
      dsimp [σ,τ]
      field_simp; ring
    rw [show q (τ s) = line x X (σ (τ s)) from rfl,h]
  have hτ₀ : τ 0 = 1/2 := by norm_num [τ]
  have hτin : ∀ᶠ s in 𝓝 0, τ s ∈ Icc (0 : ℝ) 1 :=
    (hτ 0).continuousAt.eventually (hτ₀ ▸ Icc_mem_nhds (by norm_num) (by norm_num))
  let F (s : ℝ) i := J (τ s) (e i)
  refine ⟨F,funext fun i => by rw [show F 0 i = J (τ 0) (e i) from rfl,hτ₀,hJ₀],?_,?_⟩
  · intro i
    have hj := (hJ (τ 0) (hτ₀ ▸ hmid) (e i)).hasDerivAt
      (hτ₀ ▸ Icc_mem_nhds (by norm_num) (by norm_num))
    have h := hj.scomp 0 (hτ 0)
    have hV : (1 / (2 * δ)) • V = X := by
      dsimp only [V]
      rw [smul_smul]
      field_simp
    have hv : (1 / (2 * δ)) • (-m.Γ x V (e i)) = -m.Γ x X (e i) := by
      rw [smul_neg,← smul_apply,← map_smul,hV]
    simpa only [F,Function.comp_apply,hτ₀,hqmid,hJ₀,hv] using h
  · filter_upwards [hτin] with t ht
    have hO (i j : I4) : m.g (line x X t) (F t i) (F t j) = m.g x (e i) (e j) := by
      simpa only [F,hF] using hpair (τ t) ht (e i) (e j)
    refine ⟨⟨fun i => (hO i i).trans (he.unit i),?_⟩,fun i j => (hO i j).trans (ho i j)⟩
    intro w
    let L := (P.P (τ t)).comp (P.Q (1/2))
    let R := (P.P (1/2)).comp (P.Q (τ t))
    have hLR : L (R w) = w := by simp only [L,R,comp_apply,P.QP _ hmid,P.PQ _ ht]
    have hpres (u z : E) : m.g (line x X t) (L u) (L z) = m.g x u z := by
      simpa only [L,comp_apply,J,hF] using hpair (τ t) ht u z
    nth_rw 1 [← hLR]
    simp_rw [show ∀ i, F t i = L (e i) from fun _ => rfl,hpres]
    calc
      _ = L (∑ i, m.g x (e i) (R w) • e i) := by simp only [map_sum,map_smul]
      _ = w := by rw [he.expand,hLR]

set_option maxHeartbeats 1600000 in
/-- Transport the chosen signed Weyl eigenform to a parallel test
frame. Its sign is fixed by transporting the form itself. -/
theorem exists_weylRayFrame [CompleteSpace E] [FiniteDimensional ℝ E]
    (m : MetricConnection E) (κ : ℝ) (x : E) (e : E → I4 → E)
    (n : E → I3 → ℝ) (d : E → ℝ) (a : I4)
    (hE : ∀ᶠ y in 𝓝 x, EinsteinFrameAt m κ y (e y))
    (hΓ : ∀ᶠ y in 𝓝 x, ContinuousAt m.Γ y)
    (he : ∀ i, DifferentiableAt ℝ (fun y => e y i) x)
    (hn : ∀ i, DifferentiableAt ℝ (fun y => n y i) x)
    (hm : ∀ᶠ y in 𝓝 x, ∀ i j, chiralBlock (metricWeylTensor m y (e y)) (-1) (-1) i j = 0)
    (hp : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1 ∧ chiralBlock (metricWeylTensor m y (e y)) 1 1 =
      repeatedBlock (n y) (2 * d y / 3) (-d y / 3)) :
    Nonempty (WeylRayFrame m κ x (e x) (fun y => metricAxisMap (m.g y) (e y) (n y)) d (n x) a) := by
  let q := line x (e x a)
  have hq : HasDerivAt q (e x a) 0 := line_deriv x (e x a)
  have hq₀ : q 0 = x := by simp [q,line]
  have hq' : Tendsto q (𝓝 0) (𝓝 x) := by simpa only [hq₀] using hq.continuousAt.tendsto
  have h0 := hE.self_of_nhds
  obtain ⟨F,hF₀,hFd,hF⟩ := exists_orthonormal_parallel_line m (e x a) (e x)
    h0.domain hΓ h0.frame h0.ortho
  let Q (t : ℝ) := frameMatrix (m.g (q t)) (e (q t)) (F t)
  have hQ₀ : Q 0 = 1 := by
    ext i j
    simpa only [Q,frameMatrix,hq₀,hF₀,Matrix.one_apply] using h0.ortho i j
  have hg : DifferentiableAt ℝ m.g x := h0.smooth.differentiableAt (by norm_num)
  have hg' : DifferentiableAt ℝ (fun t => m.g (q t)) 0 := by
    have h : DifferentiableAt ℝ m.g (q 0) := by rwa [hq₀]
    exact h.comp (f := q) (g := m.g) 0 hq.differentiableAt
  have he' (i : I4) : DifferentiableAt ℝ (fun t => e (q t) i) 0 := by
    have h : DifferentiableAt ℝ (fun y => e y i) (q 0) := by rw [hq₀]; exact he i
    exact h.comp 0 hq.differentiableAt
  have hn' (i : I3) : DifferentiableAt ℝ (fun t => n (q t) i) 0 := by
    have h : DifferentiableAt ℝ (fun y => n y i) (q 0) := by rw [hq₀]; exact hn i
    exact h.comp 0 hq.differentiableAt
  have hQd (i j : I4) : DifferentiableAt ℝ (fun t => Q t i j) 0 :=
    (hg'.clm_apply (he' i)).clm_apply (hFd j).differentiableAt
  have hQc : ContinuousAt Q 0 := by
    exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hQd i j).continuousAt
  have hdetc : ContinuousAt (fun t => (Q t).det) 0 :=
    (continuous_id.matrix_det.continuousAt (x := Q 0)).comp hQc
  have hdet₀ : (Q 0).det = 1 := by rw [hQ₀,Matrix.det_one]
  have hdetpos : ∀ᶠ t in 𝓝 0, 0 < (Q t).det :=
    (hdet₀ ▸ hdetc.tendsto).eventually (Ioi_mem_nhds zero_lt_one)
  have hdata : ∀ᶠ t in 𝓝 0, (Q t).det = 1 ∧ MetricFrame (m.g (q t)) (F t) ∧
      ∀ i j, m.g (q t) (F t i) (F t j) = if i = j then 1 else 0 := by
    filter_upwards [hF,hq'.eventually hE,hdetpos] with t hFt hEt hpos
    have h := congrArg Matrix.det (frameMatrix_orthogonal _ _ _ hEt.frame hFt.2)
    simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
    have hdet : (Q t).det = 1 := by
      change (Q t).det * (Q t).det = 1 at h
      nlinarith only [h,hpos]
    exact ⟨hdet,hFt⟩
  let coeff (t : ℝ) := hodgeChange 1 (Q t) *ᵥ n (q t)
  have hcoeff₀ : coeff 0 = n x := by simp only [coeff,hq₀,hQ₀,hodgeChange_one,Matrix.one_mulVec]
  have hcd (j : I3) : DifferentiableAt ℝ (fun t => coeff t j) 0 := by
    have hd (j i : I3) : DifferentiableAt ℝ (fun t => hodgeChange 1 (Q t) j i) 0 := by
      simp only [hodgeChange,Matrix.mul_apply,Matrix.transpose_apply]
      exact DifferentiableAt.sum fun k _ => (DifferentiableAt.sum fun l _ =>
        (hQd l 0).mul_const _).mul (hQd k j.succ)
    simp only [coeff,Matrix.mulVec,dotProduct]
    exact DifferentiableAt.sum fun i _ => (hd j i).mul (hn' i)
  have hblocks : ∀ᶠ t in 𝓝 0, EinsteinFrameAt m κ (q t) (F t) ∧ coeff t ⬝ᵥ coeff t = 1 ∧
      (∀ i j, chiralBlock (metricWeylTensor m (q t) (F t)) (-1) (-1) i j = 0) ∧
      chiralBlock (metricWeylTensor m (q t) (F t)) 1 1 =
        repeatedBlock (coeff t) (2 * d (q t) / 3) (-d (q t) / 3) := by
    filter_upwards [hdata,hq'.eventually hE,hq'.eventually hm,hq'.eventually hp]
      with t ⟨hdet,hFt,hFo⟩ hEt hmt ⟨hut,hpt⟩
    obtain ⟨hRic,hu,hB⟩ := actual_repeated_frame_transport m κ (e (q t)) (F t)
      hEt.frame hFt hFo hdet hEt.domain hEt.smooth hEt.symbols hEt.einstein _ hut _ _ hmt hpt
    refine ⟨⟨hEt.domain,hEt.smooth,hEt.symbols,hFt,hFo,hRic⟩,hu,?_,?_⟩
    · intro i j
      simpa only [add_neg_cancel,mul_zero,zero_mul,zero_div] using hB (-1) (-1) i j
    · ext i j
      simpa only [coeff,Q,show ((1 + 1) * (1 + 1) / 4 : ℝ) = 1 by norm_num,one_mul]
        using hB 1 1 i j
  refine ⟨⟨F,coeff,hF₀,hcoeff₀,fun i => by simpa only [hF₀] using hFd i,hcd,
    hblocks.mono fun _ h => h.2.1,hblocks.mono fun _ h => ⟨h.1,h.2.2⟩,?_⟩⟩
  filter_upwards [hdata,hq'.eventually hE] with t ⟨hdet,_,hFo⟩ hEt i j
  exact signed_form_change_frame (m.g (q t)) (e (q t)) (F t) hEt.frame hdet hFo
    (metricAxisMap (m.g (q t)) (e (q t)) (n (q t))) (n (q t))
    (metricAxisMap_form _ _ _ hEt.ortho) i j

private theorem coordinates_pairing (B : Pairing E) (e : I4 → E) (he : MetricFrame B e)
    (X Y : E) : coordinates B e X ⬝ᵥ coordinates B e Y = B X Y := by
  have h := congrArg (fun z => B z Y) (he.expand X)
  simpa only [coordinates,dotProduct,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] using h

private theorem coordinates_axis (B : Pairing E) (e : I4 → E) (he : MetricFrame B e)
    (hs : ∀ v w, B v w = B w v) (ho : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (I : E →L[ℝ] E) (n : I3 → ℝ)
    (hform : ∀ i j, B (I (e i)) (e j) = ∑ k, n k * selfDualCoeff k i j) (Y : E) :
    coordinates B e (I Y) = axis n (coordinates B e Y) := by
  rw [axis_of_normalized_weyl_form B e he hs I n hform,metricAxis]
  funext j
  simp only [coordinates,map_sum,map_smul,smul_eq_mul,ho,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem coordinates_correction (B : Pairing E) (e : I4 → E) (he : MetricFrame B e)
    (df : E →L[ℝ] ℝ) (G : E) (hG : ∀ Y, B G Y = df Y) (X Y : E) :
    coordinates B e (conformalCorrection B df G X Y) =
      correction (coordinates B e G) (coordinates B e X) (coordinates B e Y) := by
  funext j
  simp only [correction,coordinates_pairing B e he,hG,conformalCorrection,
    coordinates,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,map_add,map_sub,map_smul]

private theorem coordinates_zero (B : Pairing E) (e : I4 → E) (he : MetricFrame B e)
    {v : E} (h : coordinates B e v = 0) : v = 0 := by
  rw [← he.expand v]
  simp only [show ∀ j, B (e j) v = 0 from fun j => congrFun h j,zero_smul,Finset.sum_const_zero]

private theorem basis_axis (n : I3 → ℝ) (b c : I4) :
    axis n (fun i => if i = b then 1 else 0) c = ∑ k, n k * selfDualCoeff k b c := by
  simp [axis,mul_ite]

/-- Conformal parallelism on actual chart tangent vectors, from the
compatible moving-frame representation of the simple Weyl form. -/
theorem covariantEnd_rescale_eq_zero (m : MetricConnection E) (κ : ℝ) {x : E}
    (S : Set E) (hS : S ⊆ m.domain) (hx : x ∈ S)
    (e : I4 → E) (n₀ : I3 → ℝ) (hn₀ : n₀ ⬝ᵥ n₀ = 1)
    (hΓ : ContDiffAt ℝ 2 m.Γ x) (he : EinsteinFrameAt m κ x e)
    (I : E → E →L[ℝ] E) (hI : DifferentiableAt ℝ I x)
    (d : E → ℝ) (hd : DifferentiableAt ℝ d x) (hd₀ : d x ≠ 0)
    (f : E → ℝ) (hf : ∀ y ∈ S, DifferentiableAt ℝ f y)
    (hscale : f =ᶠ[𝓝 x] fun y => Real.log (d y) / 3)
    (G : E → E) (hG : ∀ y ∈ S, ∀ v, m.g y (G y) v = fderiv ℝ f y v)
    (P : ∀ a, WeylRayFrame m κ x e I d n₀ a) (X Y : E) :
    covariantEnd (rescale m S hS f G hf hG).Γ I x X Y = 0 := by
  let q a := line x (e a)
  have hq (a : I4) : HasDerivAt (q a) (e a) 0 := line_deriv _ _
  have hq₀ (a : I4) : q a 0 = x := by simp [q,line]
  let η (j : I3) (a : I4) := deriv (fun t => (P a).coeff t j) 0
  let D' (a : I4) := fderiv ℝ d x (e a)
  have hd' (a : I4) : HasDerivAt (d ∘ q a) (D' a) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hq a) (hq₀ a).symm
  have hη (a : I4) (j : I3) : HasDerivAt (fun t => (P a).coeff t j) (η j a) 0 :=
    (P a).differentiable j |>.hasDerivAt
  let B := m.g x
  let H := coordinates B e (G x)
  have hH (a : I4) : H a = D' a / (3 * d x) := by
    have hs : Tendsto (q a) (𝓝 0) (𝓝 x) := hq₀ a ▸ (hq a).continuousAt.tendsto
    have hh := (conformal_scale_derivative (hd' a) (by simpa only [Function.comp_apply,hq₀] using hd₀))
    have hh' : HasDerivAt (fun t => f (q a t)) (D' a / (3 * d x)) 0 := by
      simpa only [Function.comp_apply,hq₀] using hh.congr_of_eventuallyEq
        (hs.eventually hscale)
    have h := ((hf x hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hq a) (hq₀ a).symm).unique hh'
    exact ((m.symmetric x (hS hx) _ _).trans (hG x hx _)).trans h
  have ha := conformal_parallel_in_frame m κ hΓ e n₀ hn₀ q
    (fun a => (P a).frame) (fun a => (P a).coeff) (fun a => d ∘ q a) (d x) hd₀ D' η
    hq hq₀ (fun a => (P a).base_frame) (fun a => (P a).base_coeff)
    (fun a => by simp only [Function.comp_apply,hq₀]) (fun a => (P a).velocity)
    hη hd' (fun a => (P a).unit) (fun a => (P a).blocks)
  have hform (i j : I4) : B (I x (e i)) (e j) = ∑ k, n₀ k * selfDualCoeff k i j := by
    have h := (P 0).form.self_of_nhds i j
    simpa only [(P 0).base_frame,(P 0).base_coeff,line,zero_smul,add_zero,B] using h
  have hIA := coordinates_axis B e he.frame (m.symmetric x (hS hx)) he.ortho (I x) n₀ hform
  have hC := coordinates_correction B e he.frame (fderiv ℝ f x) (G x) (hG x hx)
  have hDeriv (a b : I4) :
      coordinates B e (covariantEnd m.Γ I x (e a) (e b)) =
        axis (fun j => η j a) (coordinates B e (e b)) := by
    funext c
    have hL := hasDerivAt_end_pair_parallel m (hq a) (hq₀ a) (hS hx) hI
      ((P a).velocity b) ((P a).velocity c)
    have hEq := (P a).form.mono fun _ h => (h b c).symm
    have hR := HasDerivAt.sum (u := Finset.univ) fun k _ =>
      (hη a k).mul_const (selfDualCoeff k b c)
    have h := (hL.congr_of_eventuallyEq hEq).unique hR
    have hc : coordinates B e (e b) = fun j => if j = b then 1 else 0 :=
      funext fun j => he.ortho j b
    rw [hc,basis_axis]
    simpa only [(P a).base_frame,coordinates,B,m.symmetric x (hS hx) (e c)] using h
  let hat := rescale m S hS f G hf hG
  have hb (a b : I4) : covariantEnd hat.Γ I x (e a) (e b) = 0 := by
    apply coordinates_zero B e he.frame
    have hsplit : covariantEnd hat.Γ I x (e a) (e b) =
        covariantEnd m.Γ I x (e a) (e b) +
          conformalCorrection B (fderiv ℝ f x) (G x) (e a) (I x (e b)) -
          I x (conformalCorrection B (fderiv ℝ f x) (G x) (e a) (e b)) := by
      simp only [covariantEnd,hat,rescale_connection,B,map_add]
      abel
    rw [hsplit]
    have hA := ha (coordinates B e (e a)) (coordinates B e (e b))
    simp_rw [← hH] at hA
    have hEta (j : I3) : η j ⬝ᵥ coordinates B e (e a) = η j a := by
      change (∑ k, η j k * m.g x (e k) (e a)) = η j a
      simp [he.ortho,mul_ite]
    have hl (u v w : E) : coordinates B e (u + v - w) =
        coordinates B e u + coordinates B e v - coordinates B e w := by
      funext j
      simp [coordinates]
    rw [hl,hDeriv,hIA,hC,hC,hIA]
    simpa only [hEta,H] using hA
  have hX (w : E) : covariantEnd hat.Γ I x X w =
      ∑ a, B (e a) X • covariantEnd hat.Γ I x (e a) w := by
    conv_lhs => rw [← he.frame.expand X]
    simp only [covariantEnd,map_sum,sum_apply,map_smul,smul_apply,
      smul_sub,smul_add,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,B]
  have hY (a : I4) : covariantEnd hat.Γ I x (e a) Y =
      ∑ b, B (e b) Y • covariantEnd hat.Γ I x (e a) (e b) := by
    conv_lhs => rw [← he.frame.expand Y]
    simp only [covariantEnd,map_sum,sum_apply,map_smul,smul_apply,
      smul_sub,smul_add,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,B]
  change covariantEnd hat.Γ I x X Y = 0
  simp only [hX,hY,hb,smul_zero,Finset.sum_const_zero]

section Hull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
/-- Construct the Kähler data required by the hull theorem on a local
Einstein chart. The remaining frame input expresses one smooth signed
eigenform in the four parallel-to-first-order test frames at each point. -/
theorem exists_kahlerWeylAt_of_compatible_frames (m : MetricConnection E) (κ : ℝ)
    (S : Set E) (e : E → I4 → E) (n : E → I3 → ℝ) (d : E → ℝ)
    (hE : ∀ x ∈ S, EinsteinFrameAt m κ x (e x))
    (hΓ : ∀ x ∈ S, ContDiffAt ℝ 2 m.Γ x)
    (he : ∀ x ∈ S, ∀ i, DifferentiableAt ℝ (fun y => e y i) x)
    (hn : ∀ x ∈ S, ∀ i, DifferentiableAt ℝ (fun y => n y i) x)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ d x) (hd₀ : ∀ x ∈ S, d x ≠ 0)
    (hu : ∀ x ∈ S, n x ⬝ᵥ n x = 1)
    (hminus : ∀ x ∈ S, ∀ i j, chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0)
    (hplus : ∀ x ∈ S, chiralBlock (metricWeylTensor m x (e x)) 1 1 =
      repeatedBlock (n x) (2 * d x / 3) (-d x / 3))
    (hP : ∀ x ∈ S, ∀ a, Nonempty (WeylRayFrame m κ x (e x)
      (fun y => metricAxisMap (m.g y) (e y) (n y)) d (n x) a)) :
    ∃ (hat : MetricConnection E) (I : E → E →L[ℝ] E) (f : E → ℝ) (G : E → E),
      (∀ x, f x = Real.log (d x) / 3) ∧
      ∀ x ∈ S, KahlerWeylAt m hat κ I f G (fun y => 2 * d y / 3) (fun y => -d y / 3) x := by
  classical
  let f x := Real.log (d x) / 3
  let I x := metricAxisMap (m.g x) (e x) (n x)
  let G x := frameGradient (e x) (fderiv ℝ f x)
  have hrestr : S ⊆ m.domain := fun x hx => mem_of_mem_nhds (hE x hx).domain
  have hf (x : E) (hx : x ∈ S) : DifferentiableAt ℝ f x := by
    have hl : DifferentiableAt ℝ (fun y => Real.log (d y)) x := (hd x hx).log (hd₀ x hx)
    simpa only [f,div_eq_mul_inv,mul_comm] using
      (differentiableAt_const (𝕜 := ℝ) (x := x) ((3 : ℝ)⁻¹)).mul hl
  have hgrad (x : E) (hx : x ∈ S) (v : E) : m.g x (G x) v = fderiv ℝ f x v :=
    pairing_frameGradient (e x) (hE x hx).frame (fderiv ℝ f x) v
  let hat := rescale m S hrestr f G hf hgrad
  refine ⟨hat,I,f,G,fun _ => rfl,?_⟩
  intro x hx
  have hx' := hrestr hx
  have hg : DifferentiableAt ℝ m.g x := (hE x hx).smooth.differentiableAt (by norm_num)
  have hI : DifferentiableAt ℝ I x :=
    metricAxisMap_differentiable hg (he x hx) (hn x hx)
  obtain ⟨hs,hi⟩ := metricAxisMap_geometry (m.g x) (e x) (n x) (hE x hx).frame
    (m.symmetric x hx') (hE x hx).ortho (hu x hx)
  have hK (v w : E) : covariantEnd hat.Γ I x v w = 0 :=
    covariantEnd_rescale_eq_zero m κ S hrestr hx (e x) (n x) (hu x hx) (hΓ x hx) (hE x hx)
      I hI d (hd x hx) (hd₀ x hx) f hf (EventuallyEq.rfl) G hgrad
      (fun a => Classical.choice (hP x hx a)) v w
  exact ⟨(hE x hx).domain,hx,(hE x hx).smooth,(hE x hx).symbols,hI,hs,hi,hf x hx,
    EventuallyEq.rfl,hgrad x hx,hK,⟨e x,n x,(hE x hx).frame,(hE x hx).ortho,hu x hx,
      (hE x hx).einstein,hminus x hx,hplus x hx,metricAxisMap_form _ _ _ (hE x hx).ortho⟩⟩

set_option maxHeartbeats 1000000 in
/-- Starting with the Weyl blocks of the actual Einstein metric, choose
the signed eigenform and the scale and assemble the local Kähler data.
The signed form is transported to the parallel test frames. -/
theorem exists_kahlerWeylAt_near [CompleteSpace E] [FiniteDimensional ℝ E] (m : MetricConnection E) (κ : ℝ) (p : E) (e : E → I4 → E)
    (hE : ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (e x))
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 m.Γ x)
    (he : ∀ i, ContDiffAt ℝ 1 (fun y => e y i) p)
    (hminus : ∀ᶠ x in 𝓝 p, ∀ i j, chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0)
    (hrep : ∀ᶠ x in 𝓝 p, ∃ (n : I3 → ℝ) (d : ℝ), n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧
      chiralBlock (metricWeylTensor m x (e x)) 1 1 = repeatedBlock n (2 * d / 3) (-d / 3))
    :
    let d y := EinsteinWeylEigenline.gap (chiralBlock (metricWeylTensor m y (e y)) 1 1)
    ∃ (hat : MetricConnection E) (I : E → E →L[ℝ] E) (f : E → ℝ) (G : E → E),
      (∀ y, f y = Real.log (d y) / 3) ∧
      ∀ᶠ y in 𝓝 p, KahlerWeylAt m hat κ I f G (fun z => 2 * d z / 3) (fun z => -d z / 3) y := by
  let A y := chiralBlock (metricWeylTensor m y (e y)) 1 1
  let d y := EinsteinWeylEigenline.gap (A y)
  have hA (i j : I3) : ContDiffAt ℝ 1 (fun y => A y i j) p :=
    positive_block_contDiffAt m κ hΓ.self_of_nhds e he hE i j
  obtain ⟨n,hn,hd,hRn⟩ := EinsteinWeylEigenline.exists_smooth_signed_eigenform hA hrep
  have he' : ∀ᶠ x in 𝓝 p, ∀ i, DifferentiableAt ℝ (fun y => e y i) x :=
    Filter.eventually_all.mpr fun i => (he i).eventually (by norm_num) |>.mono
      fun _ h => h.differentiableAt (by norm_num)
  have hn' : ∀ᶠ x in 𝓝 p, ∀ i, DifferentiableAt ℝ (fun y => n y i) x :=
    Filter.eventually_all.mpr fun i => (hn i).eventually (by norm_num) |>.mono
      fun _ h => h.differentiableAt (by norm_num)
  have hd' : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ d x :=
    (hd.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hP : ∀ᶠ x in 𝓝 p, ∀ a, Nonempty (WeylRayFrame m κ x (e x)
      (fun y => metricAxisMap (m.g y) (e y) (n y)) d (n x) a) := by
    filter_upwards [hE.eventually_nhds,hΓ.eventually_nhds,he',hn',
      hminus.eventually_nhds,hRn.eventually_nhds] with x hEx hΓx hex hnx hmx hRx a
    exact exists_weylRayFrame m κ x e n d a hEx
      (hΓx.mono fun _ h => h.continuousAt) hex hnx hmx
      (hRx.mono fun _ h => ⟨h.1,h.2.2⟩)
  let S := {x | (EinsteinFrameAt m κ x (e x) ∧ ContDiffAt ℝ 2 m.Γ x) ∧
    ((∀ i, DifferentiableAt ℝ (fun y => e y i) x) ∧ (∀ i, DifferentiableAt ℝ (fun y => n y i) x) ∧
      DifferentiableAt ℝ d x) ∧
    (n x ⬝ᵥ n x = 1 ∧ d x ≠ 0 ∧ A x = repeatedBlock (n x) (2 * d x / 3) (-d x / 3)) ∧
    (∀ i j, chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0) ∧
    ∀ a, Nonempty (WeylRayFrame m κ x (e x) (fun y => metricAxisMap (m.g y) (e y) (n y)) d (n x) a)}
  have hS : S ∈ 𝓝 p := by
    filter_upwards [hE,hΓ,he',hn',hd',hRn,hminus,hP] with x hx hΓx hex hnx hdx hnx' hmx hPx
    exact ⟨⟨hx,hΓx⟩,⟨hex,hnx,hdx⟩,hnx',hmx,hPx⟩
  obtain ⟨hat,I,f,G,hf,hK⟩ := exists_kahlerWeylAt_of_compatible_frames m κ S e n d
    (fun x hx => hx.1.1) (fun x hx => hx.1.2) (fun x hx => hx.2.1.1)
    (fun x hx => hx.2.1.2.1) (fun x hx => hx.2.1.2.2)
    (fun x hx => hx.2.2.1.2.1) (fun x hx => hx.2.2.1.1)
    (fun x hx => hx.2.2.2.1) (fun x hx => hx.2.2.1.2.2) (fun x hx => hx.2.2.2.2)
  have hS' : ∀ᶠ x in 𝓝 p, x ∈ S := hS
  exact ⟨hat,I,f,G,hf,hS'.mono fun x hx => hK x hx⟩

end Hull

end KKM.EinsteinRepeatedKahler

#print axioms KKM.EinsteinRepeatedKahler.exists_orthonormal_parallel_line
#print axioms KKM.EinsteinRepeatedKahler.covariantEnd_rescale_eq_zero
#print axioms KKM.EinsteinRepeatedKahler.exists_kahlerWeylAt_of_compatible_frames
#print axioms KKM.EinsteinRepeatedKahler.exists_kahlerWeylAt_near
#print axioms KKM.EinsteinRepeatedKahler.exists_weylRayFrame
