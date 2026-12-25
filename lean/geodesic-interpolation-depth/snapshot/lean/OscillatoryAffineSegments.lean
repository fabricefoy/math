import OscillatoryHadamard
import ShortSegmentArclength
import SmoothExponentialChart
import Mathlib.Analysis.Convex.Deriv

/-! Regularity of minimizing segments for the oscillatory length metric. -/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff unitInterval

namespace KKM.OscillatoryHadamard

open OscillatoryMetric OscillatoryCollarSplit OscillatorySplitMinimization
open NormalChartLength AmbientChartDistance GaussLemma VariationalFlow
open ShortGeodesicChart ShortSegmentMinimization CurvedNormalChart
open OscillatoryKleinFan (Domain)
open private speed_lower_global from OscillatoryHadamard
open private metric_continuous from OscillatorySplitMinimization

set_option maxHeartbeats 1500000

noncomputable section

private abbrev J := Icc (0 : ℝ) 1
private abbrev Conn (a δ : ℝ) := lengthConnection a δ

private def logPair {m : MetricConnection XE} {p : XE}
    (g : ShortExponential (christoffelAcceleration m.Γ) p) (xy : XE × XE) : XE :=
  pairLog g xy.1 xy.2

private theorem logPair_contDiffAt {m : MetricConnection XE} {p : XE}
    (g : ShortExponential (christoffelAcceleration m.Γ) p)
    (ho : IsOpen m.domain) (hp : p ∈ m.domain)
    (hΓ : ∀ x ∈ m.domain, ContDiffAt ℝ ∞ m.Γ x) :
    ContDiffAt ℝ ∞ (logPair g) (p,p) := by
  have H := (smooth_endpointPair_at_rest g ho hp hΓ).to_localInverse
    g.endpointPair_strict.hasFDerivAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have he : g.endpointPair (p,0) = (p,p) := by simp [ShortExponential.endpointPair,g.endpoint_at_rest]
  rw [he] at H
  exact contDiffAt_snd.comp (p,p) H

private def verticalHessian (B : MetricPairing XE) (L : XE × XE → XE)
    (xy : XE × XE) (v : XE) : ℝ :=
  let w : XE × XE := (0,v)
  let dL := fderiv ℝ L
  2 * (B xy.1 (dL xy w) (dL xy w) + B xy.1 (L xy) (fderiv ℝ dL xy w w))

private theorem energy_line_second {B : MetricPairing XE} {L : XE × XE → XE}
    {x y v : XE} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (x,y+t • v)) (hB : ∀ u w, B x u w = B x w u) :
    (deriv^[2] (fun s : ℝ => B x (L (x,y+s • v)) (L (x,y+s • v)))) t =
      verticalHessian B L (x,y+t • v) v := by
  let c (s : ℝ) := (x,y+s • v)
  let w : XE × XE := (0,v)
  let u (s : ℝ) := fderiv ℝ L (c s) w
  let f (s : ℝ) := B x (L (c s)) (L (c s))
  have hc (s : ℝ) : HasDerivAt c w s := by
    refine (hasDerivAt_const s x).prodMk ?_
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have hLc : ContDiffAt ℝ 2 L (c t) := hL
  have hnear : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 L (c s) :=
    (hc t).continuousAt.tendsto.eventually (hLc.eventually (by norm_num))
  have hder : deriv f =ᶠ[𝓝 t] fun s => 2 * B x (L (c s)) (u s) := by
    filter_upwards [hnear] with s hs
    have hu := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hc s)
    have hd := (((B x).hasFDerivAt.comp_hasDerivAt s hu).clm_apply hu)
    rw [show deriv f s = B x (u s) (L (c s)) + B x (L (c s)) (u s) from hd.deriv,
      hB (u s) (L (c s))]
    ring
  have hdu := (hLc.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hu := ((hdu.hasFDerivAt.comp_hasDerivAt t (hc t)).clm_apply (hasDerivAt_const t w))
  have hd := (hLc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t)
  have H := (((B x).hasFDerivAt.comp_hasDerivAt t hd).clm_apply hu).const_mul 2
  change deriv (deriv f) t = _
  rw [hder.deriv_eq]
  simpa only [u,c,w,verticalHessian,map_zero,ContinuousLinearMap.zero_apply,zero_add,add_zero,add_comm]
    using H.deriv

private theorem clmAt {A : Type*} [TopologicalSpace A] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a : A}
    {S : A → F →L[ℝ] G} {u : A → F} (hS : ContinuousAt S a) (hu : ContinuousAt u a) :
    ContinuousAt (fun x => S x (u x)) a :=
  (continuous_fst.clm_apply continuous_snd :
    Continuous (fun z : (F →L[ℝ] G) × F => z.1 z.2)).continuousAt.comp (hS.prodMk hu)

private theorem strictConvex_vertical_energy {B : MetricPairing XE} {L : XE × XE → XE}
    {p : XE} (hB : ContinuousAt B p) (hpos : ∀ v : XE, v ≠ 0 → 0 < B p v v)
    (hL : ContDiffAt ℝ 2 L (p,p)) (hL₀ : L (p,p) = 0)
    (hV : HasFDerivAt (fun y : XE => L (p,y)) (ContinuousLinearMap.id ℝ XE) p)
    {U : Set XE} (hU : U ∈ 𝓝 p) (hsym : ∀ x ∈ U, ∀ u v, B x u v = B x v u) :
    ∃ r > (0 : ℝ), ∀ x ∈ ball p r, StrictConvexOn ℝ (ball p r)
      (fun y => B x (L (x,y)) (L (x,y))) := by
  let H := verticalHessian B L
  have hsnd (v : XE) : fderiv ℝ L (p,p) (0,v) = v := by
    let T := (0 : XE →L[ℝ] XE).prod (ContinuousLinearMap.id ℝ XE)
    have hT : HasFDerivAt (fun y : XE => (p,y)) T p :=
      (hasFDerivAt_const p p).prodMk (hasFDerivAt_id p)
    have H := ((hL.differentiableAt (by norm_num)).hasFDerivAt.comp p hT).unique hV
    exact congrArg (fun A : XE →L[ℝ] XE => A v) H
  have hH (v : XE) : ContinuousAt (fun z : (XE × XE) × XE => H z.1 z.2) ((p,p),v) := by
    have hF := hL.fderiv_right (m := 1) (by norm_num)
    have ht : ContinuousAt (fun z : (XE × XE) × XE => ((0 : XE),z.2)) ((p,p),v) :=
      continuousAt_const.prodMk continuousAt_snd
    have hfst : ContinuousAt (Prod.fst : (XE × XE) × XE → XE × XE) ((p,p),v) := continuousAt_fst
    have C₁ : ContinuousAt (fun z : (XE × XE) × XE => fderiv ℝ L z.1) ((p,p),v) :=
      hF.continuousAt.comp_of_eq hfst rfl
    have C₂ : ContinuousAt (fun z : (XE × XE) × XE => fderiv ℝ (fderiv ℝ L) z.1) ((p,p),v) :=
      (hF.fderiv_right (m := 0) (by norm_num)).continuousAt.comp_of_eq hfst rfl
    have C₃ : ContinuousAt (fun z : (XE × XE) × XE => B z.1.1) ((p,p),v) :=
      hB.comp_of_eq ((continuous_fst.comp (continuous_fst : Continuous (Prod.fst : (XE × XE) × XE → XE × XE)) :
        Continuous (fun z : (XE × XE) × XE => z.1.1)).continuousAt) rfl
    have C₄ : ContinuousAt (fun z : (XE × XE) × XE => L z.1) ((p,p),v) :=
      hL.continuousAt.comp_of_eq hfst rfl
    have h₁ := clmAt C₁ ht
    have h₂ := clmAt (clmAt C₂ ht) ht
    exact continuousAt_const.mul ((clmAt (clmAt C₃ h₁) h₁).add (clmAt (clmAt C₃ C₄) h₂))

  have hpv : ∀ᶠ q in 𝓝 (p,p), ∀ v ∈ sphere (0 : XE) 1, 0 < H q v := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually (fun v hv => ?_)
    have hvn : v ≠ 0 := by
      have hh : ‖v‖ = 1 := by simpa [mem_sphere,dist_zero_right] using hv
      intro he
      simp [he] at hh
    apply (hH v).tendsto.eventually
    apply Ioi_mem_nhds
    change 0 < H (p,p) v
    simpa only [H,verticalHessian,hsnd,hL₀,map_zero,ContinuousLinearMap.zero_apply,add_zero]
      using mul_pos (by norm_num : (0 : ℝ) < 2) (hpos v hvn)
  have hn : ∀ᶠ q in 𝓝 (p,p), ∀ v ≠ (0 : XE), 0 < H q v := by
    filter_upwards [hpv] with q hq v hv
    let w := ‖v‖⁻¹ • v
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hwn : w ∈ sphere (0 : XE) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hvp.le),
        inv_mul_cancel₀ hvp.ne']
    have hvw : ‖v‖ • w = v := by simp [w,smul_smul,mul_inv_cancel₀ hvp.ne']
    have hscale (r : ℝ) (u : XE) : H q (r • u) = r^2 * H q u := by
      have he : ((0 : XE),r • u) = r • ((0 : XE),u) := by simp
      simp only [H,verticalHessian,he,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    rw [← hvw,hscale]
    exact mul_pos (sq_pos_of_pos hvp) (hq w hwn)
  obtain ⟨r,hr,hB₀⟩ := Metric.mem_nhds_iff.mp
    (hn.and ((hL.eventually (by norm_num)).and (continuous_fst.continuousAt.tendsto.eventually hU)))
  refine ⟨r,hr,fun x hx => ⟨convex_ball _ _,?_⟩⟩
  intro y hy z hz hyz a b ha hb hab
  let v := z-y
  let f (t : ℝ) := B x (L (x,y+t • v)) (L (x,y+t • v))
  have hv : v ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hpair (t : ℝ) (ht : t ∈ J) : (x,y+t • v) ∈ ball (p,p) r := by
    have H := (convex_ball p r) hy hz (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t = 1)
    have he : (1-t) • y+t • z = y+t • v := by
      simp only [v,smul_sub,sub_smul,one_smul]; abel
    rw [he] at H
    change max (dist x p) (dist (y+t • v) p) < r
    exact max_lt_iff.mpr ⟨hx,H⟩
  have hc : Continuous (fun t : ℝ => (x,y+t • v)) := by fun_prop
  have hf : ContinuousOn f J := fun t ht => by
    have hl : ContinuousAt (fun s : ℝ => L (x,y+s • v)) t :=
      ContinuousAt.comp (g := L) (hB₀ (hpair t ht)).2.1.continuousAt hc.continuousAt
    exact (clmAt (clmAt (continuousAt_const : ContinuousAt (fun _ : ℝ => B x) t) hl) hl).continuousWithinAt
  have hF := strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) hf
    (fun t ht => by
      obtain ⟨hpos,hcd,hxU⟩ := hB₀ (hpair t ht)
      rw [energy_line_second hcd (hsym x hxU)]
      exact hpos v hv)
  have H := hF.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (zero_ne_one : (0 : ℝ) ≠ 1) ha hb hab
  have he : a • y + b • z = y+b • v := by
    have h : a = 1-b := by linarith
    simp only [h,v,smul_sub,sub_smul,one_smul]; abel
  simpa [f,v,he,add_sub_cancel] using H

private theorem weighted_dist_min {M : Type*} [MetricSpace M] (x y z : M) {t : ℝ}
    (ht : t ∈ J) (h₀ : dist x z = t*dist x y) (h₁ : dist y z = (1-t)*dist x y) (w : M) :
    (1-t)*dist x z ^ 2+t*dist y z ^ 2 ≤ (1-t)*dist x w ^ 2+t*dist y w ^ 2 := by
  have H := dist_triangle_right x y w
  have H₂ := pow_le_pow_left₀ dist_nonneg H 2
  have h := mul_le_mul_of_nonneg_left H₂ (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  rw [h₀,h₁]
  nlinarith only [h, sq_nonneg ((1-t)*dist x w - t*dist y w)]

/-- A fixed normal neighborhood identifies distance dividers with the
affinely parametrized local geodesic. -/
theorem exists_local_affine_dividers {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J) (p : Domain) :
    ∃ r > (0 : ℝ), ∀ x y : Domain, (x : XE) ∈ ball (p : XE) r → (y : XE) ∈ ball (p : XE) r →
      ∃ γ : ChartCurve (Conn a δ).domain x y,
        (∀ t ∈ J, HasDerivWithinAt γ.vel
          (-(Conn a δ).Γ (γ.pos t) (γ.vel t) (γ.vel t)) J t) ∧
        γ.length (Conn a δ).g = lengthDist a δ x y ∧
        ∀ (t : I) (z : Domain), (z : XE) ∈ ball (p : XE) r →
          lengthDist a δ x z = (t:ℝ)*lengthDist a δ x y →
          lengthDist a δ y z = (1-(t:ℝ))*lengthDist a δ x y →
          (z : XE) = γ.pos t := by
  let m := Conn a δ
  have hp : (p : XE) ∈ m.domain := p.2
  have ho : IsOpen m.domain := halfSpace_open.preimage toCoordinates.continuous
  have hΓ (x : XE) (hx : x ∈ m.domain) : ContDiffAt ℝ ∞ m.Γ x :=
    connection_contDiffAt a δ hx
  have hΓ₂ := (hΓ p hp).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨g⟩ := exists_christoffel_shortExponential
    (hΓ₂.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num))
  have hg : ContinuousAt m.g (p : XE) :=
    (metric_continuous a δ p hp).continuousAt (ho.mem_nhds hp)
  have hpY : 0 < toCoordinates (p : XE) 1 := p.2
  let Y := toCoordinates (p : XE) 1+1
  let k := 1/(4*Y)
  have hk : 0 < k := by dsimp [k,Y]; positivity
  have hs : ∀ᶠ x in 𝓝 (p : XE), ∀ v, k * ‖v‖ ≤ √(m.g x v v) := by
    have hu : ∀ᶠ x : XE in 𝓝 (p : XE), toCoordinates x 1 < Y := by
      exact ((continuous_apply 1).comp toCoordinates.continuous).continuousAt.tendsto.eventually
        (Iio_mem_nhds (lt_add_one _))
    filter_upwards [ho.mem_nhds hp,hu] with x hx hxy v
    have hxp : 0 < toCoordinates x 1 := hx
    have H := speed_lower_global ha hδ hxp v
    calc
      k * ‖v‖ = ‖v‖/(4*Y) := by simp [k,one_div,div_eq_mul_inv,mul_comm]
      _ ≤ ‖v‖/(4*toCoordinates x 1) := by
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hxy.le (by norm_num))
      _ ≤ _ := H
  have hpsd (x : XE) (hx : x ∈ m.domain) (u : XE) : 0 ≤ m.g x u u := by
    by_cases h : u = 0
    · simp [h]
    · have hx' : 0 < toCoordinates x 1 := hx
      have H := speed_lower_global ha hδ hx' u
      exact (Real.sqrt_pos.mp ((div_pos (norm_pos_iff.mpr h) (by positivity : 0 < 4*toCoordinates x 1)).trans_le H)).le
  have hpd (v : XE) (hv : v ≠ 0) : 0 < m.g p v v := by
    have H := hs.self_of_nhds v
    exact Real.sqrt_pos.mp ((mul_pos hk (norm_pos_iff.mpr hv)).trans_le H)
  obtain ⟨r₀,hr₀,hconv⟩ := strictConvex_vertical_energy hg hpd
    ((logPair_contDiffAt g ho hp hΓ).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (pairLog_self g g.segmentDomain_base) g.inverse_velocity_deriv.hasFDerivAt
    (ho.mem_nhds hp) (fun x hx u v => m.symmetric x hx u v)
  have hmin := eventually_distance_eq_log_of_speed_lower g hΓ₂ ho hp hpsd hk hs
  obtain ⟨r₁,hr₁,hd⟩ := Metric.mem_nhds_iff.mp
    (hmin.and (eventually_segment_arclength_of_speed_lower g hΓ₂ ho hp hpsd hk hs))
  obtain ⟨r₂,hr₂,hdom⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  let R := min r₀ (min r₁ r₂)
  have hR : 0 < R := lt_min hr₀ (lt_min hr₁ hr₂)
  have hR₀ : R ≤ r₀ := min_le_left _ _
  have hR₁ : R ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hR₂ : R ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hmem {z : XE} (hz : z ∈ ball (p : XE) R) : z ∈ m.domain :=
    hdom (mem_ball.mpr (hz.trans_le hR₂))
  have hpair {x y : XE} (hx : x ∈ ball (p : XE) R) (hy : y ∈ ball (p : XE) R) :
      (x,y) ∈ ball ((p : XE),(p : XE)) r₁ := by
    change max (dist x p) (dist y p) < r₁
    exact max_lt_iff.mpr ⟨hx.trans_le hR₁,hy.trans_le hR₁⟩
  have hStay : ∀ᶠ ab in 𝓝 ((p : XE),(p : XE)), ∀ t ∈ J, g.segment ab t ∈ ball (p : XE) R := by
    have hrest := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply,g.endpoint_at_rest] at hrest
    have h := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    have hT := h.tendsto
    rw [hrest] at hT
    exact hT.eventually (g.stays_near _ (ball_mem_nhds _ hR))
  obtain ⟨r₃,hr₃,hinner⟩ := Metric.mem_nhds_iff.mp hStay
  let r := min R r₃
  have hrR : r ≤ R := min_le_left _ _
  refine ⟨r,lt_min hR hr₃,?_⟩
  intro x y hx hy
  have hxR : (x : XE) ∈ ball (p : XE) R := hx.trans_le hrR
  have hyR : (y : XE) ∈ ball (p : XE) R := hy.trans_le hrR
  have hab := hd (hpair hxR hyR)
  let γ := segmentCurve g hab.1.1 hab.1.2.1
  have hlen : γ.length m.g = lengthDist a δ x y :=
    (length_segmentCurve g hab.1.1 hab.1.2.1).trans hab.1.2.2.symm
  have hinside : ∀ t ∈ J, γ.pos t ∈ ball (p : XE) R := hinner (show
      max (dist (x : XE) p) (dist (y : XE) p) < r₃ from
        max_lt_iff.mpr ⟨hx.trans_le (min_le_right _ _),hy.trans_le (min_le_right _ _)⟩)
  refine ⟨γ,fun t ht => (g.follows _ hab.1.1.1.2 t ht).snd,hlen,?_⟩
  intro t z hz h₀ h₁
  by_cases ht0 : (t : ℝ) = 0
  · rw [ht0,zero_mul] at h₀
    rw [ht0,γ.start]
    exact (congrArg Subtype.val ((lengthMetric ha hδ).eq_of_dist_eq_zero h₀)).symm
  by_cases ht1 : (t : ℝ) = 1
  · rw [ht1,sub_self,zero_mul] at h₁
    rw [ht1,γ.finish]
    exact (congrArg Subtype.val ((lengthMetric ha hδ).eq_of_dist_eq_zero h₁)).symm
  let v : Domain := ⟨γ.pos t,γ.mem t.2⟩
  have hv : (v : XE) ∈ ball (p : XE) R := hinside t t.2
  have hzR : (z : XE) ∈ ball (p : XE) R := hz.trans_le hrR
  have htime₀ : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  have htime₁ : 0 < 1-(t:ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)
  have hv₀ : lengthDist a δ x v = (t:ℝ)*lengthDist a δ x y := by
    have H := hab.2 0 (left_mem_Icc.mpr zero_le_one) t t.2
    change piecewiseLengthDistance m.g m.domain (γ.pos 0) (v : XE) = _ at H
    simpa only [γ.start,sub_zero,abs_of_nonneg t.2.1] using H
  have hv₁ : lengthDist a δ y v = (1-(t:ℝ))*lengthDist a δ x y := by
    have H := hab.2 1 (right_mem_Icc.mpr zero_le_one) t t.2
    change piecewiseLengthDistance m.g m.domain (γ.pos 1) (v : XE) = _ at H
    rw [γ.finish,abs_of_nonpos (sub_nonpos.mpr t.2.2),neg_sub] at H
    exact H
  let E (w q : XE) := m.g w (logPair g (w,q)) (logPair g (w,q))
  let F (q : XE) := (1-(t:ℝ))*E x q + (t:ℝ)*E y q
  have hF : StrictConvexOn ℝ (ball (p : XE) R) F := by
    have hX := hconv x (hxR.trans_le hR₀)
    have hY := hconv y (hyR.trans_le hR₀)
    refine ⟨convex_ball _ _,?_⟩
    intro w hw q hq hne b c hb hc hbc
    have Hx := hX.2 (mem_ball.mpr (hw.trans_le hR₀)) (mem_ball.mpr (hq.trans_le hR₀)) hne hb hc hbc
    have Hy := hY.2 (mem_ball.mpr (hw.trans_le hR₀)) (mem_ball.mpr (hq.trans_le hR₀)) hne hb hc hbc
    change E x (b • w+c • q) < b*E x w+c*E x q at Hx
    change E y (b • w+c • q) < b*E y w+c*E y q at Hy
    dsimp only [F,smul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left Hx htime₁,mul_lt_mul_of_pos_left Hy htime₀]
  have hE (w q : Domain) (hw : (w : XE) ∈ ball (p : XE) R) (hq : (q : XE) ∈ ball (p : XE) R) :
      E w q = lengthDist a δ w q ^ 2 := by
    change m.g w (pairLog g w q) (pairLog g w q) = _
    have H := (hd (hpair hw hq)).1.2.2
    change lengthDist a δ w q = _ at H
    rw [H,Real.sq_sqrt (hpsd _ w.2 _)]
  have heq (q : Domain) (hq : (q : XE) ∈ ball (p : XE) R) :
      F q = (1-(t:ℝ))*lengthDist a δ x q ^ 2+(t:ℝ)*lengthDist a δ y q ^ 2 := by
    dsimp only [F]
    rw [hE x q hxR hq,hE y q hyR hq]
  have hFmin (w : Domain) (hw : (w : XE) ∈ ball (p : XE) R)
      (h0 : lengthDist a δ x w = (t:ℝ)*lengthDist a δ x y)
      (h1 : lengthDist a δ y w = (1-(t:ℝ))*lengthDist a δ x y) :
      IsMinOn F (ball (p : XE) R) w := by
    intro q hq
    let q' : Domain := ⟨q,hmem hq⟩
    change F w ≤ F q'
    rw [heq w hw,heq q' hq]
    exact @weighted_dist_min Domain (lengthMetric ha hδ) x y w t t.2 h0 h1 q'
  exact hF.eq_of_isMinOn (hFmin z hzR h₀ h₁) (hFmin v hv hv₀ hv₁) hzR hv

private theorem interval_window {t : ℝ} (ht : t ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ l r : ℝ, l ∈ J ∧ r ∈ J ∧ l < r ∧ t ∈ Icc l r ∧ Icc l r ∈ 𝓝[J] t ∧
      Icc l r ⊆ ball t ε := by
  let l := max 0 (t-ε/2)
  let r := min 1 (t+ε/2)
  have hl : l ≤ t := max_le ht.1 (by linarith)
  have hr : t ≤ r := le_min ht.2 (by linarith)
  have hlt : l < r := by
    refine max_lt_iff.mpr ⟨lt_min zero_lt_one (by linarith [ht.1]),?_⟩
    exact lt_min (by linarith [ht.2]) (by linarith)
  have hsub : Icc l r ⊆ ball t ε := by
    intro w hw
    rw [mem_ball,Real.dist_eq,abs_lt]
    have h₀ := (le_max_right (0 : ℝ) (t-ε/2)).trans hw.1
    have h₁ := hw.2.trans (min_le_right (1 : ℝ) (t+ε/2))
    exact ⟨by linarith,by linarith⟩
  refine ⟨l,r,⟨le_max_left _ _,hl.trans ht.2⟩,⟨ht.1.trans hr,min_le_left _ _⟩,
    hlt,⟨hl,hr⟩,?_,hsub⟩
  have H := (nhdsWithin_le_nhds (s := J)) (ball_mem_nhds t (half_pos hε))
  filter_upwards [H,self_mem_nhdsWithin (s := J)] with w hw hwJ
  rw [mem_ball,Real.dist_eq,abs_lt] at hw
  exact ⟨max_le hwJ.1 (by linarith [hw.1]),le_min hwJ.2 (by linarith [hw.2])⟩

private theorem metric_segment_window {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (γ : I → Domain) (D : ℝ)
    (hs : ∀ s t : I, lengthDist a δ (γ s) (γ t) = |(s:ℝ)-t| * D)
    (t : I) :
    ∃ l r : ℝ, ∃ hl : l ∈ J, ∃ hr : r ∈ J, l < r ∧
      (t : ℝ) ∈ Icc l r ∧ Icc l r ∈ 𝓝[J] (t : ℝ) ∧
      ∃ P : ChartCurve (Conn a δ).domain (γ ⟨l,hl⟩) (γ ⟨r,hr⟩),
        (∀ u ∈ J, HasDerivWithinAt P.vel
          (-(Conn a δ).Γ (P.pos u) (P.vel u) (P.vel u)) J u) ∧
        P.length (Conn a δ).g = (r-l)*D ∧
        ∀ s : I, (s : ℝ) ∈ Icc l r → (γ s : XE) = P.pos (((s : ℝ)-l)/(r-l)) := by
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  letI : Dist Domain := (lengthMetric ha hδ).toDist
  letI : PseudoEMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace.toPseudoEMetricSpace
  have hd : 0 ≤ D := by
    have H := hs 1 0
    have hn : 0 ≤ lengthDist a δ (γ 1) (γ 0) :=
      @dist_nonneg Domain (lengthMetric ha hδ).toPseudoMetricSpace (γ 1) (γ 0)
    rw [H] at hn
    simpa using hn
  have hγ : Continuous γ := by
    refine (@LipschitzWith.of_dist_le_mul I Domain inferInstance
      (lengthMetric ha hδ).toPseudoMetricSpace D.toNNReal γ ?_).continuous
    intro s u
    change lengthDist a δ (γ s) (γ u) ≤ _ * |(s:ℝ)-u|
    rw [hs,Real.coe_toNNReal _ hd,mul_comm]
  obtain ⟨ρ,hρ,hlocal⟩ := exists_local_affine_dividers ha hδ (γ t)
  let Q (s : ℝ) := (γ (projIcc 0 1 zero_le_one s) : XE)
  have hQ : Continuous Q := continuous_subtype_val.comp (hγ.comp continuous_projIcc)
  have hQt : Q t = γ t := by simp [Q,projIcc_of_mem zero_le_one t.2]
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    (hQ.continuousAt.tendsto.eventually (by rw [hQt]; exact ball_mem_nhds _ hρ))
  obtain ⟨l,r,hl,hr,hlr,ht,hn,hsub⟩ := interval_window t.2 hε
  have hw (s : I) (h : (s:ℝ) ∈ Icc l r) : (γ s : XE) ∈ ball (γ t : XE) ρ := by
    have H := he (hsub h)
    simpa [Q,projIcc_of_mem zero_le_one s.2] using H
  let x := γ ⟨l,hl⟩
  let y := γ ⟨r,hr⟩
  have hxy : lengthDist a δ x y = (r-l)*D := by
    rw [show lengthDist a δ x y = |l-r| * D from hs ⟨l,hl⟩ ⟨r,hr⟩,
      abs_of_nonpos (sub_nonpos.mpr hlr.le),neg_sub]
  obtain ⟨P,hP,hL,hmatch⟩ := hlocal x y (hw ⟨l,hl⟩ (left_mem_Icc.mpr hlr.le))
    (hw ⟨r,hr⟩ (right_mem_Icc.mpr hlr.le))
  refine ⟨l,r,hl,hr,hlr,ht,hn,P,hP,hL.trans hxy,?_⟩
  intro s h
  have hrl := sub_pos.mpr hlr
  let u : I := ⟨((s:ℝ)-l)/(r-l),div_nonneg (sub_nonneg.mpr h.1) hrl.le,
    (div_le_one hrl).mpr (sub_le_sub_right h.2 _)⟩
  refine hmatch u (γ s) (hw s h) ?_ ?_
  · rw [show lengthDist a δ x (γ s) = |l-(s:ℝ)| * D from hs ⟨l,hl⟩ s,
      abs_of_nonpos (sub_nonpos.mpr h.1),neg_sub,hxy]
    change ((s:ℝ)-l)*D = (((s:ℝ)-l)/(r-l))*((r-l)*D)
    field_simp [hrl.ne']
    ring
  · rw [show lengthDist a δ y (γ s) = |r-(s:ℝ)| * D from hs ⟨r,hr⟩ s,
      abs_of_nonneg (sub_nonneg.mpr h.2),hxy]
    change (r-(s:ℝ))*D = (1-((s:ℝ)-l)/(r-l))*((r-l)*D)
    field_simp [hrl.ne']
    ring

private theorem smooth_affine_chart {a δ : ℝ} {x y : Domain}
    (P : ChartCurve (Conn a δ).domain x y)
    (hP : ∀ t ∈ J, HasDerivWithinAt P.vel
      (-(Conn a δ).Γ (P.pos t) (P.vel t) (P.vel t)) J t) :
    ContDiffOn ℝ ∞ P.pos J := by
  let phase (t : ℝ) := (P.pos t,P.vel t)
  let A := christoffelAcceleration (Conn a δ).Γ
  have hd (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt phase (spray A (phase t)) J t := (P.deriv t ht).prodMk (hP t ht)
  have hspr (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ ∞ (spray A) (phase t) := by
    have hΓ := connection_contDiffAt a δ (show 0 < toCoordinates (P.pos t) 1 from P.mem ht)
    have h := hΓ.comp (phase t) (contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst (phase t))
    exact contDiffAt_snd.prodMk (((h.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg)
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have hder : EqOn (derivWithin phase J) (spray A ∘ phase) J := fun t ht =>
    (hd t ht).derivWithin (hu t ht)
  have hf (n : ℕ) : ContDiffOn ℝ n phase J := by
    induction n with
    | zero => exact contDiffOn_zero.mpr (fun t ht => (hd t ht).continuousWithinAt)
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin hu]
      refine ⟨fun t ht => (hd t ht).differentiableWithinAt,by simp,?_⟩
      have hcomp : ContDiffOn ℝ n (spray A ∘ phase) J := fun t ht =>
        ((hspr t ht).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt.comp
          t (ih t ht) (mapsTo_univ _ _)
      exact hcomp.congr hder
  exact contDiff_fst.comp_contDiffOn (contDiffOn_infty.mpr hf)

open private affine_speed from OscillatorySplitMinimization

/-- Every constant-speed metric segment has a smooth affine representative
in the original half-space chart, with the same parameter and length. -/
theorem affine_representation {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J) {x y : Domain}
    (γ : I → Domain) (hx : γ 0 = x) (hy : γ 1 = y)
    (hs : ∀ s t : I, lengthDist a δ (γ s) (γ t) = |(s:ℝ)-t| * lengthDist a δ x y) :
    ∃ P : ChartCurve (Conn a δ).domain x y,
      ContDiffOn ℝ ∞ P.pos J ∧
      (∀ t ∈ J, HasDerivWithinAt P.vel
        (-(Conn a δ).Γ (P.pos t) (P.vel t) (P.vel t)) J t) ∧
      P.length (Conn a δ).g = lengthDist a δ x y ∧
      ∀ t : I, (γ t : XE) = P.pos t := by
  let m := Conn a δ
  let D := lengthDist a δ x y
  let q (t : ℝ) := (γ (projIcc 0 1 zero_le_one t) : XE)
  let u := derivWithin q J
  have hq (t : I) : q t = γ t := by simp [q,projIcc_of_mem zero_le_one t.2]
  have hw₀ (t : ℝ) (ht : t ∈ J) := metric_segment_window ha hδ γ D hs ⟨t,ht⟩
  have hwindow (t : ℝ) (ht : t ∈ J) :
      ∃ l r : ℝ, l ∈ J ∧ r ∈ J ∧ l < r ∧ t ∈ Icc l r ∧ Icc l r ∈ 𝓝[J] t ∧
        ∃ v : ℝ → XE, (∀ s ∈ Icc l r, HasDerivWithinAt q (v s) (Icc l r) s) ∧
          (∀ s ∈ Icc l r, HasDerivWithinAt v (-(m.Γ (q s) (v s) (v s))) (Icc l r) s) ∧
          ∀ s ∈ Icc l r, √(m.g (q s) (v s) (v s)) = D := by
    obtain ⟨l,r,hl,hr,hlr,htw,hn,P,hP,hL,hmatch⟩ := hw₀ t ht
    let f (s : ℝ) := (s-l)/(r-l)
    let k : ℝ := (r-l)⁻¹
    let v (s : ℝ) := k • P.vel (f s)
    have hk : 0 < k := inv_pos.mpr (sub_pos.mpr hlr)
    have hrl := sub_pos.mpr hlr
    have hsub : Icc l r ⊆ J := Icc_subset_Icc hl.1 hr.2
    have hf : MapsTo f (Icc l r) J := fun s hs =>
      ⟨div_nonneg (sub_nonneg.mpr hs.1) hrl.le,(div_le_one hrl).mpr (sub_le_sub_right hs.2 _)⟩
    have hfd (s : ℝ) : HasDerivAt f k s := by
      simpa [f,k] using (((hasDerivAt_id s).sub_const l).div_const (r-l))
    have he : EqOn q (P.pos ∘ f) (Icc l r) := fun s hs =>
      (hq ⟨s,hsub hs⟩).trans (hmatch ⟨s,hsub hs⟩ hs)
    refine ⟨l,r,hl,hr,hlr,htw,hn,v,?_,?_,?_⟩
    · intro s hs
      exact ((P.deriv _ (hf hs)).scomp _ (hfd s).hasDerivWithinAt hf).congr he (he hs)
    · intro s hs
      have H := (((hP _ (hf hs)).scomp _ (hfd s).hasDerivWithinAt hf).const_smul k)
      simpa only [v,m,Function.comp_apply,he hs,map_smul,ContinuousLinearMap.smul_apply,smul_neg]
        using H
    · intro s hs
      have H := affine_speed P hP (hf hs)
      rw [hL] at H
      rw [he hs]
      simp only [Function.comp_apply,v,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      rw [← mul_assoc,← pow_two,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hk,H]
      dsimp only [k]
      field_simp [hrl.ne']
  have hu (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt q (u t) J t := by
    obtain ⟨l,r,_,_,_,htw,hn,v,hv,_,_⟩ := hwindow t ht
    have H := (hv t htw).mono_of_mem_nhdsWithin hn
    rw [show u t = v t from H.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact H
  have hODE (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt u (-(m.Γ (q t) (u t) (u t))) J t ∧
        √(m.g (q t) (u t) (u t)) = D := by
    obtain ⟨l,r,hl,hr,hlr,htw,hn,v,hv,hv',hvel⟩ := hwindow t ht
    have hsub : Icc l r ⊆ J := Icc_subset_Icc hl.1 hr.2
    have he : EqOn u v (Icc l r) := fun s hs => by
      have huniq := uniqueDiffOn_Icc hlr s hs
      exact (((hu s (hsub hs)).mono hsub).derivWithin huniq).symm.trans ((hv s hs).derivWithin huniq)
    rw [he htw]
    exact ⟨(((hv' t htw).congr he (he htw))).mono_of_mem_nhdsWithin hn,hvel t htw⟩
  let P : ChartCurve m.domain x y :=
    ⟨q,u,(hq 0).trans (congrArg Subtype.val hx),(hq 1).trans (congrArg Subtype.val hy),
      fun t ht => (hq ⟨t,ht⟩).symm ▸ (γ ⟨t,ht⟩).2,hu,fun t ht => (hODE t ht).1.continuousWithinAt⟩
  have hP (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt P.vel (-(m.Γ (P.pos t) (P.vel t) (P.vel t))) J t := (hODE t ht).1
  refine ⟨P,smooth_affine_chart P hP,hP,?_,fun t => (hq t).symm⟩
  exact (affine_speed P hP (left_mem_Icc.mpr zero_le_one)).symm.trans (hODE 0 (left_mem_Icc.mpr zero_le_one)).2

open InterpolationTreeClipping OscillatoryChordHeight

private theorem interpolation_dist {M : Type*} [MetricSpace M] (g : Interpolation M)
    (hs : EndpointSpeed g) (x y : M) (s t : I) :
    dist (g.interp x y s) (g.interp x y t) = |(s:ℝ)-t| * dist x y := by
  have H (s t : I) (hst : (s:ℝ) ≤ t) :
      dist (g.interp x y s) (g.interp x y t) = ((t:ℝ)-s)*dist x y := by
    by_cases h : (s:ℝ) = 1
    · have he : s = t := Subtype.ext (h.trans (le_antisymm t.2.2 (h ▸ hst)).symm)
      simp [he]
    have hpos : 0 < 1-(s:ℝ) := sub_pos.mpr (lt_of_le_of_ne s.2.2 h)
    let u : I := ⟨((t:ℝ)-s)/(1-(s:ℝ)),div_nonneg (sub_nonneg.mpr hst) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right t.2.2 _)⟩
    have hu : (1-(u:ℝ))*(s:ℝ)+(u:ℝ)*1 = (t:ℝ) := by
      change (1-((t:ℝ)-s)/(1-(s:ℝ)))*(s:ℝ)+((t:ℝ)-s)/(1-(s:ℝ))*1 = (t:ℝ)
      field_simp [hpos.ne']
      ring
    have H₀ := g.subsegment x y s.2 (right_mem_Icc.mpr zero_le_one) s.2.2 u.2
    rw [g.right,hu] at H₀
    change g.interp (g.interp x y s) y u = g.interp x y t at H₀
    have H₁ := (hs (g.interp x y s) y u).1
    rw [H₀,(hs x y s).2,dist_comm] at H₁
    refine H₁.trans ?_
    change (((t:ℝ)-s)/(1-(s:ℝ)))*((1-(s:ℝ))*dist x y) = _
    field_simp [hpos.ne']
    ring
  rcases le_total (s:ℝ) (t:ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact H s t h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),dist_comm (g.interp x y s) (g.interp x y t)]
    exact H t s h

/-- The witness theorem's minimizing-chart hypothesis follows from the
endpoint distances of the interpolation on the constructed length metric. -/
theorem hasMinimizingChartChords {a δ : ℝ} (ha : a ∈ J) (hδ : δ ∈ J)
    (g : @Interpolation Domain (lengthMetric ha hδ))
    (hs : @EndpointSpeed Domain (lengthMetric ha hδ) g) :
    @HasMinimizingChartChords Domain (lengthMetric ha hδ) a δ (Equiv.refl Domain) g := by
  letI : MetricSpace Domain := lengthMetric ha hδ
  intro x y
  obtain ⟨P,_,hODE,hL,hmatch⟩ := affine_representation ha hδ (g.interp x y) (g.left x y)
    (g.right x y) (interpolation_dist g hs x y)
  exact ⟨P,hODE,hL,fun t => Subtype.ext (hmatch t).symm⟩

end
end KKM.OscillatoryHadamard
