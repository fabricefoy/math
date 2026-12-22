import SprayFiveArcJoins

/-! A missing supported point in the actual three-point hull closure. -/

open Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff unitInterval

namespace KKM.SprayFiveArcCompletion

open ShortGeodesicChart SprayScaledEndpoints SpraySignedPartners SprayMovingPlanes SprayFiveArcJoins
open SprayFiveArcDescent HullStageDescent HullInterpolation CoupledQuarticSpray ShortSegmentMinimization ShortHullTrapping
open TangentChord GaussLemma
open private homogeneous_bounds from CoupledQuarticRegularity
open private convexOn_sq_norm_of_acceleration_le from ShortHullTrapping

noncomputable section

set_option maxHeartbeats 3500000

private abbrev J := Icc (0 : ℝ) 1
private abbrev euc : Coord3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm

variable {A : Coord3 × Coord3 → Coord3}

/-- The acceleration bound along short phases makes all sufficiently small
Euclidean balls invariant under the selected chords. -/
theorem spray_coordinate_balls (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) :
    ∃ R > (0 : ℝ), ∀ s ≤ R, ∀ ab : Coord3 × Coord3,
      ab.1 ∈ coordinateBall euc 0 s → ab.2 ∈ coordinateBall euc 0 s →
      ab ∈ g.segmentDomain ∧ ∀ t ∈ J, g.segment ab t ∈ coordinateBall euc 0 s := by
  obtain ⟨ρ,hρ,C,hC₀,hbound⟩ := homogeneous_bounds hhom hC
  let k := ‖(euc : Coord3 →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ * C *
    ‖(euc.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] Coord3)‖ ^ 2
  let N := {z : Coord3 × Coord3 | z ∈ ball (0,0) ρ ∧ ‖euc z.1‖ * k < 1}
  have hki : Continuous (fun z : Coord3 × Coord3 => ‖euc z.1‖*k) :=
    ((euc.continuous.comp continuous_fst).norm).mul continuous_const
  have hcut : (fun z : Coord3 × Coord3 => ‖euc z.1‖*k) ⁻¹' Iio 1 ∈ 𝓝 ((0 : Coord3),0) := by
    apply hki.continuousAt.preimage_mem_nhds
    apply Iio_mem_nhds
    exact (show ‖euc (0 : Coord3)‖*k < (1 : ℝ) by rw [map_zero,norm_zero,zero_mul]; exact zero_lt_one)
  have hN : N ∈ 𝓝 ((0 : Coord3),0) :=
    inter_mem (ball_mem_nhds _ hρ) hcut
  have hbase := g.endpointChart.left_inv g.endpointChart_rest_mem
  rw [g.endpointChart_apply,g.endpoint_at_rest] at hbase
  have hinv : Tendsto g.endpointChart.symm (𝓝 (0,0)) (𝓝 (0,0)) := by
    have H := (g.endpointChart.continuousOn_symm _ g.endpointChart_base_mem).continuousAt
      (g.endpointChart.open_target.mem_nhds g.endpointChart_base_mem)
    have H' := H.tendsto
    rw [show g.endpointChart.symm ((0 : Coord3),(0 : Coord3)) = (0,0) from hbase] at H'
    exact H'
  have hdom : ∀ᶠ ab in 𝓝 ((0 : Coord3),(0 : Coord3)), ab ∈ g.segmentDomain :=
    g.segmentDomain_open.mem_nhds g.segmentDomain_base
  have hevent := hdom.and
    (hinv.eventually (shortExponential_phase_stays_near g hN))
  let f := fun ab : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
    (euc.symm ab.1,euc.symm ab.2)
  have hf : Tendsto f (𝓝 (0,0)) (𝓝 (0,0)) := by
    have H : Continuous f := (euc.symm.continuous.comp continuous_fst).prodMk
      (euc.symm.continuous.comp continuous_snd)
    simpa only [f,Prod.fst_zero,Prod.snd_zero,map_zero] using H.continuousAt (x := (0,0)).tendsto
  obtain ⟨δ,hδ,hlocal⟩ := Metric.mem_nhds_iff.mp (hf.eventually hevent)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro s hs ab h₁ h₂
  have h₁' : ‖euc ab.1‖ ≤ s := by simpa [coordinateBall] using h₁
  have h₂' : ‖euc ab.2‖ ≤ s := by simpa [coordinateBall] using h₂
  have hₛ : 0 ≤ s := (norm_nonneg _).trans h₁'
  have hm : (euc ab.1,euc ab.2) ∈ ball (0,0) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    simpa only [Prod.fst_zero,Prod.snd_zero,dist_zero_right] using
      And.intro (h₁'.trans_lt (hs.trans_lt (half_lt_self hδ)))
        (h₂'.trans_lt (hs.trans_lt (half_lt_self hδ)))
  have H := hlocal hm
  change f (euc ab.1,euc ab.2) ∈ g.segmentDomain ∧
    (∀ t ∈ J, g.path (g.endpointChart.symm (f (euc ab.1,euc ab.2))) t ∈ N) at H
  rw [show f (euc ab.1,euc ab.2) = ab by simp [f,Prod.eta]] at H
  obtain ⟨hab,hphase⟩ := H
  let z := g.endpointChart.symm ab
  let x (t : ℝ) := euc (g.path z t).1
  let v (t : ℝ) := euc (g.path z t).2
  let a (t : ℝ) := euc (A (g.path z t))
  have hx (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt x (v t) J t :=
    euc.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      ((fst ℝ Coord3 Coord3).hasFDerivAt.comp_hasDerivWithinAt t (g.follows z hab.1.2 t ht))
  have hv (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt v (a t) J t :=
    euc.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      ((snd ℝ Coord3 Coord3).hasFDerivAt.comp_hasDerivWithinAt t (g.follows z hab.1.2 t ht))
  have hacc (t : ℝ) (ht : t ∈ J) : ‖x t‖*‖a t‖ ≤ ‖v t‖^2 := by
    have hw : ‖(g.path z t).2‖ ≤ ‖(euc.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] Coord3)‖*‖v t‖ := by
      simpa [v] using (euc.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] Coord3).le_opNorm (v t)
    have hb : ‖a t‖ ≤ k*‖v t‖^2 := by
      calc
        _ ≤ ‖(euc : Coord3 →L[ℝ] EuclideanSpace ℝ (Fin 3))‖*‖A (g.path z t)‖ :=
          (euc : Coord3 →L[ℝ] EuclideanSpace ℝ (Fin 3)).le_opNorm _
        _ ≤ _ := by
          have hb := (hbound (g.path z t) (hphase t ht).1).1
          have h := hb.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hw 2) (zero_le_one.trans hC₀))
          convert mul_le_mul_of_nonneg_left h
            (norm_nonneg (euc : Coord3 →L[ℝ] EuclideanSpace ℝ (Fin 3))) using 1
          dsimp [k]
          ring
    calc
      _ ≤ ‖x t‖*(k*‖v t‖^2) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (sq_nonneg _) (hphase t ht).2.le
  have hconv := convexOn_sq_norm_of_acceleration_le hx hv hacc
  refine ⟨hab,fun t ht => ?_⟩
  have h0 : ‖x 0‖ ≤ s := by
    change ‖euc (g.segment ab 0)‖ ≤ s
    rwa [g.segment_zero hab]
  have h1 : ‖x 1‖ ≤ s := by
    change ‖euc (g.segment ab 1)‖ ≤ s
    rwa [g.segment_one hab]
  have h := hconv.2 (show (0 : ℝ) ∈ J by norm_num) (show (1 : ℝ) ∈ J by norm_num)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at h
  have hle : ‖x t‖^2 ≤ s^2 := h.trans (calc
    _ ≤ (1-t)*s^2+t*s^2 := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h0 2) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) ht.1)
    _ = _ := by ring)
  simpa [coordinateBall,x,z,ShortExponential.segment] using (sq_le_sq₀ (norm_nonneg _) hₛ).mp hle

/-- The closure of each small ordinary hull is compact, chord closed, and
shrinks to the base point. -/
theorem actual_triangle_traps (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) (a b c : Coord3) :
    let Q := fun r => closure (hull (interpolation g) (fiveVertices a b c r))
    (∀ R > (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, Q r ⊆ ball 0 R) ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompact (Q r) ∧
      ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r) := by
  intro Q
  obtain ⟨R,hR,htrap⟩ := spray_coordinate_balls g hhom hC
  let M := 1+‖euc a‖+‖euc b‖+‖euc c‖
  have hM : 0 < M := by dsimp [M]; positivity
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Q r ⊆ coordinateBall euc 0 (r*M) ∧
      IsCompact (Q r) ∧ ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hR hM))]
      with r hr hsmall
    have hr' : 0 < r := hr
    have hRr : r*M ≤ R := ((lt_div_iff₀ hM).mp hsmall).le
    have hVert : fiveVertices a b c r ⊆ coordinateBall euc 0 (r*M) := by
      intro x hx
      simp only [fiveVertices,mem_insert_iff,mem_singleton_iff] at hx
      have hp (u : Coord3) (hu : ‖euc u‖ ≤ M) :
          r • u ∈ coordinateBall euc 0 (r*M) := by
        simpa [coordinateBall,norm_smul,Real.norm_of_nonneg hr'.le] using
          mul_le_mul_of_nonneg_left hu hr'.le
      rcases hx with rfl | rfl | rfl
      · exact hp a (by
        change ‖euc a‖ ≤ 1+‖euc a‖+‖euc b‖+‖euc c‖
        linarith only [norm_nonneg (euc b),norm_nonneg (euc c)])
      · exact hp b (by
        change ‖euc b‖ ≤ 1+‖euc a‖+‖euc b‖+‖euc c‖
        linarith only [norm_nonneg (euc a),norm_nonneg (euc c)])
      · exact hp c (by
        change ‖euc c‖ ≤ 1+‖euc a‖+‖euc b‖+‖euc c‖
        linarith only [norm_nonneg (euc a),norm_nonneg (euc b)])
    have hE : hull (interpolation g) (fiveVertices a b c r) = shortHull g (fiveVertices a b c r) := by
      classical
      let B := coordinateBall euc 0 (r*M)
      have aux (x y : Coord3) (hx : x ∈ B) (hy : y ∈ B) := htrap _ hRr (x,y) hx hy
      have hB : ∀ n, stage (interpolation g) (fiveVertices a b c r) n ⊆ B := by
        intro n
        induction n with
        | zero => exact hVert
        | succ n ih =>
          rintro _ (hx | ⟨x,hx,y,hy,t,rfl⟩)
          · exact ih hx
          · exact (aux x y (ih hx) (ih hy)).2 t t.property
      have hEq (n : ℕ) : stage (interpolation g) (fiveVertices a b c r) n =
          stage (fun x y t => if (x,y) ∈ g.segmentDomain then g.segment (x,y) t else x)
            (fiveVertices a b c r) n := by
        induction n with
        | zero => rfl
        | succ n ih =>
          change (stage (interpolation g) _ n ∪ _) = (stage _ _ n ∪ _)
          rw [← ih]
          congr 1
          ext p
          constructor <;> rintro ⟨x,hx,y,hy,t,ht⟩ <;>
            exact ⟨x,hx,y,hy,t,by
              simpa only [interpolation,(aux x y (hB n hx) (hB n hy)).1,if_pos] using ht⟩
      exact iUnion_congr hEq
    dsimp only [Q]
    rw [hE]
    obtain ⟨hBQ,hK,hQ⟩ := compact_closed_shortHull euc g hVert (htrap _ hRr)
    exact ⟨hBQ,hK,hQ,(subset_shortHull g _).trans subset_closure⟩
  refine ⟨?_,h.mono fun _ hi => hi.2⟩
  intro δ hδ
  let k := ‖(euc.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] Coord3)‖*M
  have ht : Tendsto (fun r : ℝ => r*k) (𝓝[>] 0) (𝓝 0) := by
    have hR : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using hR.mul
      (tendsto_const_nhds (x := k))
  filter_upwards [h,ht.eventually_lt_const hδ] with r hr hsmall u hu
  have hu' : ‖euc u‖ ≤ r*M := by simpa [coordinateBall] using hr.1 hu
  have hn : ‖u‖ ≤ ‖(euc.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] Coord3)‖*‖euc u‖ := by
    simpa using (euc.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] Coord3).le_opNorm (euc u)
  rw [mem_ball,dist_zero_right]
  apply lt_of_le_of_lt (hn.trans (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)))
  convert hsmall using 1
  dsimp [k]
  ring

private def horizontalError (z q : Coord3) : ℝ := (q 0-z 0)^2+(q 1-z 1)^2

private theorem continuous_horizontalError (z : Coord3) : Continuous (horizontalError z) := by
  unfold horizontalError
  fun_prop

private theorem horizontalError_eq_zero {z q : Coord3} :
    horizontalError z q = 0 ↔ q 0 = z 0 ∧ q 1 = z 1 := by
  unfold horizontalError
  constructor
  · intro h
    constructor
    · nlinarith [sq_nonneg (q 1-z 1)]
    · nlinarith [sq_nonneg (q 0-z 0)]
  · rintro ⟨h₀,h₁⟩
    rw [h₀,h₁]
    ring

private def objective (r : ℝ) (z q : Coord3) : ℝ :=
  q 2-horizontalError z (r⁻¹ • q)

private def objectiveDerivative (r : ℝ) (z q : Coord3) : Coord3 →L[ℝ] ℝ :=
  vertical - (2*r⁻¹*(r⁻¹*q 0-z 0)) • proj 0 - (2*r⁻¹*(r⁻¹*q 1-z 1)) • proj 1

private theorem objective_hasFDerivAt (r : ℝ) (z q : Coord3) :
    HasFDerivAt (objective r z) (objectiveDerivative r z q) q := by
  have h (i : Fin 3) : HasFDerivAt (fun q : Coord3 => (r⁻¹*q i-z i)^2)
      ((2*r⁻¹*(r⁻¹*q i-z i)) • (proj i : Coord3 →L[ℝ] ℝ)) q := by
    have D := ((((proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
      (x := q)).const_mul r⁻¹).sub_const (z i))
    have H := D.mul D
    have he : (fun q : Coord3 => (r⁻¹*q i-z i)^2) =
        fun q => (r⁻¹*q i-z i)*(r⁻¹*q i-z i) := by funext q; ring
    rw [he]
    refine H.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    simp only [coe_smul',Pi.smul_apply,smul_eq_mul,proj_apply,add_apply]
    ring
  have H := (vertical.hasFDerivAt (x := q)).sub ((h 0).add (h 1))
  refine H.congr_fderiv ?_
  unfold objectiveDerivative
  abel

private theorem support_at_objective_max {r : ℝ} {z q : Coord3} {Q : Set Coord3}
    (hmax : IsMaxOn (objective r z) Q q) : HasSupport Q q := by
  let m := objectiveDerivative r z q
  refine ⟨m,?_,?_⟩
  · intro h
    have H := congrArg (fun (f : Coord3 →L[ℝ] ℝ) => f verticalUnit) h
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    norm_num [m,objectiveDerivative,vertical,verticalUnit,Pi.single_apply,h02,h12] at H
  · apply closure_minimal (s := arcVelocities Q q) (t := {w : Coord3 | m w ≤ 0})
      _ (isClosed_le m.continuous continuous_const)
    rintro w ⟨f,hf₀,hf,hfQ⟩
    have hd := (objective_hasFDerivAt r z q).comp_hasDerivAt_of_eq 0 hf hf₀.symm
    apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [hfQ,self_mem_nhdsWithin] with t ht hpos
    simp only [slope_def_field,zero_add,Function.comp_apply,hf₀,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr (hmax ht))

/-- A flat interior fan point can avoid any finite family of lines with
nonzero horizontal direction. -/
theorem flat_fan_avoids_arcs {a b c : Coord3} (hdet : minor (b-a) (c-a) ≠ 0)
    {ι : Type*} [Finite ι] (flat : ι → Coord3 × Coord3)
    (hn : ∀ i, ((flat i).2-(flat i).1) 0 ≠ 0 ∨ ((flat i).2-(flat i).1) 1 ≠ 0) :
    ∃ t ∈ J, ∃ s ∈ J,
      let z := (a+t • (b-a))+s • (c-(a+t • (b-a)))
      ∀ i (u : ℝ), horizontalError z ((flat i).1+u • ((flat i).2-(flat i).1)) ≠ 0 := by
  let v := b-a
  let w := c-a
  let d (i : ι) := (flat i).2-(flat i).1
  have hab (i : ι) : minor (d i) v ≠ 0 ∨ minor (d i) w ≠ 0 := by
    by_contra h
    push_neg at h
    have h₀ : (d i) 0 * minor v w = 0 := by
      unfold minor at h ⊢
      linear_combination v 0*h.2 - w 0*h.1
    have h₁ : (d i) 1 * minor v w = 0 := by
      unfold minor at h ⊢
      linear_combination v 1*h.2 - w 1*h.1
    exact (hn i).elim (fun he => he ((mul_eq_zero.mp h₀).resolve_right hdet))
      (fun he => he ((mul_eq_zero.mp h₁).resolve_right hdet))
  obtain ⟨x,hx,y,hy,hd⟩ := box_avoids_finite_lines
    (fun i => minor (d i) v) (fun i => minor (d i) w) (fun i => minor (d i) ((flat i).1-a))
    hab (show (1/4 : ℝ) < 1/3 by norm_num) (show (1/4 : ℝ) < 1/3 by norm_num)
  let t := x/(1-y)
  have hy₁ : 0 < 1-y := by linarith [hy.2]
  have ht : t ∈ J := ⟨div_nonneg (by linarith [hx.1]) hy₁.le,
    (div_le_iff₀ hy₁).mpr (by linarith [hx.2,hy.2])⟩
  refine ⟨t,ht,y,⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
  intro z i u hz
  have hty : (1-y)*t = x := by rw [mul_comm]; exact div_mul_cancel₀ _ hy₁.ne'
  have hZ : z = a+x • v+y • w := by
    have he : z = a+((1-y)*t) • v+y • w := by dsimp [z,v,w]; module
    rwa [hty] at he
  have he := horizontalError_eq_zero.mp hz
  rw [hZ] at he
  let p₁ := (flat i).1+u • ((flat i).2-(flat i).1)
  let p₂ := a+x • v+y • w
  have hd' : (p₁ 0,p₁ 1) = (p₂ 0,p₂ 1) := Prod.ext he.1 he.2
  have H := congrArg (fun q : ℝ × ℝ => (d i) 0*q.2-(d i) 1*q.1) hd'
  dsimp only [p₁,p₂] at H
  apply hd i
  simp only [minor,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at H ⊢
  change _ = _ at H
  simp only [d,Pi.sub_apply] at H ⊢
  dsimp [v,w] at H ⊢
  try simp only [Pi.sub_apply] at H ⊢
  linear_combination -H

private theorem eventually_arc_error_gap (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v))
    {ι : Type*} [Finite ι] [Nonempty ι] {arcs : ℝ → ι → Coord3 × Coord3}
    {flat : ι → Coord3 × Coord3}
    (hE : ∀ i, Tendsto (fun r => arcs r i) (𝓝[>] 0) (𝓝 (flat i))) {z : Coord3}
    (hz : ∀ i (u : ℝ), horizontalError z ((flat i).1+u • ((flat i).2-(flat i).1)) ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ q ∈ arcUnion g r (arcs r), ε < horizontalError z (r⁻¹ • q) := by
  classical
  letI := Fintype.ofFinite ι
  letI : TopologicalSpace ι := ⊥
  letI : DiscreteTopology ι := ⟨rfl⟩
  let F := fun q : ι × ℝ => horizontalError z ((flat q.1).1+q.2 • ((flat q.1).2-(flat q.1).1))
  let T : Set (ι × ℝ) := univ ×ˢ J
  have hT : IsCompact T := isCompact_univ.prod isCompact_Icc
  have hnon : T.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨(i,0),mem_univ _,by norm_num [J]⟩
  have hcont : Continuous F := (continuous_horizontalError z).comp
    (((continuous_of_discreteTopology : Continuous (fun i : ι => (flat i).1)).comp continuous_fst).add
      (continuous_snd.smul
        ((continuous_of_discreteTopology : Continuous (fun i : ι => (flat i).2-(flat i).1)).comp
          continuous_fst)))
  obtain ⟨q,hq,hmin⟩ := hT.exists_isMinOn hnon hcont.continuousOn
  have hp : 0 < F q := lt_of_le_of_ne (by unfold F horizontalError; positivity) (Ne.symm (hz q.1 q.2))
  let ε := F q/2
  refine ⟨ε,half_pos hp,?_⟩
  have hEach (i : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ J,
      ε < horizontalError z (r⁻¹ • arcPoint g r (arcs r i) t) := by
    let Bad (r t : ℝ) := horizontalError z (r⁻¹ • arcPoint g r (arcs r i) t) ≤ ε
    have H := eventually_on_compact_of_limit (P := Bad) (O := (∅ : Set ℝ)) isCompact_Icc isOpen_empty
      (by
        intro r t u hr hrpos ht htlim hu hb
        have hr' : Tendsto r atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall hrpos⟩
        have hrn : ∀ᶠ n in atTop, r n ≠ 0 := Eventually.of_forall (fun n => (hrpos n).ne')
        have ha := ((hE i).fst_nhds.comp hr')
        have hb' := ((hE i).snd_nhds.comp hr')
        have hlim := (scaledBase_tendsto g hhom hC hr hrn ha hb' htlim
          (Eventually.of_forall ht)).fst_nhds
        have hDom := (scaled_arc_uniform_error g hhom hC hr hrn ha hb' 1 zero_lt_one).mono
          (fun _ h => h.1)
        have he := hlim.congr' (show (fun n => (scaledBase g (arcs (r n) i).1 (arcs (r n) i).2
              (r n,t n)).1) =ᶠ[atTop] (fun n => (r n)⁻¹ • arcPoint g (r n) (arcs (r n) i) (t n)) by
          filter_upwards [hDom,hrn] with n hd hn
          change (r n • (arcs (r n) i).1,r n • (arcs (r n) i).2) ∈ g.segmentDomain at hd
          rw [scaledBase_of_domain g _ _ hn hd]
          rfl)
        have hle : F (i,u) ≤ ε :=
          le_of_tendsto ((continuous_horizontalError z).continuousAt.tendsto.comp he) (Eventually.of_forall hb)
        exact ((not_lt_of_ge ((hmin (show (i,u) ∈ T from ⟨mem_univ _,hu⟩)).trans hle))
          (half_lt_self hp)).elim)
    exact H.mono fun _ H' t ht => lt_of_not_ge (fun hh => H' t ht hh)
  have HH := Filter.eventually_all.mpr hEach
  filter_upwards [HH] with r hr q hq
  obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hq
  exact hr i t ht

/-- A fixed affine fan point attracts a maximizer of the height minus the
squared horizontal error. The derivative in the vertical direction is one,
so the maximizer has a nonzero support even at a singular boundary point. -/
theorem eventually_missing_supported_point (g : ShortExponential A 0)
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hC : ∀ v ≠ 0, ContDiffAt ℝ 2 A (0,v)) {a b c : Coord3}
    (hdet : minor (b-a) (c-a) ≠ 0) {ι : Type*} [Finite ι] [Nonempty ι]
    {arcs : ℝ → ι → Coord3 × Coord3} {flat : ι → Coord3 × Coord3}
    (hE : ∀ i, Tendsto (fun r => arcs r i) (𝓝[>] 0) (𝓝 (flat i)))
    (hn : ∀ i, ((flat i).2-(flat i).1) 0 ≠ 0 ∨ ((flat i).2-(flat i).1) 1 ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let Q := closure (hull (interpolation g) (fiveVertices a b c r))
      ∃ q ∈ Q, HasSupport Q q ∧ q ∉ arcUnion g r (arcs r) := by
  let Q := fun r => closure (hull (interpolation g) (fiveVertices a b c r))
  obtain ⟨hsmall,htrap⟩ := actual_triangle_traps g hhom hC a b c
  obtain ⟨t,ht,s,hs,hz⟩ := flat_fan_avoids_arcs hdet flat hn
  let z₁ := a+t • (b-a)
  let z := z₁+s • (c-z₁)
  obtain ⟨ε,hε,hgap⟩ := eventually_arc_error_gap g hhom hC hE (z := z) hz
  let B (r : ℝ) := scaledBase g a b (r,t)
  let U (r : ℝ) := g.segment (arcPoint g r (a,b) t,r • c) s
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrn : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≠ 0 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono fun _ h => h.ne'
  have hB : Tendsto (fun r => (B r).1) (𝓝[>] 0) (𝓝 z₁) :=
    (scaledBase_tendsto g hhom hC hr hrn tendsto_const_nhds tendsto_const_nhds
      (tendsto_const_nhds (x := t)) (Eventually.of_forall fun _ => ht)).fst_nhds
  have hU₀ := (scaledBase_tendsto g hhom hC hr hrn hB (tendsto_const_nhds (x := c))
    (tendsto_const_nhds (x := s)) (Eventually.of_forall fun _ => hs)).fst_nhds
  have hU : Tendsto (fun r => r⁻¹ • U r) (𝓝[>] 0) (𝓝 z) := by
    apply hU₀.congr'
    filter_upwards [htrap,hrn] with r hq hn
    have haQ := hq.2.2 (show r • a ∈ fiveVertices a b c r by simp [fiveVertices])
    have hbQ := hq.2.2 (show r • b ∈ fiveVertices a b c r by simp [fiveVertices])
    have hcQ := hq.2.2 (show r • c ∈ fiveVertices a b c r by simp [fiveVertices])
    obtain ⟨hd,hcbr⟩ := hq.2.1 (r • a,r • b) haQ hbQ
    have he : r • (B r).1 = arcPoint g r (a,b) t := by
      simp only [B,scaledBase_of_domain g a b hn hd,smul_smul,mul_inv_cancel₀ hn,
        one_smul,arcPoint,ShortExponential.segment]
    rw [scaledBase_of_domain _ _ _ hn (hq.2.1 _ (he.symm ▸ hcbr t ht) hcQ).1]
    rw [he]
    rfl
  have hUQ : ∀ᶠ r in 𝓝[>] (0 : ℝ), U r ∈ Q r := by
    refine htrap.mono fun r hq => ?_
    have haQ := hq.2.2 (show r • a ∈ fiveVertices a b c r by simp [fiveVertices])
    have hbQ := hq.2.2 (show r • b ∈ fiveVertices a b c r by simp [fiveVertices])
    have hcQ := hq.2.2 (show r • c ∈ fiveVertices a b c r by simp [fiveVertices])
    exact (hq.2.1 (arcPoint g r (a,b) t,r • c) ((hq.2.1 (r • a,r • b) haQ hbQ).2 t ht) hcQ).2 s hs
  have hErr := (continuous_horizontalError z).continuousAt.tendsto.comp hU
  rw [horizontalError_eq_zero.mpr ⟨rfl,rfl⟩] at hErr
  filter_upwards [htrap,hsmall _ (show 0 < ε/4 by positivity),hgap,hUQ,
    hErr.eventually_lt_const (show 0 < ε/4 by positivity)]
    with r hq hbound hrGap hu he
  have hcont : Continuous (objective r z) :=
    (proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).continuous.sub
      ((continuous_horizontalError z).comp (continuous_const_smul _))
  obtain ⟨q,hqQ,hmax⟩ := hq.1.exists_isMaxOn ⟨U r,hu⟩ hcont.continuousOn
  refine ⟨q,hqQ,support_at_objective_max hmax,fun hK => ?_⟩
  have absZ (v : Coord3) (hv : v ∈ Q r) : |v 2| < ε/4 :=
    (norm_le_pi_norm v 2).trans_lt (by simpa using hbound hv)
  have hle := hmax hu
  change U r 2-horizontalError z (r⁻¹ • U r) ≤ q 2-horizontalError z (r⁻¹ • q) at hle
  change horizontalError z (r⁻¹ • U r) < ε/4 at he
  linarith only [hle,hrGap q hK,(abs_lt.mp (absZ q hqQ)).2,(abs_lt.mp (absZ (U r) hu)).1,he,hε]


/-- Descent for all supported joins and all supported finite-stage points,
with an omitted supported point of the same compact closure. -/
structure SupportedFiveArcHull {p : Coord3} (g : ShortExponential A p)
    (H K : Set Coord3) : Prop where
  compact : IsCompact (closure H)
  chordClosed : ∀ xy : Coord3 × Coord3, xy.1 ∈ closure H → xy.2 ∈ closure H →
    xy ∈ g.segmentDomain ∧ ∀ t ∈ J, g.segment xy t ∈ closure H
  nonclosed : ¬ IsClosed H
  join : ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Ioo (0 : ℝ) 1, HasSupport (closure H) (g.segment (x,y) t) →
    g.segment (x,y) t ∈ K
  supported : H ∩ {x | HasSupport (closure H) x} ⊆ K
  omitted : ∃ q ∈ closure H, HasSupport (closure H) q ∧ q ∉ K ∧ q ∉ H

/-- The three edges and the chords from two actual base points to the apex. -/
def physicalFiveArcs {p : Coord3} (g : ShortExponential A p)
    (a b c : Coord3) (s t : ℝ) : Set Coord3 :=
  g.segment (a,b) '' J ∪ g.segment (a,c) '' J ∪ g.segment (b,c) '' J ∪
    g.segment (g.segment (a,b) s,c) '' J ∪ g.segment (g.segment (a,b) t,c) '' J

theorem eventually_physicalFiveArcs (g : ShortExponential A 0) (a b c : Coord3)
    (f₁ f₂ : ℝ → ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r) =
        physicalFiveArcs g (r • a) (r • b) (r • c) (f₁ r) (f₂ r) := by
  filter_upwards [scaledBase_actual g a b, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with r hr hpos
  have hbase (t : ℝ) : r • (scaledBase g a b (r,t)).1 = g.segment (r • a,r • b) t := by
    rw [hr.2 t]
    exact smul_inv_smul₀ (ne_of_gt hpos) _
  rw [physicalFiveArcs, ← hbase (f₁ r), ← hbase (f₂ r)]
  ext x
  simp only [arcUnion, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact .inl (.inl (.inl (.inl hi)))
    · exact .inl (.inl (.inl (.inr hi)))
    · exact .inl (.inl (.inr hi))
    · exact .inl (.inr hi)
    · exact .inr hi
  · rintro ((((h|h)|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩

/-- The actual hull retains both moving feet and both supported descent statements. -/
theorem selected_flat_contacts_give_supported_hulls_with_roots
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A)
    (a b c : Coord3) (ha : a 2 = 0) (hb : b 2 = 0) (hc : c 2 = 0)
    (hdet : minor (b-a) (c-a) ≠ 0)
    {f₁₀ f₂₀ : ℝ} (h₁ : f₁₀ ∈ Ioo 0 1) (h₂ : f₂₀ ∈ Ioo 0 1) (hne : f₁₀ ≠ f₂₀)
    (hc₁ : c ≠ a+f₁₀ • (b-a)) (hc₂ : c ≠ a+f₂₀ • (b-a))
    (hs₁ : SimpleFlatFoot (flatProfile A a b c 1) (c-(a+f₁₀ • (b-a))) (b-a))
    (hs₂ : SimpleFlatFoot (flatProfile A a b c (-1)) (c-(a+f₂₀ • (b-a))) (b-a))
    (hp₁ : ∀ t ∈ J, TouchingPair (flatProfile A a b c 1) (c-(a+t • (b-a))) (b-a) → t = f₁₀)
    (hp₂ : ∀ t ∈ J, TouchingPair (flatProfile A a b c (-1)) (c-(a+t • (b-a))) (b-a) → t = f₂₀)
    (hInd : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      minor ((flat i).2-(flat i).1) ((flat j).2-(flat j).1) ≠ 0)
    (hGap : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      DiagonalGap A (k • vertical) ((flat i).2-(flat i).1) ((flat j).2-(flat j).1))
    (hInteriorFlat : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      let v := (flat i).2-(flat i).1
      let w := (flat j).2-(flat j).1
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      ∀ U : Coord3, U ≠ 0 → U 2 = 0 →
      (∀ q : ℝ, U ≠ q • v) → (∀ q : ℝ, U ≠ q • w) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) v U →
      TouchingPair (signedProfile A 0 (k • vertical) 1) w U → False)
    (hVertexDet : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      minor (e.2-e.1) ((![a,b] : Fin 2 → Coord3) d-e.1) ≠ 0)
    (hSimple : ∀ d : Fin 2, ∀ i : Fin 5, i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      SimpleFlatFoot (flatProfile A e.1 e.2 v 1) (v-e.1) (e.2-e.1))
    (hVertexFlat : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      ∀ s ∈ J, ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) (e.2-e.1) (v-(e.1+s • (e.2-e.1))) →
      if i = 3 ∨ i = 4 then s = 0 else False) :
    ∃ (g : ShortExponential A 0) (f₁ f₂ : ℝ → ℝ),
      Tendsto f₁ (𝓝[>] 0) (𝓝 f₁₀) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 f₂₀) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), apexFootEquation g a b c 1 (r,f₁ r) = 0 ∧
        apexFootEquation g a b c (-1) (r,f₂ r) = 0) ∧
      ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
        f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 ∧ f₁ r ≠ f₂ r ∧
        SupportedFiveArcHull g (hull (interpolation g) (fiveVertices a b c r))
          (arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r)) := by
  obtain ⟨g,f₁,f₂,hf₁,hf₂,hroots,hthreshold⟩ := selected_five_arcs_uniform_descent_with_roots hhom hsmooth
    a b c ha hb hc hdet h₁ h₂ hne hc₁ hc₂ hs₁ hs₂ hp₁ hp₂ hInd hGap hInteriorFlat
    hVertexDet hSimple hVertexFlat
  have hC (v : Coord3) (hv : v ≠ 0) : ContDiffAt ℝ 2 A (0,v) := by
    obtain ⟨R,hR,h⟩ := hsmooth
    exact (h 0 v (by simpa using hR) hv).of_le (WithTop.coe_le_coe.mpr le_top)
  let Q := fun r => closure (hull (interpolation g) (fiveVertices a b c r))
  obtain ⟨hsmall,htrap⟩ := actual_triangle_traps g hhom hC a b c
  have hQ : ∀ᶠ r in 𝓝[>] 0, ChordClosed g (Q r) ∧ fiveVertices a b c r ⊆ Q r :=
    htrap.mono fun _ hi => hi.2
  obtain ⟨R,hR,hdescent⟩ := hthreshold Q hsmall hQ
  have hab : b-a ≠ 0 := fun h => hdet (by rw [h]; simp [minor])
  have hfI : ∀ᶠ r in 𝓝[>] 0, f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 := by
    filter_upwards [hf₁.eventually (isOpen_Ioo.mem_nhds h₁),hf₂.eventually (isOpen_Ioo.mem_nhds h₂)]
      with r h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨hE,_⟩ := five_arc_flat_data g hhom hC a b c hf₁ hf₂ hfI hQ hab
    (sub_ne_zero.mpr hc₁) (sub_ne_zero.mpr hc₂)
  have hn (i : Fin 5) :
      ((fiveFlatEndpoints a b c f₁₀ f₂₀ i).2-(fiveFlatEndpoints a b c f₁₀ f₂₀ i).1) 0 ≠ 0 ∨
      ((fiveFlatEndpoints a b c f₁₀ f₂₀ i).2-(fiveFlatEndpoints a b c f₁₀ f₂₀ i).1) 1 ≠ 0 := by
    obtain ⟨j,hj⟩ : ∃ j : Fin 5, i ≠ j := by
      by_cases h : i = 0
      · exact ⟨1,by rw [h]; decide⟩
      · exact ⟨0,h⟩
    by_contra H
    push_neg at H
    exact hInd i j hj (by simp only [minor,H.1,H.2,zero_mul,sub_self])
  have hmissing := eventually_missing_supported_point g hhom hC hdet hE hn
  have hne' : ∀ᶠ r in 𝓝[>] (0 : ℝ), f₁ r ≠ f₂ r :=
    ((hf₁.sub hf₂).eventually_ne (sub_ne_zero.mpr hne)).mono
      fun _ h => sub_ne_zero.mp h
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 ∧ f₁ r ≠ f₂ r ∧
        SupportedFiveArcHull g (hull (interpolation g) (fiveVertices a b c r))
          (arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r)) := by
    filter_upwards [hmissing,htrap,hfI,hne',(mem_nhdsGT_iff_exists_Ioo_subset.mpr
      ⟨R,hR,Subset.rfl⟩ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 R)] with r hm ht hi hneR hr
    obtain ⟨q,hq,hS,hK⟩ := hm
    obtain ⟨hjoin,hsub⟩ := hdescent r hr
    have hn : q ∉ hull (interpolation g) (fiveVertices a b c r) :=
      fun hH => hK (hsub ⟨hH,hS⟩)
    refine ⟨hi.1,hi.2,hneR,ht.1,ht.2.1,fun hClosed => hn ?_,hjoin,hsub,q,hq,hS,hK,hn⟩
    rwa [← hClosed.closure_eq]
  obtain ⟨r₀,hr₀,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨g,f₁,f₂,hf₁,hf₂,hroots,r₀,hr₀,h⟩

/-- The supported hull theorem without the auxiliary foot equations. -/
theorem selected_flat_contacts_give_supported_hulls
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A)
    (a b c : Coord3) (ha : a 2 = 0) (hb : b 2 = 0) (hc : c 2 = 0)
    (hdet : minor (b-a) (c-a) ≠ 0)
    {f₁₀ f₂₀ : ℝ} (h₁ : f₁₀ ∈ Ioo 0 1) (h₂ : f₂₀ ∈ Ioo 0 1) (hne : f₁₀ ≠ f₂₀)
    (hc₁ : c ≠ a+f₁₀ • (b-a)) (hc₂ : c ≠ a+f₂₀ • (b-a))
    (hs₁ : SimpleFlatFoot (flatProfile A a b c 1) (c-(a+f₁₀ • (b-a))) (b-a))
    (hs₂ : SimpleFlatFoot (flatProfile A a b c (-1)) (c-(a+f₂₀ • (b-a))) (b-a))
    (hp₁ : ∀ t ∈ J, TouchingPair (flatProfile A a b c 1) (c-(a+t • (b-a))) (b-a) → t = f₁₀)
    (hp₂ : ∀ t ∈ J, TouchingPair (flatProfile A a b c (-1)) (c-(a+t • (b-a))) (b-a) → t = f₂₀)
    (hInd : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      minor ((flat i).2-(flat i).1) ((flat j).2-(flat j).1) ≠ 0)
    (hGap : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      DiagonalGap A (k • vertical) ((flat i).2-(flat i).1) ((flat j).2-(flat j).1))
    (hInteriorFlat : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      let v := (flat i).2-(flat i).1
      let w := (flat j).2-(flat j).1
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      ∀ U : Coord3, U ≠ 0 → U 2 = 0 →
      (∀ q : ℝ, U ≠ q • v) → (∀ q : ℝ, U ≠ q • w) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) v U →
      TouchingPair (signedProfile A 0 (k • vertical) 1) w U → False)
    (hVertexDet : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      minor (e.2-e.1) ((![a,b] : Fin 2 → Coord3) d-e.1) ≠ 0)
    (hSimple : ∀ d : Fin 2, ∀ i : Fin 5, i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      SimpleFlatFoot (flatProfile A e.1 e.2 v 1) (v-e.1) (e.2-e.1))
    (hVertexFlat : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      ∀ s ∈ J, ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) (e.2-e.1) (v-(e.1+s • (e.2-e.1))) →
      if i = 3 ∨ i = 4 then s = 0 else False) :
    ∃ (g : ShortExponential A 0) (f₁ f₂ : ℝ → ℝ),
      Tendsto f₁ (𝓝[>] 0) (𝓝 f₁₀) ∧ Tendsto f₂ (𝓝[>] 0) (𝓝 f₂₀) ∧
      ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
        f₁ r ∈ Ioo 0 1 ∧ f₂ r ∈ Ioo 0 1 ∧ f₁ r ≠ f₂ r ∧
        SupportedFiveArcHull g (hull (interpolation g) (fiveVertices a b c r))
          (arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r)) := by
  obtain ⟨g,f₁,f₂,hf₁,hf₂,_,r₀,hr₀,h⟩ := selected_flat_contacts_give_supported_hulls_with_roots
    hhom hsmooth a b c ha hb hc hdet h₁ h₂ hne hc₁ hc₂ hs₁ hs₂ hp₁ hp₂ hInd hGap
    hInteriorFlat hVertexDet hSimple hVertexFlat
  exact ⟨g,f₁,f₂,hf₁,hf₂,r₀,hr₀,h⟩

/-- The checked flat tests imply compact closure and an actual missing point. -/
theorem selected_flat_contacts_give_nonclosed_hulls
    (hhom : ∀ (x v : Coord3) (r : ℝ), A (x,r • v) = r^2 • A (x,v))
    (hsmooth : SmoothOffRest A)
    (a b c : Coord3) (ha : a 2 = 0) (hb : b 2 = 0) (hc : c 2 = 0)
    (hdet : minor (b-a) (c-a) ≠ 0)
    {f₁₀ f₂₀ : ℝ} (h₁ : f₁₀ ∈ Ioo 0 1) (h₂ : f₂₀ ∈ Ioo 0 1) (hne : f₁₀ ≠ f₂₀)
    (hc₁ : c ≠ a+f₁₀ • (b-a)) (hc₂ : c ≠ a+f₂₀ • (b-a))
    (hs₁ : SimpleFlatFoot (flatProfile A a b c 1) (c-(a+f₁₀ • (b-a))) (b-a))
    (hs₂ : SimpleFlatFoot (flatProfile A a b c (-1)) (c-(a+f₂₀ • (b-a))) (b-a))
    (hp₁ : ∀ t ∈ J, TouchingPair (flatProfile A a b c 1) (c-(a+t • (b-a))) (b-a) → t = f₁₀)
    (hp₂ : ∀ t ∈ J, TouchingPair (flatProfile A a b c (-1)) (c-(a+t • (b-a))) (b-a) → t = f₂₀)
    (hInd : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      minor ((flat i).2-(flat i).1) ((flat j).2-(flat j).1) ≠ 0)
    (hGap : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      DiagonalGap A (k • vertical) ((flat i).2-(flat i).1) ((flat j).2-(flat j).1))
    (hInteriorFlat : ∀ i j : Fin 5, i ≠ j →
      let flat := fiveFlatEndpoints a b c f₁₀ f₂₀
      let v := (flat i).2-(flat i).1
      let w := (flat j).2-(flat j).1
      ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      fiveLimitTest A a b c f₁₀ f₂₀ j (k • vertical) →
      ∀ U : Coord3, U ≠ 0 → U 2 = 0 →
      (∀ q : ℝ, U ≠ q • v) → (∀ q : ℝ, U ≠ q • w) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) v U →
      TouchingPair (signedProfile A 0 (k • vertical) 1) w U → False)
    (hVertexDet : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      minor (e.2-e.1) ((![a,b] : Fin 2 → Coord3) d-e.1) ≠ 0)
    (hSimple : ∀ d : Fin 2, ∀ i : Fin 5, i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      SimpleFlatFoot (flatProfile A e.1 e.2 v 1) (v-e.1) (e.2-e.1))
    (hVertexFlat : ∀ d : Fin 2, ∀ i : Fin 5,
      i = (if d = 0 then 2 else 1) ∨ i = 3 ∨ i = 4 →
      let e := fiveFlatEndpoints a b c f₁₀ f₂₀ i
      let v := (![a,b] : Fin 2 → Coord3) d
      ∀ s ∈ J, ∀ k ≠ (0 : ℝ), fiveLimitTest A a b c f₁₀ f₂₀ i (k • vertical) →
      TouchingPair (signedProfile A 0 (k • vertical) 1) (e.2-e.1) (v-(e.1+s • (e.2-e.1))) →
      if i = 3 ∨ i = 4 then s = 0 else False) :
    ∃ (g : ShortExponential A 0) (f₁ f₂ : ℝ → ℝ), ∃ r₀ > 0,
      ∀ r ∈ Ioo (0 : ℝ) r₀,
        let H := hull (interpolation g) (fiveVertices a b c r)
        let K := arcUnion g r (fiveArcEndpoints g a b c f₁ f₂ r)
        IsCompact (closure H) ∧ ¬ IsClosed H ∧ ∃ q ∈ closure H, HasSupport (closure H) q ∧ q ∉ K ∧ q ∉ H := by
  obtain ⟨g,f₁,f₂,_,_,r₀,hr₀,h⟩ := selected_flat_contacts_give_supported_hulls hhom hsmooth
    a b c ha hb hc hdet h₁ h₂ hne hc₁ hc₂ hs₁ hs₂ hp₁ hp₂ hInd hGap hInteriorFlat
    hVertexDet hSimple hVertexFlat
  refine ⟨g,f₁,f₂,r₀,hr₀,fun r hr => ?_⟩
  have hH := (h r hr).2.2.2
  exact ⟨hH.compact,hH.nonclosed,hH.omitted⟩

end
end KKM.SprayFiveArcCompletion

#print axioms KKM.SprayFiveArcCompletion.actual_triangle_traps

#print axioms KKM.SprayFiveArcCompletion.eventually_missing_supported_point

#print axioms KKM.SprayFiveArcCompletion.eventually_physicalFiveArcs
#print axioms KKM.SprayFiveArcCompletion.selected_flat_contacts_give_supported_hulls
#print axioms KKM.SprayFiveArcCompletion.selected_flat_contacts_give_nonclosed_hulls
