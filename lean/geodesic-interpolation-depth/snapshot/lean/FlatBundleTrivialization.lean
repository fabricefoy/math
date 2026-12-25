import FlatBundleConnection

/-! Local parallel gauges for smooth flat connections on trivial bundles.
Solve radial transport and identify its parameter derivative by the flat
radial variation equation. -/

open Filter Set Metric
open scoped Topology ContDiff

set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1600000

namespace KKM.FlatBundleConnection

open ShortGeodesicChart VariationalFlow

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

local notation "Op" => (F →L[ℝ] F)
local notation "State" => (E × E × Op)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem path_eq_of_const_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : ℝ → G} {v : G} {T : ℝ}
    (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt x v (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t = x 0 + t • v := by
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun q => x q - q • v) (0:G) (Icc 0 T) s := by
    simpa using (h s hs).sub (((hasDerivAt_id s).smul_const v).hasDerivWithinAt (s := Icc 0 T))
  have hz := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun _ _ => (show ‖(0 : G)‖ ≤ 0 by simp)) t ht
  have he : x t - t • v = x 0 := by
    simpa [norm_le_zero_iff, sub_eq_zero] using hz
  exact sub_eq_iff_eq_add.mp he

private def transportField (A : Connection E F) (z : State) : State :=
  (z.2.1,0,z.2.2.comp (A z.1 z.2.1))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem transportField_smooth {A : Connection E F} {z : State}
    (hA : ContDiffAt ℝ ∞ A z.1) : ContDiffAt ℝ ∞ (transportField A) z := by
  have hv : ContDiffAt ℝ ∞ (fun y : State => y.2.1) z := contDiffAt_fst.comp z contDiffAt_snd
  have hM : ContDiffAt ℝ ∞ (fun y : State => y.2.2) z := contDiffAt_snd.comp z contDiffAt_snd
  exact hv.prodMk (contDiffAt_const.prodMk
    (hM.clm_comp ((hA.comp z contDiffAt_fst).clm_apply hv)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem transportField_fderiv {A : Connection E F} {z : State}
    (hA : DifferentiableAt ℝ A z.1) (w : State) :
    (fderiv ℝ (transportField A) z w).2.2 =
      w.2.2.comp (A z.1 z.2.1) + z.2.2.comp
        (fderiv ℝ A z.1 w.1 z.2.1 + A z.1 w.2.1) := by
  let vx := (ContinuousLinearMap.fst ℝ E Op).comp (ContinuousLinearMap.snd ℝ E (E × Op))
  let Mx := (ContinuousLinearMap.snd ℝ E Op).comp (ContinuousLinearMap.snd ℝ E (E × Op))
  have hv := vx.hasFDerivAt (x := z)
  have hM := Mx.hasFDerivAt (x := z)
  let X := ContinuousLinearMap.fst ℝ E (E × Op)
  have hA' := hA.hasFDerivAt
  have ha := hA'.comp z X.hasFDerivAt
  have he := hv.prodMk ((hasFDerivAt_const (c := (0:E)) (x := z)).prodMk
    (hM.clm_comp (ha.clm_apply hv)))
  change HasFDerivAt (transportField A) _ z at he
  rw [he.fderiv]
  simp [vx,Mx,X,add_comm]

/-- A flat connection has a smooth local gauge satisfying dH = H A
and taking the identity value at the chosen base point. -/
theorem exists_parallel_gauge {A : Connection E F} {p : E} {W : Set E}
    (hW : IsOpen W) (hp : p ∈ W)
    (hA : ∀ x ∈ W, ContDiffAt ℝ ∞ A x)
    (hflat : ∀ x ∈ W, ∀ a b, curvature A x a b = 0) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      ∃ H : E → Op, H p = ContinuousLinearMap.id ℝ F ∧ ContDiffOn ℝ ∞ H U ∧
        ∀ x ∈ U, ∀ a : E, fderiv ℝ H x a = (H x).comp (A x a) := by
  let I := ContinuousLinearMap.id ℝ F
  let p₀ : State := (p,0,I)
  let V := transportField A
  let W₀ := W ×ˢ (univ : Set (E × Op))
  have hp₀ : p₀ ∈ W₀ := ⟨hp,mem_univ _⟩
  have hW₀ : IsOpen W₀ := hW.prod isOpen_univ
  have hV (z : State) (hz : z ∈ W₀) : ContDiffAt ℝ ∞ V z := transportField_smooth (hA z.1 hz.1)
  have hV₀ : V p₀ = 0 := by simp [V,p₀,transportField]
  letI : CompleteSpace State := FiniteDimensional.complete ℝ State
  letI : ProperSpace State := FiniteDimensional.proper ℝ State
  obtain ⟨flow⟩ := exists_localFlow hV₀
    ((hV p₀ hp₀).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨R,hR,hS⟩ := Metric.mem_nhds_iff.mp (hW₀.mem_nhds hp₀)
  let S := closedBall p₀ (R/2)
  have hSW : S ⊆ W₀ := (closedBall_subset_ball (half_lt_self hR)).trans hS
  let δ := min flow.radius (R / 2 / flow.bound)
  have hδ : 0 < δ := lt_min flow.radius_pos (div_pos (half_pos hR) flow.bound_pos)
  let O := ball p₀ δ
  let T := flow.time
  have hT : 0 < T := flow.time_pos
  have hO (z : State) (hz : z ∈ O) : z ∈ closedBall p₀ flow.radius :=
    (mem_ball.mp hz).le.trans (min_le_left _ _)
  have hin (z : State) (hz : z ∈ O) (t : ℝ) (ht : t ∈ Icc 0 T) : flow.path z t ∈ S := by
    have hcen := flow.stationary p₀ (mem_closedBall_self flow.radius_pos.le) hV₀ t ht
    have hstab := flow.stability z (hO z hz) p₀ (mem_closedBall_self flow.radius_pos.le) t ht
    have hdist : dist z p₀ ≤ R / 2 / flow.bound :=
      (mem_ball.mp hz).le.trans (min_le_right _ _)
    exact mem_closedBall.mpr ((by simpa only [hcen] using hstab :
      dist (flow.path z t) p₀ ≤ flow.bound * dist z p₀).trans
        (by simpa only [mul_comm flow.bound (dist z p₀)] using (le_div_iff₀ flow.bound_pos).mp hdist))
  have hinit : ∀ z ∈ O, flow.path z 0 = z := fun z hz => flow.initial z (hO z hz)
  have hpath : ∀ z ∈ O, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (flow.path z) (V (flow.path z t)) (Icc 0 T) t :=
    fun z hz => flow.deriv z (hO z hz)
  have hvel (z : State) (hz : z ∈ O) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (flow.path z t).2.1 = z.2.1 := by
    let L := (ContinuousLinearMap.fst ℝ E Op).comp (ContinuousLinearMap.snd ℝ E (E × Op))
    have he := path_eq_of_const_deriv (x := fun s => (flow.path z s).2.1) (v := (0:E))
      (fun s hs => L.hasFDerivAt.comp_hasDerivWithinAt s (hpath z hz s hs)) ht
    simpa [hinit z hz] using he
  have hpos (z : State) (hz : z ∈ O) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (flow.path z t).1 = z.1 + t • z.2.1 := by
    have he := path_eq_of_const_deriv (x := fun s => (flow.path z s).1) (v := z.2.1) (fun s hs => by
      rw [← hvel z hz s hs]
      exact (ContinuousLinearMap.fst ℝ E (E × Op)).hasFDerivAt.comp_hasDerivWithinAt s (hpath z hz s hs)) ht
    simpa [hinit z hz] using he
  obtain ⟨_,J,_,hJ⟩ := compact_variation hT.le (isCompact_closedBall _ _) (convex_closedBall _ _)
    (show IsOpen O from isOpen_ball) hSW hV hin hinit hpath
  let z (x : E) : State := (p,T⁻¹ • (x-p),I)
  have hzcont : Continuous z := by
    unfold z
    fun_prop
  have hzp : z p = p₀ := by simp [z,p₀]
  let U := W ∩ z ⁻¹' O
  have hU : IsOpen U := hW.inter (isOpen_ball.preimage hzcont)
  have hpU : p ∈ U := ⟨hp,by change z p ∈ O; rw [hzp]; exact mem_ball_self hδ⟩
  let H (x : E) : Op := (flow.path (z x) T).2.2
  have hH₀ : H p = I := by
    unfold H
    rw [hzp,flow.stationary p₀ (mem_closedBall_self flow.radius_pos.le) hV₀ T ⟨hT.le,le_rfl⟩]
  have hHsmooth : ContDiffOn ℝ ∞ H U := by
    have hzsm : ContDiff ℝ ∞ z := contDiff_const.prodMk
      ((contDiff_id.sub contDiff_const).const_smul (T⁻¹ : ℝ) |>.prodMk contDiff_const)
    have hh := (smooth_flow hT.le (isCompact_closedBall _ _) (convex_closedBall _ _)
      (show IsOpen O from isOpen_ball) hSW hV hin hinit hpath ⟨hT.le,le_rfl⟩).comp
        (hzsm.contDiffOn (s := U)) (fun x hx => hx.2)
    exact contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hh)
  refine ⟨U,hU,hpU,inter_subset_left,H,hH₀,hHsmooth,?_⟩
  intro x hx a
  let Z := z x
  have hZ : Z ∈ O := hx.2
  let L := (ContinuousLinearMap.snd ℝ E Op).comp (ContinuousLinearMap.snd ℝ E (E × Op))
  let D : E →L[ℝ] State := (0 : E →L[ℝ] E).prod
    ((T⁻¹ • ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] Op))
  have hdZ : HasFDerivAt z D x := by
    have hh := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).const_smul (T⁻¹ : ℝ)
    exact (hasFDerivAt_const (c := p) (x := x)).prodMk
      (hh.prodMk (hasFDerivAt_const (c := I) (x := x)))
  have hDt := (L.hasFDerivAt.comp Z ((hJ Z hZ).2 T ⟨hT.le,le_rfl⟩).2.1).comp x hdZ
  change HasFDerivAt H _ x at hDt
  rw [hDt.fderiv]
  let X (t : ℝ) := (flow.path Z t).1
  let Y (t : ℝ) := (flow.path Z t).2.2
  let K (t : ℝ) := (J Z t (D a)).2.2
  let v := Z.2.1
  let w := T⁻¹ • a
  have hX (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt X v (Icc 0 T) t := by
    change HasDerivWithinAt X Z.2.1 (Icc 0 T) t
    rw [← hvel Z hZ t ht]
    exact (ContinuousLinearMap.fst ℝ E (E × Op)).hasFDerivAt.comp_hasDerivWithinAt t
      (hpath Z hZ t ht)
  have hXA (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffAt ℝ ∞ A (X t) :=
    hA _ (hSW (hin Z hZ t ht)).1
  have hY (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt Y ((Y t).comp (A (X t) v)) (Icc 0 T) t := by
    change HasDerivWithinAt Y ((Y t).comp (A (X t) Z.2.1)) (Icc 0 T) t
    rw [← hvel Z hZ t ht]
    exact L.hasFDerivAt.comp_hasDerivWithinAt t (hpath Z hZ t ht)
  have hK₀ : K 0 = 0 := by
    change (J Z 0 (D a)).2.2 = _
    rw [(hJ Z hZ).1]
    rfl
  have hJcomponents (t : ℝ) (ht : t ∈ Icc 0 T) :
      (J Z t (D a)).1 = t • w ∧ (J Z t (D a)).2.1 = w := by
    have he : (fun q => (flow.path q t).1) =ᶠ[𝓝 Z] (fun q => q.1 + t • q.2.1) :=
      eventually_of_mem (isOpen_ball.mem_nhds hZ) fun q hq => hpos q hq t ht
    have hf : (fun q => (flow.path q t).2.1) =ᶠ[𝓝 Z] (fun q => q.2.1) :=
      eventually_of_mem (isOpen_ball.mem_nhds hZ) fun q hq => hvel q hq t ht
    let P := ContinuousLinearMap.fst ℝ E (E × Op)
    let Q := (ContinuousLinearMap.fst ℝ E Op).comp (ContinuousLinearMap.snd ℝ E (E × Op))
    have hj := ((hJ Z hZ).2 t ht).2.1
    have h₁ := ((P.hasFDerivAt.comp Z hj).congr_of_eventuallyEq he.symm).unique
      (P.hasFDerivAt.add (Q.hasFDerivAt.const_smul t))
    have h₂ := ((Q.hasFDerivAt.comp Z hj).congr_of_eventuallyEq hf.symm).unique Q.hasFDerivAt
    refine ⟨?_,?_⟩
    · simpa [P,Q,D,w] using congrArg (fun B : State →L[ℝ] E => B (D a)) h₁
    · simpa [Q,D,w] using congrArg (fun B : State →L[ℝ] E => B (D a)) h₂
  have hK (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt K ((K t).comp (A (X t) v) +
        (Y t).comp (fderiv ℝ A (X t) (t • w) v + A (X t) w)) (Icc 0 T) t := by
    have hu := (ContinuousLinearMap.apply ℝ State (D a)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hJ Z hZ).2 t ht).1
    have hu' := L.hasFDerivAt.comp_hasDerivWithinAt t hu
    change HasDerivWithinAt K (fderiv ℝ (transportField A) (flow.path Z t)
      (J Z t (D a))).2.2 (Icc 0 T) t at hu'
    rw [transportField_fderiv ((hXA t ht).differentiableAt (by simp)),
      hvel Z hZ t ht,(hJcomponents t ht).1,(hJcomponents t ht).2] at hu'
    exact hu'
  have he := radial_variation_eq hX (fun t ht => (hXA t ht).differentiableAt (by simp))
    (fun t ht => hflat _ (hSW (hin Z hZ t ht)).1 _ _) hY hK₀ hK T ⟨hT.le,le_rfl⟩
  have hXT : X T = x := by
    rw [show X T = Z.1 + T • Z.2.1 from hpos Z hZ T ⟨hT.le,le_rfl⟩]
    change p + T • (T⁻¹ • (x-p)) = x
    rw [smul_smul,mul_inv_cancel₀ hT.ne',one_smul]
    abel
  change K T = (Y T).comp (A x a)
  rw [he,hXT,show T • w = a by dsimp [w]; rw [smul_smul,mul_inv_cancel₀ hT.ne',one_smul]]

end
end KKM.FlatBundleConnection

#print axioms KKM.FlatBundleConnection.exists_parallel_gauge
