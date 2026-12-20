import ChenTeoFrame

/-! The actual Jacobi tests in the Chen–Teo frame. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace ChenTeo

open KKM.Kerr (I X weighted weighted_comm quad)
open KKM.CoordinateMetricJet KKM.ShortGeodesicChart KKM.ShortChordJacobiJet
open KKM.CovariantJacobi KKM.ParallelJacobi

def domainOpen : IsOpen {q : X | Domain q} :=
  isOpen_iff_mem_nhds.mpr fun _ hq => domain_near hq

theorem christoffel_smooth {q : X} (hq : Domain q) :
    ContDiffAt ℝ 2 (metricChristoffel metric) q :=
  metricChristoffel_contDiffAt_succ (metric_posDef hq) (fun i j => metric_smooth hq i j _)

theorem christoffel_symmetric {q : X} (hq : Domain q) (u v : X) :
    metricChristoffel metric q u v = metricChristoffel metric q v u :=
  (coordinateMetricConnection metric _ domainOpen (fun _ h => metric_posDef h)
    (fun _ h i j => (metric_smooth h i j 1).differentiableAt le_rfl)).torsion_free q hq u v

private theorem component_diff {q : X} (hq : Domain q) (i j k l : I) :
    DifferentiableAt ℝ (component metric i j k l) q := by
  have h := (KKM.Kerr.Expr.smooth (n := 1) (good_curvature hq i j k l)).differentiableAt le_rfl
  exact h.congr_of_eventuallyEq ((domain_near hq).mono fun _ h => curvature_eq h i j k l)

private theorem contract_quad (r : RArray ℝ) (a b c d : X) :
    contractR r a b c d = quad r a b c d := by
  unfold contractR quad
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem contract_weighted (r : RArray ℝ) (a b c d : X) :
    contractR r a b c d = weighted a (fun i => weighted b (fun j =>
      weighted c (fun k => weighted d (r i j k)))) := by
  simp only [contractR, weighted, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem weighted_frame (a : X) (q : I → ℝ) :
    weighted (fromFrame a) q = weighted a (fun i => weighted (frame i) q) := by
  simp only [weighted, fromFrame, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem contract_frame (r : RArray ℝ) (a b c d : X) :
    contractR r (fromFrame a) (fromFrame b) (fromFrame c) (fromFrame d) =
      contractR (fun i j k l => contractR r (frame i) (frame j) (frame k) (frame l)) a b c d := by
  simp only [contract_weighted, weighted_frame]
  refine congrArg (weighted a) ?_
  funext i
  rw [weighted_comm (frame i) b]
  refine congrArg (weighted b) ?_
  funext j
  simp only [weighted_comm (frame j) c]
  rw [weighted_comm (frame i) c]
  refine congrArg (weighted c) ?_
  funext k
  simp only [weighted_comm (frame k) d, weighted_comm (frame j) d]
  rw [weighted_comm (frame i) d]

private theorem contract_weighted_tensor (R : I → RArray ℝ) (s a b c d : X) :
    weighted s (fun m => contractR (R m) a b c d) =
      contractR (fun i j k l => weighted s (fun m => R m i j k l)) a b c d := by
  rw [contract_weighted]
  simp only [contract_weighted, weighted_comm s a, weighted_comm s b, weighted_comm s c,
    weighted_comm s d]

private theorem curvature_contract (q v n u : X) :
    metricPairing metric q n (curvature (metricChristoffel metric) q u v) =
      contractR (fun i j k l => component metric i j k l q) v u n u := by
  rw [KKM.GibbonsHawkingFamily.metric_contract, contract_quad]
  unfold KKM.GibbonsHawkingFamily.contractChord quad
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem derivative_contract (q : X) (hq : Domain q) (v n u : X) :
    metricPairing metric q n (jacobiDerivative (metricChristoffel metric) q u v) =
      weighted u (fun m => contractR (fun i j k l => derivativeComponent metric m i j k l q)
        v u n u) := by
  simp only [contract_quad]
  exact KKM.Kerr.metric_jacobiDerivative_contraction metric domainOpen
    (fun _ h => metric_posDef h)
    (fun _ h i j => (metric_smooth h i j 1).differentiableAt le_rfl) hq
    (christoffel_smooth hq) (component_diff hq) v n u

theorem jacobi_frame (v n u : X) :
    metricPairing metric point (fromFrame n)
      (curvature (metricChristoffel metric) point (fromFrame u) (fromFrame v)) =
      contractR frameR v u n u := by
  rw [curvature_contract, contract_frame]
  rfl

theorem derivative_frame (v n u : X) :
    metricPairing metric point (fromFrame n)
      (jacobiDerivative (metricChristoffel metric) point (fromFrame u) (fromFrame v)) =
      ∑ m, u m * contractR (frameD m) v u n u := by
  rw [derivative_contract _ point_domain, weighted_frame]
  unfold weighted
  refine Finset.sum_congr rfl fun m _ => congrArg (u m * ·) ?_
  change weighted (frame m) (fun k =>
      contractR (fun i j l h => derivativeComponent metric k i j l h point)
        (fromFrame v) (fromFrame u) (fromFrame n) (fromFrame u)) = _
  rw [contract_weighted_tensor, contract_frame]
  congr 1
  funext i j k l
  unfold frameD weighted
  exact (contract_weighted_tensor
    (fun m i j k l => derivativeComponent metric m i j k l point)
    (frame m) (frame i) (frame j) (frame k) (frame l)).symm

private theorem contract_swap_normal (R : RArray ℝ) (h : ∀ i j k l, R i j k l = R k l i j)
    (a b c : X) : contractR R a b c b = contractR R c b a b := by
  simp only [contract_weighted]
  have hmove (i : I) : weighted b (fun j => weighted c (fun k => weighted b (R i j k))) =
      weighted c (fun k => weighted b (fun j => weighted b (R i j k))) := weighted_comm b c _
  simp_rw [hmove]
  rw [weighted_comm a c]
  refine congrArg (weighted c) ?_
  funext k
  have hs (i : I) : weighted b (fun j => weighted b (R i j k)) =
      weighted b (fun l => weighted b (fun j => R i j k l)) := weighted_comm b b _
  simp_rw [hs]
  rw [weighted_comm a b]
  refine congrArg (weighted b) ?_
  funext l
  refine congrArg (weighted a) ?_
  funext i
  refine congrArg (weighted b) ?_
  funext j
  exact h i j k l

private theorem frame_pair_symmetry :
    (∀ i j k l : I, frameRQ i j k l = frameRQ k l i j) ∧
    (∀ m i j k l : I, frameDQ m i j k l = frameDQ m k l i j) := by
  native_decide

private theorem frameR_swap (i j k l : I) : frameR i j k l = frameR k l i j := by
  rw [frameR_eq, frameR_eq, frame_pair_symmetry.1 i j k l]

private theorem frameD_swap (m i j k l : I) : frameD m i j k l = frameD m k l i j := by
  rw [frameD_eq, frameD_eq, frame_pair_symmetry.2 m i j k l]

private theorem contract_scale (r : RArray ℝ) (e u n : X) (c d : ℝ) :
    contractR r e (d • u) (c • n) (d • u) = (c*d^2) * contractR r e u n u := by
  simp only [contractR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem frame_tests_excluded (n u : X) (hn : n ≠ 0) (hu : u ≠ 0)
    (h₂ : n 2 = 0) (h₃ : n 3 = 0) (horth : gramPair n u = 0)
    (h : ∀ e : X, gramPair n e = 0 →
      contractR frameR e u n u = 0 ∧ (∑ m, u m * contractR (frameD m) e u n u) = 0) :
    False := by
  obtain ⟨s,p,x,c,d,hc,hd,hn',hu'⟩ := charts_cover hn hu h₂ h₃ horth
  have hv (j : Fin 3) : curvaturePair x.val s p j = 0 ∧ derivativePair x.val s p j = 0 := by
    let e := tangentBasis x.val s j
    have hne : gramPair n e = 0 := by
      rw [hn', gramPair_smul_left, tangentBasis_normal]
      simp only [mul_zero]
    obtain ⟨hR,hD⟩ := h e hne
    rw [hn', hu', contract_scale, contract_swap_normal _ frameR_swap] at hR
    have hcd : c*d^2 ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hd)
    refine ⟨(mul_eq_zero.mp hR).resolve_left hcd, ?_⟩
    rw [hn', hu'] at hD
    simp only [contract_scale, Pi.smul_apply, smul_eq_mul] at hD
    have he :
        (∑ m, (d * tangent x.val s p m) *
            ((c * d ^ 2) * contractR (frameD m) e (tangent x.val s p)
              (normal x.val s) (tangent x.val s p))) =
        (d*(c*d^2)) * derivativePair x.val s p j := by
      simp only [derivativePair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [contract_swap_normal _ (frameD_swap m)]
      ring
    rw [he] at hD
    exact (mul_eq_zero.mp hD).resolve_left (mul_ne_zero hd hcd)
  obtain ⟨j,hj⟩ := chenTeo_chart_no_common_zero s p x
  apply hj
  by_cases hlt : j.val < 2
  · simp [jacobiMinor, hlt, (hv (nonpivot p j)).1, (hv p).1]
  · simp [jacobiMinor, hlt, (hv (nonpivot p j)).2, (hv p).2]

theorem jacobi_tests_excluded (n u : X) (hn : n ≠ 0) (hu : u ≠ 0)
    (h₂ : metricPairing metric point n (frame 2) = 0)
    (h₃ : metricPairing metric point n (frame 3) = 0)
    (horth : metricPairing metric point n u = 0)
    (h : ∀ e : X, metricPairing metric point n e = 0 →
      metricPairing metric point n (curvature (metricChristoffel metric) point u e) = 0 ∧
      metricPairing metric point n (jacobiDerivative (metricChristoffel metric) point u e) = 0) :
    False := by
  obtain ⟨a,rfl⟩ : ∃ a, fromFrame a = n := frameEquiv.surjective n
  obtain ⟨b,rfl⟩ : ∃ b, fromFrame b = u := frameEquiv.surjective u
  have hna : a ≠ 0 := by rintro rfl; exact hn (frameEquiv.map_zero)
  have hub : b ≠ 0 := by rintro rfl; exact hu (frameEquiv.map_zero)
  rw [← fromFrame_axis, metric_frame_pair, gramPair_axis] at h₂ h₃
  apply frame_tests_excluded a b hna hub
    ((mul_eq_zero.mp h₂).resolve_left (frame_weight_pos 2).ne')
    ((mul_eq_zero.mp h₃).resolve_left (frame_weight_pos 3).ne')
    ((metric_frame_pair a b) ▸ horth)
  intro e he
  have he' := h (fromFrame e) ((metric_frame_pair a e).symm ▸ he)
  rw [jacobi_frame, derivative_frame] at he'
  exact he'

end ChenTeo
