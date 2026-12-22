import QuarticFinslerFiveArcs
import HullStageDescent
import FrontierFunctional
import SprayFiveArcDescent
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Metric Set Filter
open scoped Topology unitInterval

namespace QuarticFinslerFiveArcs

open KKM.HullStageDescent

noncomputable section

/-- The three generators in the rescaled, rotated model. -/
def modelA : Point := ((-1, 0), 0)
def modelB : Point := ((1, 0), 0)
def modelC : Point := ((0, 1 / 4), 0)
def modelFoot (s : ℝ) : Point := ((-s / 4, 0), 0)

def modelGenerators : Set Point := {modelA, modelB, modelC}

def modelInterp (p q : Point) (t : I) : Point := join p q t

def modelHull : Set Point := hull modelInterp modelGenerators

def modelClosure : Set Point := closure modelHull

def arc (p q : Point) : Set Point := range (modelInterp p q)

def modelFiveArcs : Set Point :=
  arc modelA modelB ∪ arc modelA modelC ∪ arc modelB modelC ∪
    arc (modelFoot 1) modelC ∪ arc (modelFoot (-1)) modelC

private theorem generators_subset_modelHull : modelGenerators ⊆ modelHull :=
  subset_iUnion (stage modelInterp modelGenerators) 0

private theorem profile_abs_le_sq (v : Plane) : |profile v| ≤ sq v := by
  have h₁ := touching_majorant (s := 1) (k := 0) (Or.inl rfl) v
  have h₂ := touching_majorant (s := -1) (k := 0) (Or.inr rfl) v
  exact abs_le.mpr ⟨by simpa [touching] using neg_le_neg h₂, by simpa [touching] using h₁⟩

private theorem profile_small (v : Plane) : ‖profile v‖ ≤ 2 * ‖v‖ ^ 2 := by
  rw [Real.norm_eq_abs]
  apply (profile_abs_le_sq v).trans
  have hx : |v.1| ≤ ‖v‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using (le_max_left (‖v.1‖) (‖v.2‖))
  have hy : |v.2| ≤ ‖v‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using (le_max_right (‖v.1‖) (‖v.2‖))
  have h₁ := pow_le_pow_left₀ (abs_nonneg v.1) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg v.2) hy 2
  rw [sq_abs] at h₁ h₂
  unfold sq
  linarith

private theorem profile_deriv_zero : HasFDerivAt profile (0 : Plane →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [ContinuousLinearMap.zero_apply, sub_zero, show profile (0 : Plane) = 0 by simp [profile, sq]]
  apply squeeze_zero_norm (a := fun v : Plane => 2 * ‖v‖)
  · intro v
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
    apply (mul_le_mul_of_nonneg_left (profile_small v) (inv_nonneg.mpr (norm_nonneg _))).trans
    by_cases h : ‖v‖ = 0
    · simp [h]
    · apply le_of_eq
      field_simp
      ring
  · have h : ContinuousAt (fun v : Plane => 2 * ‖v‖) 0 := by fun_prop
    simpa using h.tendsto

private theorem differentiable_profile : Differentiable ℝ profile := by
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · exact profile_deriv_zero.differentiableAt
  · have hd : sq v ≠ 0 := by
      intro h
      have hx : v.1 = 0 := by dsimp [sq] at h; nlinarith
      have hy : v.2 = 0 := by dsimp [sq] at h; nlinarith
      exact hv (Prod.ext hx hy)
    have hn : DifferentiableAt ℝ (fun w : Plane => -4 * w.1 * w.2 * (w.1 ^ 2 - w.2 ^ 2)) v := by
      fun_prop
    have hs : DifferentiableAt ℝ sq v := by unfold sq; fun_prop
    simpa only [profile, div_eq_mul_inv] using hn.mul (hs.inv hd)

private theorem continuous_profile : Continuous profile := differentiable_profile.continuous

private theorem continuous_potential (s k : ℝ) : Continuous (potential s k) := by
  unfold potential touching sq form
  fun_prop

private theorem continuous_interp_pair (t : I) :
    Continuous (fun pq : Point × Point => modelInterp pq.1 pq.2 t) := by
  have hp : Continuous (fun pq : Point × Point => profile (pq.2.1 - pq.1.1)) :=
    continuous_profile.comp (continuous_snd.fst.sub continuous_fst.fst)
  unfold modelInterp join
  fun_prop

private theorem modelClosure_segmentClosed : SegmentClosed modelInterp modelClosure :=
  closure_hull_segmentClosed modelInterp modelGenerators continuous_interp_pair

private theorem modelClosure_potential_le {s k M : ℝ} (hs : s = 1 ∨ s = -1)
    (hgen : ∀ p ∈ modelGenerators, potential s k p ≤ M) :
    ∀ p ∈ modelClosure, potential s k p ≤ M := by
  apply closure_minimal _ (isClosed_le (continuous_potential s k) continuous_const)
  apply hull_minimal _ _ hgen
  intro p hp q hq t
  change potential s k (join p q t) ≤ M
  calc
    _ ≤ (1 - (t : ℝ)) * potential s k p + (t : ℝ) * potential s k q :=
      potential_join_le hs k p q t.prop
    _ ≤ (1 - (t : ℝ)) * M + (t : ℝ) * M :=
      add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr t.prop.2))
        (mul_le_mul_of_nonneg_left hq t.prop.1)
    _ = M := by ring

/-- The complete finite-stage hull of the exact model has compact closure. -/
theorem isCompact_modelClosure : IsCompact modelClosure := by
  have h₁ := modelClosure_potential_le (s := 1) (k := 0) (M := 1) (Or.inl rfl)
    (by intro p hp; simp [modelGenerators] at hp; rcases hp with rfl | rfl | rfl <;>
        norm_num [potential, touching, sq, modelA, modelB, modelC])
  have h₂ := modelClosure_potential_le (s := -1) (k := 0) (M := 1) (Or.inr rfl)
    (by intro p hp; simp [modelGenerators] at hp; rcases hp with rfl | rfl | rfl <;>
        norm_num [potential, touching, sq, modelA, modelB, modelC])
  apply (isCompact_closedBall (0 : Point) 1).of_isClosed_subset isClosed_closure
  intro p hp
  have a := h₁ p hp
  have b := h₂ p hp
  simp only [potential, touching, sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, one_mul, mul_zero, zero_mul, sub_zero, neg_one_mul] at a b
  simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero,
    max_le_iff, abs_le]
  constructor
  · constructor
    · constructor <;> nlinarith [sq_nonneg p.1.2]
    · constructor <;> nlinarith [sq_nonneg p.1.1]
  · constructor <;> nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]

private theorem foot_in_base {s : ℝ} (hs : s = 1 ∨ s = -1) :
    modelFoot s ∈ arc modelA modelB := by
  let t : I := ⟨1 / 2 - s / 8, by rcases hs with rfl | rfl <;> norm_num⟩
  refine ⟨t, ?_⟩
  rcases hs with rfl | rfl <;>
    norm_num [modelInterp, join, modelFoot, modelA, modelB, profile, sq, t, smul_eq_mul]

private theorem arc_subset_modelHull
    {p q : Point} (hp : p ∈ modelHull) (hq : q ∈ modelHull) : arc p q ⊆ modelHull := by
  rintro _ ⟨t, rfl⟩
  exact hull_segmentClosed modelInterp modelGenerators p hp q hq t

private theorem a_mem_modelHull : modelA ∈ modelHull :=
  generators_subset_modelHull (by simp [modelGenerators])

private theorem b_mem_modelHull : modelB ∈ modelHull :=
  generators_subset_modelHull (by simp [modelGenerators])

private theorem c_mem_modelHull : modelC ∈ modelHull :=
  generators_subset_modelHull (by simp [modelGenerators])

theorem modelFiveArcs_subset_hull : modelFiveArcs ⊆ modelHull := by
  have hab := arc_subset_modelHull a_mem_modelHull b_mem_modelHull
  have hac := arc_subset_modelHull a_mem_modelHull c_mem_modelHull
  have hbc := arc_subset_modelHull b_mem_modelHull c_mem_modelHull
  have hplus := arc_subset_modelHull (hab (foot_in_base (Or.inl rfl))) c_mem_modelHull
  have hminus := arc_subset_modelHull (hab (foot_in_base (Or.inr rfl))) c_mem_modelHull
  exact union_subset (union_subset (union_subset (union_subset hab hac) hbc) hplus) hminus

theorem centroid_has_modelHull_point : ∃ z : ℝ, ((0, 1 / 12), z) ∈ modelHull := by
  let t : I := ⟨1 / 2, by norm_num⟩
  let u : I := ⟨1 / 3, by norm_num⟩
  let w := modelInterp (modelInterp modelA modelB t) modelC u
  have h : w ∈ modelHull :=
    hull_segmentClosed modelInterp modelGenerators _
      (hull_segmentClosed modelInterp modelGenerators _ a_mem_modelHull _ b_mem_modelHull _) _
      c_mem_modelHull _
  have hproj : w.1 = (0, 1 / 12) := centroid_in_second_stage_projection
  exact ⟨w.2, by rwa [← hproj, Prod.eta]⟩

private def affineSide (a b c : ℝ) (p : Point) : ℝ := a * p.1.1 + b * p.1.2 + c

private theorem affineSide_join (a b c : ℝ) (p q : Point) (t : I) :
    affineSide a b c (modelInterp p q t) =
      (1 - (t : ℝ)) * affineSide a b c p + (t : ℝ) * affineSide a b c q := by
  simp [affineSide, modelInterp, join, smul_eq_mul]
  ring

private theorem affineSide_le (a b c : ℝ)
    (h : ∀ p ∈ modelGenerators, affineSide a b c p ≤ 0) :
    ∀ p ∈ modelClosure, affineSide a b c p ≤ 0 := by
  have hc : Continuous (affineSide a b c) := by unfold affineSide; fun_prop
  refine closure_minimal (hull_minimal _ _ h ?_) (isClosed_le hc continuous_const)
  intro p hp q hq t
  change affineSide a b c (modelInterp p q t) ≤ 0
  rw [affineSide_join]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.prop.2) hp)
    (mul_nonpos_of_nonneg_of_nonpos t.prop.1 hq)

private theorem frontier_of_barrier {p : Point} (hp : p ∈ modelClosure)
    (f : Point → ℝ) (hf : ∀ q ∈ modelClosure, f q ≤ 0) (v : Point) (hv : ‖v‖ ≤ 1)
    (hpos : ∀ δ > (0 : ℝ), 0 < f (p + δ • v)) : p ∈ frontier modelClosure := by
  refine ⟨subset_closure hp, ?_⟩
  intro hi
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hDist : p + (ε / 2) • v ∈ ball p ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle := mul_le_mul_of_nonneg_left hv (show 0 ≤ ε / 2 by positivity)
    linarith
  exact (not_lt_of_ge (hf _ (hεball hDist))) (hpos (ε / 2) (by positivity))

private theorem edge_frontier {p q : Point} (hp : p ∈ modelHull) (hq : q ∈ modelHull)
    (a b c : ℝ) (h : ∀ x ∈ modelGenerators, affineSide a b c x ≤ 0)
    (hp0 : affineSide a b c p = 0) (hq0 : affineSide a b c q = 0)
    (v : Point) (hv : ‖v‖ ≤ 1) (hd : 0 < a * v.1.1 + b * v.1.2) :
    arc p q ⊆ frontier modelClosure := by
  rintro _ ⟨t, rfl⟩
  have ha := hull_segmentClosed modelInterp modelGenerators _ hp _ hq t
  have hzero : affineSide a b c (modelInterp p q t) = 0 := by
    rw [affineSide_join, hp0, hq0]
    ring
  apply frontier_of_barrier (subset_closure ha) _ (affineSide_le a b c h) v hv
  intro δ hδ
  have he : affineSide a b c (modelInterp p q t + δ • v) =
      δ * (a * v.1.1 + b * v.1.2) + affineSide a b c (modelInterp p q t) := by
    simp [affineSide, smul_eq_mul]
    ring
  rw [he, hzero, add_zero]
  exact mul_pos hδ hd

private def diagonalBarrier (s : ℝ) (p : Point) : ℝ := potential s 1 p - p.1.2

private theorem diagonalBarrier_le {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∀ p ∈ modelClosure, diagonalBarrier s p ≤ 0 := by
  have hc : Continuous (diagonalBarrier s) := (continuous_potential s 1).sub continuous_fst.snd
  refine closure_minimal (hull_minimal _ _ ?_ ?_) (isClosed_le hc continuous_const)
  · intro p hp
    change diagonalBarrier s p ≤ 0
    simp [modelGenerators] at hp
    rcases hs with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
      norm_num [diagonalBarrier, potential, touching, sq, form, modelA, modelB, modelC]
  · intro p hp q hq t
    change diagonalBarrier s (join p q t) ≤ 0
    have h := potential_join_le hs 1 p q t.prop
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.prop.2) hp
    have h₂ := mul_nonpos_of_nonneg_of_nonpos t.prop.1 hq
    dsimp [diagonalBarrier] at h₁ h₂ ⊢
    have hpj : (join p q t).1.2 = (1 - (t : ℝ)) * p.1.2 + (t : ℝ) * q.1.2 := rfl
    rw [hpj]
    linarith only [h, h₁, h₂]

private theorem diagonal_frontier {s : ℝ} (hs : s = 1 ∨ s = -1) :
    arc (modelFoot s) modelC ⊆ frontier modelClosure := by
  rintro _ ⟨t, rfl⟩
  have hp := (arc_subset_modelHull a_mem_modelHull b_mem_modelHull) (foot_in_base hs)
  have hm := hull_segmentClosed modelInterp modelGenerators _ hp _ c_mem_modelHull t
  have he : diagonalBarrier s (modelInterp (modelFoot s) modelC t) = 0 := by
    unfold diagonalBarrier modelInterp
    rw [potential_join]
    rcases hs with rfl | rfl <;>
      simp [modelFoot, modelC, potential, touching, sq, form, join, profile, smul_eq_mul] <;> ring
  let v : Point := ((0, 0), s)
  have hv : ‖v‖ ≤ 1 := by rcases hs with rfl | rfl <;> norm_num [v, Prod.norm_def, Real.norm_eq_abs]
  apply frontier_of_barrier (subset_closure hm) _ (diagonalBarrier_le hs) v hv
  intro δ hδ
  have e (x : Point) : diagonalBarrier s (x + δ • v) = diagonalBarrier s x + δ := by
    rcases hs with rfl | rfl <;> simp [v, diagonalBarrier, potential, smul_eq_mul] <;> ring
  rwa [e, he, zero_add]

/-- Each proposed model arc is attained and lies on the ambient frontier. -/
theorem modelFiveArcs_subset_attained_frontier :
    modelFiveArcs ⊆ modelHull ∩ frontier modelClosure := by
  refine subset_inter modelFiveArcs_subset_hull ?_
  have hAB := edge_frontier a_mem_modelHull b_mem_modelHull 0 (-1) 0
    (by
      intro p hp
      simp [modelGenerators] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num [affineSide, modelA, modelB, modelC])
    (by norm_num [affineSide, modelA]) (by norm_num [affineSide, modelB])
    ((0, -1), 0) (by norm_num [Prod.norm_def, Real.norm_eq_abs]) (by norm_num)
  have hAC := edge_frontier a_mem_modelHull c_mem_modelHull (-1) 4 (-1)
    (by
      intro p hp
      simp [modelGenerators] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num [affineSide, modelA, modelB, modelC])
    (by norm_num [affineSide, modelA]) (by norm_num [affineSide, modelC])
    ((0, 1), 0) (by norm_num [Prod.norm_def, Real.norm_eq_abs]) (by norm_num)
  have hBC := edge_frontier b_mem_modelHull c_mem_modelHull 1 4 (-1)
    (by
      intro p hp
      simp [modelGenerators] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num [affineSide, modelA, modelB, modelC])
    (by norm_num [affineSide, modelB]) (by norm_num [affineSide, modelC])
    ((0, 1), 0) (by norm_num [Prod.norm_def, Real.norm_eq_abs]) (by norm_num)
  exact union_subset (union_subset (union_subset (union_subset hAB hAC) hBC)
    (diagonal_frontier (Or.inl rfl))) (diagonal_frontier (Or.inr rfl))

private theorem centroid_projection_not_mem_five_arcs {p : Point} (hp : p.1 = (0, 1 / 12)) :
    p ∉ modelFiveArcs := by
  intro hm
  simp only [modelFiveArcs, mem_union, arc, mem_range] at hm
  rcases hm with ((((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
  · exact (centroid_off_five_segments t).1 hp.symm
  · exact (centroid_off_five_segments t).2.1 hp.symm
  · exact (centroid_off_five_segments t).2.2.1 hp.symm
  · apply (centroid_off_five_segments t).2.2.2.1
    norm_num [modelInterp, join, modelFoot, modelC] at hp ⊢
    exact ⟨hp.1, hp.2.symm⟩
  · apply (centroid_off_five_segments t).2.2.2.2
    norm_num [modelInterp, join, modelFoot, modelC] at hp ⊢
    exact ⟨hp.1, hp.2.symm⟩

/-- The highest point over the projected centroid is on the frontier
and outside all five specified arcs. -/
theorem exists_model_frontier_off_five_arcs :
    ∃ p ∈ frontier modelClosure, p.1 = (0, 1 / 12) ∧ p ∉ modelFiveArcs := by
  let S := {p : Point | p.1 = (0, 1 / 12)}
  have hS : IsClosed S := isClosed_eq continuous_fst continuous_const
  obtain ⟨z, hz⟩ := centroid_has_modelHull_point
  have hne : (modelClosure ∩ S).Nonempty := ⟨_, subset_closure hz, rfl⟩
  obtain ⟨p, hp, hmax⟩ := (isCompact_modelClosure.inter_right hS).exists_isMaxOn hne
    continuous_snd.continuousOn
  refine ⟨p, ⟨subset_closure hp.1, ?_⟩, hp.2, centroid_projection_not_mem_five_arcs hp.2⟩
  intro hi
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let q : Point := (p.1, p.2 + ε / 2)
  have hq : q ∈ ball p ε := by
    change dist q p < ε
    rw [Prod.dist_eq]
    simp only [q, dist_self, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hε), max_eq_right (le_of_lt (half_pos hε))]
    exact half_lt_self hε
  have h := hmax (show q ∈ modelClosure ∩ S from ⟨hεball hq, hp.2⟩)
  change p.2 + ε / 2 ≤ p.2 at h
  linarith

private theorem join_deriv_zero (p q : Point) :
    HasDerivAt (join p q) (logVector p q) 0 := by
  have ht := hasDerivAt_id (0 : ℝ)
  have h₁ := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ht).smul_const p.1).add
    (ht.smul_const q.1)
  have h₂ := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ht).mul_const p.2).add
    (ht.mul_const q.2)
  have h₃ := (ht.mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ht)).mul_const
    (profile (q.1 - p.1))
  change HasDerivAt (fun t : ℝ => ((1 - t) • p.1 + t • q.1,
    (1 - t) * p.2 + t * q.2 + t * (1 - t) * profile (q.1 - p.1))) (logVector p q) 0
  simpa [logVector, sub_eq_add_neg, add_comm, mul_comm] using h₁.prodMk (h₂.add h₃)

/-- Every boundary point admits a nonzero support for the exact model logarithm. -/
theorem model_frontier_has_log_support {q : Point} (hq : q ∈ frontier modelClosure) :
    ∃ n : Point →L[ℝ] ℝ, n ≠ 0 ∧ ∀ p ∈ modelClosure, n (logVector q p) ≤ 0 := by
  refine KKM.HullContactGeometry.supporting_functional_of_frontier isCompact_modelClosure
    hq logVector (fun p _ => ?_) (fun p hp z hz => ?_)
  · have hc : Continuous (fun w : Point => profile (p.1 - w.1)) :=
      continuous_profile.comp (continuous_const.sub continuous_fst)
    apply Continuous.continuousAt
    unfold logVector
    fun_prop
  · refine ⟨join p z, by simp [join], join_deriv_zero p z, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
    exact modelClosure_segmentClosed _ hp _ hz ⟨t, ht.le, ht1.le⟩

/-- The model chord equation is preserved by affine restriction. -/
theorem model_join_subarc (p q : Point) (s t u : ℝ) :
    join (join p q s) (join p q t) u = join p q (s + (t - s) * u) := by
  have h : (join p q t).1 - (join p q s).1 = (t - s) • (q.1 - p.1) := by
    ext <;> simp [join, smul_eq_mul] <;> ring
  apply Prod.ext
  · ext <;> simp [join, smul_eq_mul] <;> ring
  · change _ + u * (1 - u) * profile ((join p q t).1 - (join p q s).1) = _
    rw [h, profile_smul]
    simp [join]
    ring

theorem model_join_reverse (p q : Point) (t : ℝ) :
    join q p (1 - t) = join p q t := by
  have h : p.1 - q.1 = (-1 : ℝ) • (q.1 - p.1) := by simp [neg_sub]
  apply Prod.ext
  · ext <;> simp [join, smul_eq_mul] <;> ring
  · change _ + (1 - t) * (1 - (1 - t)) * profile (p.1 - q.1) = _
    rw [h, profile_smul]
    simp [join]
    ring

private theorem log_deriv_self (p : Point) :
    HasFDerivAt (logVector p) (ContinuousLinearMap.id ℝ Point) p := by
  let L := ContinuousLinearMap.fst ℝ Plane ℝ
  have hdiff : HasFDerivAt (fun z : Point => z.1 - p.1) L p :=
    L.hasFDerivAt.sub_const p.1
  have hd : HasFDerivAt profile (0 : Plane →L[ℝ] ℝ) (p.1 - p.1) := by simpa using profile_deriv_zero
  have hv : HasFDerivAt (fun z : Point => ((0 : Plane), profile (z.1 - p.1))) (0 : Point →L[ℝ] Point) p := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (0 : Plane) p).prodMk (hd.comp p hdiff)
  convert ((hasFDerivAt_id p).sub_const p).add hv using 1
  · funext z
    exact Prod.ext (by simp [logVector]) (by simp [logVector])
  · simp

/-- The endpoint map derivative after division by the positive interpolation fraction. -/
def modelRightTransport (p q : Point) (t : ℝ) : Point →L[ℝ] Point :=
  let L := ContinuousLinearMap.fst ℝ Plane ℝ
  L.prod (ContinuousLinearMap.snd ℝ Plane ℝ +
    (1 - t) • ((fderiv ℝ profile (q.1 - p.1)).comp L))

private theorem model_join_right_deriv (p q : Point) (t : ℝ) :
    HasFDerivAt (fun z => join p z t) (t • modelRightTransport p q t) q := by
  let L := ContinuousLinearMap.fst ℝ Plane ℝ
  let M := ContinuousLinearMap.snd ℝ Plane ℝ
  have hdiff : HasFDerivAt (fun z : Point => z.1 - p.1) L q :=
    L.hasFDerivAt.sub_const p.1
  have hp := (differentiable_profile (q.1 - p.1)).hasFDerivAt.comp q hdiff
  have h₁ := ((L.hasFDerivAt (x := q)).const_smul t).const_add ((1 - t) • p.1)
  have h₂ := ((M.hasFDerivAt (x := q)).const_mul t).const_add ((1 - t) * p.2)
  have h₃ := hp.const_mul (t * (1 - t))
  convert h₁.prodMk (h₂.add h₃) using 1
  ext <;> simp [modelRightTransport, L, M, smul_eq_mul] <;> ring

/-- The exact model support descends to the right endpoint with its vertical
coefficient unchanged. -/
theorem model_log_support_to_right {p q : Point} (hp : p ∈ modelClosure)
    (hq : q ∈ modelClosure) {n : Point →L[ℝ] ℝ} (hn : n ≠ 0) (t : I)
    (ht : 0 < (t : ℝ))
    (h : ∀ z ∈ modelClosure, n (logVector (modelInterp p q t) z) ≤ 0) :
    let T := modelRightTransport p q t
    (n.comp T ≠ 0) ∧ ∀ z ∈ modelClosure, (n.comp T) (logVector q z) ≤ 0 := by
  let T := modelRightTransport p q t
  have hsurj : Function.Surjective T := by
    intro w
    refine ⟨(w.1, w.2 - (1 - (t : ℝ)) * fderiv ℝ profile (q.1 - p.1) w.1), ?_⟩
    apply Prod.ext
    · rfl
    · simp [T, modelRightTransport, smul_eq_mul]
  refine ⟨fun hh => hn (ContinuousLinearMap.ext ?_), ?_⟩
  · intro v
    obtain ⟨w, rfl⟩ := hsurj v
    have hh' := congrArg (fun A : Point →L[ℝ] ℝ => A w) hh
    simpa [ContinuousLinearMap.comp_apply] using hh'
  · intro z hz
    let x := modelInterp p q t
    let f := fun s : ℝ => join p (join q z s) t
    have hf : HasDerivAt f ((t : ℝ) • T (logVector q z)) 0 := by
      have h₀ : join q z 0 = q := by simp [join]
      have hd := (model_join_right_deriv p q t).comp_hasDerivAt_of_eq 0
        (join_deriv_zero q z) h₀.symm
      simpa [f, T] using hd
    have hf0 : f 0 = x := by simp [f, x, modelInterp, join]
    have hs : HasDerivAt (fun s => n (logVector x (f s)))
        ((t : ℝ) * n (T (logVector q z))) 0 := by
      have hd := (n.hasFDerivAt.comp x (log_deriv_self x)).comp_hasDerivAt_of_eq 0 hf hf0.symm
      simpa [smul_eq_mul] using hd
    have h₀ : logVector x x = 0 := by simp [logVector, profile, sq]
    have hlim : Tendsto (fun s : ℝ => s⁻¹ * n (logVector x (f s))) (𝓝[>] 0)
        (𝓝 ((t : ℝ) * n (T (logVector q z)))) := by
      simpa [slope_def_field, hf0, h₀, smul_eq_mul] using hs.tendsto_slope_zero_right
    have hle : (t : ℝ) * n (T (logVector q z)) ≤ 0 := by
      apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hs1
      have hm := modelClosure_segmentClosed _ hp _ (modelClosure_segmentClosed _ hq _ hz
        ⟨s, hs.le, hs1.le⟩) t
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) (h _ hm)
    exact nonpos_of_mul_nonpos_right hle ht

open private fderiv_smul_of_homogeneous from SprayFiveArcDescent

private theorem jet_join (o : Point) (U : Plane) (α h d t : ℝ) :
    join (o + chordJet U α h) (o + chordJet U α d) t =
      o + chordJet U α (h + (d - h) * t) := by
  have hxy : (o + chordJet U α d).1 - (o + chordJet U α h).1 = (d - h) • U := by
    ext <;> simp [chordJet, smul_eq_mul] <;> ring
  apply Prod.ext
  · ext <;> simp [join, chordJet, smul_eq_mul] <;> ring
  · change _ + t * (1 - t) * profile ((o + chordJet U α d).1 -
      (o + chordJet U α h).1) = _
    rw [hxy, profile_smul]
    simp [join, chordJet, smul_eq_mul]
    ring

private theorem jet_deriv (o : Point) (U : Plane) (α d : ℝ) :
    HasDerivAt (fun h => o + chordJet U α h) (U, α - 2 * d * profile U) d := by
  have ht := hasDerivAt_id d
  have h₁ := ht.smul_const U
  have h₂ := (ht.mul_const α).sub ((hasDerivAt_pow 2 d).mul_const (profile U))
  simpa [chordJet] using (h₁.prodMk h₂).const_add o

private theorem profile_euler (U : Plane) : fderiv ℝ profile U U = 2 * profile U := by
  have ht : HasDerivAt (fun t : ℝ => t • U) U 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const U
  have hl := (differentiable_profile U).hasFDerivAt.comp_hasDerivAt_of_eq 1 ht
    (one_smul ℝ U).symm
  have h : HasDerivAt (fun t : ℝ => profile (t • U)) (2 * profile U) 1 := by
    simp_rw [profile_smul]
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (profile U)
  exact hl.unique h

private theorem jet_support_annihilates (o : Point) (U : Plane) (α d : ℝ)
    (n : Point →L[ℝ] ℝ)
    (hmem : ∀ᶠ s in 𝓝 d, o + chordJet U α s ∈ modelClosure)
    (h : ∀ z ∈ modelClosure, n (logVector (o + chordJet U α d) z) ≤ 0) :
    n (U, α - 2 * d * profile U) = 0 := by
  let J := fun s => o + chordJet U α s
  have h₀ : logVector (J d) (J d) = 0 := by simp [logVector, profile, sq]
  have hmax : IsLocalMax (fun s => n (logVector (J d) (J s))) d := by
    filter_upwards [hmem] with s hs
    simpa only [h₀, map_zero] using h (J s) hs
  have hjet := jet_deriv o U α d
  have hd := (n.hasFDerivAt.comp (J d) (log_deriv_self (J d))).comp_hasDerivAt d hjet
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hd
  exact hmax.hasDerivAt_eq_zero hd

private theorem support_decompose (n : Point →L[ℝ] ℝ) (w : Point) :
    n w = n (w.1, 0) + w.2 * n ((0 : Plane), 1) := by
  have h : w = (w.1, 0) + w.2 • ((0 : Plane), (1 : ℝ)) := by ext <;> simp [smul_eq_mul]
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The transported support along an outgoing model chord depends affinely
on its parameter, with the velocity derivative as its horizontal slope. -/
theorem model_jet_transport (o : Point) (U : Plane) (α e d h : ℝ)
    (hd : d < e) (hh : h ≤ d) (n : Point →L[ℝ] ℝ) (w : Point) :
    let t := (e - d) / (e - h)
    let T := modelRightTransport (o + chordJet U α e) (o + chordJet U α h) t
    n (T w) = n w + (h - d) * n ((0 : Plane), 1) * fderiv ℝ profile U w.1 := by
  have hne : h - e ≠ 0 := sub_ne_zero.mpr (hh.trans_lt hd).ne
  have hxy : (o + chordJet U α h).1 - (o + chordJet U α e).1 = (h - e) • U := by
    ext <;> simp [chordJet, smul_eq_mul] <;> ring
  have hdP := fderiv_smul_of_homogeneous profile_smul hne (differentiable_profile U)
  have ht : (1 - (e - d) / (e - h)) * (h - e) = h - d := by
    field_simp [(sub_pos.mpr (hh.trans_lt hd)).ne']
    ring
  dsimp only
  have he : modelRightTransport (o + chordJet U α e) (o + chordJet U α h)
      ((e - d) / (e - h)) w = w + ((0 : Plane), (h - d) * fderiv ℝ profile U w.1) := by
    apply Prod.ext
    · simp [modelRightTransport]
    · simp only [modelRightTransport, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, Prod.snd_add, smul_eq_mul, hxy, hdP]
      rw [← mul_assoc, ht]
      rfl
  rw [he, map_add]
  have hv : (((0 : Plane), (h - d) * fderiv ℝ profile U w.1) : Point) =
      ((h - d) * fderiv ℝ profile U w.1) • ((0 : Plane), (1 : ℝ)) := by
    ext <;> simp [smul_eq_mul]
  rw [hv, map_smul, smul_eq_mul]
  ring

private theorem pair_of_linear (L : Plane →L[ℝ] ℝ) (v : Plane) :
    pair (L (1, 0), L (0, 1)) v = L v := by
  have h : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    ext <;> simp [smul_eq_mul]
  calc
    _ = L (v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane)) := by
      simp only [pair, map_add, map_smul, smul_eq_mul]
      ring
    _ = L v := congrArg L h.symm

/-- Lemma 2 for exact model rays with a common initial point. A support
on the outgoing chord gives a nonzero vertical coefficient and a touching
quadratic majorant with that coefficient. -/
theorem model_jet_touching_majorant (o : Point) (U V : Plane) (α β e d δ : ℝ)
    (hd : 0 < d) (hde : d < e) (hδ : 0 < δ) (hind : det U V ≠ 0)
    (hnew : ∀ h ∈ Icc 0 e, o + chordJet U α h ∈ modelClosure)
    (hold : ∀ h ∈ Icc (-δ) δ, o + chordJet V β h ∈ modelClosure)
    (n : Point →L[ℝ] ℝ) (hn : n ≠ 0)
    (h : ∀ z ∈ modelClosure, n (logVector (o + chordJet U α d) z) ≤ 0) :
    let c := n ((0 : Plane), 1)
    c ≠ 0 ∧ ∀ a b : ℝ, c * profile (a • U + b • V) ≤
      c * (a^2 * profile U + a * b * fderiv ℝ profile U V + b^2 * profile V) := by
  let J := fun h => o + chordJet U α h
  let W := fun j => o + chordJet V β j
  let N := fun h => n.comp (modelRightTransport (J e) (J h) ((e - d) / (e - h)))
  let c := n ((0 : Plane), 1)
  have he : 0 < e := hd.trans hde
  have hNh (k : ℝ) (hk : k ∈ Icc 0 d) :
      N k ≠ 0 ∧ ∀ z ∈ modelClosure, N k (logVector (J k) z) ≤ 0 := by
    have het : 0 < e - k := sub_pos.mpr (hk.2.trans_lt hde)
    let t : I := ⟨(e - d) / (e - k), (div_pos (sub_pos.mpr hde) het).le,
      (div_le_one het).mpr (by linarith [hk.2])⟩
    have hj : modelInterp (J e) (J k) t = J d := by
      change join (o + chordJet U α e) (o + chordJet U α k) _ = _
      rw [jet_join]
      congr 2
      change e + (k - e) * ((e - d) / (e - k)) = d
      field_simp [het.ne']
      ring
    exact model_log_support_to_right (hnew e ⟨he.le, le_rfl⟩)
      (hnew k ⟨hk.1, hk.2.trans hde.le⟩) hn t (div_pos (sub_pos.mpr hde) het) (by rwa [hj])
  have hN (k : ℝ) (hk : k ≤ d) (w : Point) :
      N k w = n w + (k - d) * c * fderiv ℝ profile U w.1 :=
    model_jet_transport o U α e d k hde hk n w
  have hrel (k : ℝ) (hk : k ≤ d) (w : Point) :
      N k w = N 0 w + k * c * fderiv ℝ profile U w.1 := by
    rw [hN k hk, hN 0 hd.le]
    ring
  have hnvert : N 0 ((0 : Plane), 1) = c := by simp [hN 0 hd.le, c]
  have hnnew := jet_support_annihilates o U α d n
    (mem_of_superset (isOpen_Ioo.mem_nhds ⟨hd, hde⟩) fun _ hk => hnew _ (Ioo_subset_Icc_self hk)) h
  have hnold := jet_support_annihilates o V β 0 (N 0)
    (mem_of_superset (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩) fun _ hk =>
      hold _ (Ioo_subset_Icc_self hk)) (by
        simpa [J, chordJet, W] using (hNh 0 ⟨le_rfl, hd.le⟩).2)
  have hu : N 0 (U, α) = 0 := by
    rw [hN 0 hd.le, profile_euler]
    rw [support_decompose n (U, α - 2 * d * profile U)] at hnnew
    rw [support_decompose n (U, α)]
    dsimp [c]
    linear_combination hnnew
  have hv : N 0 (V, β) = 0 := by simpa using hnold
  let l := (N 0 ((1, 0), 0), N 0 ((0, 1), 0))
  let L := (N 0).comp (ContinuousLinearMap.inl ℝ Plane ℝ)
  have hl (w : Plane) : pair l w = N 0 (w, 0) := pair_of_linear L w
  have hlu : pair l U + c * α = 0 := by
    rw [support_decompose (N 0) (U, α), hnvert] at hu
    rw [hl, mul_comm]
    exact hu
  have hlv : pair l V + c * β = 0 := by
    rw [support_decompose (N 0) (V, β), hnvert] at hv
    rw [hl, mul_comm]
    exact hv
  have hcn : c ≠ 0 := by
    intro hc
    have h₁ : l.1 * det U V = 0 := by
      simp [pair, hc] at hlu hlv
      unfold det
      linear_combination V.2 * hlu - U.2 * hlv
    have h₂ : l.2 * det U V = 0 := by
      simp [pair, hc] at hlu hlv
      unfold det
      linear_combination U.1 * hlv - V.1 * hlu
    have hz₁ := (mul_eq_zero.mp h₁).resolve_right hind
    have hz₂ := (mul_eq_zero.mp h₂).resolve_right hind
    apply (hNh 0 ⟨le_rfl, hd.le⟩).1
    apply ContinuousLinearMap.ext
    intro w
    change N 0 w = 0
    rw [support_decompose, ← hl, hnvert, hc]
    simp [pair, hz₁, hz₂]
  let G := (fderiv ℝ profile U (1, 0), fderiv ℝ profile U (0, 1))
  have hG (v : Plane) : pair G v = fderiv ℝ profile U v :=
    pair_of_linear (fderiv ℝ profile U) v
  have htest (r : ℝ) : c * profile (U - r • V) ≤
      c * (profile U - r * fderiv ℝ profile U V + r^2 * profile V) := by
    let k := min d (δ / (|r| + 1))
    have hkr : 0 < |r| + 1 := by positivity
    have hk : 0 < k := lt_min hd (div_pos hδ hkr)
    have hkd : k ≤ d := min_le_left _ _
    have hkδ : (|r| + 1) * k ≤ δ := by
      rw [mul_comm, ← le_div_iff₀ hkr]
      exact min_le_right _ _
    have hmin : r * k ∈ Icc (-δ) δ := by
      have hle : |r * k| ≤ δ := by
        rw [abs_mul, abs_of_pos hk]
        nlinarith only [hkδ, hk]
      exact abs_le.mp hle
    have hnlog := (hNh k ⟨hk.le, hkd⟩).2 (W (r * k)) (hold _ hmin)
    have htr : logVector (J k) (W (r * k)) =
        logVector (chordJet U α k) (chordJet V β (r * k)) := by
      simp only [J, W, logVector, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]
    rw [htr] at hnlog
    rw [← hG]
    apply chord_test_of_log_comparison hk hlu hlv (by rw [hG, profile_euler])
    let w := logVector (chordJet U α k) (chordJet V β (r * k))
    change pair (l + (c*k) • G) w.1 + c*w.2 ≤ 0
    change N k w ≤ 0 at hnlog
    rw [hrel k hkd, support_decompose, hnvert, ← hl, ← hG] at hnlog
    simp [pair, smul_eq_mul] at hnlog ⊢
    linarith only [hnlog]
  refine ⟨hcn, fun a b => ?_⟩
  have hscaled (t : ℝ) (v : Plane) : c * profile (t • v) = t^2 * (c * profile v) := by
    rw [profile_smul]
    ring
  have hh (r : ℝ) : c * profile (U - r • V) ≤
      c * profile U - r * (c * fderiv ℝ profile U V) + r^2 * (c * profile V) :=
    (htest r).trans_eq (by ring)
  have hm := KKM.SprayFiveArcDescent.signed_test_on_span (P := fun v => c * profile v) hscaled hh a b
  exact hm.trans_eq (by ring)

private theorem jet_from_arc (p q : Point) (s h : ℝ) :
    join p q (s + h) =
      join p q s + chordJet (q.1 - p.1)
        (q.2 - p.2 + (1 - 2 * s) * profile (q.1 - p.1)) h := by
  apply Prod.ext
  · ext <;> simp [join, chordJet, smul_eq_mul] <;> ring
  · simp [join, chordJet]
    ring

/-- The partner rule at an interior parent of a supported join, retaining
the sign of the original support. -/
theorem model_join_partner {p q z : Point} (hp : p ∈ modelClosure) (hq : q ∈ modelClosure)
    (hz : z ∈ modelClosure) {s d : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hd : d ∈ Ioo (0 : ℝ) 1) {n : Point →L[ℝ] ℝ} (hn : n ≠ 0)
    (h : ∀ x ∈ modelClosure, n (logVector (join (join p q s) z d) x) ≤ 0)
    (hind : det (z.1 - (join p q s).1) (q.1 - p.1) ≠ 0) :
    let c := n ((0 : Plane), 1)
    let sign := if 0 < c then (1 : ℝ) else -1
    c ≠ 0 ∧ (det (q.1 - p.1) (partner sign (q.1 - p.1)) ≠ 0 →
      det (partner sign (q.1 - p.1)) (z.1 - (join p q s).1) = 0) := by
  let o := join p q s
  let U := z.1 - o.1
  let V := q.1 - p.1
  let α := z.2 - o.2 + profile U
  let β := q.2 - p.2 + (1 - 2 * s) * profile V
  let δ := min s (1 - s)
  have hδ := lt_min hs.1 (sub_pos.mpr hs.2)
  have ho : o ∈ modelClosure :=
    modelClosure_segmentClosed p hp q hq ⟨s, hs.1.le, hs.2.le⟩
  have hjo (t : ℝ) : o + chordJet U α t = join o z t := by
    simpa [join, U, α] using (jet_from_arc o z 0 t).symm
  have hnew (t : ℝ) (ht : t ∈ Icc 0 1) : o + chordJet U α t ∈ modelClosure := by
    rw [hjo]
    exact modelClosure_segmentClosed o ho z hz ⟨t, ht⟩
  have hold (t : ℝ) (ht : t ∈ Icc (-δ) δ) : o + chordJet V β t ∈ modelClosure := by
    have htt : s + t ∈ Icc (0 : ℝ) 1 := by
      constructor
      · linarith [ht.1, min_le_left s (1 - s)]
      · linarith [ht.2, min_le_right s (1 - s)]
    rw [← jet_from_arc]
    exact modelClosure_segmentClosed p hp q hq ⟨s+t, htt⟩
  obtain ⟨hc, hm⟩ := model_jet_touching_majorant o U V α β 1 d δ hd.1 hd.2 hδ hind
    hnew hold n hn (by rwa [hjo])
  refine ⟨hc, ?_⟩
  let c := n ((0 : Plane), 1)
  let sign := if 0 < c then (1 : ℝ) else -1
  have hs' : sign = 1 ∨ sign = -1 := by unfold sign; split <;> simp
  intro hsep
  apply partner_of_chord_test (d := fderiv ℝ profile U V) hs' hind hsep
  intro t
  have ht := hm 1 (-t)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, one_pow, one_mul, neg_sq] at ht
  change c * profile (U - t • V) ≤ c * (profile U + -t * fderiv ℝ profile U V +
    t ^ 2 * profile V) at ht
  by_cases hp' : 0 < c
  · simp only [sign, if_pos hp', one_mul]
    have hle := le_of_mul_le_mul_left ht hp'
    exact hle.trans_eq (by ring)
  · have hn' : 0 < -c := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp') hc)
    simp only [sign, if_neg hp', neg_one_mul]
    apply le_of_mul_le_mul_left _ hn'
    linear_combination ht

#print axioms isCompact_modelClosure
#print axioms modelFiveArcs_subset_hull
#print axioms centroid_has_modelHull_point
#print axioms modelFiveArcs_subset_attained_frontier
#print axioms exists_model_frontier_off_five_arcs
#print axioms model_frontier_has_log_support
#print axioms model_log_support_to_right
#print axioms model_jet_transport
#print axioms model_jet_touching_majorant
#print axioms model_join_partner

end

end QuarticFinslerFiveArcs
