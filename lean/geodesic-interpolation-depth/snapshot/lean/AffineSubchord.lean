import GaussLemma

/-! Affine subsegments of the actual short geodesic, including reversed
orientation. -/

open Filter Metric Set
open scoped Topology NNReal

namespace KKM.AffineSubchord

open KKM.ShortGeodesicChart KKM.GaussLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Phase point of the affine reparametrization from time a to time b. -/
def affinePhase (q : ℝ → E × E) (a b : ℝ) (s : ℝ) : E × E :=
  ((q (a + (b - a) * s)).1, (b - a) • (q (a + (b - a) * s)).2)

theorem affine_path_derivative {A : E × E → E} {q : ℝ → E × E}
    (hquad : ∀ x v : E, ∀ k : ℝ, A (x, k • v) = k ^ 2 • A (x, v))
    (hq : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt q (spray A (q t)) (Icc 0 1) t)
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt (affinePhase q a b)
      (spray A (affinePhase q a b t)) (Icc 0 1) t := by
  let l := b - a
  let scale := (ContinuousLinearMap.fst ℝ E E).prod (l • ContinuousLinearMap.snd ℝ E E)
  have hscale (z : E × E) : scale z = (z.1, l • z.2) := rfl
  have htime : MapsTo (fun t : ℝ => a + l * t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 ha hb (sub_nonneg.mpr ht.2) ht.1
      (show 1 - t + t = 1 by ring)
    have he : (1 - t) • a + t • b = a + l * t := by simp only [l, smul_eq_mul]; ring
    rwa [he] at h
  intro t ht
  have hd : HasDerivWithinAt (fun s : ℝ => a + l * s) l (Icc 0 1) t := by
    simpa using (((hasDerivAt_id t).const_mul l).const_add a).hasDerivWithinAt
  have hh := (hq _ (htime ht)).scomp t hd htime
  have H := scale.hasFDerivAt.comp_hasDerivWithinAt t hh
  convert H using 1
  rw [map_smul]
  change spray A (scale (q (a + l * t))) = l • scale (spray A (q (a + l * t)))
  rw [hscale, spray, hquad, hscale]
  simp only [hscale, Prod.smul_mk, pow_two, smul_smul, spray]

/-- Near rest, affine subpaths agree with both the endpoint-selected
path and the path from the corresponding scaled initial phase. -/
theorem short_geodesic_affine_data [CompleteSpace E] {A : E × E → E} {p : E}
    (g : ShortExponential A p)
    (hquad : ∀ x v : E, ∀ k : ℝ, A (x, k • v) = k ^ 2 • A (x, v))
    (hL : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) S) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ a ∈ Icc 0 (1 : ℝ), ∀ b ∈ Icc 0 (1 : ℝ),
        let ab := ((g.path z a).1, (g.path z b).1)
        ab ∈ g.endpointChart.target ∧
          EqOn (g.path (g.endpointChart.symm ab)) (affinePhase (g.path z) a b) (Icc 0 1) ∧
          EqOn (g.path (affinePhase (g.path z) a b 0)) (affinePhase (g.path z) a b) (Icc 0 1) := by
  obtain ⟨K, S, hS, hL⟩ := hL
  let r := (p, (0 : E))
  obtain ⟨R, hR, hRS⟩ := Metric.mem_nhds_iff.mp hS
  have hphase := shortExponential_phase_stays_near g (ball_mem_nhds r hR)
  have hsource : ∀ᶠ z in 𝓝 r, z ∈ g.source := g.source_open.mem_nhds g.rest_mem
  have he : ∀ᶠ z in 𝓝 r, z ∈ g.endpointChart.source :=
    g.endpointChart.open_source.mem_nhds g.endpointChart_rest_mem
  obtain ⟨ρ, hρ, hρS⟩ := Metric.mem_nhds_iff.mp
    (hsource.and (he.and (hphase.and (ball_mem_nhds r hR))))
  have hscaled {z : E × E} (hz : z ∈ ball r ρ) {l : ℝ} (hl : |l| ≤ 1) :
      (z.1, l • z.2) ∈ ball r ρ := by
    change dist z (p, (0 : E)) < ρ at hz
    change dist (z.1, l • z.2) (p, (0 : E)) < ρ
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right] at hz
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact ⟨hz.1, (mul_le_of_le_one_left (norm_nonneg _) hl).trans_lt hz.2⟩
  filter_upwards [hsource, shortExponential_phase_stays_near g (ball_mem_nhds r hρ)] with z hz hstay
  refine ⟨hz, ?_⟩
  intro a ha b hb
  let q := g.path z
  let l := b - a
  let z' := ((q a).1, l • (q a).2)
  let ab := ((q a).1, (q b).1)
  have hl : |l| ≤ 1 := abs_le.mpr ⟨by dsimp [l]; linarith [ha.2, hb.1],
    by dsimp [l]; linarith [ha.1, hb.2]⟩
  have htime : MapsTo (fun t : ℝ => a + l * t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 ha hb (sub_nonneg.mpr ht.2) ht.1
      (show 1 - t + t = 1 by ring)
    have he : (1 - t) • a + t • b = a + l * t := by simp only [l, smul_eq_mul]; ring
    rwa [he] at h
  have hz' := hρS (hscaled (hstay a ha) hl)
  have hf := affine_path_derivative hquad (g.follows z hz) ha hb
  have hg := g.follows z' hz'.1
  have hq : EqOn (g.path z') (affinePhase q a b) (Icc 0 1) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => spray A) (s := fun _ => S) (K := K)
      (fun _ _ => hL)
      (fun t ht => (hg t ht).continuousWithinAt)
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hRS (hz'.2.2.1 t (Ico_subset_Icc_self ht)))
      (fun t ht => (hf t ht).continuousWithinAt)
      (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
    · intro t ht
      exact hRS (hρS (hscaled (hstay _ (htime (Ico_subset_Icc_self ht))) hl)).2.2.2
    · rw [g.initial _ hz'.1]
      simp [affinePhase, z', l]
  have h1 := congrArg Prod.fst (hq (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩))
  have hpair : g.endpointChart z' = ab := by
    rw [g.endpointChart_apply]
    change ((q a).1, (g.path z' 1).1) = ((q a).1, (q b).1)
    simpa [affinePhase] using congrArg (fun x => ((q a).1, x)) h1
  have hin := g.endpointChart.left_inv hz'.2.1
  rw [hpair] at hin
  have ht := g.endpointChart.map_source hz'.2.1
  rw [hpair] at ht
  have he : affinePhase q a b 0 = z' := by simp [affinePhase, z', l]
  exact ⟨ht, hin.symm ▸ hq, he.symm ▸ hq⟩

/-- On a uniform neighborhood of the resting phase, all affine subpaths
are the actual short segments selected by the endpoint inverse. -/
theorem short_geodesic_affine_subsegments [CompleteSpace E] {A : E × E → E} {p : E}
    (g : ShortExponential A p)
    (hquad : ∀ x v : E, ∀ k : ℝ, A (x, k • v) = k ^ 2 • A (x, v))
    (hL : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (p, (0 : E)), LipschitzOnWith K (spray A) S) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ a ∈ Icc 0 (1 : ℝ), ∀ b ∈ Icc 0 (1 : ℝ),
        let ab := ((g.path z a).1, (g.path z b).1)
        ab ∈ g.endpointChart.target ∧
          EqOn (g.path (g.endpointChart.symm ab)) (affinePhase (g.path z) a b) (Icc 0 1) := by
  filter_upwards [short_geodesic_affine_data g hquad hL] with z hz
  exact ⟨hz.1, fun a ha b hb => ⟨(hz.2 a ha b hb).1, (hz.2 a ha b hb).2.1⟩⟩

end KKM.AffineSubchord

#print axioms KKM.AffineSubchord.short_geodesic_affine_subsegments
#print axioms KKM.AffineSubchord.short_geodesic_affine_data
