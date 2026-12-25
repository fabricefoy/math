import ChenTeoGenerators
import GibbonsHawkingNonclosed

/-! Compactness upgrades the point test to all sufficiently close contacts. -/

open Filter Metric Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace ChenTeo

open KKM.Kerr (I X)
open KKM.ShortChordJacobiJet KKM.CovariantJacobi KKM.ShortGeodesicChart
open KKM.GibbonsHawkingFamily (coordinateDot metric_unit_support)

abbrev Euclidean := EuclideanSpace ℝ I

noncomputable def ec : X ≃L[ℝ] Euclidean :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm

theorem dot_ec (x y : X) : coordinateDot x y = ⟪ec x, ec y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct x y = dotProduct y (star x)
  rw [star_trivial, dotProduct_comm]

noncomputable def dotCLM (v : X) : X →L[ℝ] ℝ :=
  (innerSL ℝ (ec v)).comp (ec : X →L[ℝ] Euclidean)

theorem dotCLM_apply (v w : X) : dotCLM v w = coordinateDot v w := by
  simpa only [dotCLM, ContinuousLinearMap.comp_apply, innerSL_apply] using (dot_ec v w).symm

theorem origin_tests_excluded (n u : X) (hn : n ≠ 0) (hu : u ≠ 0)
    (hv : coordinateDot n (direction 2) = 0) (hw : coordinateDot n (direction 3) = 0)
    (horth : coordinateDot n u = 0)
    (h : ∀ w, coordinateDot n w = 0 →
      coordinateDot n (curvature (metricChristoffel metric) point u w) = 0 ∧
      coordinateDot n (jacobiDerivative (metricChristoffel metric) point u w) = 0) :
    False := by
  obtain ⟨N,b,hb,hN,hpair⟩ := metric_unit_support metric point n (metric_posDef point_domain) hn
  have hNz : N ≠ 0 := by rintro rfl; simp at hN
  have he (w : X) : metricPairing metric point N w = 0 ↔ coordinateDot n w = 0 := by
    rw [hpair, mul_eq_zero, or_iff_right hb.ne']
  have hdir (j : I) (hj : coordinateDot n (direction j) = 0) :
      metricPairing metric point N (frame j) = 0 := by
    have ht := (he _).mpr hj
    rw [direction, map_smul, smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (scaleDir_ne_zero j)
  exact jacobi_tests_excluded N u hNz hu (hdir 2 hv) (hdir 3 hw) ((he _).mpr horth)
    (fun e he' => let hh := h e ((he _).mp he'); ⟨(he _).mpr hh.1, (he _).mpr hh.2⟩)

private theorem dot_continuous : Continuous (fun z : X × X => coordinateDot z.1 z.2) := by
  unfold coordinateDot
  fun_prop

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem nearby_tests_excluded :
    ∀ᶠ z : X × (ℝ × ℝ) in 𝓝 (point, 0, 0), ∀ n u : Euclidean, ‖n‖ = 1 → ‖u‖ = 1 →
      let N := ec.symm n
      let U := ec.symm u
      coordinateDot N (direction 2) = z.2.1 → coordinateDot N (direction 3) = z.2.2 →
      coordinateDot N U = 0 →
      (∀ w, coordinateDot N w = 0 →
        coordinateDot N (curvature (metricChristoffel metric) z.1 U w) = 0 ∧
        coordinateDot N (jacobiDerivative (metricChristoffel metric) z.1 U w) = 0) →
      False := by
  classical
  let A := X × (ℝ × ℝ)
  let base : A := (point,0,0)
  let K := sphere (0 : Euclidean) 1 ×ˢ sphere (0 : Euclidean) 1
  let Γ := metricChristoffel metric
  let N (v : Euclidean × Euclidean) := ec.symm v.1
  let U (v : Euclidean × Euclidean) := ec.symm v.2
  let P (z : A) (v : Euclidean × Euclidean) : Prop :=
    ‖v.1‖ = 1 → ‖v.2‖ = 1 →
    coordinateDot (N v) (direction 2) = z.2.1 → coordinateDot (N v) (direction 3) = z.2.2 →
    coordinateDot (N v) (U v) = 0 →
    (∀ w, coordinateDot (N v) w = 0 →
      coordinateDot (N v) (curvature Γ z.1 (U v) w) = 0 ∧
      coordinateDot (N v) (jacobiDerivative Γ z.1 (U v) w) = 0) → False
  have hcN : Continuous N := ec.symm.continuous.comp continuous_fst
  have hcU : Continuous U := ec.symm.continuous.comp continuous_snd
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hlocal (v : Euclidean × Euclidean) (hv : v ∈ K) : ∀ᶠ b : A × (Euclidean × Euclidean) in 𝓝 (base, v), P b.1 b.2 := by
    have h₀ : Continuous (fun b : A × (Euclidean × Euclidean) => coordinateDot (N b.2) (direction 2) - b.1.2.1) :=
      (dot_continuous.comp ((hcN.comp continuous_snd).prodMk continuous_const)).sub continuous_fst.snd.fst
    have h₁ : Continuous (fun b : A × (Euclidean × Euclidean) => coordinateDot (N b.2) (direction 3) - b.1.2.2) :=
      (dot_continuous.comp ((hcN.comp continuous_snd).prodMk continuous_const)).sub continuous_fst.snd.snd
    have h₂ : Continuous (fun b : A × (Euclidean × Euclidean) => coordinateDot (N b.2) (U b.2)) :=
      dot_continuous.comp ((hcN.comp continuous_snd).prodMk (hcU.comp continuous_snd))
    by_cases hn₀ : coordinateDot (N v) (direction 2) = 0
    swap
    · have h := (h₀.continuousAt (x := (base,v))).eventually_ne
        (show coordinateDot (N v) (direction 2) - base.2.1 ≠ 0 by simpa [base] using hn₀)
      exact h.mono fun _ hb _ _ he _ _ _ => hb (sub_eq_zero.mpr he)
    by_cases hn₁ : coordinateDot (N v) (direction 3) = 0
    swap
    · have h := (h₁.continuousAt (x := (base,v))).eventually_ne
        (show coordinateDot (N v) (direction 3) - base.2.2 ≠ 0 by simpa [base] using hn₁)
      exact h.mono fun _ hb _ _ _ he _ _ => hb (sub_eq_zero.mpr he)
    by_cases hnu : coordinateDot (N v) (U v) = 0
    swap
    · exact (h₂.continuousAt.eventually_ne hnu).mono fun _ hb _ _ _ _ he _ => hb he
    have hn : ‖v.1‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv.1
    have hu : ‖v.2‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv.2
    have hNN : N v ≠ 0 := by
      intro he
      have hh : v.1 = 0 := ec.symm.injective (he.trans ec.symm.map_zero.symm)
      simp [hh] at hn
    have hUU : U v ≠ 0 := by
      intro he
      have hh : v.2 = 0 := ec.symm.injective (he.trans ec.symm.map_zero.symm)
      simp [hh] at hu
    obtain ⟨w,hw,hbad⟩ : ∃ w : X, coordinateDot (N v) w = 0 ∧
        ¬ (coordinateDot (N v) (curvature Γ point (U v) w) = 0 ∧
           coordinateDot (N v) (jacobiDerivative Γ point (U v) w) = 0) := by
      by_contra hh
      apply origin_tests_excluded _ _ hNN hUU hn₀ hn₁ hnu
      intro w hw
      by_contra he
      exact hh ⟨w,hw,he⟩
    let W (b : Euclidean × Euclidean) := w - coordinateDot (N b) w • N b
    have hW : Continuous W :=
      continuous_const.sub ((dot_continuous.comp (hcN.prodMk continuous_const)).smul hcN)
    have hWv : W v = w := by simp [W, hw]
    have hFn : Continuous (fun b : A × (Euclidean × Euclidean) => (b.1.1,U b.2,W b.2)) :=
      continuous_fst.fst.prodMk ((hcU.comp continuous_snd).prodMk (hW.comp continuous_snd))
    have hJ := (jacobi_contDiffAt (z := (point,U v,W v)) (christoffel_smooth point_domain)).continuousAt
    have hD := jacobiDerivative_continuousAt (z := (point,U v,W v)) (christoffel_smooth point_domain)
    have hfV := hFn.continuousAt (x := (base,v))
    have hN := (hcN.comp continuous_snd).continuousAt (x := (base,v))
    have hJJ := hJ.comp (f := fun b : A × (Euclidean × Euclidean) => (b.1.1,U b.2,W b.2)) hfV
    have hDD := hD.comp (f := fun b : A × (Euclidean × Euclidean) => (b.1.1,U b.2,W b.2)) hfV
    let testR (b : A × (Euclidean × Euclidean)) : ℝ :=
      coordinateDot (N b.2) (curvature Γ b.1.1 (U b.2) (W b.2))
    let testD (b : A × (Euclidean × Euclidean)) : ℝ :=
      coordinateDot (N b.2) (jacobiDerivative Γ b.1.1 (U b.2) (W b.2))
    have h1 : ContinuousAt testR (base,v) :=
      dot_continuous.continuousAt.comp (hN.prodMk hJJ)
    have h2 : ContinuousAt testD (base,v) :=
      dot_continuous.continuousAt.comp (hN.prodMk hDD)
    have hbad' : (testR (base,v),testD (base,v)) ≠ (0,0) := by
      intro he
      simp only [testR, testD, Prod.fst, Prod.snd, hWv, base] at he
      obtain ⟨hr, hd⟩ := Prod.mk.inj he
      exact hbad ⟨hr,hd⟩
    have hne := (h1.prodMk h2).eventually_ne hbad'
    have hnorm (b : Euclidean × Euclidean) (hb : ‖b.1‖ = 1) : coordinateDot (N b) (W b) = 0 := by
      have hh : coordinateDot (N b) (N b) = 1 := by
        rw [dot_ec]
        change ⟪ec (ec.symm b.1), ec (ec.symm b.1)⟫_ℝ = 1
        rw [ec.apply_symm_apply, real_inner_self_eq_norm_sq, hb, one_pow]
      let k := coordinateDot (N b) w
      change (∑ i, N b i * (w i - k * N b i)) = 0
      have he : (∑ i, N b i * (k * N b i)) = k * coordinateDot (N b) (N b) := by
        rw [coordinateDot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [mul_sub, Finset.sum_sub_distrib, he, hh, mul_one]
      exact sub_self k
    filter_upwards [hne] with b hb hm _ _ _ _ h
    have he := h _ (hnorm b.2 hm)
    exact hb (Prod.ext he.1 he.2)
  filter_upwards [hK.eventually_forall_of_forall_eventually (P := P) hlocal] with z h n u hn hu
  exact h (n,u) ⟨by simpa [mem_sphere, dist_zero_right] using hn,
    by simpa [mem_sphere, dist_zero_right] using hu⟩ hn hu

end ChenTeo
