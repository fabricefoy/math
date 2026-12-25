import CovariantJacobi
import JacobiMidpoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Parallel coordinates for the short Jacobi boundary problem. -/

open Filter Set Asymptotics
open scoped Topology

namespace KKM.ParallelJacobi

open KKM.CovariantJacobi KKM.VariationalFlow KKM.JacobiMidpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev End (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

/-- Parallel transport from zero and back for the coordinate covariant
derivative (Y' + C Y). -/
structure ParallelFrame (C : ℝ → End E) where
  P : ℝ → End E
  Q : ℝ → End E
  P₀ : P 0 = ContinuousLinearMap.id ℝ E
  Q₀ : Q 0 = ContinuousLinearMap.id ℝ E
  Pderiv : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt P (-(C t).comp (P t)) (Icc 0 1) t
  Qderiv : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Q ((Q t).comp (C t)) (Icc 0 1) t
  PQ : ∀ t ∈ Icc 0 (1 : ℝ), ∀ v, P t (Q t v) = v
  QP : ∀ t ∈ Icc 0 (1 : ℝ), ∀ v, Q t (P t v) = v

/-- Frames with the same connection and initial point agree on the interval. -/
theorem ParallelFrame.eq_at {C : ℝ → End E} (P R : ParallelFrame C)
    {t : ℝ} (ht : t ∈ Icc 0 1) : P.P t = R.P t ∧ P.Q t = R.Q t := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivWithinAt (fun u => (R.Q u).comp (P.P u)) 0 (Icc 0 1) u := by
    simpa only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc, add_neg_cancel] using
      (R.Qderiv u hu).clm_comp (P.Pderiv u hu)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun _ _ => (show ‖(0 : End E)‖ ≤ 0 by simp)) t ht
  have he : (R.Q t).comp (P.P t) = ContinuousLinearMap.id ℝ E := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, R.Q₀, P.P₀,
      ContinuousLinearMap.id_comp] using h
  have hP : P.P t = R.P t := by
    ext v
    have hh := congrArg (fun f : End E => R.P t (f v)) he
    simpa only [ContinuousLinearMap.comp_apply, R.PQ t ht, ContinuousLinearMap.id_apply] using hh
  refine ⟨hP, ?_⟩
  ext v
  have hh := P.QP t ht (R.Q t v)
  rwa [hP, R.PQ t ht] at hh

/-- Reanchor parallel transport at the first point of an affine subinterval. -/
def ParallelFrame.reanchor {C C' : ℝ → End E} (R : ParallelFrame C) {a l : ℝ}
    (hτ : MapsTo (fun t : ℝ => a + l * t) (Icc 0 1) (Icc 0 1))
    (hC : ∀ t ∈ Icc 0 (1 : ℝ), C' t = l • C (a + l * t)) : ParallelFrame C' := by
  let τ (t : ℝ) := a + l * t
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ha : a ∈ Icc 0 1 := by simpa only [mul_zero, add_zero] using hτ h0
  have hτd (t : ℝ) : HasDerivWithinAt τ l (Icc 0 1) t := by
    simpa only [τ, id_eq, mul_one] using
      (((hasDerivAt_id t).const_mul l).const_add a).hasDerivWithinAt
  let N := fun t => (R.P (τ t)).comp (R.Q a)
  let M := fun t => (R.P a).comp (R.Q (τ t))
  refine ⟨N, M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v
    simpa only [N, τ, mul_zero, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using R.PQ a ha v
  · ext v
    simpa only [M, τ, mul_zero, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using R.PQ a ha v
  · intro t ht
    have hd := (R.Pderiv _ (hτ ht)).scomp t (hτd t) hτ
    have hh := hd.clm_comp (hasDerivWithinAt_const _ _ (R.Q a))
    simpa only [N, τ, Function.comp_apply, hC t ht, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_zero, zero_add, add_zero, smul_neg,
      ContinuousLinearMap.comp_assoc] using hh
  · intro t ht
    have hd := (R.Qderiv _ (hτ ht)).scomp t (hτd t) hτ
    have hh := (hasDerivWithinAt_const _ _ (R.P a)).clm_comp hd
    simpa only [M, τ, Function.comp_apply, hC t ht, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.zero_comp, add_zero, zero_add, ContinuousLinearMap.comp_assoc] using hh
  · intro t ht v
    have ht' : τ t ∈ Icc 0 1 := hτ ht
    simp only [N, M, ContinuousLinearMap.comp_apply, R.QP a ha, R.PQ _ ht']
  · intro t ht v
    have ht' : τ t ∈ Icc 0 1 := hτ ht
    simp only [N, M, ContinuousLinearMap.comp_apply, R.QP _ ht', R.PQ a ha]

private theorem solve_linear [CompleteSpace E] {B : ℝ → End E}
    (hB : ContinuousOn B (Icc 0 1)) :
    ∃ P : ℝ → End E, P 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt P ((B t).comp (P t)) (Icc 0 1) t := by
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, zero_le_one⟩) hB.norm
  exact exists_variation zero_le_one (show 0 < ‖B t₀‖ + 1 by positivity) hB
    (fun t ht => (hmax ht).trans (le_add_of_nonneg_right zero_le_one))

/-- The parallel frame comes from ordinary linear ODEs. -/
theorem exists_parallelFrame [CompleteSpace E] [FiniteDimensional ℝ E]
    {C : ℝ → End E} (hc : ContinuousOn C (Icc 0 1)) : Nonempty (ParallelFrame C) := by
  obtain ⟨P, hp, hP⟩ := solve_linear (B := fun t => -C t) hc.neg
  let B (t : ℝ) : End (End E) := (ContinuousLinearMap.compL ℝ E E E).flip (C t)
  have hBc : ContinuousOn B (Icc 0 1) :=
    (ContinuousLinearMap.compL ℝ E E E).flip.continuous.comp_continuousOn hc
  obtain ⟨Qmap, hQ₀, hQmap⟩ := solve_linear hBc
  let idE := ContinuousLinearMap.id ℝ E
  let Q (t : ℝ) := Qmap t idE
  have hq : Q 0 = idE := by simp [Q, hQ₀]
  have hQ (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt Q ((Q t).comp (C t)) (Icc 0 1) t := by
    let ev : End (End E) →L[ℝ] End E := ContinuousLinearMap.apply ℝ (End E) idE
    have he : HasFDerivAt (fun A => ev A) ev (Qmap t) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := End (End E)) (F := End E) ev
    have hh := HasFDerivAt.comp_hasDerivWithinAt (E := End E) (F := End (End E)) t he (hQmap t ht)
    exact hh
  have hP' (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt P (-(C t).comp (P t)) (Icc 0 1) t := by
    simpa only [ContinuousLinearMap.neg_comp] using hP t ht
  have hprod (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt (fun t => (Q t).comp (P t)) 0 (Icc 0 1) t := by
    have h := (hQ t ht).clm_comp (hP' t ht)
    simpa only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc, add_neg_cancel] using h
  have hleft (t : ℝ) (ht : t ∈ Icc 0 1) (v : E) : Q t (P t v) = v := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hprod
      (fun _ _ => (show ‖(0 : End E)‖ ≤ 0 by simp)) t ht
    have he : (Q t).comp (P t) = idE := by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, hq, hp, ContinuousLinearMap.id_comp] using h
    exact congrArg (fun A : End E => A v) he
  refine ⟨⟨P, Q, hp, hq, hP', hQ, ?_, hleft⟩⟩
  intro t ht v
  have hinj : Function.Injective (P t) := (show Function.LeftInverse (Q t) (P t) from hleft t ht).injective
  have hs : Function.Surjective (P t) := LinearMap.surjective_of_injective
    (f := (P t).toLinearMap) hinj
  obtain ⟨u, rfl⟩ := hs v
  rw [hleft t ht]

/-- The coordinate Jacobi operator as a continuous linear map. -/
noncomputable def curvatureOperator (Γ : Symbols E) (x U : E) : End E :=
  (ContinuousLinearMap.apply ℝ E U).comp
      ((ContinuousLinearMap.apply ℝ (End E) U).comp (fderiv ℝ Γ x)) -
    ((fderiv ℝ Γ x U).flip U) +
    (Γ x).flip (Γ x U U) - (Γ x U).comp ((Γ x).flip U)

theorem curvatureOperator_apply (Γ : Symbols E) (x U v : E) :
    curvatureOperator Γ x U v = curvature Γ x U v := rfl

theorem curvature_smul (Γ : Symbols E) (x U v : E) (l : ℝ) :
    curvature Γ x (l • U) v = l ^ 2 • curvature Γ x U v := by
  simp only [curvature, map_smul, ContinuousLinearMap.smul_apply, smul_smul, pow_two,
    smul_sub, smul_add]

/-- A covariant Jacobi field satisfies the elementary second-order
equation after pulling it to a parallel frame. The base velocity is
`l` times the velocity used to define the curvature coefficient. -/
theorem jacobi_in_parallel_coordinates {Γ : Symbols E} {γ Y : ℝ → E × E}
    (P Q : ℝ → End E)
    (hQ : ∀ t ∈ Icc 0 (1 : ℝ), HasDerivWithinAt Q
      ((Q t).comp (Γ (γ t).1 (γ t).2)) (Icc 0 1) t)
    (hPQ : ∀ t ∈ Icc 0 (1 : ℝ), ∀ v, P t (Q t v) = v)
    (hY : IsCovariantJacobi Γ γ Y)
    {U : ℝ → E} {l : ℝ} (hU : ∀ t ∈ Icc 0 (1 : ℝ), (γ t).2 = l • U t) :
    let y := fun t => Q t (Y t).1
    let dy := fun t => Q t (Y t).2
    let B := fun t => (Q t).comp ((curvatureOperator Γ (γ t).1 (U t)).comp (P t))
    ∀ t ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt y (dy t) (Icc 0 1) t ∧
        HasDerivWithinAt dy (-(l ^ 2) • B t (y t)) (Icc 0 1) t := by
  dsimp only
  intro t ht
  obtain ⟨h₁, h₂⟩ := hY t ht
  have h₁' := (hQ t ht).clm_apply h₁
  have h₂' := (hQ t ht).clm_apply h₂
  constructor
  · simpa only [ContinuousLinearMap.comp_apply, map_sub, add_sub_cancel] using h₁'
  · have he : -(l ^ 2) • ((Q t).comp ((curvatureOperator Γ (γ t).1 (U t)).comp (P t)))
        (Q t (Y t).1) = -(Q t (curvature Γ (γ t).1 (γ t).2 (Y t).1)) := by
      rw [hU t ht, curvature_smul, map_smul, neg_smul]
      simp only [ContinuousLinearMap.comp_apply, hPQ t ht, curvatureOperator_apply]
    rw [he]
    convert h₂' using 1
    simp only [ContinuousLinearMap.comp_apply, map_sub, map_neg]
    abel

/-- The Jacobi equation in a parallel frame anchored at the initial point. -/
theorem jacobi_in_parallel_frame {Γ : Symbols E} {γ Y : ℝ → E × E}
    (P : ParallelFrame (fun t => Γ (γ t).1 (γ t).2)) (hY : IsCovariantJacobi Γ γ Y)
    {U : ℝ → E} {l : ℝ} (hU : ∀ t ∈ Icc 0 (1 : ℝ), (γ t).2 = l • U t) :
    let y := fun t => P.Q t (Y t).1
    let dy := fun t => P.Q t (Y t).2
    let B := fun t => (P.Q t).comp ((curvatureOperator Γ (γ t).1 (U t)).comp (P.P t))
    ∀ t ∈ Icc 0 (1 : ℝ),
      HasDerivWithinAt y (dy t) (Icc 0 1) t ∧
        HasDerivWithinAt dy (-(l ^ 2) • B t (y t)) (Icc 0 1) t :=
  jacobi_in_parallel_coordinates P.P P.Q P.Qderiv P.PQ hY hU

/-- In the frame of an actual chord, endpoint data given by parallel
transport of the same vector have the positive curvature midpoint
correction. The coefficient bound refers to the transported operator. -/
theorem covariant_midpoint_estimate {Γ : Symbols E} {γ Y : ℝ → E × E}
    (P : ParallelFrame (fun t => Γ (γ t).1 (γ t).2)) (hY : IsCovariantJacobi Γ γ Y)
    {U : ℝ → E} {l : ℝ} (hU : ∀ t ∈ Icc 0 (1 : ℝ), (γ t).2 = l • U t)
    (B₀ : End E) (w : E) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hsmall : 2 * l ^ 2 * K ≤ 1 / 2)
    (hBounds : ∀ t ∈ Icc 0 (1 : ℝ),
      let B := (P.Q t).comp ((curvatureOperator Γ (γ t).1 (U t)).comp (P.P t))
      ‖B‖ ≤ K ∧ ‖B - B₀‖ ≤ δ)
    (h0 : (Y 0).1 = P.P 0 w) (h1 : (Y 1).1 = P.P 1 w) :
    ‖P.Q (1 / 2) (Y (1 / 2)).1 - w - (l ^ 2 / 8) • B₀ w‖ ≤
      2 * l ^ 2 * (4 * l ^ 2 * K ^ 2 + δ) * ‖w‖ := by
  have h := jacobi_in_parallel_frame P hY hU
  exact midpoint_estimate B₀ w hK hδ hsmall (fun t ht => (hBounds t ht).1)
    (fun t ht => (hBounds t ht).2) (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)
    (by rw [h0, P.QP 0 ⟨le_rfl, zero_le_one⟩])
    (by rw [h1, P.QP 1 ⟨zero_le_one, le_rfl⟩])

/-- The covariant fields with equal transported endpoint values have
the Lytchak–Petrunin midpoint expansion on shrinking centered chords. -/
theorem covariant_midpoint_expansion
    {Γ : Symbols E} {γ Y : ℝ → ℝ → E × E} {U : ℝ → ℝ → E}
    (P : ∀ ε, ParallelFrame (fun t => Γ (γ ε t).1 (γ ε t).2))
    {A : ℝ → End E} {a : ℝ} (hA : ContinuousAt A a) (w : E)
    (h : ∀ᶠ ε in 𝓝 (0 : ℝ),
      IsCovariantJacobi Γ (γ ε) (Y ε) ∧ (Y ε 0).1 = (P ε).P 0 w ∧
        (Y ε 1).1 = (P ε).P 1 w ∧ ∀ t ∈ Icc 0 (1 : ℝ),
        (γ ε t).2 = (2 * ε) • U ε t ∧
          ((P ε).Q t).comp ((curvatureOperator Γ (γ ε t).1 (U ε t)).comp ((P ε).P t)) =
            A (a + (2 * t - 1) * ε)) :
    (fun ε => (P ε).Q (1 / 2) (Y ε (1 / 2)).1 - w - (ε ^ 2 / 2) • A a w) =o[𝓝 0]
      fun ε => ε ^ 2 := by
  apply midpoint_expansion_on_shrinking_intervals hA w
    (Y := fun ε t => (P ε).Q t (Y ε t).1)
    (Y' := fun ε t => (P ε).Q t (Y ε t).2)
  filter_upwards [h] with ε he
  obtain ⟨hY, h0, h1, hh⟩ := he
  have hfield := jacobi_in_parallel_frame (P ε) hY (fun t ht => (hh t ht).1)
  refine ⟨by rw [h0, (P ε).QP 0 ⟨le_rfl, zero_le_one⟩],
    by rw [h1, (P ε).QP 1 ⟨zero_le_one, le_rfl⟩], ?_⟩
  intro t ht
  obtain ⟨hy, hd⟩ := hfield t ht
  exact ⟨hy, (hh t ht).2 ▸ hd⟩

open KKM.ShortGeodesicChart

/-- The coefficient of parallel transport along a short geodesic is
continuous as soon as its chart symbols are continuous along the path. -/
theorem short_geodesic_parallelFrame [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    {z : E × E} (hz : z ∈ g.source) {S : Set E}
    (hc : ContinuousOn Γ S) (hS : ∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ S) :
    Nonempty (ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2)) := by
  have hγ : ContinuousOn (g.path z) (Icc 0 (1 : ℝ)) :=
    fun t ht => (g.follows z hz t ht).continuousWithinAt
  have hpos : ContinuousOn (fun t => (g.path z t).1) (Icc 0 (1 : ℝ)) := continuous_fst.comp_continuousOn hγ
  have hvel : ContinuousOn (fun t => (g.path z t).2) (Icc 0 (1 : ℝ)) := continuous_snd.comp_continuousOn hγ
  exact exists_parallelFrame ((hc.comp hpos hS).clm_apply hvel)

/-- The midpoint derivative of the actual short segment satisfies the
curvature estimate when its two endpoint directions are parallel data. -/
theorem endpoint_midpoint_estimate [CompleteSpace E] {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ ab : E × E in 𝓝 (p, p),
      let γ := g.path (g.endpointChart.symm ab)
      ∃ M : (E × E) →L[ℝ] E,
        HasFDerivAt (fun c => g.segment c (1 / 2)) M ab ∧
        ∀ (P : ParallelFrame (fun t => Γ (γ t).1 (γ t).2)) (U : ℝ → E) (l : ℝ),
          (∀ t ∈ Icc 0 (1 : ℝ), (γ t).2 = l • U t) →
          ∀ (B₀ : End E) (w : E) (K δ : ℝ), 0 ≤ K → 0 ≤ δ → 2 * l ^ 2 * K ≤ 1 / 2 →
            (∀ t ∈ Icc 0 (1 : ℝ),
              let B := (P.Q t).comp ((curvatureOperator Γ (γ t).1 (U t)).comp (P.P t))
              ‖B‖ ≤ K ∧ ‖B - B₀‖ ≤ δ) →
            ‖P.Q (1 / 2) (M (P.P 0 w, P.P 1 w)) - w - (l ^ 2 / 8) • B₀ w‖ ≤
              2 * l ^ 2 * (4 * l ^ 2 * K ^ 2 + δ) * ‖w‖ := by
  filter_upwards [endpoint_covariant_jacobi g hΓ hsym] with ab hab
  obtain ⟨_, D, hD, hj⟩ := hab
  let fst := ContinuousLinearMap.fst ℝ E E
  refine ⟨fst.comp (D (1 / 2)), hD _ (by norm_num), ?_⟩
  intro P U l hU B₀ w K δ hK hδ hs hb
  obtain ⟨hY, h0, h1, _⟩ := hj (P.P 0 w, P.P 1 w)
  exact covariant_midpoint_estimate P hY hU B₀ w hK hδ hs hb h0 h1

end KKM.ParallelJacobi

#print axioms KKM.ParallelJacobi.exists_parallelFrame
#print axioms KKM.ParallelJacobi.jacobi_in_parallel_frame
#print axioms KKM.ParallelJacobi.covariant_midpoint_estimate
#print axioms KKM.ParallelJacobi.covariant_midpoint_expansion
#print axioms KKM.ParallelJacobi.endpoint_midpoint_estimate
#print axioms KKM.ParallelJacobi.short_geodesic_parallelFrame
