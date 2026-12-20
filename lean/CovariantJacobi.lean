import EndpointJacobi

/-! The covariant Jacobi equation in a torsion-free coordinate chart. -/

open Filter Set
open scoped Topology

namespace KKM.CovariantJacobi

open KKM.ShortGeodesicChart KKM.EndpointJacobi KKM.VariationalFlow
open KKM.GaussLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Symbols (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] E

/-- The usual coordinate contraction `R(V,U)U`, in the convention in which
the Jacobi equation is `∇ₜ²Y + R(Y,U)U = 0`. -/
noncomputable def curvature (Γ : Symbols E) (x U V : E) : E :=
  fderiv ℝ Γ x V U U - fderiv ℝ Γ x U V U +
    Γ x V (Γ x U U) - Γ x U (Γ x V U)

theorem symbols_derivative_symmetric {Γ : Symbols E} {x : E}
    (hΓ : DifferentiableAt ℝ Γ x) (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, Γ y a b = Γ y b a)
    (d a b : E) : fderiv ℝ Γ x d a b = fderiv ℝ Γ x d b a := by
  let eval (a b : E) := (ContinuousLinearMap.apply ℝ E b).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) a)
  have hD (a b : E) : HasFDerivAt (fun y => Γ y a b)
      ((eval a b).comp (fderiv ℝ Γ x)) x := by
    have hg : HasFDerivAt Γ (fderiv ℝ Γ x) x :=
      DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) hΓ
    exact HasFDerivAt.comp (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] E) x (eval a b).hasFDerivAt hg
  have heq : (fun y => Γ y b a) =ᶠ[𝓝 x] (fun y => Γ y a b) :=
    hsym.mono fun y h => h b a
  exact congrArg (fun L : E →L[ℝ] E => L d) ((hD a b).unique ((hD b a).congr_of_eventuallyEq heq.symm))

private theorem spray_fderiv_apply {Γ : Symbols E} {x U : E}
    (hΓ : DifferentiableAt ℝ Γ x) (Y W : E) :
    fderiv ℝ (spray (christoffelAcceleration Γ)) (x, U) (Y, W) =
      (W, -(fderiv ℝ Γ x Y U U + Γ x W U + Γ x U W)) := by
  let fst := ContinuousLinearMap.fst ℝ E E
  let snd := ContinuousLinearMap.snd ℝ E E
  have hg : HasFDerivAt Γ (fderiv ℝ Γ x) (fst (x, U)) :=
      DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) hΓ
  have hD := HasFDerivAt.comp (𝕜 := ℝ) (F := E) (G := E →L[ℝ] E →L[ℝ] E)
    (x, U) hg fst.hasFDerivAt
  have hv := snd.hasFDerivAt (x := (x, U))
  have hs := hv.prodMk (((hD.clm_apply hv).clm_apply hv).neg)
  have hh := congrArg (fun L : (E × E) →L[ℝ] (E × E) => L (Y, W)) hs.fderiv
  refine hh.trans ?_
  simp only [fst, snd, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst,
    ContinuousLinearMap.coe_snd, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply]
  congr 1
  change -(Γ x U W + (Γ x W U + fderiv ℝ Γ x Y U U)) = _
  abel

/-- A Jacobi field in covariant form. The second component of `Y` is
the first covariant derivative of its first component. -/
def IsCovariantJacobiOn (S : Set ℝ) (Γ : Symbols E) (γ : ℝ → E × E) (Y : ℝ → E × E) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt (fun s => (Y s).1)
      ((Y t).2 - Γ (γ t).1 (γ t).2 (Y t).1) S t ∧
    HasDerivWithinAt (fun s => (Y s).2)
      (-curvature Γ (γ t).1 (γ t).2 (Y t).1 - Γ (γ t).1 (γ t).2 (Y t).2) S t

abbrev IsCovariantJacobi (Γ : Symbols E) (γ Y : ℝ → E × E) : Prop :=
  IsCovariantJacobiOn (Icc 0 1) Γ γ Y

def toCovariant (Γ : Symbols E) (γ Y : ℝ → E × E) (t : ℝ) : E × E :=
  ((Y t).1, (Y t).2 + Γ (γ t).1 (γ t).2 (Y t).1)

private def toOrdinary (Γ : Symbols E) (γ Y : ℝ → E × E) (t : ℝ) : E × E :=
  ((Y t).1, (Y t).2 - Γ (γ t).1 (γ t).2 (Y t).1)

private theorem toCovariant_toOrdinary (Γ : Symbols E) (γ Y : ℝ → E × E) :
    toCovariant Γ γ (toOrdinary Γ γ Y) = Y := by
  funext t
  simp [toCovariant, toOrdinary]

private theorem christoffel_field_deriv {Γ : Symbols E} {γ : ℝ → E × E} {Y : ℝ → E}
    {S : Set ℝ} {t : ℝ} {V : E}
    (hΓ : DifferentiableAt ℝ Γ (γ t).1)
    (hγ : HasDerivWithinAt γ (spray (christoffelAcceleration Γ) (γ t)) S t)
    (hY : HasDerivWithinAt Y V S t) :
    HasDerivWithinAt (fun s => Γ (γ s).1 (γ s).2 (Y s))
      (fderiv ℝ Γ (γ t).1 (γ t).2 (γ t).2 (Y t) -
        Γ (γ t).1 (Γ (γ t).1 (γ t).2 (γ t).2) (Y t) +
        Γ (γ t).1 (γ t).2 V) S t := by
  have hx : HasDerivWithinAt (fun s => (γ s).1) (γ t).2 S t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have hu : HasDerivWithinAt (fun s => (γ s).2) (-(Γ (γ t).1 (γ t).2 (γ t).2)) S t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have hg := HasFDerivAt.comp_hasDerivWithinAt
    (E := E →L[ℝ] E →L[ℝ] E) (F := E) t hΓ.hasFDerivAt hx
  have hh := (hg.clm_apply hu).clm_apply hY
  simpa only [Function.comp_apply, ContinuousLinearMap.add_apply, map_neg, sub_eq_add_neg] using hh

/-- The coordinate change from ordinary to covariant velocity converts
the linearized spray exactly to the curvature Jacobi equation. -/
theorem phaseJacobi_iff_covariant_on {Γ : Symbols E} {S : Set ℝ} {γ : ℝ → E × E}
    (hγ : ∀ t ∈ S, HasDerivWithinAt γ (spray (christoffelAcceleration Γ) (γ t)) S t)
    (hΓ : ∀ t ∈ S, DifferentiableAt ℝ Γ (γ t).1)
    (hsym : ∀ t ∈ S, ∀ᶠ x in 𝓝 (γ t).1, ∀ u v, Γ x u v = Γ x v u)
    (Y : ℝ → E × E) :
    (∀ t ∈ S, HasDerivWithinAt Y
        (fderiv ℝ (spray (christoffelAcceleration Γ)) (γ t) (Y t)) S t) ↔
      IsCovariantJacobiOn S Γ γ (toCovariant Γ γ Y) := by
  have hsymm (t : ℝ) (ht : t ∈ S) := (hsym t ht).self_of_nhds
  have hfirst (t : ℝ) :
      ((toCovariant Γ γ Y t).2 - Γ (γ t).1 (γ t).2 (toCovariant Γ γ Y t).1) = (Y t).2 := by
    simp [toCovariant]
  have hsum (t : ℝ) (ht : t ∈ S) :
      -(fderiv ℝ Γ (γ t).1 (Y t).1 (γ t).2 (γ t).2 +
        Γ (γ t).1 (Y t).2 (γ t).2 + Γ (γ t).1 (γ t).2 (Y t).2) +
      (fderiv ℝ Γ (γ t).1 (γ t).2 (γ t).2 (Y t).1 -
        Γ (γ t).1 (Γ (γ t).1 (γ t).2 (γ t).2) (Y t).1 +
        Γ (γ t).1 (γ t).2 (Y t).2) =
      -curvature Γ (γ t).1 (γ t).2 (Y t).1 - Γ (γ t).1 (γ t).2 (toCovariant Γ γ Y t).2 := by
    simp only [toCovariant, curvature, map_add]
    rw [symbols_derivative_symmetric (hΓ t ht) (hsym t ht) (γ t).2 (γ t).2 (Y t).1,
      hsymm t ht (Y t).2 (γ t).2, hsymm t ht (Γ (γ t).1 (γ t).2 (γ t).2) (Y t).1,
      hsymm t ht (Y t).1 (γ t).2]
    abel
  constructor
  · intro h t ht
    have hh : HasDerivWithinAt Y (fderiv ℝ (spray (christoffelAcceleration Γ))
        ((γ t).1, (γ t).2) ((Y t).1, (Y t).2)) S t := h t ht
    rw [spray_fderiv_apply (hΓ t ht)] at hh
    have hY : HasDerivWithinAt (fun s => (Y s).1) (Y t).2 S t :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hh
    have hW := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hh
    have hF := christoffel_field_deriv (hΓ t ht) (hγ t ht) hY
    refine ⟨by rw [hfirst]; exact hY, ?_⟩
    change HasDerivWithinAt (fun s => (toCovariant Γ γ Y s).2)
      (-curvature Γ (γ t).1 (γ t).2 (Y t).1 - Γ (γ t).1 (γ t).2 (toCovariant Γ γ Y t).2) S t
    rw [← hsum t ht]
    exact hW.add hF
  · intro h t ht
    obtain ⟨hY, hZ⟩ := h t ht
    rw [hfirst] at hY
    have hY' : HasDerivWithinAt (fun s => (Y s).1) (Y t).2 S t := hY
    have hF := christoffel_field_deriv (hΓ t ht) (hγ t ht) hY'
    change HasDerivWithinAt (fun s => (toCovariant Γ γ Y s).2)
      (-curvature Γ (γ t).1 (γ t).2 (Y t).1 - Γ (γ t).1 (γ t).2 (toCovariant Γ γ Y t).2) S t at hZ
    rw [← hsum t ht] at hZ
    have hW := hZ.sub hF
    change HasDerivWithinAt _ (_ + _ - _) S t at hW
    have hW' : HasDerivWithinAt
        (fun s => (toCovariant Γ γ Y s).2 - Γ (γ s).1 (γ s).2 (Y s).1)
        (-(fderiv ℝ Γ (γ t).1 (Y t).1 (γ t).2 (γ t).2 +
          Γ (γ t).1 (Y t).2 (γ t).2 + Γ (γ t).1 (γ t).2 (Y t).2)) S t :=
      by simpa only [add_sub_cancel_right] using hW
    have heq : (fun s => (toCovariant Γ γ Y s).2 - Γ (γ s).1 (γ s).2 (Y s).1) =
        (fun s => (Y s).2) := funext fun s => by simp [toCovariant]
    rw [heq] at hW'
    change HasDerivWithinAt Y (fderiv ℝ (spray (christoffelAcceleration Γ))
      ((γ t).1, (γ t).2) ((Y t).1, (Y t).2)) S t
    rw [spray_fderiv_apply (hΓ t ht)]
    exact hY'.prodMk hW'

theorem phaseJacobi_iff_covariant {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p) {z : E × E} (hz : z ∈ g.source)
    (hΓ : ∀ t ∈ Icc 0 (1 : ℝ), DifferentiableAt ℝ Γ (g.path z t).1)
    (hsym : ∀ t ∈ Icc 0 (1 : ℝ), ∀ᶠ x in 𝓝 (g.path z t).1, ∀ u v, Γ x u v = Γ x v u)
    (Y : ℝ → E × E) :
    IsPhaseJacobi g z Y ↔ IsCovariantJacobi Γ (g.path z) (toCovariant Γ (g.path z) Y) := by
  exact phaseJacobi_iff_covariant_on (g.follows z hz) hΓ hsym Y

/-- Near the diagonal, the endpoint derivative of the actual short
segment is the unique covariant Jacobi field with those endpoint values,
together with its first covariant derivative. -/
theorem endpoint_covariant_jacobi [CompleteSpace E] {Γ : Symbols E} {p : E}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ ab : E × E in 𝓝 (p, p),
      ab ∈ g.segmentDomain ∧ ∃ D : ℝ → (E × E) →L[ℝ] (E × E),
        (∀ t ∈ Icc 0 (1 : ℝ), HasFDerivAt (fun c => g.segment c t)
          ((ContinuousLinearMap.fst ℝ E E).comp (D t)) ab) ∧
        ∀ u : E × E,
          let γ := g.path (g.endpointChart.symm ab)
          let Y := toCovariant Γ γ (fun t => D t u)
          IsCovariantJacobi Γ γ Y ∧ (Y 0).1 = u.1 ∧ (Y 1).1 = u.2 ∧
            ∀ Z, IsCovariantJacobi Γ γ Z →
              (Z 0).1 = u.1 → (Z 1).1 = u.2 → EqOn Z Y (Icc 0 1) := by
  obtain ⟨U, hUo, hU₀, hUseg, hU⟩ := endpoint_variation g (christoffel_spray_contDiffAt hΓ)
  have hdiff := (hΓ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by simp)
  obtain ⟨V, hV, hVo, hV₀⟩ := eventually_nhds_iff.mp (hdiff.and hsym)
  have hstay := g.stays_near V (hVo.mem_nhds hV₀)
  have hc : ContinuousAt g.endpointChart.symm (p, p) := g.endpointChart.continuousAt_symm g.endpointChart_base_mem
  have hzero : g.endpointChart.symm (p, p) = (p, 0) := by
    have hh := g.endpointChart.left_inv g.endpointChart_rest_mem
    rw [g.endpointChart_apply, g.endpoint_at_rest] at hh
    exact hh
  have hpath : ∀ᶠ ab : E × E in 𝓝 (p, p), ∀ t ∈ Icc 0 (1 : ℝ),
      (g.path (g.endpointChart.symm ab) t).1 ∈ V := by
    have ht := hc.tendsto
    rw [hzero] at ht
    exact ht.eventually hstay
  filter_upwards [hUo.mem_nhds hU₀, hpath] with ab hab hpath
  obtain ⟨D, hD, hsol⟩ := hU ab hab
  have hseg := hUseg hab
  let γ := g.path (g.endpointChart.symm ab)
  have hdiff' (t : ℝ) (ht : t ∈ Icc 0 1) : DifferentiableAt ℝ Γ (γ t).1 :=
    ((hV (γ t).1 (hpath t ht)).1).differentiableAt (by norm_num)
  have hsym' (t : ℝ) (ht : t ∈ Icc 0 1) : ∀ᶠ x in 𝓝 (γ t).1, ∀ a b, Γ x a b = Γ x b a :=
    Filter.eventually_of_mem (hVo.mem_nhds (hpath t ht)) fun x hx => (hV x hx).2
  have hiff := phaseJacobi_iff_covariant g hseg.1.2 hdiff' hsym'
  refine ⟨hseg, D, ?_, ?_⟩
  · intro t ht
    exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp ab (hD t ht)
  · intro u
    obtain ⟨hJac, h0, h1, huniq⟩ := hsol u
    refine ⟨(hiff _).mp hJac, h0, h1, ?_⟩
    intro Z hZ hZ0 hZ1
    have hOrd : IsPhaseJacobi g (g.endpointChart.symm ab) (toOrdinary Γ γ Z) := by
      apply (hiff _).mpr
      rw [toCovariant_toOrdinary]
      exact hZ
    have heq := huniq _ hOrd hZ0 hZ1
    intro t ht
    have h := congrArg (fun y : E × E => (y.1, y.2 + Γ (γ t).1 (γ t).2 y.1)) (heq ht)
    simpa [toOrdinary, toCovariant] using h

end KKM.CovariantJacobi

#print axioms KKM.CovariantJacobi.phaseJacobi_iff_covariant
#print axioms KKM.CovariantJacobi.endpoint_covariant_jacobi
