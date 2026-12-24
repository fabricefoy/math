import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Local regularity of a continuous foot selected by a scalar critical equation. -/

open Filter Set
open scoped Topology ContDiff

namespace KKM.BowditchFreeFoot

/-- A continuous root branch of a smooth scalar equation is smooth at
a point where the derivative in the root coordinate is nonzero. -/
theorem contDiffAt_foot_of_critical_equation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {F : E × ℝ → ℝ} {p : E} {π : E → ℝ}
    (hπ : ContinuousAt π p) (hF : ContDiffAt ℝ n F (p,π p))
    (hz : ∀ᶠ x in 𝓝 p, F (x,π x) = 0)
    {D : E × ℝ →L[ℝ] ℝ} (hD : HasFDerivAt F D (p,π p)) (hD₀ : D (0,1) ≠ 0) :
    ContDiffAt ℝ n π p := by
  let T (x : E × ℝ) := (x.1,F x)
  let A := (ContinuousLinearEquiv.refl ℝ E).skewProd
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (0,1)) hD₀))
    (D.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have hT : ContDiffAt ℝ n T (p,π p) := contDiffAt_fst.prodMk hF
  have hA : (A : (E × ℝ) →L[ℝ] (E × ℝ)) =
      (ContinuousLinearMap.fst ℝ E ℝ).prod D := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · rfl
    · have he : D x = D (x.1,0)+x.2*D (0,1) := by
        rw [← smul_eq_mul,← map_smul,← map_add]
        congr 1
        ext <;> simp
      simp [A,he,add_comm]
  have hd : HasFDerivAt T (A : (E × ℝ) →L[ℝ] (E × ℝ)) (p,π p) := by
    rw [hA]
    exact (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.prodMk hD
  let inv := hT.toPartialHomeomorph T hd hn
  have hsrc : (p,π p) ∈ inv.source := hT.mem_toPartialHomeomorph_source hd hn
  have hfix : T (p,π p) = (p,0) := by simp [T,hz.self_of_nhds]
  have hi : ContDiffAt ℝ n inv.symm (p,0) := by
    rw [← hfix]
    exact hT.to_localInverse hd hn
  have hlocal : ∀ᶠ x in 𝓝 p, (x,π x) ∈ inv.source :=
    (continuousAt_id.prodMk hπ) (inv.open_source.mem_nhds hsrc)
  have he : (fun x => (inv.symm (x,0)).2) =ᶠ[𝓝 p] π := by
    filter_upwards [hlocal,hz] with x hx h
    have H := inv.left_inv hx
    change inv.symm (T (x,π x)) = (x,π x) at H
    simpa only [T,h] using congrArg Prod.snd H
  have hpair : ContDiffAt ℝ n (fun x : E => (x,(0:ℝ))) p :=
    contDiffAt_id.prodMk contDiffAt_const
  exact (contDiffAt_snd.comp p (hi.comp p hpair)).congr_of_eventuallyEq he.symm

end KKM.BowditchFreeFoot
