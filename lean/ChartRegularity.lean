import HarmonicCoordinateChart

open Set Filter KKM.CoordinateMetricJet
open scoped Topology
namespace KKM.HarmonicCoordinateChart

variable {I : Type} [Fintype I]
local notation "E" => Coords I
local notation "B" => ((Coords I) →L[ℝ] (Coords I) →L[ℝ] (Coords I))

set_option maxHeartbeats 2000000 in
private theorem post_smooth {s : Set E} {n : WithTop ℕ∞}
    {J : E → E →L[ℝ] E} {A : E → B}
    (hJ : ContDiffOn ℝ n J s) (hA : ContDiffOn ℝ n A s) :
    ContDiffOn ℝ n (fun x => postB (J x) (A x)) s := by
  exact (((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hJ).clm_comp hA)

set_option maxHeartbeats 2000000 in
private theorem pull_smooth {s : Set E} {n : WithTop ℕ∞}
    {J : E → E →L[ℝ] E} {A : E → B}
    (hJ : ContDiffOn ℝ n J s) (hA : ContDiffOn ℝ n A s) :
    ContDiffOn ℝ n (fun x => pullB (J x) (A x)) s := by
  let L := (ContinuousLinearMap.compL ℝ E E E).flip
  have hL₀ : ContDiff ℝ n (fun T : E →L[ℝ] E => L T) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := (E →L[ℝ] E))
      (F := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E) L
  have hL := hL₀.comp_contDiffOn hJ
  have hLB : ContDiffOn ℝ n (fun x => (L (J x)).comp (A x)) s := hL.clm_comp hA
  exact hLB.clm_comp hJ

/-- Bootstrap on the fixed open domain using the connection transformation law. -/
theorem connection_bootstrap {U V : Set E} (hV : IsOpen V)
    {Γ Γ' : E → B} (hΓ : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) Γ U) (hΓ' : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) Γ' V)
    {q : E → E} (hq : ContDiffOn ℝ 2 q V) (hm : MapsTo q V U)
    (hlaw : ∀ x ∈ V, fderiv ℝ (fderiv ℝ q) x =
      postB (fderiv ℝ q x) (Γ' x) - pullB (fderiv ℝ q x) (Γ (q x))) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) q V := by
  apply contDiffOn_infty.mpr
  have step (n : ℕ) (hn : ContDiffOn ℝ (n + 2 : ℕ) q V) :
      ContDiffOn ℝ (n + 3 : ℕ) q V := by
    have hd : ContDiffOn ℝ (n + 1 : ℕ) (fderiv ℝ q) V :=
      hn.fderiv_of_isOpen hV (by exact_mod_cast (show n + 1 + 1 ≤ n + 2 by omega))
    have hle : (↑(n+1) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by
      exact_mod_cast (show (↑(n+1) : ℕ∞) ≤ ⊤ from le_top)
    have hc : ContDiffOn ℝ (n + 1 : ℕ) (fun x => Γ (q x)) V :=
      (hΓ.of_le hle).comp
        (hn.of_le (by exact_mod_cast (show n+1 ≤ n+2 by omega))) hm
    have hc' : ContDiffOn ℝ (n + 1 : ℕ) Γ' V :=
      hΓ'.of_le hle
    have hh : ContDiffOn ℝ (n + 1 : ℕ) (fderiv ℝ (fderiv ℝ q)) V :=
      ((post_smooth hd hc').sub (pull_smooth hd hc)).congr (fun x hx => (hlaw x hx))
    have hd' : ContDiffOn ℝ (n + 2 : ℕ) (fderiv ℝ q) V := by
      rw [show (↑(n+2) : WithTop ℕ∞) = ↑(n+1) + 1 by exact_mod_cast (show n+2 = (n+1)+1 by omega),
        contDiffOn_succ_iff_fderiv_of_isOpen hV]
      exact ⟨hd.differentiableOn (by exact_mod_cast (show 1 ≤ n+1 by omega)),
        by simp, hh⟩
    rw [show (↑(n+3) : WithTop ℕ∞) = ↑(n+2) + 1 by exact_mod_cast (show n+3 = (n+2)+1 by omega),
      contDiffOn_succ_iff_fderiv_of_isOpen hV]
    exact ⟨hn.differentiableOn (by exact_mod_cast (show 1 ≤ n+2 by omega)), by simp, hd'⟩
  intro n
  have hall : ∀ k : ℕ, ContDiffOn ℝ (k + 2 : ℕ) q V := by
    intro k
    induction k with
    | zero => simpa using hq
    | succ k ih => simpa [Nat.succ_eq_add_one, Nat.add_assoc] using step k ih
  exact (hall n).of_le (by exact_mod_cast (show n ≤ n+2 by omega))

/-- The bootstrapped chart has a smooth inverse germ at any nonsingular point. -/
theorem smooth_inverse_germ {V : Set E} (hV : IsOpen V) {q : E → E}
    (hq : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) q V) {x : E} (hx : x ∈ V)
    (J : E ≃L[ℝ] E) (hJ : HasFDerivAt q (J : E →L[ℝ] E) x) :
    ∃ ψ : E → E, ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ (q x) ∧ ψ (q x) = x ∧
      (∀ᶠ y in 𝓝 x, ψ (q y) = y) ∧ (∀ᶠ z in 𝓝 (q x), q (ψ z) = z) := by
  have hc := hq.contDiffAt (hV.mem_nhds hx)
  let ψ := hc.localInverse hJ (by simp)
  have hs : HasStrictFDerivAt q (J : E →L[ℝ] E) x := by
    simpa only [hJ.fderiv] using hc.hasStrictFDerivAt (by simp)
  exact ⟨ψ, hc.to_localInverse hJ (by simp), hc.localInverse_apply_image hJ (by simp),
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩

end KKM.HarmonicCoordinateChart
