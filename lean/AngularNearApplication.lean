import SimultaneousContactPersistence
import SprayContentSlopeBounds

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.SignedWindowApplication
open KKM.SprayContentSlopeBounds KKM.StrongContactPersistence KKM.SimultaneousContactPersistence

namespace KKM.AngularNearApplication
noncomputable section

theorem slope_jet {θ g : ℝ → ℝ} {σ : ℝ} (hs : σ^2 = 1)
    (hθ : ∀ t, HasDerivAt θ (σ/(1+t^2)) t) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    jet (slopeValue θ g) t = (slopeValue θ g t, slopeFirst θ g (deriv g) σ t,
      slopeSecond θ g (deriv g) (deriv (deriv g)) σ t) := by
  have hg₁ := (contDiff_infty_iff_deriv.mp hg).2
  obtain ⟨h₁,h₂⟩ := slope_derivatives hs hθ
    (fun x => ((hg.differentiable (by simp)) x).hasDerivAt)
    (fun x => ((hg₁.differentiable (by simp)) x).hasDerivAt)
  have he : deriv (slopeValue θ g) = slopeFirst θ g (deriv g) σ :=
    funext fun x => (h₁ x).deriv
  have he' : deriv (slopeFirst θ g (deriv g) σ) =
      slopeSecond θ g (deriv g) (deriv (deriv g)) σ :=
    funext fun x => (h₂ x).deriv
  simp only [jet,he,he']

/-- Uniform error in angular derivatives through order two controls the
ordinary two-jet on a fixed slope interval. -/
theorem slope_jet_bound {θ g g' : ℝ → ℝ} {σ M η t : ℝ}
    (hs : σ^2 = 1) (hθ : ∀ x, HasDerivAt θ (σ/(1+x^2)) x)
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (hM : 0 ≤ M) (hη : 0 ≤ η)
    (h : ∀ x, |g' x-g x| ≤ η ∧ |deriv g' x-deriv g x| ≤ η ∧
      |deriv (deriv g') x-deriv (deriv g) x| ≤ η)
    (ht : |t| ≤ M) :
    dist (jet (slopeValue θ g') t) (jet (slopeValue θ g) t) ≤ (4+2*M+M^2)*η := by
  let u := fun x => g' x - g x
  let u₁ := fun x => deriv g' x - deriv g x
  let u₂ := fun x => deriv (deriv g') x - deriv (deriv g) x
  have H := slope_bounds (θ := θ) (u := u) (u₁ := u₁) (u₂ := u₂) hs hM hη
    (fun x => (h _).1) (fun x => (h _).2.1) (fun x => (h _).2.2) ht
  rw [slope_jet hs hθ hg', slope_jet hs hθ hg]
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff]
  refine ⟨?_,?_,?_⟩
  · convert H.1 using 1
    unfold slopeValue u
    congr 1
    ring
  · convert H.2.1 using 1
    unfold slopeFirst u u₁
    congr 1
    ring
  · convert H.2.2 using 1
    unfold slopeSecond u u₁ u₂
    congr 1
    ring

def AngularNear (η : ℝ) (g g' : ℝ → ℝ) : Prop :=
  ∀ x, |g' x-g x| ≤ η ∧ |deriv g' x-deriv g x| ≤ η ∧
    |deriv (deriv g') x-deriv (deriv g) x| ≤ η

/-- The two fixed slope charts are controlled by the same angular error. -/
theorem near_of_angular {g : ℝ → ℝ} {M δ : ℝ}
    (hg : ContDiff ℝ ∞ g) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ η > 0, ∀ {g' : ℝ → ℝ}, ContDiff ℝ ∞ g' → AngularNear η g g' →
      Near M δ (slopeValue Real.arctan g)
        (slopeValue (fun x => Real.pi/2-Real.arctan x) g)
        (slopeValue Real.arctan g')
        (slopeValue (fun x => Real.pi/2-Real.arctan x) g') := by
  let C := 4+2*M+M^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ/(2*C),by positivity,?_⟩
  intro g' hg' h t ht
  have ht' := abs_le.mpr ht
  have hη : 0 ≤ δ/(2*C) := by positivity
  have hb : (4+2*M+M^2)*(δ/(2*C)) < δ := by
    change C * (δ/(2*C)) < δ
    have he : C * (δ/(2*C)) = δ/2 := by field_simp; ring
    rw [he]
    linarith
  constructor
  · exact (slope_jet_bound (by norm_num : (1:ℝ)^2 = 1)
      (fun x => by simpa using Real.hasDerivAt_arctan x) hg hg' hM hη h ht').trans_lt hb
  · exact (slope_jet_bound (by norm_num : (-1:ℝ)^2 = 1)
      (fun x => by simpa only [neg_div,one_div] using reciprocal_angle_deriv x)
      hg hg' hM hη h ht').trans_lt hb

#print axioms slope_jet
#print axioms slope_jet_bound
#print axioms near_of_angular
end
end KKM.AngularNearApplication
