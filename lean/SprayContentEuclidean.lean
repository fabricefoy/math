import SprayContentTransport
import ShortGeodesicChange
import AffineHullTrapping

open Filter Set
open scoped Topology ContDiff

namespace KKM.SprayContentEuclidean

open ShortGeodesicChart SprayProjectiveReparametrization
open AffineProjectiveRigidity CovariantJacobi
open HullInterpolation AffineHullTrapping ShortHullTrapping

noncomputable section

abbrev V (n : ℕ) := Fin (n+3) → ℝ
abbrev T (n : ℕ) := EuclideanSpace ℝ (Fin (n+3))
abbrev e (n : ℕ) : V n ≃L[ℝ] T n := (EuclideanSpace.equiv _ ℝ).symm

private def conjugation (n : ℕ) :
    (V n →L[ℝ] V n) →L[ℝ] (T n →L[ℝ] T n) :=
  (ContinuousLinearMap.compL ℝ (T n) (V n) (T n) (e n).toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (T n) (V n) (V n)).flip (e n).symm.toContinuousLinearMap)

private def conjugation₂ (n : ℕ) :
    (V n →L[ℝ] V n →L[ℝ] V n) →L[ℝ] (T n →L[ℝ] T n →L[ℝ] T n) :=
  (ContinuousLinearMap.compL ℝ (T n) (V n →L[ℝ] V n) (T n →L[ℝ] T n) (conjugation n)).comp
    ((ContinuousLinearMap.compL ℝ (T n) (V n) (V n →L[ℝ] V n)).flip
      (e n).symm.toContinuousLinearMap)

def euclideanSymbols {n : ℕ} (Γ : Symbols (V n)) : Symbols (T n) :=
  fun x => conjugation₂ n (Γ ((e n).symm x))

theorem euclideanSymbols_apply {n : ℕ} (Γ : Symbols (V n)) (x u v : T n) :
    euclideanSymbols Γ x u v = e n (Γ ((e n).symm x) ((e n).symm u) ((e n).symm v)) := rfl

theorem euclideanSymbols_smooth {n : ℕ} {Γ : Symbols (V n)} {x : V n}
    (h : ContDiffAt ℝ ∞ Γ x) : ContDiffAt ℝ ∞ (euclideanSymbols Γ) (e n x) := by
  have h' : ContDiffAt ℝ ∞ Γ ((e n).symm (e n x)) := by simpa using h
  have hc : ContDiff ℝ ∞ (conjugation₂ n) :=
    @ContinuousLinearMap.contDiff ℝ _ (V n →L[ℝ] V n →L[ℝ] V n) _ _
      (T n →L[ℝ] T n →L[ℝ] T n) _ _ ∞ (conjugation₂ n)
  exact hc.contDiffAt.comp (e n x) (h'.comp (e n x) (e n).symm.contDiff.contDiffAt)

theorem affine_transport {n : ℕ} {Γ : Symbols (V n)} {p : V n}
    (g : ShortExponential (christoffelAcceleration Γ) p) :
    ∃ g' : ShortExponential (christoffelAcceleration (euclideanSymbols Γ)) (e n p),
      ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
        (e n).prod (e n) ab ∈ g'.segmentDomain ∧
          ∀ t, g'.segment ((e n).prod (e n) ab) t = e n (g.segment ab t) := by
  have hA (x v : V n) : e n (christoffelAcceleration Γ (x,v)) =
      christoffelAcceleration (euclideanSymbols Γ) (e n x,e n v) := by
    simp [christoffelAcceleration,euclideanSymbols_apply,map_neg]
  obtain ⟨g',hPath⟩ := g.exists_linear_change_at (e n) rfl (Eventually.of_forall hA)
  exact ⟨g',g.eventually_segment_linear_change_at (e n) g' rfl hPath⟩

/-- Transfer vanishing second-stage content through the linear coordinate
change, restricting to a common trapping neighborhood. -/
theorem affine_zero_in_euclidean_coordinates {n : ℕ} {Γ : Symbols (V n)} {p : V n}
    (g : ShortExponential (christoffelAcceleration Γ) p)
    (g' : ShortExponential (christoffelAcceleration (euclideanSymbols Γ)) (e n p))
    (hΓ : ContDiffAt ℝ 1 Γ p)
    (h : ∀ᶠ ab in 𝓝 (p,p), ab ∈ g.segmentDomain ∧
      (e n).prod (e n) ab ∈ g'.segmentDomain ∧
        ∀ t, g'.segment ((e n).prod (e n) ab) t = e n (g.segment ab t))
    (hc : ∀ᶠ ab : V n × V n in 𝓝 (p,p),
      SprayContent3.content (shortStage g ({p,ab.1,ab.2} : Set (V n)) 2) = 0) :
    ∀ᶠ ab : T n × T n in 𝓝 (e n p,e n p),
      SprayContent3.content (shortStage g' ({e n p,ab.1,ab.2} : Set (T n)) 2) = 0 := by
  obtain ⟨N₁,hN₁,N₂,hN₂,hN⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hTrap⟩ := exists_common_trapping_balls (e n) g g hΓ (inter_mem hN₁ hN₂)
  obtain ⟨hB,hSub,_,hStay,_⟩ := hTrap r hr le_rfl
  let B := ShortHullTrapping.coordinateBall (e n) p r
  have h₀ : ∀ᶠ ab : V n × V n in 𝓝 (p,p),
      SprayContent3.content (shortStage g' ({e n p,e n ab.1,e n ab.2} : Set (T n)) 2) = 0 := by
    filter_upwards [hc,show B ×ˢ B ∈ 𝓝 (p,p) from prod_mem_nhds hB hB] with ab hC hb
    let G : Set (V n) := {p,ab.1,ab.2}
    have hG : G ⊆ B := by
      intro x hx
      simp only [G,mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · exact mem_of_mem_nhds hB
      · exact hb.1
      · exact hb.2
    have hStage := SprayContent3.shortStage_image_on (e n) hG
      (g := g) (g' := g') (by
        intro x hx y hy
        have H := hN (show (x,y) ∈ N₁ ×ˢ N₂ from ⟨(hSub hx).1,(hSub hy).2⟩)
        obtain ⟨hdom,_,H'⟩ := hStay (x,y) hx hy
        exact ⟨H.1,H.2.1,fun t ht => ⟨(H' t ht).1,(H.2.2 t).symm⟩⟩) 2
    have hK : 0 < ‖(e n).toContinuousLinearMap‖₊ + 1 := by positivity
    have hl : LipschitzOnWith (‖(e n).toContinuousLinearMap‖₊ + 1) (e n)
        (shortStage g G 2) :=
      (((e n).toContinuousLinearMap.lipschitz.weaken (by simp)).lipschitzOnWith)
    have H := SprayContent3.content_image_le hK hl
    change SprayContent3.content (shortStage g G 2) = 0 at hC
    rw [hStage.2, hC, mul_zero] at H
    have he : (e n) '' G = {e n p,e n ab.1,e n ab.2} := by
      simp only [G,image_insert_eq,image_singleton]
    rw [he] at H
    exact le_antisymm H bot_le
  have he : Tendsto ((e n).symm.prod (e n).symm)
      (𝓝 (e n p,e n p)) (𝓝 (p,p)) := by
    have ht := ((e n).symm.prod (e n).symm).continuous.continuousAt
      (x := (e n p,e n p))
    simpa only [ContinuousLinearEquiv.prod_apply,ContinuousLinearEquiv.symm_apply_apply] using ht.tendsto
  simpa only [ContinuousLinearEquiv.prod_apply,ContinuousLinearEquiv.apply_symm_apply] using he.eventually h₀

#print axioms euclideanSymbols_apply
#print axioms euclideanSymbols_smooth
#print axioms affine_transport
#print axioms affine_zero_in_euclidean_coordinates

end
end KKM.SprayContentEuclidean
