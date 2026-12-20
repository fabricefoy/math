import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! # Universality and extension to the boundary of a ball -/

namespace KKM.Ball

open Set
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit ball and sphere written in terms of the norm. -/
abbrev UnitBall (E : Type*) [Norm E] := {v : E // ‖v‖ ≤ 1}
abbrev UnitSphere (E : Type*) [Norm E] := {v : E // ‖v‖ = 1}

private def direction (x y : E) : E := ‖x - y‖⁻¹ • (x - y)

private theorem norm_direction {x y : E} (h : x ≠ y) : ‖direction x y‖ = 1 := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

private def rayEnd (x v : E) : E :=
  x + (Real.sqrt (⟪x, v⟫_ℝ ^ 2 + (1 - ‖x‖ ^ 2)) - ⟪x, v⟫_ℝ) • v

private theorem norm_rayEnd {x v : E} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ = 1) :
    ‖rayEnd x v‖ = 1 := by
  let a := ⟪x, v⟫_ℝ
  let r := Real.sqrt (a ^ 2 + (1 - ‖x‖ ^ 2))
  have hs : r ^ 2 = a ^ 2 + (1 - ‖x‖ ^ 2) :=
    Real.sq_sqrt (by nlinarith [norm_nonneg x, sq_nonneg a])
  have h : ‖rayEnd x v‖ ^ 2 = 1 := calc
    ‖rayEnd x v‖ ^ 2 = ‖x‖ ^ 2 + 2 * ((r - a) * a) + (r - a) ^ 2 := by
      change ‖x + (r - a) • v‖ ^ 2 = _
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one,
        sq_abs]
    _ = 1 := by nlinarith only [hs]
  nlinarith [norm_nonneg (rayEnd x v)]

private theorem rayEnd_direction_of_norm_eq_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) :
    rayEnd x (direction x y) = x := by
  have hn : 0 ≤ ⟪x, direction x y⟫_ℝ := by
    rw [direction, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hx]
    have hxy := real_inner_le_norm x y
    rw [hx, one_mul] at hxy
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (by linarith)
  simp [rayEnd, hx, Real.sqrt_sq hn]

variable {X : Type*} [TopologicalSpace X]

/-- A sphere-valued map on the domain that agrees on the boundary preimage. -/
def HasBoundaryExtension (f : X → UnitBall E) : Prop :=
  ∃ r : X → UnitSphere E, Continuous r ∧ ∀ x, ‖(f x : E)‖ = 1 → (r x : E) = f x

/-- Universality means every continuous competitor has a coincidence. -/
def IsUniversal {Y : Type*} [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ g : X → Y, Continuous g → ∃ x, f x = g x

theorem isUniversal_iff_comp_homeomorph {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (f : X → Y) : IsUniversal f ↔ IsUniversal (e ∘ f) := by
  constructor
  · intro hu g hg
    obtain ⟨x, hx⟩ := hu (e.symm ∘ g) (e.symm.continuous.comp hg)
    exact ⟨x, by simpa using congrArg e hx⟩
  · intro hu g hg
    obtain ⟨x, hx⟩ := hu (e ∘ g) (e.continuous.comp hg)
    exact ⟨x, e.injective hx⟩

/-- Universality is equivalent to failure of extension of the boundary restriction.
A coincidence-free competitor supplies the direction in which to prolong each ray. -/
theorem isUniversal_iff_no_boundaryExtension {f : X → UnitBall E} (hf : Continuous f) :
    IsUniversal f ↔ ¬ HasBoundaryExtension f := by
  constructor
  · rintro hu ⟨r, hr, hboundary⟩
    let g (x : X) : UnitBall E := ⟨-(r x : E), by simp [(r x).property]⟩
    have hg : Continuous g := (continuous_subtype_val.comp hr).neg.subtype_mk _
    obtain ⟨x, hx⟩ := hu g hg
    have heq : (f x : E) = -(r x : E) := congrArg Subtype.val hx
    have hnorm : ‖(f x : E)‖ = 1 := by rw [heq, norm_neg]; exact (r x).property
    have hz : (f x : E) = 0 := by
      have hsum : (f x : E) + (f x : E) = 0 := by
        calc
          (f x : E) + (f x : E) = -(r x : E) + (r x : E) :=
            congrArg₂ (· + ·) heq (hboundary x hnorm).symm
          _ = 0 := neg_add_cancel _
      have htwo : (2 : ℝ) • (f x : E) = 0 := by simpa only [two_smul] using hsum
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    simp [hz] at hnorm
  · intro h
    by_contra hn
    unfold IsUniversal at hn
    push_neg at hn
    obtain ⟨g, hg, hne⟩ := hn
    have hne' (x : X) : (f x : E) ≠ (g x : E) := fun heq => hne x (Subtype.ext heq)
    let v (x : X) := direction (f x : E) (g x : E)
    have hv : Continuous v := by
      have hd := (continuous_subtype_val.comp hf).sub (continuous_subtype_val.comp hg)
      exact (hd.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne' x)))).smul hd
    let r (x : X) : UnitSphere E :=
      ⟨rayEnd (f x : E) (v x), norm_rayEnd (f x).property (norm_direction (hne' x))⟩
    have hcont : Continuous fun x => rayEnd (f x : E) (v x) := by
      unfold rayEnd
      have hfv : Continuous fun x => (f x : E) := continuous_subtype_val.comp hf
      have hi : Continuous fun x => ⟪(f x : E), v x⟫_ℝ := hfv.inner hv
      fun_prop
    exact h ⟨r, hcont.subtype_mk _, fun x hx =>
      rayEnd_direction_of_norm_eq_one hx (g x).property⟩

/-- The restriction to the frontier preimage extends continuously into the frontier. -/
def HasFrontierExtension {s : Set E} (f : X → s) : Prop :=
  ∃ r : X → frontier s, Continuous r ∧
    ∀ x, (f x : E) ∈ frontier s → (r x : E) = f x

/-- The boundary extension test also holds for closed convex bodies. -/
theorem isUniversal_iff_no_frontierExtension {s : Set E}
    (hc : Convex ℝ s) (hclosed : IsClosed s) (hbounded : Bornology.IsBounded s)
    (hne : (interior s).Nonempty) {f : X → s} (hf : Continuous f) :
    IsUniversal f ↔ ¬ HasFrontierExtension f := by
  obtain ⟨e, _, hball, hfront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hbounded
  rw [hclosed.closure_eq] at hball
  have hB : e '' s = {x : E | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using hball
  have hS : e '' frontier s = {x : E | ‖x‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using hfront
  let eB : s ≃ₜ UnitBall E := (e.image s).trans (Homeomorph.setCongr hB)
  let eS : frontier s ≃ₜ UnitSphere E :=
    (e.image (frontier s)).trans (Homeomorph.setCongr hS)
  have heS (z : frontier s) : (eS z : E) = e z := rfl
  have hmem (z : E) : z ∈ frontier s ↔ ‖e z‖ = 1 := by
    change z ∈ frontier s ↔ e z ∈ {x : E | ‖x‖ = 1}
    rw [← hS]
    exact e.injective.mem_set_image.symm
  have hext : HasFrontierExtension f ↔ HasBoundaryExtension (eB ∘ f) := by
    constructor
    · rintro ⟨r, hr, he⟩
      exact ⟨eS ∘ r, eS.continuous.comp hr, fun x hx =>
        congrArg e (he x ((hmem (f x)).2 hx))⟩
    · rintro ⟨r, hr, he⟩
      refine ⟨eS.symm ∘ r, eS.symm.continuous.comp hr, ?_⟩
      intro x hx
      apply e.injective
      change e (eS.symm (r x) : E) = e (f x)
      rw [← heS, eS.apply_symm_apply]
      exact he x ((hmem (f x)).1 hx)
  rw [isUniversal_iff_comp_homeomorph eB f, isUniversal_iff_no_boundaryExtension
    (eB.continuous.comp hf), ← hext]

#print axioms isUniversal_iff_no_boundaryExtension
#print axioms isUniversal_iff_no_frontierExtension

end

end KKM.Ball
