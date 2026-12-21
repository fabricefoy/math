import KerrBoltStationaryHandoff

open KKM KKM.Kerr
open Set

namespace KKM.KerrBolt

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Linear Cartesian ordering of the local coordinates. -/
noncomputable def cartSplit : X ≃ₜ (ℝ × ℝ) × (ℝ × ℝ) where
  toFun p := ((p 0,p 1),(p 2,p 3))
  invFun p := ![p.1.1,p.1.2,p.2.1,p.2.2]
  left_inv p := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨u,v⟩,x,ψ⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

/-- Each unwrapped interval gives a genuine topological chart for the
co-rotating spectator circle, even over the bolt. -/
noncomputable def cartPatch (c : ℝ) : PartialHomeomorph X BoltCoordinates :=
  cartSplit.toPartialHomeomorph.trans
    ((PartialHomeomorph.refl (ℝ × ℝ)).prod
      ((PartialHomeomorph.refl ℝ).prod (AddCircle.partialHomeomorphCoe (2*Real.pi) c)))

theorem cartPatch_apply (c : ℝ) (p : X) :
    cartPatch c p = ((p 0,p 1),(p 2,(p 3 : AddCircle (2*Real.pi)))) := rfl

theorem cartPatch_source (c : ℝ) :
    (cartPatch c).source = {p : X | p 3 ∈ Ioo c (c+2*Real.pi)} := by
  ext p
  simp [cartPatch, PartialHomeomorph.trans_source, PartialHomeomorph.prod_source,
    AddCircle.partialHomeomorphCoe_source, cartSplit]

theorem cartPatch_covers (p : X) : ∃ c, p ∈ (cartPatch c).source := by
  refine ⟨p 3-Real.pi, ?_⟩
  rw [cartPatch_source]
  change p 3 ∈ Ioo (p 3-Real.pi) (p 3-Real.pi+2*Real.pi)
  constructor <;> linarith [Real.pi_pos]

theorem cartPair_depends (p q m n : X)
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    cartPair p m n = cartPair q m n := by
  simp only [cartPair, radiusSq, band, h0,h1,h2]

/-- The analytic metric coefficients agree on every overlap of angular
lifts, with the Cartesian frame unchanged by a period translation. -/
theorem cartPatch_metric_lifts (c d : ℝ) (p q m n : X)
    (h : cartPatch c p = cartPatch d q) : cartPair p m n = cartPair q m n := by
  rw [cartPatch_apply, cartPatch_apply, Prod.mk.injEq, Prod.mk.injEq,
    Prod.mk.injEq] at h
  exact cartPair_depends p q m n h.1.1 h.1.2 h.2.1

#print axioms cartPatch_source
#print axioms cartPatch_covers
#print axioms cartPatch_metric_lifts

end KKM.KerrBolt
