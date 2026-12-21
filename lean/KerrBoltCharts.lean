import KerrBoltPatch

open KKM KKM.Kerr KKM.KerrQuotient KKM.CoordinateMetricJet
open Set Filter
open scoped Topology

namespace KKM.KerrBolt

theorem boltRead_blPoint (ρ τ x ψ : ℝ) (hρ : 0 ≤ ρ) :
    boltRead (project period (2*Real.pi) twist (blPoint ρ τ x ψ)) =
      ((ρ*Real.cos τ,ρ*Real.sin τ),(x,(ψ : AddCircle (2*Real.pi)))) := by
  have hr : rate*(τ/rate) = τ := mul_div_cancel₀ _ rate_pos.ne'
  have hp : ψ - twist*(τ/rate) + twist*(τ/rate) = ψ := by ring
  rw [boltRead_project]
  simp [boltReadRaw, blPoint, hr, hp, Real.sqrt_sq hρ,
    Matrix.cons_val_two, Matrix.cons_val_three]

theorem boltRead_blPoint_patch (c ρ τ x ψ : ℝ) (hρ : 0 ≤ ρ) :
    boltRead (project period (2*Real.pi) twist (blPoint ρ τ x ψ)) =
      cartPatch c (polarPoint ρ (Real.cos τ) (Real.sin τ) x ψ) := by
  rw [boltRead_blPoint _ _ _ _ hρ, cartPatch_apply]
  rfl

/-- Changes between spectator-angle lifts are translations in the fourth
coordinate. Thus their germs have identity derivative and are smooth. -/
theorem cartPatch_transition_germ (c d : ℝ) (p q : X)
    (hq : q ∈ (cartPatch d).source) (h : cartPatch c p = cartPatch d q) :
    (fun v => (cartPatch d).symm (cartPatch c v)) =ᶠ[𝓝 p]
      (fun v => v + (q 3-p 3) • axis (3 : Fin 4)) := by
  have hh := h
  rw [cartPatch_apply, cartPatch_apply, Prod.mk.injEq, Prod.mk.injEq,
    Prod.mk.injEq] at hh
  have hshift : (((q 3-p 3 : ℝ)) : AddCircle (2*Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, ← hh.2.2, sub_self]
  let T : X → X := fun v => v + (q 3-p 3) • axis (3 : Fin 4)
  have hT : T p = q := by
    funext i
    fin_cases i <;> simp [T, axis]
    · exact hh.1.1
    · exact hh.1.2
    · exact hh.2.1
  have hc : Continuous T := by dsimp [T]; fun_prop
  have he : ∀ᶠ v : X in 𝓝 p, T v ∈ (cartPatch d).source :=
    hc.continuousAt.eventually ((cartPatch d).open_source.mem_nhds (hT ▸ hq))
  have hmap (v : X) : cartPatch d (T v) = cartPatch c v := by
    rw [cartPatch_apply, cartPatch_apply]
    have ht0 : T v 0 = v 0 := by simp [T, axis]
    have ht1 : T v 1 = v 1 := by simp [T, axis]
    have ht2 : T v 2 = v 2 := by simp [T, axis]
    have ht3 : T v 3 = v 3 + (q 3-p 3) := by simp [T, axis]
    simp only [ht0,ht1,ht2,ht3,AddCircle.coe_add,hshift,add_zero]
  filter_upwards [he] with v hv
  change (cartPatch d).symm (cartPatch c v) = T v
  rw [← hmap]
  exact (cartPatch d).left_inv hv

#print axioms boltRead_blPoint
#print axioms boltRead_blPoint_patch
#print axioms cartPatch_transition_germ

end KKM.KerrBolt
