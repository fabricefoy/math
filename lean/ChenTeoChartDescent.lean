import Mathlib

open Function Topology
namespace ChenTeo.ChartDescent

noncomputable def descend {X Q V : Type*} [TopologicalSpace X]
    [TopologicalSpace Q] [TopologicalSpace V] {q : X → Q} {p : X → V}
    (hq : IsQuotientMap q) (hp : IsQuotientMap p)
    (hf : ∀ x y, q x = q y ↔ p x = p y) : Q ≃ₜ V := by
  classical
  let f := fun z => p (surjInv hq.surjective z)
  let g := fun z => q (surjInv hp.surjective z)
  have h₁ (x) : f (q x) = p x :=
    (hf _ _).mp (surjInv_eq hq.surjective _)
  have h₂ (x) : g (p x) = q x :=
    (hf _ _).mpr (surjInv_eq hp.surjective _)
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
           continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro z
    obtain ⟨x,rfl⟩ := hq.surjective z
    rw [h₁,h₂]
  · intro z
    obtain ⟨x,rfl⟩ := hp.surjective z
    rw [h₂,h₁]
  · apply hq.continuous_iff.mpr
    simpa only [Function.comp_def,h₁] using hp.continuous
  · apply hp.continuous_iff.mpr
    simpa only [Function.comp_def,h₂] using hq.continuous

theorem descend_apply {X Q V : Type*} [TopologicalSpace X]
    [TopologicalSpace Q] [TopologicalSpace V] {q : X → Q} {p : X → V}
    (hq : IsQuotientMap q) (hp : IsQuotientMap p)
    (hf : ∀ x y, q x = q y ↔ p x = p y) (x : X) :
    descend hq hp hf (q x) = p x := by
  unfold descend
  exact (hf _ _).mp (surjInv_eq hq.surjective _)

theorem saturated_open {X Q V : Type*} [TopologicalSpace X]
    [TopologicalSpace Q] [TopologicalSpace V] {q : X → Q} {p : X → V}
    (hq : IsQuotientMap q) (hp : IsQuotientMap p)
    (hf : ∀ x y, q x = q y ↔ p x = p y) {U : Set Q} (hU : IsOpen U) :
    IsOpen (p '' (q ⁻¹' U)) ∧ p ⁻¹' (p '' (q ⁻¹' U)) = q ⁻¹' U := by
  have he : p ⁻¹' (p '' (q ⁻¹' U)) = q ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      change q x ∈ U
      rw [← (hf y x).mpr he]
      exact hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  have ho : IsOpen (p ⁻¹' (p '' (q ⁻¹' U))) := by
    rw [he]
    exact hq.continuous.isOpen_preimage _ hU
  exact ⟨hp.isOpen_preimage.mp ho,he⟩

#print axioms descend
#print axioms descend_apply
end ChenTeo.ChartDescent
