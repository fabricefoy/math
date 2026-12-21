import KerrGlobalPathMetric

open Set
open scoped Matrix Topology
open KKM.Kerr KKM.KerrQuotient

namespace KKM.KerrBolt

def pairProjection (second : Bool) : X →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := if second then ![z 2,z 3] else ![z 0,z 1]
  map_add' x y := by
    cases second <;> funext j <;> fin_cases j <;>
      simp [Matrix.cons_val_zero,Matrix.cons_val_one]
  map_smul' r x := by
    cases second <;> funext j <;> fin_cases j <;>
      simp [Matrix.cons_val_zero,Matrix.cons_val_one]

theorem pairProjection_surjective (second : Bool) : Function.Surjective (pairProjection second) := by
  intro y
  cases second
  · refine ⟨![y 0,y 1,0,0],?_⟩
    funext j
    fin_cases j <;> rfl
  · refine ⟨![0,0,y 0,y 1],?_⟩
    funext j
    fin_cases j <;> rfl

noncomputable def pairStratum (second : Bool) : Submodule ℝ KerrE :=
  LinearMap.ker ((pairProjection second).comp contactCoordinates.symm.toLinearEquiv.toLinearMap)

theorem pairStratum_codim (second : Bool) :
    Module.finrank ℝ (pairStratum second) + 2 = Module.finrank ℝ KerrE := by
  let L := (pairProjection second).comp contactCoordinates.symm.toLinearEquiv.toLinearMap
  have h := L.finrank_range_add_finrank_ker
  have hs : Function.Surjective L := (pairProjection_surjective second).comp contactCoordinates.symm.surjective
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_fin_fun] at h
  simpa only [pairStratum,add_comm] using h

private theorem disk_nonzero_iff (p : AngularSphere) :
    (p.val.1.re,p.val.1.im) ≠ (0,0) ↔ p.val.2 ∈ Ioo (-1 : ℝ) 1 := by
  have h := p.property
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  have hf : (p.val.1.re,p.val.1.im) = (0,0) ↔ p.val.1.re = 0 ∧ p.val.1.im = 0 := by simp
  rw [ne_eq,hf]
  constructor
  · intro hp
    have hs : 0 < p.val.1.re^2+p.val.1.im^2 := by
      rcases not_and_or.mp hp with h₁|h₂
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    exact ⟨by nlinarith [sq_nonneg (p.val.2+1)],by nlinarith [sq_nonneg (p.val.2-1)]⟩
  · rintro ⟨hl,hr⟩ ⟨h₁,h₂⟩
    rw [h₁,h₂] at h
    have hn := mul_neg_of_pos_of_neg (show 0 < p.val.2+1 by linarith) (show p.val.2-1 < 0 by linarith)
    nlinarith

private theorem middle_height (p : AngularSphere) (θ : ℝ)
    (hp : p ∈ (sphereMiddleChart θ).source) : p.val.2 ∈ Ioo (-1 : ℝ) 1 := by
  have hh := (sphereMiddleChart θ).map_source hp
  have hh' : p.val.2 * p.val.2 < 1 := hh.1
  exact ⟨by nlinarith [sq_nonneg (p.val.2+1)],by nlinarith [sq_nonneg (p.val.2-1)]⟩

theorem regularImage_on_chart (i : AngularIndex) {z : KerrE} (hz : z ∈ (euclideanChart i).target) :
    (euclideanChart i).symm z ∈ regularImage ↔
      z ∉ pairStratum false ∧ (∀ e : PoleSign, i = .inl e → z ∉ pairStratum true) := by
  let p := (euclideanChart i).symm z
  have hsrc : p ∈ (euclideanChart i).source := (euclideanChart i).map_target hz
  have hp : modelLinear (productChart i p) = contactCoordinates.symm z := by
    apply contactCoordinates.injective
    change euclideanChart i p = contactCoordinates (contactCoordinates.symm z)
    rw [contactCoordinates.apply_symm_apply,(euclideanChart i).right_inv hz]
  have hn0 : z ∉ pairStratum false ↔ p.1 ≠ 0 := by
    change pairProjection false (contactCoordinates.symm z) ≠ 0 ↔ p.1 ≠ 0
    rw [← hp]
    change ![p.1.re,p.1.im] ≠ 0 ↔ p.1 ≠ 0
    constructor
    · intro hn he
      apply hn
      ext k
      fin_cases k <;> simp [he]
    · intro hn he
      apply hn
      apply Complex.ext
      · exact congrFun he 0
      · exact congrFun he 1
  rw [hn0]
  cases i with
  | inl e =>
    have hn1 : z ∉ pairStratum true ↔ p.2.val.2 ∈ Ioo (-1 : ℝ) 1 := by
      change pairProjection true (contactCoordinates.symm z) ≠ 0 ↔ _
      rw [← hp]
      change ![p.2.val.1.re,p.2.val.1.im] ≠ 0 ↔ _
      rw [← disk_nonzero_iff]
      constructor
      · intro hn he
        apply hn
        ext k
        fin_cases k
        · exact congrArg Prod.fst he
        · exact congrArg Prod.snd he
      · intro hn he
        exact hn (Prod.ext (congrFun he 0) (congrFun he 1))
    exact and_congr_right (fun _ => ⟨fun hp' d hd => hn1.mpr hp',
      fun hd => hn1.mp (hd e rfl)⟩)
  | inr θ =>
    have hm : p.2 ∈ (sphereMiddleChart θ).source := hsrc.1.1.2
    exact and_congr_right (fun _ => ⟨fun _ e he => Sum.noConfusion he,
      fun _ => middle_height p.2 θ hm⟩)

theorem atlas_strata (j : AngularIndex) (x : KerrE) (hx : x ∈ (euclideanChart j).target) :
    ∃ (W : Fin 2 → Submodule ℝ KerrE) (I : Set (Fin 2)) (U : Set KerrE), U ∈ 𝓝 x ∧
      (∀ k ∈ I, Module.finrank ℝ (W k) + 2 ≤ Module.finrank ℝ KerrE) ∧
      ∀ z ∈ U, (euclideanChart j).symm z ∈ range regularInclusion ↔ ∀ k ∈ I, z ∉ W k := by
  let W : Fin 2 → Submodule ℝ KerrE := ![pairStratum false,pairStratum true]
  let I : Set (Fin 2) := match j with | .inl _ => univ | .inr _ => {0}
  refine ⟨W,I,_,(euclideanChart j).open_target.mem_nhds hx,fun k _ => ?_,?_⟩
  · fin_cases k
    · exact (pairStratum_codim false).le
    · exact (pairStratum_codim true).le
  · intro z hz
    have hr : range regularInclusion = regularImage := by
      ext p
      exact ⟨fun ⟨r,hr⟩ => hr ▸ (regularImageHomeomorph r).property, fun hp =>
        ⟨regularImageHomeomorph.symm ⟨p,hp⟩,
          congrArg Subtype.val (regularImageHomeomorph.apply_symm_apply ⟨p,hp⟩)⟩⟩
    rw [hr,regularImage_on_chart j hz]
    cases j with
    | inl e =>
      constructor
      · rintro ⟨h₀,h₁⟩ k _
        fin_cases k
        · exact h₀
        · exact h₁ e rfl
      · exact fun h => ⟨h 0 (mem_univ _),fun _ _ => h 1 (mem_univ _)⟩
    | inr θ =>
      have hI : I = {0} := rfl
      rw [hI]
      exact ⟨fun h k hk => (mem_singleton_iff.mp hk).symm ▸ h.1,
        fun h => ⟨h 0 rfl,fun _ he => Sum.noConfusion he⟩⟩

#print axioms atlas_strata

end KKM.KerrBolt
