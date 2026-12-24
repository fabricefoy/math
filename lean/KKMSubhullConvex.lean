import KKMSubhullAffineFaces
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import KKMSubhullFixedPoint
import KKMSubhullRestriction
import KKMUniformSeparation
import Mathlib.Analysis.Convex.Caratheodory

/-! Classification of nonempty subhulls of finite convex hulls. -/

open Set
open scoped BigOperators Topology unitInterval

namespace KKM.Subhull

noncomputable section

universe u

variable {V D : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

def convexHullIn (U : Set V) (v : D → V) (A : Finset D) : Set U :=
  Subtype.val ⁻¹' convexHull ℝ (v '' (A : Set D))

theorem hullIn_mono (U : Set V) (v : D → V) {A B : Finset D} (h : A ⊆ B) :
    convexHullIn U v A ⊆ convexHullIn U v B :=
  preimage_mono (convexHull_mono (Set.image_subset v h))

theorem hullIn_closed (U : Set V) (v : D → V) (A : Finset D) :
    IsClosed (convexHullIn U v A) :=
  (A.finite_toSet.image v).isClosed_convexHull.preimage continuous_subtype_val

variable (U : Set V) (v : D → V) (hU : convexHull ℝ (Set.range v) ⊆ U)

def baryMap {ι : Type*} [Fintype ι] (j : ι → D) (p : stdSimplex ℝ ι) : U :=
  ⟨barycentric (v ∘ j) p, hU (mem_convexHull_of_exists_fintype p.1 (v ∘ j)
    p.2.1 p.2.2 (fun i => mem_range_self (j i)) rfl)⟩

theorem continuous_baryMap {ι : Type*} [Fintype ι] (j : ι → D) :
    Continuous (baryMap U v hU j) :=
  (continuous_barycentric (v ∘ j)).subtype_mk _

theorem baryMap_face {ι : Type*} [Fintype ι] (j : ι ↪ D) (A : Finset ι) :
    baryMap U v hU j '' Face A = convexHullIn U v (A.map j) := by
  have he : (v ∘ j) '' (A : Set ι) = v '' ((A.map j : Finset D) : Set D) := by
    rw [Finset.coe_map, image_image]
    rfl
  have hb := barycentric_face (v ∘ j) A
  rw [he] at hb
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    change barycentric (v ∘ j) p ∈ convexHull ℝ _
    exact hb ▸ ⟨p,hp,rfl⟩
  · intro hx
    have hv : x.1 ∈ barycentric (v ∘ j) '' Face A := hb.symm ▸ hx
    obtain ⟨p,hp,heq⟩ := hv
    exact ⟨p,hp,Subtype.ext heq⟩

include hU

private theorem ordinary_suff {admissible : Set U → Prop}
    (hSimplex : ∀ {ι : Type u} [Fintype ι] [Nonempty ι],
      ∀ e : stdSimplex ℝ ι → U, Continuous e →
      ∀ G : ι → Set U, (∀ i, admissible (G i)) →
      Covers Face (fun i => e ⁻¹' G i) → ∃ p, ∀ i, e p ∈ G i) :
    Principle (convexHullIn U v) admissible := by
  classical
  intro G hG hc A hA
  letI : Nonempty (↑A : Type _) := hA.to_subtype
  let j : A ↪ D := ⟨Subtype.val,Subtype.val_injective⟩
  let e := baryMap U v hU j
  have he : Covers Face (fun i : A => e ⁻¹' G i.1) := by
    intro B hB p hp
    have hx : e p ∈ convexHullIn U v (B.map j) :=
      (baryMap_face U v hU j B) ▸ ⟨p,hp,rfl⟩
    obtain ⟨d,hd,hgd⟩ := hc (B.map j) hB.map hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
    exact ⟨i,hi,hgd⟩
  obtain ⟨p,hp⟩ := hSimplex e (continuous_baryMap U v hU j) _ (fun i => hG i.1) he
  exact ⟨e p,fun i hi => hp ⟨i,hi⟩⟩

theorem ordinary_convex_principles :
    Principle (convexHullIn U v) IsClosed ∧ Principle (convexHullIn U v) IsOpen := by
  constructor
  · apply ordinary_suff U v hU
    intro ι _ _ e he G hG hc
    obtain ⟨p,hp⟩ := simplex_principles.1 (fun i => e ⁻¹' G i)
      (fun i => (hG i).preimage he) hc Finset.univ Finset.univ_nonempty
    exact ⟨p,fun i => hp i (Finset.mem_univ _)⟩
  · apply ordinary_suff U v hU
    intro ι _ _ e he G hG hc
    obtain ⟨p,hp⟩ := simplex_principles.2 (fun i => e ⁻¹' G i)
      (fun i => (hG i).preimage he) hc Finset.univ Finset.univ_nonempty
    exact ⟨p,fun i => hp i (Finset.mem_univ _)⟩

theorem exists_positive_subsimplex (hv : Function.Injective v) {A : Finset D} {x : U}
    (hx : x ∈ convexHullIn U v A) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : Nonempty ι) (j : ι ↪ D) (p : stdSimplex ℝ ι),
      (∀ i, j i ∈ A) ∧ AffineIndependent ℝ (v ∘ j) ∧ (∀ i, 0 < p.1 i) ∧
      baryMap U v hU j p = x := by
  classical
  obtain ⟨ι,hi,z,w,hz,ha,hw,hs,hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI : Fintype ι := hi
  have hne : Nonempty ι := by
    by_contra hn
    letI : IsEmpty ι := not_nonempty_iff.mp hn
    simpa using hs
  have hex (i : ι) : ∃ j ∈ A, v j = z i := hz (mem_range_self i)
  choose j hj hjz using hex
  have hji : Function.Injective j := fun a b he => ha.injective (by rw [← hjz a,← hjz b,he])
  let emb : ι ↪ D := ⟨j,hji⟩
  have hvz : v ∘ emb = z := funext hjz
  exact ⟨ι,hi,hne,emb,⟨w,fun i => (hw i).le,hs⟩,hj,hvz.symm ▸ ha,hw,
    Subtype.ext (by change ∑ i, w i • v (j i) = x.1; simpa only [hjz] using hx)⟩

omit hU in
private theorem sat_subset {Γ : Finset D → Set U}
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) (A : Finset D) :
    saturation Γ A ⊆ convexHullIn U v A := by
  exact fun _ ⟨B,hB,hne,hx⟩ => hullIn_mono U v hB (hΓ B hne hx)

theorem convex_subhull_open_iff (hv : Function.Injective v)
    (Γ : Finset D → Set U)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsOpen ↔ ∀ A, A.Nonempty → saturation Γ A = convexHullIn U v A := by
  classical
  letI : T35Space U := topological_add_subtype_t35 U
  constructor
  · intro h A _
    apply (sat_subset U v hΓ A).antisymm
    intro x hx
    by_contra hmiss
    obtain ⟨ι,hi,hne,j,p,hj,ha,hp,rfl⟩ := exists_positive_subsimplex U v hU hv hx
    letI : Fintype ι := hi
    letI : Nonempty ι := hne
    let e := baryMap U v hU j
    let Δ (B : Finset ι) := Γ (B.map j)
    have hΔ (B : Finset ι) (hB : B.Nonempty) : Δ B ⊆ e '' Face B :=
      (baryMap_face U v hU j B).symm ▸ hΓ (B.map j) hB.map
    have hlocal : e p ∉ Δ Finset.univ := by
      intro he
      exact hmiss ⟨Finset.univ.map j,fun d hd => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
        exact hj i,Finset.univ_nonempty.map,he⟩
    obtain ⟨G,hG,hc,he⟩ := open_missing_point e (continuous_baryMap U v hU j)
      (fun _ _ h => barycentric_injective _ ha (congrArg Subtype.val h)) Δ p hp hΔ hlocal
    exact not_principle_of_restricted_witness Γ j IsOpen isOpen_univ G hG hc he h
  · intro h G hG hc
    apply (ordinary_convex_principles U v hU).2 G hG
    intro A hA x hx
    rw [← h A hA] at hx
    exact (covers_saturation_iff Γ G).mpr hc A hA hx

theorem convex_subhull_closed_iff (hv : Function.Injective v)
    (Γ : Finset D → Set U) (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsClosed ↔ ∀ A, A.Nonempty → closure (saturation Γ A) = convexHullIn U v A := by
  classical
  letI : T35Space U := topological_add_subtype_t35 U
  constructor
  · intro h A _
    apply (closure_minimal (sat_subset U v hΓ A) (hullIn_closed U v A)).antisymm
    intro x hx
    by_contra hmiss
    obtain ⟨ι,hi,hneι,j,p,hj,ha,hp,rfl⟩ := exists_positive_subsimplex U v hU hv hx
    letI : Fintype ι := hi
    letI : Nonempty ι := hneι
    let e := baryMap U v hU j
    let Δ (B : Finset ι) := Γ (B.map j)
    have hΔ (B : Finset ι) (hB : B.Nonempty) : Δ B ⊆ e '' Face B :=
      (baryMap_face U v hU j B).symm ▸ hΓ (B.map j) hB.map
    have hlocal : e p ∉ closure (Δ Finset.univ) := by
      intro he
      apply hmiss
      apply closure_mono _ he
      intro y hy
      exact ⟨Finset.univ.map j,fun d hd => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
        exact hj i,Finset.univ_nonempty.map,hy⟩
    obtain ⟨G,hG,hc,he⟩ := closed_missing_point e (continuous_baryMap U v hU j)
      (fun _ _ h => barycentric_injective _ ha (congrArg Subtype.val h)) Δ p hp hΔ
      (fun B hB => hne (B.map j) hB.map) hlocal
    exact not_principle_of_restricted_witness Γ j IsClosed isClosed_univ G hG hc he h
  · intro h G hG hc
    apply (ordinary_convex_principles U v hU).1 G hG
    intro A hA x hx
    let S := ⋃ i : A, G i.1
    have hS : IsClosed S := isClosed_iUnion_of_finite fun i => hG i.1
    have hsat : saturation Γ A ⊆ S := fun y hy => by
      obtain ⟨i,hi,hgi⟩ := (covers_saturation_iff Γ G).mpr hc A hA hy
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hgi⟩
    have hxS := closure_minimal hsat hS (h A hA ▸ hx)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxS
    exact ⟨i,i.2,hi⟩

/-- The original open hulls need only be tested at positive barycentric
coordinates on affinely independent labels. -/
theorem open_original_hulls_iff (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsOpen ↔
      ∀ {ι : Type u} [Fintype ι] [Nonempty ι] (j : ι ↪ D),
        AffineIndependent ℝ (v ∘ j) → ∀ p : stdSimplex ℝ ι,
          (∀ i, 0 < p.1 i) → baryMap U v hU j p ∈ Γ (Finset.univ.map j) := by
  classical
  letI : T35Space U := topological_add_subtype_t35 U
  constructor
  · intro h ι _ _ j ha p hp
    by_contra hmiss
    let e := baryMap U v hU j
    let Δ (B : Finset ι) := Γ (B.map j)
    have hΔ (B : Finset ι) (hB : B.Nonempty) : Δ B ⊆ e '' Face B :=
      (baryMap_face U v hU j B).symm ▸ hΓ (B.map j) hB.map
    obtain ⟨G,hG,hc,he⟩ := open_missing_point e (continuous_baryMap U v hU j)
      (fun _ _ h => barycentric_injective _ ha (congrArg Subtype.val h)) Δ p hp hΔ hmiss
    exact not_principle_of_restricted_witness Γ j IsOpen isOpen_univ G hG hc he h
  · intro h
    apply (convex_subhull_open_iff U v hU hv Γ hΓ).mpr
    intro A _
    apply (sat_subset U v hΓ A).antisymm
    intro x hx
    obtain ⟨ι,hi,hne,j,p,hj,ha,hp,rfl⟩ := exists_positive_subsimplex U v hU hv hx
    letI : Fintype ι := hi
    letI : Nonempty ι := hne
    refine ⟨Finset.univ.map j, ?_, Finset.univ_nonempty.map, h j ha p hp⟩
    intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
    exact hj i

/-- The original closed hulls can likewise be tested on positive barycentric
coordinates, with closure in the given ambient subset. -/
theorem closed_original_hulls_positive_iff (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsClosed ↔
      ∀ {ι : Type u} [Fintype ι] [Nonempty ι] (j : ι ↪ D),
        AffineIndependent ℝ (v ∘ j) → ∀ p : stdSimplex ℝ ι,
          (∀ i, 0 < p.1 i) → baryMap U v hU j p ∈ closure (Γ (Finset.univ.map j)) := by
  classical
  letI : T35Space U := topological_add_subtype_t35 U
  constructor
  · intro h ι _ _ j ha p hp
    by_contra hmiss
    let e := baryMap U v hU j
    let Δ (B : Finset ι) := Γ (B.map j)
    have hΔ (B : Finset ι) (hB : B.Nonempty) : Δ B ⊆ e '' Face B :=
      (baryMap_face U v hU j B).symm ▸ hΓ (B.map j) hB.map
    obtain ⟨G,hG,hc,he⟩ := closed_missing_point e (continuous_baryMap U v hU j)
      (fun _ _ h => barycentric_injective _ ha (congrArg Subtype.val h)) Δ p hp hΔ
      (fun B hB => hne (B.map j) hB.map) hmiss
    exact not_principle_of_restricted_witness Γ j IsClosed isClosed_univ G hG hc he h
  · intro h
    apply (convex_subhull_closed_iff U v hU hv Γ hne hΓ).mpr
    intro A _
    apply (closure_minimal (sat_subset U v hΓ A) (hullIn_closed U v A)).antisymm
    intro x hx
    obtain ⟨ι,hi,hneι,j,p,hj,ha,hp,rfl⟩ := exists_positive_subsimplex U v hU hv hx
    letI : Fintype ι := hi
    letI : Nonempty ι := hneι
    have hb : Finset.univ.map j ⊆ A := fun d hd => by
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
      exact hj i
    have hsub : Γ (Finset.univ.map j) ⊆ saturation Γ A :=
      fun _ hy => ⟨Finset.univ.map j,hb,Finset.univ_nonempty.map,hy⟩
    exact closure_mono hsub (h j ha p hp)


omit hU in
private theorem dense_positive_simplex {ι : Type u} [Fintype ι] [Nonempty ι] :
    Dense {p : stdSimplex ℝ ι | ∀ i, 0 < p.1 i} := by
  intro x
  rw [mem_closure_iff_nhds]
  intro O hO
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  let v : stdSimplex ℝ ι :=
    ⟨fun _ => (Fintype.card ι : ℝ)⁻¹,fun _ => (inv_pos.mpr hN).le, by
      simp [mul_inv_cancel₀ (ne_of_gt hN)]⟩
  let f (t : I) : stdSimplex ℝ ι :=
    ⟨fun i => (1-(t:ℝ))*x.1 i+(t:ℝ)*v.1 i,
      fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.2.1 i))
        (mul_nonneg t.2.1 (v.2.1 i)),by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,x.2.2,v.2.2]
        ring⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have h0 : f 0 = x := by
    apply Subtype.ext
    funext i
    simp [f]
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (h0.symm ▸ hO))
  let t : I := ⟨min (ε/2) (1/2),le_min (by positivity) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  have ht : 0 < (t:ℝ) := lt_min (by positivity) (by norm_num)
  have hlt : (t:ℝ) < ε := (min_le_left _ _).trans_lt (by linarith only [hε])
  have hb : t ∈ Metric.ball (0:I) ε := by
    change dist (t:ℝ) 0 < ε
    simpa [Real.dist_eq,abs_of_nonneg ht.le] using hlt
  exact ⟨f t,hball hb,fun i => add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr t.2.2) (x.2.1 i)) (mul_pos ht (inv_pos.mpr hN))⟩

/-- For a closed-valued principle, testing the closures of the original
hulls on affinely independent label sets suffices. -/
theorem closed_original_hulls_iff (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsClosed ↔
      ∀ {ι : Type u} [Fintype ι] [Nonempty ι] (j : ι ↪ D), AffineIndependent ℝ (v ∘ j) →
        closure (Γ (Finset.univ.map j)) = convexHullIn U v (Finset.univ.map j) := by
  rw [closed_original_hulls_positive_iff U v hU hv Γ hne hΓ]
  constructor
  · intro h ι _ _ j ha
    apply (closure_minimal (hΓ _ Finset.univ_nonempty.map) (hullIn_closed U v _)).antisymm
    intro x hx
    have hm : x ∈ baryMap U v hU j '' Face Finset.univ := (baryMap_face U v hU j _).symm ▸ hx
    obtain ⟨p,_,rfl⟩ := hm
    let K := (baryMap U v hU j) ⁻¹' closure (Γ (Finset.univ.map j))
    have hK : IsClosed K := isClosed_closure.preimage (continuous_baryMap U v hU j)
    have hpos : {x : stdSimplex ℝ ι | ∀ i, 0 < x.1 i} ⊆ K := fun x hx => h j ha x hx
    have hd := closure_minimal hpos hK
    rw [(dense_positive_simplex (ι := ι)).closure_eq] at hd
    exact hd (mem_univ p)
  · intro h ι _ _ j ha p _
    rw [h j ha]
    exact (baryMap_face U v hU j _) ▸ ⟨p,fun i hi => (hi (Finset.mem_univ i)).elim,rfl⟩


/-- A positive-support test can use at most one more label than the affine
dimension of the entire label set. The same test serves both missing-point witnesses. -/
theorem exists_positive_support_with_card_bound
    [FiniteDimensional ℝ (vectorSpan ℝ (Set.range v))]
    (hv : Function.Injective v) {A : Finset D} {x : U}
    (hx : x ∈ convexHullIn U v A) :
    ∃ (ι : Type u) (hi : Fintype ι) (_ : Nonempty ι) (j : ι ↪ D)
      (p : @stdSimplex ℝ ι _ _ hi),
      (∀ i, j i ∈ A) ∧ AffineIndependent ℝ (v ∘ j) ∧ (∀ i, 0 < p.1 i) ∧
        baryMap U v hU j p = x ∧
        @Fintype.card ι hi ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range v)) + 1 := by
  obtain ⟨ι,hi,hne,j,p,hj,ha,hp,hx⟩ := exists_positive_subsimplex U v hU hv hx
  letI : Fintype ι := hi
  have hm : vectorSpan ℝ (Set.range (v ∘ j)) ≤ vectorSpan ℝ (Set.range v) :=
    vectorSpan_mono _ (range_comp_subset_range _ _)
  exact ⟨ι,hi,hne,j,p,hj,ha,hp,hx,
    ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_mono hm) _)⟩


/-- A counterfamily uses only the specified finite labels and has empty
intersection on those labels. -/
def SupportedCounterfamily (Γ : Finset D → Set U) (adm : Set U → Prop) (d : ℕ) : Prop :=
  ∃ A : Finset D, A.Nonempty ∧ A.card ≤ d ∧ ∃ G : D → Set U,
    (∀ i, adm (G i)) ∧ Covers Γ G ∧ (∀ i ∉ A, G i = univ) ∧ ¬ ∃ x, ∀ i ∈ A, x ∈ G i

omit hU in
private theorem supported_counterfamily_of_extension {ι : Type*} [Fintype ι] [Nonempty ι]
    (Γ : Finset D → Set U) (adm : Set U → Prop) (d : ℕ) (j : ι ↪ D)
    (hcard : Fintype.card ι ≤ d) (hU : adm univ) (H : ι → Set U) (hH : ∀ i, adm (H i))
    (hc : Covers (fun A => Γ (A.map j)) H) (he : (⋂ i, H i) = ∅) :
    SupportedCounterfamily U Γ adm d := by
  classical
  obtain ⟨G,hG,hc,houtside,hEmpty⟩ := extend_restricted_witness Γ j adm hU H hH hc he
  refine ⟨Finset.univ.map j,Finset.univ_nonempty.map,by simpa using hcard,G,hG,hc,?_,?_⟩
  · intro i hi
    exact houtside i (fun ⟨k,hk⟩ => hi (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,hk⟩))
  · rintro ⟨x,hx⟩
    have hmem : x ∈ ⋂ i, G (j i) :=
      mem_iInter.mpr fun i => hx (j i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rwa [hEmpty] at hmem

theorem bounded_open_counterfamily [FiniteDimensional ℝ (vectorSpan ℝ (Set.range v))]
    (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A)
    (hfail : ¬ Principle Γ IsOpen) :
    SupportedCounterfamily U Γ IsOpen (Module.finrank ℝ (vectorSpan ℝ (Set.range v)) + 1) := by
  classical
  letI : T35Space U := topological_add_subtype_t35 U
  have hh := mt (convex_subhull_open_iff U v hU hv Γ hΓ).mpr hfail
  push_neg at hh
  obtain ⟨A,_,hA⟩ := hh
  obtain ⟨x,hx,hmiss⟩ := not_subset.mp fun h => hA ((sat_subset U v hΓ A).antisymm h)
  obtain ⟨ι,hi,hne,j,p,hj,ha,hp,rfl,hcard⟩ :=
    exists_positive_support_with_card_bound U v hU hv hx
  letI : Fintype ι := hi
  letI : Nonempty ι := hne
  let e := baryMap U v hU j
  let Δ (B : Finset ι) := Γ (B.map j)
  have hΔ (B : Finset ι) (hB : B.Nonempty) : Δ B ⊆ e '' Face B :=
    (baryMap_face U v hU j B).symm ▸ hΓ (B.map j) hB.map
  have hb : Finset.univ.map j ⊆ A := fun d hd => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
    exact hj i
  have hlocal : e p ∉ Δ Finset.univ := fun he =>
    hmiss ⟨Finset.univ.map j,hb,Finset.univ_nonempty.map,he⟩
  obtain ⟨G,hG,hc,he⟩ := open_missing_point e (continuous_baryMap U v hU j)
    (fun _ _ h => barycentric_injective _ ha (congrArg Subtype.val h)) Δ p hp hΔ hlocal
  exact supported_counterfamily_of_extension U Γ IsOpen _ j hcard isOpen_univ G hG hc he

theorem bounded_closed_counterfamily [FiniteDimensional ℝ (vectorSpan ℝ (Set.range v))]
    (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A)
    (hfail : ¬ Principle Γ IsClosed) :
    SupportedCounterfamily U Γ IsClosed (Module.finrank ℝ (vectorSpan ℝ (Set.range v)) + 1) := by
  classical
  letI : T35Space U := topological_add_subtype_t35 U
  have hh := mt (convex_subhull_closed_iff U v hU hv Γ hne hΓ).mpr hfail
  push_neg at hh
  obtain ⟨A,_,hA⟩ := hh
  obtain ⟨x,hx,hmiss⟩ := not_subset.mp fun h =>
    hA ((closure_minimal (sat_subset U v hΓ A) (hullIn_closed U v A)).antisymm h)
  obtain ⟨ι,hi,hneι,j,p,hj,ha,hp,rfl,hcard⟩ :=
    exists_positive_support_with_card_bound U v hU hv hx
  letI : Fintype ι := hi
  letI : Nonempty ι := hneι
  let e := baryMap U v hU j
  let Δ (B : Finset ι) := Γ (B.map j)
  have hΔ (B : Finset ι) (hB : B.Nonempty) : Δ B ⊆ e '' Face B :=
    (baryMap_face U v hU j B).symm ▸ hΓ (B.map j) hB.map
  have hb : Finset.univ.map j ⊆ A := fun d hd => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
    exact hj i
  have hsub : Δ Finset.univ ⊆ saturation Γ A := fun _ hy =>
    ⟨Finset.univ.map j,hb,Finset.univ_nonempty.map,hy⟩
  have hlocal : e p ∉ closure (Δ Finset.univ) := fun he => hmiss (closure_mono hsub he)
  obtain ⟨G,hG,hc,he⟩ := closed_missing_point e (continuous_baryMap U v hU j)
    (fun _ _ h => barycentric_injective _ ha (congrArg Subtype.val h)) Δ p hp hΔ
    (fun B hB => hne (B.map j) hB.map) hlocal
  exact supported_counterfamily_of_extension U Γ IsClosed _ j hcard isClosed_univ G hG hc he


/-- In this class, a closed-valued KKM space satisfies the open-valued
principle exactly when its saturated subhulls are ambient closed. -/
theorem open_iff_closed_saturation_of_partial (hv : Function.Injective v)
    (Γ : Finset D → Set U) (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A)
    (hclosed : Principle Γ IsClosed) :
    Principle Γ IsOpen ↔ ∀ A, A.Nonempty → IsClosed (saturation Γ A) := by
  rw [convex_subhull_open_iff U v hU hv Γ hΓ]
  have hc := (convex_subhull_closed_iff U v hU hv Γ hne hΓ).mp hclosed
  constructor
  · intro h A hA
    rw [h A hA]
    exact hullIn_closed U v A
  · intro h A hA
    simpa only [(h A hA).closure_eq] using hc A hA

end
end KKM.Subhull
