import KKMSubhullReducedHomologyGroup
import KKMSubhullRadial
import KKMSubhullConvex
import KKMSubhullPuncturedTriangle

/-! The reduced integral singular homology test for open and closed KKM. -/

open Set CategoryTheory KKM.CellularComparison KKM.FoldedAnnulus
open scoped Simplicial BigOperators NNReal Topology

namespace KKM.Subhull

noncomputable section

private def ofNonnegative {n : ℕ} (x : ⦋n+1⦌.toTopObj) : stdSimplex ℝ (Fin (n+2)) :=
  ⟨fun i => (x i : ℝ),fun i => (x i).2,by
    have h : (∑ i : Fin (n+2), x i) = 1 := x.2
    change (∑ i : Fin (n+2), (x i : ℝ)) = 1
    rw [← NNReal.coe_sum,h,NNReal.coe_one]⟩

private def toNonnegative {n : ℕ} (x : stdSimplex ℝ (Fin (n+2))) : ⦋n+1⦌.toTopObj :=
  ⟨fun i => ⟨x.1 i,x.2.1 i⟩,by
    change (∑ i : Fin (n+2), (⟨x.1 i,x.2.1 i⟩ : ℝ≥0)) = 1
    apply NNReal.eq
    rw [NNReal.coe_sum]
    exact x.2.2⟩

private theorem ofNonnegative_continuous (n : ℕ) : Continuous (@ofNonnegative n) :=
  (continuous_pi fun i => NNReal.continuous_coe.comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

private theorem toNonnegative_continuous (n : ℕ) : Continuous (@toNonnegative n) :=
  (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _).subtype_mk _

private def mapBoundaryToReal (n : ℕ) (x : singularBoundary n) :
    simplexBoundary (ι := Fin (n+2)) :=
  ⟨ofNonnegative x.1,by
    obtain ⟨i,hi⟩ := x.2
    let z : ⦋n+1⦌.toTopObj := x.1
    refine ⟨i,?_⟩
    change (z i : ℝ) = 0
    have hh : z i = 0 := hi
    exact_mod_cast hh⟩

private def mapBoundaryFromReal (n : ℕ) (x : simplexBoundary (ι := Fin (n+2))) :
    singularBoundary n :=
  ⟨toNonnegative x.1,by
    obtain ⟨i,hi⟩ := x.2
    refine ⟨i,?_⟩
    change toNonnegative x.1 i = 0
    exact NNReal.eq hi⟩

private def boundaryToReal (n : ℕ) : TopCat.of (singularBoundary n) ⟶
    TopCat.of (simplexBoundary (ι := Fin (n+2))) :=
  TopCat.ofHom (⟨mapBoundaryToReal n,
    ((ofNonnegative_continuous n).comp continuous_subtype_val).subtype_mk _⟩ :
      C(singularBoundary n,simplexBoundary (ι := Fin (n+2))))

private def boundaryFromReal (n : ℕ) : TopCat.of (simplexBoundary (ι := Fin (n+2))) ⟶
    TopCat.of (singularBoundary n) :=
  TopCat.ofHom (⟨mapBoundaryFromReal n,
    ((toNonnegative_continuous n).comp continuous_subtype_val).subtype_mk _⟩ :
      C(simplexBoundary (ι := Fin (n+2)),singularBoundary n))

private theorem boundaryRep_inverse (n : ℕ) :
    boundaryToReal n ≫ boundaryFromReal n = 𝟙 _ := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change toNonnegative (ofNonnegative x.1) = x.1
  exact SimplexCategory.toTopObj.ext _ _ (funext fun i => NNReal.eq rfl)

private theorem real_boundary_retract {n : ℕ}
    (S : Set (stdSimplex ℝ (Fin (n+2)))) (p : stdSimplex ℝ (Fin (n+2)))
    (hp : ∀ i, 0 < p.1 i) (hb : simplexBoundary ⊆ S) (hm : p ∉ S) :
    ∃ (i : TopCat.of (singularBoundary n) ⟶ TopCat.of S)
      (r : TopCat.of S ⟶ TopCat.of (singularBoundary n)), i ≫ r = 𝟙 _ := by
  have hs : S ⊆ puncturedSimplex p := fun x hx he => hm ((mem_singleton_iff.mp he) ▸ hx)
  obtain ⟨r,hr⟩ := radial_retraction_on p hp S hb hs
  let i := TopCat.ofHom (X := TopCat.of simplexBoundary) (Y := TopCat.of S)
    ⟨fun x => ⟨x.1,hb x.2⟩,continuous_subtype_val.subtype_mk _⟩
  have hir : i ≫ TopCat.ofHom r = 𝟙 _ := TopCat.hom_ext (ContinuousMap.ext hr)
  refine ⟨boundaryToReal n ≫ i,TopCat.ofHom r ≫ boundaryFromReal n,?_⟩
  rw [Category.assoc,← Category.assoc i,hir,Category.id_comp,boundaryRep_inverse]

theorem punctured_triangle_reduced_homology :
    ¬ ReducedSingularVanishing (TopCat.of (puncturedSimplex triangleCentroid)) 1 := by
  have hb : simplexBoundary ⊆ puncturedSimplex triangleCentroid := by
    rintro x ⟨i,hi⟩ hx
    have he : x = triangleCentroid := hx
    rw [he] at hi
    norm_num [triangleCentroid] at hi
  obtain ⟨i,r,hr⟩ := real_boundary_retract _ triangleCentroid (fun i => by
    norm_num [triangleCentroid]) hb (by simp [puncturedSimplex])
  exact not_reducedSingularVanishing_of_boundary_retract 1 i r hr

variable {V D : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

private def parameter (t : SimplexCategory.toTop.obj ⦋1⦌) : ℝ :=
  (show ⦋1⦌.toTopObj from t) 1

private theorem parameter_bounds (t : SimplexCategory.toTop.obj ⦋1⦌) :
    0 ≤ parameter t ∧ parameter t ≤ 1 := by
  have h := SimplexCategory.toTopObj_one_coe_add_coe_eq_one (show ⦋1⦌.toTopObj from t)
  exact ⟨NNReal.coe_nonneg _,by
    change ((show ⦋1⦌.toTopObj from t) 1 : ℝ) ≤ 1
    have hn : (0 : ℝ) ≤ (show ⦋1⦌.toTopObj from t) 0 := NNReal.coe_nonneg _
    linarith only [h,hn]⟩

theorem convex_reducedSingularVanishing {S : Set V} (hS : Convex ℝ S) (hN : S.Nonempty) (n : ℕ) :
    ReducedSingularVanishing (TopCat.of S) n := by
  obtain ⟨p,hp⟩ := hN
  let H (z : S × SimplexCategory.toTop.obj ⦋1⦌) : S :=
    ⟨(1-parameter z.2) • p + parameter z.2 • z.1.1,
      hS hp z.1.2 (sub_nonneg.mpr (parameter_bounds z.2).2) (parameter_bounds z.2).1
        (by ring)⟩
  have hc : Continuous H := by
    have ht : Continuous parameter := NNReal.continuous_coe.comp
      ((continuous_apply 1).comp continuous_subtype_val)
    exact (((continuous_const.sub (ht.comp continuous_snd)).smul continuous_const).add
      ((ht.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  refine reducedSingularVanishing_of_contraction (TopCat.ofHom ⟨H,hc⟩) ⟨p,hp⟩ ?_ ?_ n
  · intro x
    apply Subtype.ext
    have h : parameter (lineEnd 0) = 0 := by
      change (((Pi.single 0 1 : Fin 2 → ℝ≥0) 1) : ℝ) = 0
      simp
    change (1-parameter (lineEnd 0)) • p + parameter (lineEnd 0) • x.1 = p
    simp [h]
  · intro x
    apply Subtype.ext
    have h : parameter (lineEnd 1) = 1 := by
      change (((Pi.single 1 1 : Fin 2 → ℝ≥0) 1) : ℝ) = 1
      simp
    change (1-parameter (lineEnd 1)) • p + parameter (lineEnd 1) • x.1 = x.1
    simp [h]

private theorem vanishing_congr {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : f ≫ g = 𝟙 X) (n : ℕ) (hY : ReducedSingularVanishing Y n) :
    ReducedSingularVanishing X n := by
  intro c hc
  obtain ⟨b,hb⟩ := hY _ (reducedCycle_push f hc)
  exact ⟨push g b,by rw [boundary_push_chain,hb,push_comp_singular,h]; simp [push]⟩

variable (U : Set V) (v : D → V)

private theorem hullIn_vanishing (A : Finset D) (hA : A.Nonempty)
    (hU : convexHull ℝ (range v) ⊆ U) (n : ℕ) :
    ReducedSingularVanishing (TopCat.of (convexHullIn U v A)) n := by
  let S := convexHull ℝ (v '' (A : Set D))
  have hS : S ⊆ U := (convexHull_mono (image_subset_range _ _)).trans hU
  let f : TopCat.of (convexHullIn U v A) ⟶ TopCat.of S :=
    TopCat.ofHom ⟨fun x => ⟨x.1.1,x.2⟩,continuous_subtype_val.comp
      continuous_subtype_val |>.subtype_mk _⟩
  let g : TopCat.of S ⟶ TopCat.of (convexHullIn U v A) :=
    TopCat.ofHom ⟨fun x => ⟨⟨x.1,hS x.2⟩,x.2⟩,
      (continuous_subtype_val.subtype_mk (fun x => hS x.2)).subtype_mk _⟩
  have hne : S.Nonempty := by
    obtain ⟨a,ha⟩ := hA
    exact ⟨v a,subset_convexHull ℝ _ (mem_image_of_mem _ ha)⟩
  exact vanishing_congr f g rfl n (convex_reducedSingularVanishing (convex_convexHull _ _) hne n)

private theorem deficient_support {K : Finset D → Set U}
    (hU : convexHull ℝ (range v) ⊆ U) (hv : Function.Injective v) (hmono : Monotone K)
    {A : Finset D} {x : U} (hx : x ∈ convexHullIn U v A) (hm : x ∉ K A) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (j : ι ↪ D)
      (p : stdSimplex ℝ ι),
      (Finset.univ.map j ⊆ A) ∧ AffineIndependent ℝ (v ∘ j) ∧
      (∀ i, 0 < p.1 i) ∧ baryMap U v hU j p ∉ K (Finset.univ.map j) := by
  classical
  obtain ⟨ι,hi,hne,j,p,hj,ha,hp,rfl⟩ := exists_positive_subsimplex U v hU hv hx
  letI := hi
  have hsub : Finset.univ.map j ⊆ A := fun d hd => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
    exact hj i
  exact ⟨ι,hi,hne,j,p,hsub,ha,hp,fun h => hm (hmono hsub h)⟩

private def BadSize (K : Finset D → Set U) (m : ℕ) : Prop :=
  ∃ j : Fin m ↪ D, AffineIndependent ℝ (v ∘ j) ∧
    ∃ x ∈ convexHullIn U v (Finset.univ.map j), x ∉ K (Finset.univ.map j)

private theorem exists_badSize {K : Finset D → Set U}
    (hU : convexHull ℝ (range v) ⊆ U) (hv : Function.Injective v) (hmono : Monotone K)
    {A : Finset D} {x : U} (hx : x ∈ convexHullIn U v A) (hm : x ∉ K A) :
    ∃ m ≤ A.card, BadSize U v K m := by
  classical
  obtain ⟨ι,hi,hne,j,p,hsub,ha,_,hp⟩ := deficient_support U v hU hv hmono hx hm
  letI := hi
  let e := (Fintype.equivFin ι).symm
  let j' := e.toEmbedding.trans j
  have hA : Finset.univ.map j' = Finset.univ.map j := by
    ext a
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩,fun ⟨i,hi⟩ => ⟨e.symm i,by simpa [j'] using hi⟩⟩
  refine ⟨Fintype.card ι,by simpa using Finset.card_le_card hsub,
    j',ha.comp_embedding e.toEmbedding,baryMap U v hU j p,?_,?_⟩
  · rw [hA,← baryMap_face U v hU j Finset.univ]
    exact ⟨p,fun i hi => (hi (Finset.mem_univ i)).elim,rfl⟩
  · rwa [hA]

private theorem minimal_boundary_obstruction {K : Finset D → Set U}
    (hU : convexHull ℝ (range v) ⊆ U) (hv : Function.Injective v) (hmono : Monotone K)
    (hK : ∀ A : Finset D, K A ⊆ convexHullIn U v A)
    (hsingle : ∀ a : D, convexHullIn U v {a} ⊆ K {a})
    (hbad : ∃ m, BadSize U v K m) :
    ∃ (n : ℕ) (j : Fin (n+2) ↪ D), AffineIndependent ℝ (v ∘ j) ∧
      ∃ (c : Chain (TopCat.of (K (Finset.univ.map j))) n)
        (φ : Chain (TopCat.of (K (Finset.univ.map j))) n →ₗ[ℤ] ℤ),
        ReducedCycle _ n c ∧ φ c = 1 ∧
        ∀ b : Chain (TopCat.of (K (Finset.univ.map j))) (n+1), φ (boundary b) = 0 := by
  classical
  let m := Nat.find hbad
  have ha : BadSize U v K m := Nat.find_spec hbad
  have hmin (k : ℕ) (hk : k < m) : ¬ BadSize U v K k := Nat.find_min hbad hk
  have hm : 2 ≤ m := by
    by_contra! hh
    obtain h0|h1 : m = 0 ∨ m = 1 := by omega
    · have ha0 : BadSize U v K 0 := h0 ▸ ha
      obtain ⟨j,_,x,hx,_⟩ := ha0
      have he : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
      simp [convexHullIn,he] at hx
    · have ha1 : BadSize U v K 1 := h1 ▸ ha
      obtain ⟨j,_,x,hx,hm⟩ := ha1
      have he : Finset.univ.map j = {j 0} := by
        ext a
        simp [Fin.exists_fin_one,eq_comm]
      rw [he] at hx hm
      exact hm (hsingle _ hx)
  let n := m-2
  have hnm : m = n+2 := by dsimp [n]; omega
  have hex : BadSize U v K (n+2) := hnm ▸ ha
  obtain ⟨j,hj,x,hx,hxmiss⟩ := hex
  let A := Finset.univ.map j
  let e := baryMap U v hU j
  let S := e ⁻¹' K A
  have hface : e '' Face Finset.univ = convexHullIn U v A := baryMap_face U v hU j _
  obtain ⟨p,_,rfl⟩ := (show x ∈ e '' Face Finset.univ from hface.symm ▸ hx)
  have he : Continuous e := continuous_baryMap U v hU j
  have hi : Function.Injective e := fun _ _ h => barycentric_injective _ hj (congrArg Subtype.val h)
  have hb : simplexBoundary ⊆ S := by
    rintro q ⟨i,hi⟩
    let B := (Finset.univ : Finset (Fin (n+2))).erase i
    have hB : B.card = n+1 := by simp [B]
    have hs : B.map j ⊆ A := Finset.map_subset_map.mpr (Finset.subset_univ B)
    have hq : q ∈ Face B := by
      intro a ha
      have h : a = i := by simpa [B] using ha
      simpa [h] using hi
    have hxq : e q ∈ convexHullIn U v (B.map j) :=
      (baryMap_face U v hU j B) ▸ ⟨q,hq,rfl⟩
    apply Classical.byContradiction
    intro hmq
    have hmissing : e q ∉ K (B.map j) := fun h => hmq (hmono hs h)
    obtain ⟨k,hk,hbadk⟩ := exists_badSize U v hU hv hmono hxq hmissing
    rw [Finset.card_map,hB] at hk
    exact hmin k (by omega) hbadk
  have hp (i : Fin (n+2)) : 0 < p.1 i :=
    lt_of_le_of_ne (p.2.1 i) (fun heq => hxmiss (hb ⟨i,heq.symm⟩))
  obtain ⟨i,r,hr⟩ := real_boundary_retract S p hp hb hxmiss
  let f (z : S) : K A := ⟨e z.1,z.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (hi (congrArg Subtype.val h)), ?_⟩
    intro z
    have hy : z.1 ∈ e '' Face Finset.univ := hface.symm ▸ hK A z.2
    obtain ⟨q,_,hq⟩ := hy
    have hqS : q ∈ S := by
      change e q ∈ K A
      rw [hq]
      exact z.2
    exact ⟨⟨q,hqS⟩,Subtype.ext hq⟩
  let g := (Equiv.ofBijective f hf).symm
  have hg (z : K A) : e (g z).1 = z.1 :=
    congrArg Subtype.val ((Equiv.ofBijective f hf).apply_symm_apply z)
  have hgc : Continuous g := by
    apply continuous_induced_rng.mpr
    have hem := (he.isClosedEmbedding hi).isEmbedding
    apply hem.isInducing.continuous_iff.mpr
    exact continuous_subtype_val.congr (fun z => (hg z).symm)
  let f' : TopCat.of S ⟶ TopCat.of (K A) :=
    TopCat.ofHom ⟨f,(he.comp continuous_subtype_val).subtype_mk _⟩
  let g' : TopCat.of (K A) ⟶ TopCat.of S := TopCat.ofHom ⟨g,hgc⟩
  have hfg : f' ≫ g' = 𝟙 _ :=
    TopCat.hom_ext (ContinuousMap.ext ((Equiv.ofBijective f hf).symm_apply_apply))
  have hret : (i ≫ f') ≫ (g' ≫ r) = 𝟙 _ := by
    rw [Category.assoc,← Category.assoc f',hfg,Category.id_comp,hr]
  obtain ⟨c,φ,hc,hφ,hboundary⟩ := reduced_obstruction_of_boundary_retract n _ _ hret
  exact ⟨n,j,hj,c,φ,hc,hφ,hboundary⟩

/-- Vanishing tests indexed by embeddings of the independent finite label sets. -/
def IndependentHullVanishing (K : Finset D → Set U) : Prop :=
  ∀ (n : ℕ) (j : Fin (n+2) ↪ D), AffineIndependent ℝ (v ∘ j) →
    ReducedSingularVanishing (TopCat.of (K (Finset.univ.map j))) n

private theorem subhull_eq_iff_reducedVanishing {K : Finset D → Set U}
    (hU : convexHull ℝ (range v) ⊆ U) (hv : Function.Injective v) (hmono : Monotone K)
    (hK : ∀ A : Finset D, K A ⊆ convexHullIn U v A)
    (hsingle : ∀ a : D, convexHullIn U v {a} ⊆ K {a}) :
    (∀ A, A.Nonempty → K A = convexHullIn U v A) ↔ IndependentHullVanishing U v K := by
  constructor
  · intro he n j _
    have hne := (Finset.univ_nonempty (α := Fin (n+2))).map (f := j)
    rw [he _ hne]
    exact hullIn_vanishing U v _ hne hU n
  · intro h A _
    apply (hK A).antisymm
    intro x hx
    by_contra hm
    have hbad : ∃ m, BadSize U v K m := by
      obtain ⟨m,_,h⟩ := exists_badSize U v hU hv hmono hx hm
      exact ⟨m,h⟩
    obtain ⟨n,j,hj,c,φ,hc,hφ,hboundary⟩ :=
      minimal_boundary_obstruction U v hU hv hmono hK hsingle hbad
    obtain ⟨b,rfl⟩ := h n j hj c hc
    exact one_ne_zero (hφ.symm.trans (hboundary b))

private theorem saturation_mono (Γ : Finset D → Set U) : Monotone (saturation Γ) :=
  fun _ _ h _ ⟨B,hB,hBn,hx⟩ => ⟨B,hB.trans h,hBn,hx⟩

private theorem saturation_le_hull {Γ : Finset D → Set U}
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) (A : Finset D) :
    saturation Γ A ⊆ convexHullIn U v A :=
  fun _ ⟨B,hB,hBn,hx⟩ => hullIn_mono U v hB (hΓ B hBn hx)

private theorem singleton_hull_le_saturation {Γ : Finset D → Set U}
    (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) (a : D) :
    convexHullIn U v {a} ⊆ saturation Γ {a} := by
  classical
  obtain ⟨q,hq⟩ := hne {a} (Finset.singleton_nonempty a)
  have hq' := hΓ {a} (Finset.singleton_nonempty a) hq
  intro x hx
  have hE : convexHullIn U v {a} = Subtype.val ⁻¹' ({v a} : Set V) := by
    simp [convexHullIn]
  rw [hE] at hq' hx
  have heq : q = x := Subtype.ext ((mem_singleton_iff.mp hq').trans (mem_singleton_iff.mp hx).symm)
  exact ⟨{a},Finset.Subset.rfl,Finset.singleton_nonempty a,heq ▸ hq⟩

theorem subhull_open_iff_reducedVanishing (hU : convexHull ℝ (range v) ⊆ U)
    (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsOpen ↔ IndependentHullVanishing U v (saturation Γ) :=
  (convex_subhull_open_iff U v hU hv Γ hΓ).trans
    (subhull_eq_iff_reducedVanishing U v hU hv (saturation_mono U Γ)
      (saturation_le_hull U v hΓ) (singleton_hull_le_saturation U v hne hΓ))

theorem subhull_closed_iff_reducedVanishing (hU : convexHull ℝ (range v) ⊆ U)
    (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsClosed ↔ IndependentHullVanishing U v (fun A => closure (saturation Γ A)) :=
  (convex_subhull_closed_iff U v hU hv Γ hne hΓ).trans
    (subhull_eq_iff_reducedVanishing U v hU hv
      (fun _ _ h => closure_mono (saturation_mono U Γ h))
      (fun A => closure_minimal (saturation_le_hull U v hΓ A) (hullIn_closed U v A))
      (fun a => (singleton_hull_le_saturation U v hne hΓ a).trans subset_closure))


theorem independentHullVanishing_iff_finiteSets (K : Finset D → Set U) :
    IndependentHullVanishing U v K ↔
      ∀ A : Finset D, 2 ≤ A.card → AffineIndependent ℝ (fun a : A => v a.1) →
        Subsingleton (ReducedSingularGroup (TopCat.of (K A)) (A.card - 2)) := by
  classical
  constructor
  · intro h A hA ha
    let n := A.card - 2
    have hn : A.card = n+2 := by dsimp [n]; omega
    let e := (A.equivFinOfCardEq hn).symm
    let j := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
    have hmap : Finset.univ.map j = A := by
      ext a
      simp only [Finset.mem_map,Finset.mem_univ,true_and]
      exact ⟨fun ⟨i,hi⟩ => hi ▸ (e i).2,fun ha =>
        ⟨e.symm ⟨a,ha⟩,by simp [j]⟩⟩
    have hv := h n j (ha.comp_embedding e.toEmbedding)
    rw [hmap] at hv
    exact (reducedSingularVanishing_iff_subsingleton _ _).mp hv
  · intro h n j hj
    let A := Finset.univ.map j
    have ha : A.card = n+2 := by simp [A]
    have hjA (i : Fin (n+2)) : j i ∈ A := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    let e : Fin (n+2) → A := fun i => ⟨j i,hjA i⟩
    have he : Function.Bijective e := ⟨fun _ _ h => j.injective (congrArg Subtype.val h),by
      intro a
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp a.2
      exact ⟨i,Subtype.ext hi⟩⟩
    have hw : AffineIndependent ℝ (fun a : A => v a.1) := by
      have ht := hj.comp_embedding (Equiv.ofBijective e he).symm.toEmbedding
      convert ht using 1
      funext a
      exact congrArg v (congrArg Subtype.val ((Equiv.ofBijective e he).apply_symm_apply a)).symm
    have hs := h A (by omega) hw
    rw [show A.card - 2 = n by omega] at hs
    exact (reducedSingularVanishing_iff_subsingleton _ _).mpr hs

theorem subhull_open_iff_reducedHomology (hU : convexHull ℝ (range v) ⊆ U)
    (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsOpen ↔
      ∀ A : Finset D, 2 ≤ A.card → AffineIndependent ℝ (fun a : A => v a.1) →
        Subsingleton (ReducedSingularGroup (TopCat.of (saturation Γ A)) (A.card - 2)) :=
  (subhull_open_iff_reducedVanishing U v hU hv Γ hne hΓ).trans
    (independentHullVanishing_iff_finiteSets U v _)

theorem subhull_closed_iff_reducedHomology (hU : convexHull ℝ (range v) ⊆ U)
    (hv : Function.Injective v) (Γ : Finset D → Set U)
    (hne : ∀ A, A.Nonempty → (Γ A).Nonempty)
    (hΓ : ∀ A, A.Nonempty → Γ A ⊆ convexHullIn U v A) :
    Principle Γ IsClosed ↔
      ∀ A : Finset D, 2 ≤ A.card → AffineIndependent ℝ (fun a : A => v a.1) →
        Subsingleton (ReducedSingularGroup (TopCat.of (closure (saturation Γ A))) (A.card - 2)) :=
  (subhull_closed_iff_reducedVanishing U v hU hv Γ hne hΓ).trans
    (independentHullVanishing_iff_finiteSets U v _)

theorem punctured_triangle_reducedGroup_nontrivial :
    ¬ Subsingleton (ReducedSingularGroup (TopCat.of (puncturedTriangleHull Finset.univ)) 1) := by
  rw [puncturedTriangleHull,if_pos rfl,← reducedSingularVanishing_iff_subsingleton]
  exact punctured_triangle_reduced_homology

end

end KKM.Subhull
