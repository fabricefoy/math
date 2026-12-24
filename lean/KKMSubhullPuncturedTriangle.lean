import KKMSubhullFixedPoint
import Mathlib.Topology.Connected.PathConnected

/-! The centroid-punctured triangle separates the two KKM principles. -/

open Set
open scoped BigOperators Topology unitInterval

namespace KKM.Subhull

noncomputable section

abbrev Triangle := stdSimplex ℝ (Fin 3)

def triangleCentroid : Triangle :=
  ⟨fun _ => 1/3,fun _ => by norm_num,by norm_num [Fin.sum_univ_three]⟩

def puncturedTriangleHull (A : Finset (Fin 3)) : Set Triangle :=
  if A = Finset.univ then {triangleCentroid}ᶜ else Face A

private theorem centroid_not_mem_proper_face {A : Finset (Fin 3)} (hA : A ≠ Finset.univ) :
    triangleCentroid ∉ Face A := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ A := by
    by_contra! h
    exact hA (Finset.eq_univ_of_forall h)
  intro h
  have hz := h i hi
  norm_num [triangleCentroid] at hz

theorem puncturedTriangleHull_mono : Monotone puncturedTriangleHull := by
  intro A B hAB p hp
  by_cases hB : B = Finset.univ
  · by_cases hA : A = Finset.univ
    · simpa [hA,hB] using hp
    · simp only [puncturedTriangleHull,hB,if_pos rfl,mem_compl_iff,mem_singleton_iff]
      intro he
      subst p
      exact centroid_not_mem_proper_face hA (by simpa [puncturedTriangleHull,hA] using hp)
  · have hA : A ≠ Finset.univ := fun h => hB (Finset.eq_univ_of_forall fun i => hAB (h ▸ Finset.mem_univ i))
    rw [puncturedTriangleHull,if_neg hB]
    have h := (show p ∈ Face A by simpa [puncturedTriangleHull,hA] using hp)
    intro i hi
    exact h i (fun ha => hi (hAB ha))

private theorem punctured_dense : Dense ({triangleCentroid}ᶜ : Set Triangle) := by
  apply dense_compl_singleton_iff_not_open.mpr
  intro ho
  let v : Triangle := KKM.simplexVertex 0
  let path (t : I) : Triangle :=
    ⟨fun i => (1-(t:ℝ))*triangleCentroid.1 i+(t:ℝ)*v.1 i,
      fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (triangleCentroid.2.1 i))
        (mul_nonneg t.2.1 (v.2.1 i)),by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,triangleCentroid.2.2,v.2.2]
        ring⟩
  have hc : Continuous path := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have h0 : path 0 = triangleCentroid := by
    apply Subtype.ext
    funext i
    simp [path]
  have he : path ⁻¹' {triangleCentroid} = {0} := by
    ext t
    simp only [mem_preimage,mem_singleton_iff]
    constructor
    · intro h
      have hcoord := congrArg (fun p : Triangle => p.1 1) h
      change (1-(t:ℝ))*(1/3)+(t:ℝ)*v.1 1 = 1/3 at hcoord
      have hv : v.1 1 = 0 := by norm_num [v,KKM.simplexVertex]
      rw [hv,mul_zero,add_zero] at hcoord
      exact Subtype.ext (by change (t:ℝ) = 0; linarith only [hcoord])
    · rintro rfl
      exact h0
  have hOpen := ho.preimage hc
  rw [he] at hOpen
  have hn := hOpen.mem_nhds (show (0:I) ∈ {(0:I)} from rfl)
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hn
  let t : I := ⟨min (ε/2) (1/2),le_min (by positivity) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  have hpos : 0 < (t:ℝ) := lt_min (by positivity) (by norm_num)
  have hlt : (t:ℝ) < ε := (min_le_left _ _).trans_lt (by linarith only [hε])
  have hball : t ∈ Metric.ball (0:I) ε := by
    change dist (t:ℝ) 0 < ε
    simpa [Real.dist_eq,abs_of_nonneg hpos.le] using hlt
  have ht := hs hball
  exact hpos.ne' (congrArg Subtype.val ht)

theorem punctured_triangle_closed : Principle puncturedTriangleHull IsClosed := by
  classical
  intro G hG hc
  apply simplex_principles.1 G hG
  intro A hA x hx
  by_cases h : A = Finset.univ
  · subst A
    let C : Set Triangle := ⋃ i, G i
    have hC : IsClosed C := isClosed_iUnion_of_finite hG
    have hcover : ({triangleCentroid}ᶜ : Set Triangle) ⊆ C := fun y hy => by
      obtain ⟨i,_,hi⟩ := hc Finset.univ Finset.univ_nonempty
        (by simpa [puncturedTriangleHull] using hy)
      exact mem_iUnion.mpr ⟨i,hi⟩
    have hu := closure_minimal hcover hC (by rw [punctured_dense.closure_eq]; exact mem_univ x)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact ⟨i,Finset.mem_univ _,hi⟩
  · exact hc A hA (by simpa [puncturedTriangleHull,h] using hx)

def centroidThreshold (i : Fin 3) : Set Triangle := {x | 1/3 < x.1 i}

theorem centroid_threshold_witness :
    (∀ i, IsOpen (centroidThreshold i)) ∧ Covers puncturedTriangleHull centroidThreshold ∧
      (⋂ i, centroidThreshold i) = ∅ := by
  refine ⟨fun i => isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val),
    ?_,?_⟩
  · intro A hA x hx
    by_contra! h
    have hall (i : Fin 3) : x.1 i ≤ 1/3 := by
      by_cases hi : i ∈ A
      · exact le_of_not_gt (h i hi)
      · have hA' : A ≠ Finset.univ := fun he => hi (he ▸ Finset.mem_univ i)
        have hface : x ∈ Face A := by simpa [puncturedTriangleHull,hA'] using hx
        rw [hface i hi]
        norm_num
    have hxC : x = triangleCentroid := by
      apply Subtype.ext
      funext i
      apply le_antisymm (hall i)
      by_contra! hi
      have hs := Finset.sum_lt_sum (fun j _ => hall j) ⟨i,Finset.mem_univ i,hi⟩
      rw [x.2.2,Fin.sum_univ_three] at hs
      norm_num at hs
    subst x
    by_cases he : A = Finset.univ
    · simpa [puncturedTriangleHull,he] using hx
    · exact centroid_not_mem_proper_face he (by simpa [puncturedTriangleHull,he] using hx)
  · apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have hgt (i : Fin 3) : (1/3 : ℝ) < x.1 i := mem_iInter.mp hx i
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 3))
      (fun i _ => hgt i)
    rw [Fin.sum_univ_three,x.2.2] at hs
    norm_num at hs

theorem punctured_triangle_open_failure : ¬ Principle puncturedTriangleHull IsOpen := by
  obtain ⟨ho,hc,he⟩ := centroid_threshold_witness
  intro h
  obtain ⟨x,hx⟩ := h centroidThreshold ho hc Finset.univ Finset.univ_nonempty
  have hm : x ∈ ⋂ i, centroidThreshold i := mem_iInter.mpr fun i => hx i (Finset.mem_univ _)
  rwa [he] at hm

theorem punctured_triangle_normal (A : Finset (Fin 3)) :
    NormalSpace (puncturedTriangleHull A) := inferInstance

private def trianglePath (x y : Triangle) : Path x y := by
  let f (t : I) : Triangle :=
    ⟨fun i => (1-(t:ℝ))*x.1 i+(t:ℝ)*y.1 i,
      fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.2.1 i))
        (mul_nonneg t.2.1 (y.2.1 i)),by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,x.2.2,y.2.2]
        ring⟩
  refine ⟨⟨f,?_⟩,?_,?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  · apply Subtype.ext
    funext i
    simp [f]
  · apply Subtype.ext
    funext i
    simp [f]

private theorem joined_below_centroid (x y : Triangle) (i : Fin 3)
    (hx : x.1 i < 1/3) (hy : y.1 i < 1/3) :
    JoinedIn ({triangleCentroid}ᶜ : Set Triangle) x y := by
  refine ⟨trianglePath x y,fun t => ?_⟩
  have hz : (trianglePath x y t).1 i < 1/3 := by
    change (1-(t:ℝ))*x.1 i + (t:ℝ)*y.1 i < 1/3
    by_cases h0 : (t : ℝ) = 0
    · simpa [h0] using hx
    · have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
      nlinarith only [mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr t.2.2),
        mul_lt_mul_of_pos_left hy ht]
  exact fun he => (by norm_num [triangleCentroid] : ¬ triangleCentroid.1 i < 1/3)
    (he ▸ hz)

private theorem vertex_coord_zero (i j : Fin 3) (h : i ≠ j) :
    (KKM.simplexVertex i).1 j = 0 := by
  simp [KKM.simplexVertex,h,h.symm]

theorem punctured_triangle_path_connected (A : Finset (Fin 3)) (hA : A.Nonempty) :
    IsPathConnected (puncturedTriangleHull A) := by
  classical
  by_cases h : A = Finset.univ
  · rw [puncturedTriangleHull,if_pos h]
    let q := KKM.simplexVertex (0 : Fin 3)
    have hq : q ∈ ({triangleCentroid}ᶜ : Set Triangle) :=
      (joined_below_centroid q q 1 (by rw [vertex_coord_zero 0 1 (by decide)]; norm_num)
        (by rw [vertex_coord_zero 0 1 (by decide)]; norm_num)).source_mem
    refine ⟨q,hq,fun {x} hx => ?_⟩
    have hh : ∃ i, x.1 i < 1/3 := by
      by_contra! hpos
      apply hx
      apply Subtype.ext
      funext i
      apply le_antisymm _ (hpos i)
      by_contra! hi
      have ht := Finset.sum_lt_sum (fun j _ => hpos j) ⟨i,Finset.mem_univ _,hi⟩
      rw [x.2.2,Fin.sum_univ_three] at ht
      norm_num at ht
    obtain ⟨i,hi⟩ := hh
    let j : Fin 3 := if i = 0 then 1 else 0
    have hji : j ≠ i := by
      by_cases he : i = 0
      · simp [j,he]
      · simpa [j,he] using Ne.symm he
    have hqj : JoinedIn ({triangleCentroid}ᶜ : Set Triangle) q (KKM.simplexVertex j) := by
      by_cases hj : i = 0
      · have hj' : j = 1 := if_pos hj
        rw [hj']
        apply joined_below_centroid q (KKM.simplexVertex 1) 2
        · rw [show q = KKM.simplexVertex 0 from rfl,vertex_coord_zero 0 2 (by decide)]
          norm_num
        · rw [vertex_coord_zero 1 2 (by decide)]
          norm_num
      · have hj' : j = 0 := if_neg hj
        rw [hj']
        exact JoinedIn.refl hq
    exact hqj.trans ((joined_below_centroid x (KKM.simplexVertex j) i hi
      (by rw [vertex_coord_zero _ _ hji]; norm_num)).symm)
  · rw [puncturedTriangleHull,if_neg h]
    obtain ⟨i,hi⟩ := hA
    let q := KKM.simplexVertex i
    have hq : q ∈ Face A := fun j hj => vertex_coord_zero i j (fun he => hj (he ▸ hi))
    refine ⟨q,hq,fun {x} hx => ⟨trianglePath q x,fun t j hj => ?_⟩⟩
    change (1-(t:ℝ))*q.1 j+(t:ℝ)*x.1 j = 0
    rw [hq j hj,hx j hj,mul_zero,mul_zero,add_zero]


end
end KKM.Subhull
