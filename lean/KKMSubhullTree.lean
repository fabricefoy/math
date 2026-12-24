import KKMSubhullSimplexConing
import KKMSubhullFixedPoint
import KKMSubhullRestriction
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.EMetricSpace.Paracompact

/-! Open and closed KKM classification for finite geodesic subhulls in real trees. -/

open Set
open scoped BigOperators Topology unitInterval

namespace KKM.Subhull

noncomputable section

variable {E : Type*} [MetricSpace E]

def treeInterval (a b : E) : Set E := {z | dist a z + dist z b = dist a b}

/-- The metric intervals of a real tree, with their constant speed parametrization. -/
structure RealTreeSegments (E : Type*) [MetricSpace E] where
  join : E × E × I → E
  continuous_join : Continuous join
  zero : ∀ x y, join (x,y,0) = x
  one : ∀ x y, join (x,y,1) = y
  dist_join : ∀ x y (s t : I),
    dist (join (x,y,s)) (join (x,y,t)) = |(s : ℝ)-(t : ℝ)| * dist x y
  range_join : ∀ x y, range (fun t => join (x,y,t)) = treeInterval x y
  tripod : ∀ x y z : E, treeInterval x y ⊆ treeInterval x z ∪ treeInterval z y

/-- The metric tripod laws imply continuity of the affine parametrizations. -/
def realTreeSegments_of_metricIntervals (join : E × E × I → E)
    (zero : ∀ x y, join (x,y,0) = x) (one : ∀ x y, join (x,y,1) = y)
    (dist_join : ∀ x y (s t : I),
      dist (join (x,y,s)) (join (x,y,t)) = |(s : ℝ)-(t : ℝ)| * dist x y)
    (range_join : ∀ x y, range (fun t => join (x,y,t)) = treeInterval x y)
    (tripod : ∀ x y z : E, treeInterval x y ⊆ treeInterval x z ∪ treeInterval z y) :
    RealTreeSegments E := by
  have hstart (x y : E) (t : I) : dist x (join (x,y,t)) = (t : ℝ) * dist x y := by
    simpa [zero,abs_of_nonneg t.2.1] using dist_join x y (0 : I) t
  have hend (x y : E) (t : I) : dist (join (x,y,t)) y = (1-(t : ℝ)) * dist x y := by
    have h := dist_join x y t (1 : I)
    rw [one] at h
    change _ = |(t : ℝ)-1| * _ at h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr t.2.2)] at h
    exact h
  have hcompare (x y : E) {p q : E} (hp : p ∈ treeInterval x y) (hq : q ∈ treeInterval x y) :
      dist p q = |dist x p - dist x q| := by
    obtain ⟨s,rfl⟩ := mem_range.mp (range_join x y ▸ hp)
    obtain ⟨t,rfl⟩ := mem_range.mp (range_join x y ▸ hq)
    rw [dist_join,hstart,hstart,← sub_mul,abs_mul,abs_of_nonneg dist_nonneg]
  have hsym (x y : E) : treeInterval x y = treeInterval y x := by
    ext z
    simp only [treeInterval,mem_setOf_eq]
    rw [dist_comm x z,dist_comm z y,dist_comm x y,add_comm]
  have hrev (x y : E) (t : I) :
      join (x,y,t) = join (y,x,unitInterval.symm t) := by
    apply dist_eq_zero.mp
    have hp : join (x,y,t) ∈ treeInterval x y := range_join x y ▸ mem_range_self t
    have hq : join (y,x,unitInterval.symm t) ∈ treeInterval x y :=
      (hsym y x) ▸ (range_join y x ▸ mem_range_self (unitInterval.symm t))
    rw [hcompare x y hp hq,hstart,dist_comm x (join (y,x,_)),hend,dist_comm y x]
    change |(t : ℝ) * dist x y - (1-(1-(t : ℝ))) * dist x y| = 0
    rw [show (1-(1-(t : ℝ))) = t by ring,sub_self,abs_zero]
  have hright (x y z : E) (t : I) : dist (join (x,y,t)) (join (x,z,t)) ≤ dist y z := by
    let p := join (x,y,t)
    let q := join (x,z,t)
    have hp : p ∈ treeInterval x y := range_join x y ▸ mem_range_self t
    have hq : q ∈ treeInterval x z := range_join x z ▸ mem_range_self t
    have he : |(t : ℝ) * (dist x y-dist x z)| ≤ dist y z := by
      rw [abs_mul,abs_of_nonneg t.2.1]
      exact (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
        ⟨by linarith only [dist_triangle x z y,dist_comm z y],
          by linarith only [dist_triangle x y z]⟩) t.2.1).trans
        (mul_le_of_le_one_left dist_nonneg t.2.2)
    change dist p q ≤ _
    rcases tripod x y z hp with hp'|hp'
    · rw [hcompare x z hp' hq,show dist x p = _ from hstart x y t,
        show dist x q = _ from hstart x z t,← mul_sub]
      exact he
    · rcases tripod x z y hq with hq'|hq'
      · rw [hcompare x y hp hq',show dist x p = _ from hstart x y t,
          show dist x q = _ from hstart x z t,← mul_sub]
        exact he
      · have hp'' : p ∈ treeInterval y z := (hsym z y) ▸ hp'
        rw [hcompare y z hp'' hq',abs_sub_le_iff]
        have hp'': dist y p + dist p z = dist y z := hp''
        have hq'': dist y q + dist q z = dist y z := hq'
        exact ⟨by linarith [dist_nonneg (x := p) (y := z),dist_nonneg (x := y) (y := q)],
          by linarith [dist_nonneg (x := q) (y := z),dist_nonneg (x := y) (y := p)]⟩
  have hleft (x y z : E) (t : I) : dist (join (x,z,t)) (join (y,z,t)) ≤ dist x y := by
    simpa only [← hrev x z t,← hrev y z t] using hright z x y (unitInterval.symm t)
  have hc : Continuous join := by
    rw [Metric.continuous_iff]
    intro p ε hε
    let M := dist p.1 p.2.1 + 2
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨ε/M,div_pos hε hM,fun q hq => ?_⟩
    have h0 : dist q.1 p.1 ≤ dist q p := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    have h1 : dist q.2.1 p.2.1 ≤ dist q p := by
      rw [Prod.dist_eq,Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
    have h2 : |(q.2.2 : ℝ)-(p.2.2 : ℝ)| ≤ dist q p := by
      rw [Prod.dist_eq,Prod.dist_eq]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hh := dist_triangle (join q) (join (p.1,q.2.1,q.2.2)) (join p)
    have hh' := dist_triangle (join (p.1,q.2.1,q.2.2))
      (join (p.1,p.2.1,q.2.2)) (join p)
    have hbound : dist (join q) (join p) ≤ dist q p * M := by
      have hd := dist_join p.1 p.2.1 q.2.2 p.2.2
      have hw := mul_le_mul_of_nonneg_right h2 (dist_nonneg (x := p.1) (y := p.2.1))
      dsimp only [M]
      rw [mul_add]
      linarith [hleft q.1 p.1 q.2.1 q.2.2,hright p.1 q.2.1 p.2.1 q.2.2]
    exact hbound.trans_lt ((lt_div_iff₀ hM).mp hq)
  exact ⟨join,hc,zero,one,dist_join,range_join,tripod⟩

variable [DecidableEq E]

def treeHull (A : Finset E) : Set E :=
  {z | ∃ a ∈ A, ∃ b ∈ A, z ∈ treeInterval a b}

private theorem treeHull_mono : Monotone (treeHull (E := E)) :=
  fun _ _ h _ ⟨a,ha,b,hb,hz⟩ => ⟨a,h ha,b,h hb,hz⟩

private theorem interval_self (a : E) : treeInterval a a = {a} := by
  ext z
  simp only [treeInterval,mem_setOf_eq,dist_self,mem_singleton_iff]
  rw [dist_comm a z]
  exact ⟨fun h => dist_eq_zero.mp (by linarith),fun h => by rw [h,dist_self,add_zero]⟩

private theorem interval_left (a b : E) : a ∈ treeInterval a b := by
  simp [treeInterval]

private theorem interval_right (a b : E) : b ∈ treeInterval a b := by
  simp [treeInterval]

private theorem interval_symm (a b : E) : treeInterval a b = treeInterval b a := by
  ext z
  simp only [treeInterval,mem_setOf_eq]
  rw [dist_comm a z,dist_comm z b,dist_comm a b,add_comm]

private theorem interval_initial {a b z : E} (hz : z ∈ treeInterval a b) :
    treeInterval a z ⊆ treeInterval a b := by
  intro w hw
  change dist a z + dist z b = dist a b at hz
  change dist a w + dist w z = dist a z at hw
  change dist a w + dist w b = dist a b
  linarith [dist_triangle a w b,dist_triangle w z b]

private theorem label_mem_treeHull {A : Finset E} {a : E} (ha : a ∈ A) :
    a ∈ treeHull A :=
  ⟨a,ha,a,ha,interval_left a a⟩

private theorem treeHull_singleton (a : E) : treeHull {a} = {a} := by
  ext z
  simp [treeHull,interval_self]

private theorem treeHull_pair (a b : E) : treeHull {a,b} = treeInterval a b := by
  apply Subset.antisymm
  · rintro z ⟨u,hu,v,hv,hz⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · rw [interval_self] at hz
      rw [mem_singleton_iff.mp hz]
      exact interval_left _ _
    · exact hz
    · rw [interval_symm] at hz
      exact hz
    · rw [interval_self] at hz
      rw [mem_singleton_iff.mp hz]
      exact interval_right _ _
  · exact fun z hz => ⟨a,Finset.mem_insert_self _ _,b,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b),hz⟩

variable (T : RealTreeSegments E)

include T in
theorem treeHull_isCompact (A : Finset E) : IsCompact (treeHull A) := by
  have he : treeHull A = ⋃ a : A, ⋃ b : A, treeInterval a.1 b.1 := by
    ext z
    simp [treeHull,Subtype.exists]
  rw [he]
  refine isCompact_iUnion (fun a => isCompact_iUnion fun b => ?_)
  rw [← T.range_join]
  exact isCompact_range (T.continuous_join.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

include T in
/-- Finite unions of tree intervals are geodesically convex when all label pairs are used. -/
theorem treeHull_interval_subset {A : Finset E} {x y : E}
    (hx : x ∈ treeHull A) (hy : y ∈ treeHull A) :
    treeInterval x y ⊆ treeHull A := by
  obtain ⟨a,ha,b,hb,hx⟩ := hx
  obtain ⟨c,hc,d,hd,hy⟩ := hy
  have hxa : treeInterval x a ⊆ treeHull A := by
    rw [interval_symm x a]
    exact fun _ h => ⟨a,ha,b,hb,interval_initial hx h⟩
  have hcy : treeInterval c y ⊆ treeHull A :=
    fun _ h => ⟨c,hc,d,hd,interval_initial hy h⟩
  exact (T.tripod x y a).trans (union_subset hxa
    ((T.tripod a y c).trans (union_subset (fun _ h => ⟨a,ha,c,hc,h⟩) hcy)))

include T in
theorem treeHull_isLeast (A : Finset E) :
    IsLeast {S : Set E | (A : Set E) ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ S, treeInterval x y ⊆ S}
      (treeHull A) := by
  refine ⟨⟨fun _ hx => label_mem_treeHull hx,fun _ hx _ hy => treeHull_interval_subset T hx hy⟩,?_⟩
  intro S hS x hx
  obtain ⟨a,ha,b,hb,h⟩ := hx
  exact hS.2 a (hS.1 ha) b (hS.1 hb) h

def RealTreeSegments.hullInterpolation : HullInterpolation (treeHull (E := E)) where
  join := T.join
  continuous_join := T.continuous_join
  zero := T.zero
  one := T.one
  mono := treeHull_mono
  label_mem := label_mem_treeHull
  join_mem := fun {A} {x y} hx hy t => treeHull_interval_subset T hx hy
    ((T.range_join x y) ▸ mem_range_self t)

variable {D : Type*} [DecidableEq D] (v : D ↪ E)

def treeHullOn (A : Finset D) : Set E := treeHull (A.map v)

private theorem treeHullOn_mono : Monotone (treeHullOn v) :=
  fun _ _ h => treeHull_mono (by simpa using h)

include T in
private theorem ordinary_tree_suff {adm : Set E → Prop}
    (hs : ∀ {n : ℕ} (f : stdSimplex ℝ (Fin (n+1)) → E) (G : D → Set E) (j : Fin (n+1) → D),
      Continuous f → (∀ d, adm (G d)) →
      Covers Face (fun i => f ⁻¹' G (j i)) → ∃ p, ∀ i, f p ∈ G (j i)) :
    Principle (treeHullOn v) adm := by
  classical
  intro G hG hcover A hA
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hA)
  let k : Fin (n+1) ≃ A := (A.equivFinOfCardEq hn).symm
  let j : Fin (n+1) ↪ D := k.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨e,he,hm⟩ := T.hullInterpolation.exists_face_map n (v ∘ j)
  have hc : Covers Face (fun i => e ⁻¹' G (j i)) := by
    intro B hB p hp
    have hb : B.image (v ∘ j) = (B.map j).map v := by
      simp [Finset.map_eq_image,Finset.image_image]
    have hx := hm p B hp
    rw [hb] at hx
    obtain ⟨d,hd,hgd⟩ := hcover (B.map j) hB.map hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
    exact ⟨i,hi,hgd⟩
  obtain ⟨p,hp⟩ := hs e G j he hG hc
  exact ⟨e p,fun d hd => by simpa [j,k] using hp (k.symm ⟨d,hd⟩)⟩

include T in
theorem ordinary_tree_principles :
    Principle (treeHullOn v) IsClosed ∧ Principle (treeHullOn v) IsOpen := by
  constructor
  · apply ordinary_tree_suff T v
    intro n f G j hf hG hcov
    obtain ⟨p,hp⟩ := simplex_principles.1 _ (fun i => (hG (j i)).preimage hf)
      hcov Finset.univ Finset.univ_nonempty
    exact ⟨p,fun i => hp i (Finset.mem_univ _)⟩
  · apply ordinary_tree_suff T v
    intro n f G j hf hG hcov
    obtain ⟨p,hp⟩ := simplex_principles.2 _ (fun i => (hG (j i)).preimage hf)
      hcov Finset.univ Finset.univ_nonempty
    exact ⟨p,fun i => hp i (Finset.mem_univ _)⟩

private def secondCoordinate (p : stdSimplex ℝ (Fin 2)) : I :=
  ⟨p.1 1,p.2.1 1,by
    have h := p.2.2
    rw [Fin.sum_univ_two] at h
    linarith [p.2.1 0]⟩

private theorem simplex_two_sum (p : stdSimplex ℝ (Fin 2)) : p.1 0 + p.1 1 = 1 := by
  simpa only [Fin.sum_univ_two] using p.2.2

private def segmentPoint (t : I) : stdSimplex ℝ (Fin 2) :=
  ⟨![1-(t : ℝ),(t : ℝ)],by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr t.2.2
      · exact t.2.1
    · rw [Fin.sum_univ_two]
      change (1-(t : ℝ))+(t : ℝ) = 1
      ring⟩

private theorem second_segmentPoint (t : I) : secondCoordinate (segmentPoint t) = t :=
  Subtype.ext rfl

private theorem continuous_secondCoordinate : Continuous secondCoordinate :=
  ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _

private def pairLabels {a b : D} (hab : a ≠ b) : Fin 2 ↪ D where
  toFun := ![a,b]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab h).elim
    · exact (hab h.symm).elim
    · rfl

private theorem pairLabels_full {a b : D} (hab : a ≠ b) :
    Finset.univ.map (pairLabels hab) = {a,b} := by
  ext d
  simp only [Finset.mem_map,Finset.mem_univ,true_and,Fin.exists_fin_two,
    Finset.mem_insert,Finset.mem_singleton]
  change (a = d ∨ b = d) ↔ d = a ∨ d = b
  simp [eq_comm]

private def segmentSimplex (a b : E) (p : stdSimplex ℝ (Fin 2)) : E :=
  T.join (a,b,secondCoordinate p)

private theorem segmentSimplex_continuous (a b : E) : Continuous (segmentSimplex T a b) :=
  T.continuous_join.comp (continuous_const.prodMk
    (continuous_const.prodMk continuous_secondCoordinate))

private theorem segmentSimplex_injective {a b : E} (hab : a ≠ b) :
    Function.Injective (segmentSimplex T a b) := by
  intro u w h
  have hd := T.dist_join a b (secondCoordinate u) (secondCoordinate w)
  change dist (segmentSimplex T a b u) (segmentSimplex T a b w) = _ at hd
  rw [h,dist_self,eq_comm,mul_eq_zero] at hd
  have h1 : u.1 1 = w.1 1 := sub_eq_zero.mp
    (abs_eq_zero.mp (hd.resolve_right (dist_ne_zero.mpr hab)))
  apply Subtype.ext
  funext i
  fin_cases i
  · change u.1 0 = w.1 0
    linarith [simplex_two_sum u,simplex_two_sum w]
  · exact h1

private theorem pair_face_cover {a b : D} (hab : a ≠ b) (B : Finset (Fin 2)) (hB : B.Nonempty) :
    treeHullOn v (B.map (pairLabels hab)) ⊆ segmentSimplex T (v a) (v b) '' Face B := by
  classical
  by_cases h0 : 0 ∈ B <;> by_cases h1 : 1 ∈ B
  · have he : B = Finset.univ := Finset.eq_univ_of_forall (fun i => by fin_cases i <;> assumption)
    subst B
    rw [pairLabels_full,treeHullOn,Finset.map_insert,Finset.map_singleton,treeHull_pair]
    intro x hx
    obtain ⟨t,ht⟩ := mem_range.mp ((T.range_join _ _).symm ▸ hx)
    exact ⟨segmentPoint t,fun i hi => (hi (Finset.mem_univ i)).elim,
      by simpa only [segmentSimplex,second_segmentPoint] using ht⟩
  · have he : B = {0} := by
      ext i
      fin_cases i <;> simp [h0,h1]
    subst B
    rw [treeHullOn,Finset.map_singleton,Finset.map_singleton,treeHull_singleton]
    intro x hx
    have hx' : x = v a := mem_singleton_iff.mp hx
    refine ⟨segmentPoint 0,?_,by rw [segmentSimplex,second_segmentPoint,T.zero,hx']⟩
    intro i hi
    fin_cases i
    · exact (hi (by simp)).elim
    · rfl
  · have he : B = {1} := by
      ext i
      fin_cases i <;> simp [h0,h1]
    subst B
    rw [treeHullOn,Finset.map_singleton,Finset.map_singleton,treeHull_singleton]
    intro x hx
    have hx' : x = v b := mem_singleton_iff.mp hx
    refine ⟨segmentPoint 1,?_,by rw [segmentSimplex,second_segmentPoint,T.one,hx']⟩
    intro i hi
    fin_cases i
    · norm_num [segmentPoint]
    · exact (hi (by simp)).elim
  · obtain ⟨i,hi⟩ := hB
    exact False.elim (by fin_cases i <;> contradiction)

private theorem interval_point_of_missing {a b : E} {x : E}
    (hx : x ∈ treeInterval a b) (ha : x ≠ a) (hb : x ≠ b) :
    ∃ p : stdSimplex ℝ (Fin 2), (∀ i, 0 < p.1 i) ∧ segmentSimplex T a b p = x := by
  obtain ⟨t,ht⟩ := mem_range.mp ((T.range_join _ _).symm ▸ hx)
  have h0 : (t : ℝ) ≠ 0 := fun h =>
    ha (by simpa only [show t = (0 : I) from Subtype.ext h,T.zero] using ht.symm)
  have h1 : (t : ℝ) ≠ 1 := fun h =>
    hb (by simpa only [show t = (1 : I) from Subtype.ext h,T.one] using ht.symm)
  refine ⟨segmentPoint t,fun i => ?_,by simpa only [segmentSimplex,second_segmentPoint] using ht⟩
  fin_cases i
  · exact sub_pos.mpr (lt_of_le_of_ne t.2.2 h1)
  · exact lt_of_le_of_ne t.2.1 (Ne.symm h0)

variable (Γ : Finset D → Set E)
  (hne : ∀ A : Finset D, A.Nonempty → (Γ A).Nonempty)
  (hΓ : ∀ A : Finset D, A.Nonempty → Γ A ⊆ treeHullOn v A)

include hΓ in
private theorem saturation_subset_treeHull (A : Finset D) :
    saturation Γ A ⊆ treeHullOn v A :=
  fun _ ⟨B,hB,hBn,hx⟩ => treeHullOn_mono v hB (hΓ B hBn hx)

include hne hΓ in
private theorem label_mem_saturation {A : Finset D} {a : D} (ha : a ∈ A) :
    v a ∈ saturation Γ A := by
  obtain ⟨x,hx⟩ := hne {a} (Finset.singleton_nonempty _)
  have h := hΓ {a} (Finset.singleton_nonempty _) hx
  rw [treeHullOn,Finset.map_singleton,treeHull_singleton] at h
  exact ⟨{a},Finset.singleton_subset_iff.mpr ha,Finset.singleton_nonempty _,
    mem_singleton_iff.mp h ▸ hx⟩

include hne hΓ

private theorem missing_tree_segment {A : Finset D} {x : E} (hx : x ∈ treeHullOn v A)
    (hmiss : x ∉ saturation Γ A) :
    ∃ (a b : D) (hab : a ≠ b) (p : stdSimplex ℝ (Fin 2)),
      a ∈ A ∧ b ∈ A ∧ (∀ i, 0 < p.1 i) ∧ segmentSimplex T (v a) (v b) p = x := by
  obtain ⟨u,hu,w,hw,huw⟩ := hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
  have hxa : x ≠ v a := fun he => hmiss (he.symm ▸ label_mem_saturation v Γ hne hΓ ha)
  have hxb : x ≠ v b := fun he => hmiss (he.symm ▸ label_mem_saturation v Γ hne hΓ hb)
  have hab : a ≠ b := by
    rintro rfl
    rw [interval_self] at huw
    exact hxa (mem_singleton_iff.mp huw)
  obtain ⟨p,hp,he⟩ := interval_point_of_missing T huw hxa hxb
  exact ⟨a,b,hab,p,ha,hb,hp,he⟩

include T in
theorem tree_subhull_open_iff :
    Principle Γ IsOpen ↔ ∀ A, A.Nonempty → saturation Γ A = treeHullOn v A := by
  classical
  constructor
  · intro hh A _
    apply (saturation_subset_treeHull v Γ hΓ A).antisymm
    intro x hx
    by_contra hm
    obtain ⟨a,b,hab,p,ha,hb,hp,rfl⟩ := missing_tree_segment T v Γ hne hΓ hx hm
    let j := pairLabels hab
    let e := segmentSimplex T (v a) (v b)
    have hlocal : e p ∉ Γ (Finset.univ.map j) := by
      intro hl
      exact hm ⟨_,by simpa [j,pairLabels_full,Finset.insert_subset_iff,ha,hb],
        Finset.univ_nonempty.map,hl⟩
    obtain ⟨G,hG,hc,hEmpty⟩ := open_missing_point e (segmentSimplex_continuous T _ _)
      (segmentSimplex_injective T (v.injective.ne hab)) (fun B => Γ (B.map j)) p hp
      (fun B hB => (hΓ _ hB.map).trans (pair_face_cover T v hab B hB)) hlocal
    exact not_principle_of_restricted_witness Γ j IsOpen isOpen_univ G hG hc hEmpty hh
  · intro h G hG hc
    apply (ordinary_tree_principles T v).2 G hG
    intro A hA x hx
    rw [← h A hA] at hx
    exact (covers_saturation_iff Γ G).mpr hc A hA hx

include T in
theorem tree_subhull_closed_iff :
    Principle Γ IsClosed ↔ ∀ A, A.Nonempty → closure (saturation Γ A) = treeHullOn v A := by
  classical
  constructor
  · intro hh A _
    apply (closure_minimal (saturation_subset_treeHull v Γ hΓ A)
      (treeHull_isCompact T _).isClosed).antisymm
    intro x hx
    by_contra hm
    obtain ⟨a,b,hab,p,ha,hb,hp,rfl⟩ :=
      missing_tree_segment T v Γ hne hΓ hx (fun h => hm (subset_closure h))
    let j := pairLabels hab
    let e := segmentSimplex T (v a) (v b)
    have hlocal : e p ∉ closure (Γ (Finset.univ.map j)) := by
      intro hl
      apply hm (closure_mono _ hl)
      intro y hy
      exact ⟨_,by simpa [j,pairLabels_full,Finset.insert_subset_iff,ha,hb],
        Finset.univ_nonempty.map,hy⟩
    obtain ⟨G,hG,hc,hEmpty⟩ := closed_missing_point e (segmentSimplex_continuous T _ _)
      (segmentSimplex_injective T (v.injective.ne hab)) (fun B => Γ (B.map j)) p hp
      (fun B hB => (hΓ _ hB.map).trans (pair_face_cover T v hab B hB))
      (fun B hB => hne _ hB.map) hlocal
    exact not_principle_of_restricted_witness Γ j IsClosed isClosed_univ G hG hc hEmpty hh
  · intro h G hG hc
    apply (ordinary_tree_principles T v).1 G hG
    intro A hA x hx
    let S := ⋃ i : A, G i.1
    have hS : IsClosed S := isClosed_iUnion_of_finite fun i => hG i.1
    have hsat : saturation Γ A ⊆ S := fun y hy => by
      obtain ⟨i,hi,hgi⟩ := (covers_saturation_iff Γ G).mpr hc A hA hy
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hgi⟩
    have hxS := closure_minimal hsat hS (h A hA ▸ hx)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxS
    exact ⟨i,i.2,hi⟩

end

end KKM.Subhull
