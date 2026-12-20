import ComplexHullFiniteStages

/-! Intrinsic complex hyperbolic planes in the global negative-line model. -/

open Complex Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization unitInterval

namespace KKM.ComplexHyperbolic

open HullStageDescent ComplexHullBoundary

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

noncomputable local instance : MetricSpace (Point E) := metricSpace
noncomputable local instance : MetricSpace (Point F) := metricSpace

section Embedding

variable (L : Lift F →ₗ[ℂ] Lift E)
  (hL : ∀ u v, pair (L u) (L v) = pair u v)

def mapNegativeUnit (a : NegativeUnit F) : NegativeUnit E :=
  ⟨L a.val, (hL _ _).trans a.property⟩

/-- A Hermitian-form-preserving linear map acts on negative rays. -/
noncomputable def mapPoint (p : Point F) : Point E := point (mapNegativeUnit L hL (unitRep p))

@[simp] theorem mapPoint_point (a : NegativeUnit F) :
    mapPoint L hL (point a) = point (mapNegativeUnit L hL a) := by
  have h := congrArg Subtype.val (point_unitRep (point a))
  obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  apply Subtype.ext
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨k, by
    change k • L a.val = L (unitRep (point a)).val
    rw [← hk,map_smul]⟩

theorem isometry_mapPoint : Isometry (mapPoint L hL) := by
  intro p q
  rw [edist_dist,edist_dist]
  congr 1
  change chDist (point (mapNegativeUnit L hL (unitRep p))) (point (mapNegativeUnit L hL (unitRep q))) =
    chDist p q
  rw [chDist_point_arcCosh]
  have hr := chDist_point_arcCosh (unitRep p) (unitRep q)
  rw [point_unitRep,point_unitRep] at hr
  rw [hr]
  congr 2
  exact hL _ _

/-- Distance uniqueness identifies the intrinsic chord with the ambient
minimizing chord, at the same fraction of its length. -/
theorem mapPoint_chordFraction (p q : Point F) (t : I) :
    mapPoint L hL (chordFraction p q t) = chordFraction (mapPoint L hL p) (mapPoint L hL q) t := by
  have h := isometry_mapPoint L hL
  apply Eq.symm
  apply chordFraction_unique t
  · simpa only [h.dist_eq] using (chordFraction_dist p q t).1
  · simpa only [h.dist_eq] using (chordFraction_dist p q t).2

theorem image_stage_mapPoint (G : Set (Point F)) (n : ℕ) :
    mapPoint L hL '' stage chordFraction G n =
      stage chordFraction (mapPoint L hL '' G) n :=
  image_stage_of_interpolation _ _ _ _ (mapPoint_chordFraction L hL) n

theorem image_ordinaryHull_mapPoint (G : Set (Point F)) :
    mapPoint L hL '' ordinaryGeodesicHull G =
      ordinaryGeodesicHull (mapPoint L hL '' G) := by
  rw [← chordFraction_hull_eq_ordinary,← chordFraction_hull_eq_ordinary]
  exact image_hull_of_interpolation _ _ _ _ (mapPoint_chordFraction L hL)

theorem isCompact_ordinaryHull_mapPoint_iff (G : Set (Point F)) :
    IsCompact (ordinaryGeodesicHull (mapPoint L hL '' G)) ↔
      IsCompact (ordinaryGeodesicHull G) := by
  rw [← image_ordinaryHull_mapPoint]
  exact (isometry_mapPoint L hL).isEmbedding.isInducing.isCompact_iff.symm

end Embedding

private def origin : NegativeUnit E := ⟨(1,0),by simp [pair]⟩

/-- Reflection across the Hermitian orthogonal complement of a nonisotropic vector. -/
private noncomputable def reflection (v : Lift E) : Lift E →ₗ[ℂ] Lift E :=
  LinearMap.id - ((2 / pair v v) •
    (show Lift E →ₗ[ℂ] ℂ from {
      toFun := fun w => pair w v
      map_add' := fun x y => pair_add_left x y v
      map_smul' := fun a x => pair_smul_left a x v })).smulRight v

private theorem reflection_apply (v w : Lift E) :
    reflection v w = w - ((2 / pair v v) * pair w v) • v := rfl

private theorem pair_reflection (v : Lift E) (hv : pair v v ≠ 0) (u w : Lift E) :
    pair (reflection v u) (reflection v w) = pair u w := by
  have hr : conj (pair v v) = pair v v := (pair_conj v v).symm
  simp only [reflection_apply,pair_sub_left,pair_sub_right,pair_smul_left,pair_smul_right,
    map_mul,map_div₀,map_ofNat,hr,← pair_conj w v]
  field_simp
  ring

private theorem reflection_involutive (v : Lift E) (hv : pair v v ≠ 0) (w : Lift E) :
    reflection v (reflection v w) = w := by
  have he : pair (reflection v w) v = -pair w v := by
    simp only [reflection_apply,pair_sub_left,pair_smul_left]
    field_simp
    ring
  nth_rw 1 [reflection_apply]
  rw [he,reflection_apply,mul_neg,neg_smul,sub_neg_eq_add,sub_add_cancel]

private theorem reflection_origin (a : NegativeUnit E)
    (ha : pair a.val (origin (E := E)).val = conj (pair a.val (origin (E := E)).val))
    (hn : (pair a.val (origin (E := E)).val).re < 0) :
    let v := a.val + (origin (E := E)).val
    pair v v ≠ 0 ∧ reflection v (origin (E := E)).val = -a.val := by
  let o := (origin (E := E)).val
  let v := a.val + o
  have hpo : pair o a.val = pair a.val o := (pair_conj a.val o).trans ha.symm
  have h : pair v v = 2 * pair o v := by
    have h₁ := a.property
    have h₂ := (origin (E := E)).property
    change pair o o = -1 at h₂
    simp only [v,pair_add_left,pair_add_right,hpo,h₁,h₂]
    ring
  have hv : pair o v ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [v,pair_add_right,hpo,show pair o o = -1 from (origin (E := E)).property,
      add_re,neg_re,one_re,zero_re] at hr
    linarith
  refine ⟨h.symm ▸ mul_ne_zero (by norm_num) hv,?_⟩
  rw [reflection_apply,h,show 2 / (2 * pair o v) * pair o v = 1 by field_simp,one_smul]
  simp [v,sub_add_eq_add_sub,sub_self]

/-- Extend a subspace to any prescribed dimension between its dimension
and the dimension of the ambient space. -/
theorem _root_.KKM.ComplexHullBoundary.extendSubspace [FiniteDimensional ℂ E] (P : Submodule ℂ E) (k : ℕ)
    (hp : Module.finrank ℂ P ≤ k) (hk : k ≤ Module.finrank ℂ E) :
    ∃ D : Submodule ℂ E, P ≤ D ∧ Module.finrank ℂ D = k := by
  induction k generalizing P with
  | zero => exact ⟨P,le_rfl,Nat.eq_zero_of_le_zero hp⟩
  | succ k ih =>
    by_cases h : Module.finrank ℂ P = k+1
    · exact ⟨P,le_rfl,h⟩
    obtain ⟨D,hPD,hD⟩ := ih P (by omega) (by omega)
    obtain ⟨u,hu⟩ := D.exists_of_finrank_lt (by omega : Module.finrank ℂ D < Module.finrank ℂ E)
    have hne : u ≠ 0 := fun he => hu 1 one_ne_zero (he ▸ by simp)
    let U := Submodule.span ℂ ({u} : Set E)
    have hd : Disjoint D U := by
      rw [Submodule.disjoint_def]
      intro v hv hv'
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv'
      by_cases ha : a = 0
      · simp [ha]
      · exact (hu a ha hv).elim
    refine ⟨D ⊔ U,hPD.trans le_sup_left,?_⟩
    have e := Submodule.finrank_sup_add_finrank_inf_eq D U
    rw [hd.eq_bot,finrank_bot,add_zero,hD,show Module.finrank ℂ U = 1 from
      finrank_span_singleton hne] at e
    exact e

private def spatialInclusion (D : Submodule ℂ E) : Lift D →ₗ[ℂ] Lift E :=
  (LinearMap.id : ℂ →ₗ[ℂ] ℂ).prodMap D.subtype

private theorem pair_spatialInclusion (D : Submodule ℂ E) (u v : Lift D) :
    pair (spatialInclusion D u) (spatialInclusion D v) = pair u v := rfl

/-- Every triple in CHⁿ, n ≥ 2, lies on an isometrically embedded
negative-line model of CH². -/
theorem exists_complexPlane [FiniteDimensional ℂ E] (hd : 2 ≤ Module.finrank ℂ E)
    (x y z : Point E) :
    ∃ (D : Submodule ℂ E), Module.finrank ℂ D = 2 ∧
      ∃ (L : Lift D →ₗ[ℂ] Lift E) (hL : ∀ u v, pair (L u) (L v) = pair u v)
        (a b c : NegativeUnit D),
        point (mapNegativeUnit L hL a) = x ∧ point (mapNegativeUnit L hL b) = y ∧
          point (mapNegativeUnit L hL c) = z := by
  let o : NegativeUnit E := origin
  obtain ⟨A,hA,hAo⟩ := exists_aligned_unit o (unitRep x)
  have hx : point A = x := hA.trans (point_unitRep x)
  let B := unitRep y
  let C := unitRep z
  let v := A.val + o.val
  have hs := reflection_origin A (by
    change pair A.val o.val = conj (pair A.val o.val)
    rw [hAo,map_neg,conj_ofReal]) (by
    change (pair A.val o.val).re < 0
    rw [hAo,neg_re,ofReal_re]
    exact neg_neg_of_pos (Real.cosh_pos _))
  have hv : pair v v ≠ 0 := hs.1
  let R := reflection v
  have hR := pair_reflection v hv
  have hInv := reflection_involutive v hv
  have hO : R o.val = -A.val := hs.2
  have hX : R A.val = -o.val := by
    have he := hInv o.val
    change R (R o.val) = o.val at he
    rw [hO,map_neg,neg_eq_iff_eq_neg] at he
    exact he
  let P := Submodule.span ℂ ({(R B.val).2,(R C.val).2} : Set E)
  have hp : Module.finrank ℂ P ≤ 2 := by
    classical
    let s : Finset E := {(R B.val).2,(R C.val).2}
    have hsP : P = Submodule.span ℂ (s : Set E) := by simp [P,s]
    rw [hsP]
    exact (finrank_span_finset_le_card s).trans (by
      simpa [s] using (Finset.card_insert_le (s := {(R C.val).2}) (a := (R B.val).2)))
  obtain ⟨D,hPD,hD⟩ := extendSubspace P 2 hp hd
  let L := R.comp (spatialInclusion D)
  have hL (u w : Lift D) : pair (L u) (L w) = pair u w :=
    (hR _ _).trans (pair_spatialInclusion D u w)
  have liftBack (d : NegativeUnit E) (hm : (R d.val).2 ∈ D) :
      ∃ e : NegativeUnit D, L e.val = d.val := by
    let w : Lift D := ((R d.val).1,⟨(R d.val).2,hm⟩)
    have hw : spatialInclusion D w = R d.val := rfl
    refine ⟨⟨w,?_⟩,?_⟩
    · rw [← pair_spatialInclusion D,hw,hR,d.property]
    · change R (spatialInclusion D w) = d.val
      rw [hw]
      exact hInv _
  obtain ⟨a,ha⟩ := liftBack A (by rw [hX]; change -(0:E) ∈ D; simp)
  obtain ⟨b,hb⟩ := liftBack B (hPD (Submodule.subset_span (by simp)))
  obtain ⟨c,hc⟩ := liftBack C (hPD (Submodule.subset_span (by simp)))
  have hpoint (a : NegativeUnit D) (d : NegativeUnit E) (e : L a.val = d.val) :
      point (mapNegativeUnit L hL a) = point d := by
    congr 1
    exact Subtype.ext e
  exact ⟨D,hD,L,hL,a,b,c,(hpoint a A ha).trans hx,(hpoint b B hb).trans (point_unitRep y),
    (hpoint c C hc).trans (point_unitRep z)⟩

private theorem injective_of_pair (L : Lift F →ₗ[ℂ] Lift E)
    (hL : ∀ u v, pair (L u) (L v) = pair u v) : Function.Injective L := by
  intro u v e
  have h (w : Lift F) : pair u w = pair v w := by rw [← hL,← hL,e]
  have h₁ : u.1 = v.1 := by simpa [pair] using h (1,0)
  have h₂ : u.2 - v.2 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_right,sub_eq_zero]
    simpa [pair] using h (0,u.2-v.2)
  exact Prod.ext h₁ (sub_eq_zero.mp h₂)

private theorem scalar_of_point_eq {a b : NegativeUnit E} (h : point a = point b) :
    ∃ k : ℂ, k ≠ 0 ∧ a.val = k • b.val := by
  obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp (congrArg Subtype.val h)
  exact ⟨k,Units.ne_zero k,hk.symm⟩

theorem span_three_scale (a b c : Lift E) {k l m : ℂ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0) :
    Submodule.span ℂ ({k • a,l • b,m • c} : Set (Lift E)) =
      Submodule.span ℂ ({a,b,c} : Set (Lift E)) := by
  have scale_mem (P : Submodule ℂ (Lift E)) (v : Lift E) (d : ℂ) (hd : d ≠ 0) :
      d • v ∈ P ↔ v ∈ P := by
    refine ⟨fun h => ?_,P.smul_mem d⟩
    simpa only [smul_smul,inv_mul_cancel₀ hd,one_smul] using P.smul_mem d⁻¹ h
  apply le_antisymm
  · rw [Submodule.span_le]
    simp only [insert_subset_iff,singleton_subset_iff]
    refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
  · rw [Submodule.span_le]
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨(scale_mem _ _ _ hk).mp (Submodule.subset_span (by simp)),
      (scale_mem _ _ _ hl).mp (Submodule.subset_span (by simp)),
      (scale_mem _ _ _ hm).mp (Submodule.subset_span (by simp))⟩

theorem scale_gram (a b c : Lift E) {k l m : ℂ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0) :
    (gramCycle form (k • a) (l • b) (m • c)).im = 0 ↔ (gramCycle form a b c).im = 0 := by
  rw [gramCycle_phase,im_ofReal_mul,mul_eq_zero]
  exact or_iff_right (mul_ne_zero
    (mul_ne_zero (normSq_pos.mpr hk).ne' (normSq_pos.mpr hl).ne')
    (normSq_pos.mpr hm).ne')

set_option maxHeartbeats 1000000 in
private theorem rank_criterion_of_intrinsic [FiniteDimensional ℂ F]
    (hDim : Module.finrank ℂ F = 2) {a b c : Point F} :
    (InComplexLine ({(unitRep a).val,(unitRep b).val,(unitRep c).val} : Set (Lift F)) ∨
      InTotallyRealPlane form ({(unitRep a).val,(unitRep b).val,(unitRep c).val} : Set (Lift F))) ↔
    Module.finrank ℂ (Submodule.span ℂ
      ({(unitRep a).val,(unitRep b).val,(unitRep c).val} : Set (Lift F))) ≤ 2 ∨
      (gramCycle form (unitRep a).val (unitRep b).val (unitRep c).val).im = 0 := by
  let S : Set (Lift F) := {(unitRep a).val,(unitRep b).val,(unitRep c).val}
  let P := Submodule.span ℂ S
  have hd : Module.finrank ℂ (Lift F) = 3 := by
    rw [Module.finrank_prod,Module.finrank_self,hDim]
  have hne : (unitRep a).val ≠ 0 := by
    intro h
    have he := (unitRep a).property
    rw [h,pair_zero_left] at he
    norm_num at he
  have hl : InComplexLine S ↔ P ≠ ⊤ :=
    inComplexLine_iff_span_ne_top hd ⟨(unitRep a).val,by simp [S],hne⟩
  have hrank : P ≠ ⊤ ↔ Module.finrank ℂ P ≤ 2 := by
    constructor
    · intro hm
      have h := Submodule.finrank_lt hm
      omega
    · intro hm e
      rw [e,finrank_top,hd] at hm
      omega
  constructor
  · rintro (h | h)
    · exact Or.inl (hrank.mp (hl.mp h))
    · exact Or.inr (gramCycle_im_eq_zero_of_real_plane (V := Lift F) (form (E := F))
        (a := (unitRep a).val) (b := (unitRep b).val) (c := (unitRep c).val) h)
  · rintro (h | h)
    · exact Or.inl (hl.mpr (hrank.mpr h))
    by_cases hP : P = ⊤
    · exact Or.inr (realPlane_of_gramCycle_real (V := Lift F) (form (E := F)) form_hermitian hd
        (s := -1) (a := (unitRep a).val) (b := (unitRep b).val) (c := (unitRep c).val) (by norm_num)
        (pair_ne_zero (unitRep a) (unitRep b)) (pair_ne_zero (unitRep a) (unitRep c)) hP h)
    · exact Or.inl (hl.mpr hP)

/-- The compactness test in terms of any three negative unit lifts. -/
def PlaneCriterion (a b c : NegativeUnit E) : Prop :=
  Module.finrank ℂ (Submodule.span ℂ ({a.val,b.val,c.val} : Set (Lift E))) ≤ 2 ∨
    (gramCycle form a.val b.val c.val).im = 0

theorem planeCriterion_of_point_eq {a b c a' b' c' : NegativeUnit E}
    (ha : point a = point a') (hb : point b = point b') (hc : point c = point c') :
    PlaneCriterion a b c ↔ PlaneCriterion a' b' c' := by
  obtain ⟨k,hk,e₁⟩ := scalar_of_point_eq ha
  obtain ⟨l,hl,e₂⟩ := scalar_of_point_eq hb
  obtain ⟨m,hm,e₃⟩ := scalar_of_point_eq hc
  unfold PlaneCriterion
  rw [e₁,e₂,e₃,span_three_scale _ _ _ hk hl hm,scale_gram _ _ _ hk hl hm]

private theorem planeCriterion_map (L : Lift F →ₗ[ℂ] Lift E)
    (hL : ∀ u v, pair (L u) (L v) = pair u v) (a b c : NegativeUnit F) :
    PlaneCriterion (mapNegativeUnit L hL a) (mapNegativeUnit L hL b) (mapNegativeUnit L hL c) ↔
      PlaneCriterion a b c := by
  let S : Set (Lift F) := {a.val,b.val,c.val}
  have hspan : Submodule.span ℂ ({L a.val,L b.val,L c.val} : Set (Lift E)) =
      (Submodule.span ℂ S).map L := by
    rw [← Submodule.span_image' L]
    simp only [S,image_insert_eq,image_singleton]
  have hrank := ((Submodule.span ℂ S).equivMapOfInjective L (injective_of_pair L hL)).finrank_eq
  unfold PlaneCriterion
  change Module.finrank ℂ (Submodule.span ℂ ({L a.val,L b.val,L c.val} : Set (Lift E))) ≤ 2 ∨
    (gramCycle form (L a.val) (L b.val) (L c.val)).im = 0 ↔ _
  rw [hspan,← hrank]
  simp only [S,gramCycle,form_apply,hL]

private theorem compact_iff_intrinsic [FiniteDimensional ℂ F]
    (hDim : Module.finrank ℂ F = 2) (a b c : Point F) :
    IsCompact (ordinaryGeodesicHull {a,b,c}) ↔ PlaneCriterion (unitRep a) (unitRep b) (unitRep c) :=
  (three_point_hull_isCompact_iff hDim a b c).trans (rank_criterion_of_intrinsic hDim)

set_option maxHeartbeats 1000000 in
/-- Global compactness classification in CHⁿ, n ≥ 2. The two tests are
complex span at most two and reality of the cyclic Hermitian product. -/
theorem three_point_hull_isCompact_iff_planeCriterion [FiniteDimensional ℂ E]
    (hd : 2 ≤ Module.finrank ℂ E) (x y z : Point E) :
    IsCompact (ordinaryGeodesicHull {x,y,z}) ↔ PlaneCriterion (unitRep x) (unitRep y) (unitRep z) := by
  obtain ⟨D,hD,L,hL,a,b,c,ha,hb,hc⟩ := exists_complexPlane hd x y z
  let f := mapPoint L hL
  have hfa : f (point a) = x := (mapPoint_point L hL a).trans ha
  have hfb : f (point b) = y := (mapPoint_point L hL b).trans hb
  have hfc : f (point c) = z := (mapPoint_point L hL c).trans hc
  have hG : f '' ({point a,point b,point c} : Set (Point D)) = {x,y,z} := by
    simp only [image_insert_eq,image_singleton,hfa,hfb,hfc]
  rw [← hG,isCompact_ordinaryHull_mapPoint_iff,compact_iff_intrinsic hD]
  calc
    _ ↔ PlaneCriterion a b c :=
      planeCriterion_of_point_eq (point_unitRep _) (point_unitRep _) (point_unitRep _)
    _ ↔ _ := (planeCriterion_map L hL a b c).symm.trans
      (planeCriterion_of_point_eq (ha.trans (point_unitRep x).symm)
        (hb.trans (point_unitRep y).symm) (hc.trans (point_unitRep z).symm))

/-- Closedness gives the same classification because the ambient closure
of the hull of a finite triple is compact. -/
theorem three_point_hull_isClosed_iff_planeCriterion [FiniteDimensional ℂ E]
    (hd : 2 ≤ Module.finrank ℂ E) (x y z : Point E) :
    IsClosed (ordinaryGeodesicHull {x,y,z}) ↔ PlaneCriterion (unitRep x) (unitRep y) (unitRep z) := by
  rw [← three_point_hull_isCompact_iff_planeCriterion hd]
  exact ⟨fun h => h.closure_eq ▸ ordinaryHull_closure_isCompact (by simp),IsCompact.isClosed⟩

/-- A real hyperbolic two-plane in the ambient lift. The real form is
taken inside its own three-dimensional complex span. -/
def InTotallyRealHyperbolicPlane (S : Set (Lift E)) : Prop :=
  ∃ W : Submodule ℝ (Lift E), Module.finrank ℝ W = 3 ∧
    Module.finrank ℂ (Submodule.span ℂ (W : Set (Lift E))) = 3 ∧
    (∀ u ∈ W, ∀ v ∈ W, (pair u v).im = 0) ∧
    ∀ u ∈ S, ∃ k : ℂ, k ≠ 0 ∧ k • u ∈ W

private theorem geometric_planes_of_intrinsic [FiniteDimensional ℂ F]
    (hd : Module.finrank ℂ F = 2) (L : Lift F →ₗ[ℂ] Lift E)
    (hL : ∀ u v, pair (L u) (L v) = pair u v) (a b c : Point F)
    (h : InComplexLine ({(unitRep a).val,(unitRep b).val,(unitRep c).val} : Set (Lift F)) ∨
      InTotallyRealPlane form ({(unitRep a).val,(unitRep b).val,(unitRep c).val} : Set (Lift F))) :
    InComplexLine ({(unitRep (mapPoint L hL a)).val,(unitRep (mapPoint L hL b)).val,
      (unitRep (mapPoint L hL c)).val} : Set (Lift E)) ∨
    InTotallyRealHyperbolicPlane ({(unitRep (mapPoint L hL a)).val,(unitRep (mapPoint L hL b)).val,
      (unitRep (mapPoint L hL c)).val} : Set (Lift E)) := by
  let f := mapPoint L hL
  have hF (d : Point F) : ∃ k : ℂ, k ≠ 0 ∧ (unitRep (f d)).val = k • L (unitRep d).val :=
    scalar_of_point_eq (point_unitRep (f d))
  have hi := injective_of_pair L hL
  rcases h with ⟨P,hP,hS⟩ | ⟨W,hW,hspan,hreal,hS⟩
  · left
    refine ⟨P.map L,((P.equivMapOfInjective L hi).finrank_eq).symm.trans hP,?_⟩
    have hm (d : Point F) (h : (unitRep d).val ∈ P) : (unitRep (f d)).val ∈ P.map L := by
      obtain ⟨k,_,e⟩ := hF d
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem h)
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hm a (hS (by simp)),hm b (hS (by simp)),hm c (hS (by simp))⟩
  · right
    let R := L.restrictScalars ℝ
    have hRank := ((Submodule.span ℂ (W : Set (Lift F))).equivMapOfInjective L hi).finrank_eq
    have hdim : Module.finrank ℂ (Lift F) = 3 := by
      rw [Module.finrank_prod,Module.finrank_self,hd]
    have he : Module.finrank ℂ (Submodule.span ℂ (W.map R : Set (Lift E))) = 3 := by
      rw [Submodule.map_coe]
      change Module.finrank ℂ (Submodule.span ℂ (L '' (W : Set (Lift F)))) = 3
      rw [Submodule.span_image,← hRank,hspan,finrank_top,hdim]
    refine ⟨W.map R,((W.equivMapOfInjective R hi).finrank_eq).symm.trans hW,he,?_,?_⟩
    · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      simpa only [R,LinearMap.restrictScalars_apply,hL,form_apply] using hreal u hu v hv
    · have hm (d : Point F) (h : ∃ l : ℂ, l ≠ 0 ∧ l • (unitRep d).val ∈ W) :
          ∃ q : ℂ, q ≠ 0 ∧ q • (unitRep (f d)).val ∈ W.map R := by
        obtain ⟨k,hk,e⟩ := hF d
        obtain ⟨l,hl,hw⟩ := h
        refine ⟨l*k⁻¹,mul_ne_zero hl (inv_ne_zero hk),?_⟩
        rw [e,smul_smul,mul_assoc,inv_mul_cancel₀ hk,mul_one,← map_smul]
        exact Submodule.mem_map_of_mem (f := R) hw
      intro u hu
      rcases (show u = (unitRep (f a)).val ∨ u = (unitRep (f b)).val ∨
          u = (unitRep (f c)).val from by simpa only [f,mem_insert_iff,mem_singleton_iff] using hu)
        with rfl | rfl | rfl
      · exact hm a (hS _ (by simp))
      · exact hm b (hS _ (by simp))
      · exact hm c (hS _ (by simp))

private theorem planeCriterion_of_geometric [FiniteDimensional ℂ E] {a b c : NegativeUnit E}
    (h : InComplexLine ({a.val,b.val,c.val} : Set (Lift E)) ∨
      InTotallyRealHyperbolicPlane ({a.val,b.val,c.val} : Set (Lift E))) :
    PlaneCriterion a b c := by
  rcases h with ⟨P,hP,hS⟩ | ⟨W,_,_,hW,hS⟩
  · exact Or.inl ((Submodule.finrank_mono (Submodule.span_le.mpr hS)).trans_eq hP)
  · obtain ⟨k,hk,ha⟩ := hS a.val (by simp)
    obtain ⟨l,hl,hb⟩ := hS b.val (by simp)
    obtain ⟨m,hm,hc⟩ := hS c.val (by simp)
    refine Or.inr ((scale_gram a.val b.val c.val hk hl hm).mp ?_)
    simp only [gramCycle,form_apply,mul_im,hW _ ha _ hb,hW _ hb _ hc,hW _ hc _ ha]
    ring

set_option maxHeartbeats 1200000 in
/-- The ambient geometric compactness classification for CHⁿ, n ≥ 2. -/
theorem three_point_hull_isCompact_iff_ambient [FiniteDimensional ℂ E]
    (hd : 2 ≤ Module.finrank ℂ E) (x y z : Point E) :
    IsCompact (ordinaryGeodesicHull {x,y,z}) ↔
      InComplexLine ({(unitRep x).val,(unitRep y).val,(unitRep z).val} : Set (Lift E)) ∨
      InTotallyRealHyperbolicPlane ({(unitRep x).val,(unitRep y).val,(unitRep z).val} : Set (Lift E)) := by
  constructor
  · intro h
    obtain ⟨D,hD,L,hL,a,b,c,ha,hb,hc⟩ := exists_complexPlane hd x y z
    have hfa := (mapPoint_point L hL a).trans ha
    have hfb := (mapPoint_point L hL b).trans hb
    have hfc := (mapPoint_point L hL c).trans hc
    have hG : mapPoint L hL '' ({point a,point b,point c} : Set (Point D)) = {x,y,z} := by
      simp only [image_insert_eq,image_singleton,hfa,hfb,hfc]
    have hK := (isCompact_ordinaryHull_mapPoint_iff L hL {point a,point b,point c}).mp (hG.symm ▸ h)
    have hp := (three_point_hull_isCompact_iff hD (point a) (point b) (point c)).mp hK
    simpa only [hfa,hfb,hfc] using geometric_planes_of_intrinsic hD L hL _ _ _ hp
  · exact fun h => (three_point_hull_isCompact_iff_planeCriterion hd x y z).mpr
      (planeCriterion_of_geometric h)

theorem three_point_hull_isClosed_iff_ambient [FiniteDimensional ℂ E]
    (hd : 2 ≤ Module.finrank ℂ E) (x y z : Point E) :
    IsClosed (ordinaryGeodesicHull {x,y,z}) ↔
      InComplexLine ({(unitRep x).val,(unitRep y).val,(unitRep z).val} : Set (Lift E)) ∨
      InTotallyRealHyperbolicPlane ({(unitRep x).val,(unitRep y).val,(unitRep z).val} : Set (Lift E)) := by
  rw [← three_point_hull_isCompact_iff_ambient hd]
  exact ⟨fun h => h.closure_eq ▸ ordinaryHull_closure_isCompact (by simp),IsCompact.isClosed⟩

#print axioms mapPoint_chordFraction
#print axioms exists_complexPlane
#print axioms three_point_hull_isClosed_iff_ambient
#print axioms three_point_hull_isCompact_iff_ambient

set_option maxHeartbeats 1200000 in
/-- From stage two on, equality with the ordinary ambient hull is
equivalent to the same two planar exceptions. -/
theorem stage_eq_ordinaryHull_iff_ambient [FiniteDimensional ℂ E]
    (hd : 2 ≤ Module.finrank ℂ E) (x y z : Point E) (n : ℕ) (hn : 2 ≤ n) :
    stage chordFraction {x,y,z} n = ordinaryGeodesicHull {x,y,z} ↔
      InComplexLine ({(unitRep x).val,(unitRep y).val,(unitRep z).val} : Set (Lift E)) ∨
      InTotallyRealHyperbolicPlane ({(unitRep x).val,(unitRep y).val,(unitRep z).val} : Set (Lift E)) := by
  rw [← three_point_hull_isCompact_iff_ambient hd]
  constructor
  · intro h
    rw [← h]
    exact isCompact_stage (by simp) n
  · intro h
    obtain ⟨D,hD,L,hL,a,b,c,ha,hb,hc⟩ := exists_complexPlane hd x y z
    let G : Set (Point D) := {point a,point b,point c}
    have hfa := (mapPoint_point L hL a).trans ha
    have hfb := (mapPoint_point L hL b).trans hb
    have hfc := (mapPoint_point L hL c).trans hc
    have hG : mapPoint L hL '' G = {x,y,z} := by
      simp only [G,image_insert_eq,image_singleton,hfa,hfb,hfc]
    have hK := (isCompact_ordinaryHull_mapPoint_iff L hL G).mp (hG.symm ▸ h)
    have hp := (three_point_hull_isCompact_iff hD (point a) (point b) (point c)).mp hK
    have hs : stage chordFraction G n = ordinaryGeodesicHull G :=
      (stage_eq_ordinaryHull_iff hD (point a) (point b) (point c) n hn).mpr hp
    rw [← hG,← image_stage_mapPoint,← image_ordinaryHull_mapPoint,hs]

#print axioms stage_eq_ordinaryHull_iff_ambient

end KKM.ComplexHyperbolic
