import ComplexHullClassification

/-! Compactness of finite geodesic hull stages and the exact stabilization
criterion for three-point hulls in the two complex space forms. -/

open Set
open scoped InnerProductSpace LinearAlgebra.Projectivization unitInterval

namespace KKM.HullStageDescent

/-- If the two distance equations determine each chord point in a compact
trap, every finite stage is compact. Only a closed graph inside the trap
is required. -/
theorem isCompact_stage_of_distances {X : Type*} [MetricSpace X]
    {interp : X → X → I → X} {G S : Set X}
    (hG : IsCompact G) (hS : IsCompact S) (htrap : hull interp G ⊆ S)
    (hchord : ∀ a ∈ S, ∀ b ∈ S, ∀ t : I, ∀ z ∈ S, interp a b t = z ↔
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (n : ℕ) :
    IsCompact (stage interp G n) := by
  induction n with
  | zero => exact hG
  | succ n ih =>
    let C : Set (X × X × I × X) :=
      {p | dist p.1 p.2.2.2 = (p.2.2.1 : ℝ) * dist p.1 p.2.1 ∧
        dist p.2.2.2 p.2.1 = (1 - (p.2.2.1 : ℝ)) * dist p.1 p.2.1}
    let K := stage interp G n ×ˢ (stage interp G n ×ˢ ((univ : Set I) ×ˢ S))
    have ht : Continuous (fun p : X × X × I × X => (p.2.2.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd.snd.fst
    have hC : IsClosed C :=
      (isClosed_eq (continuous_fst.dist continuous_snd.snd.snd)
        (ht.mul (continuous_fst.dist continuous_snd.fst))).inter
      (isClosed_eq (continuous_snd.snd.snd.dist continuous_snd.fst)
        ((continuous_const.sub ht).mul (continuous_fst.dist continuous_snd.fst)))
    have hK : IsCompact K := ih.prod (ih.prod (isCompact_univ.prod hS))
    let out : X × X × I × X → X := fun p => p.2.2.2
    have hJ : out '' (K ∩ C) =
        {z | ∃ a ∈ stage interp G n, ∃ b ∈ stage interp G n, ∃ t : I, interp a b t = z} := by
      ext z
      constructor
      · rintro ⟨⟨a,b,t,w⟩,⟨hk,he⟩,rfl⟩
        obtain ⟨ha,hb,_,hw⟩ : a ∈ stage interp G n ∧ b ∈ stage interp G n ∧ t ∈ (univ : Set I) ∧
            w ∈ S := hk
        exact ⟨a,ha,b,hb,t,(hchord a (htrap (mem_iUnion.mpr ⟨n,ha⟩))
          b (htrap (mem_iUnion.mpr ⟨n,hb⟩)) t w hw).mpr he⟩
      · rintro ⟨a,ha,b,hb,t,rfl⟩
        have ha' : a ∈ hull interp G := mem_iUnion.mpr ⟨n,ha⟩
        have hb' : b ∈ hull interp G := mem_iUnion.mpr ⟨n,hb⟩
        have hw := htrap (hull_segmentClosed interp G a ha' b hb' t)
        exact ⟨(a,b,t,interp a b t),⟨⟨ha,hb,mem_univ _,hw⟩,
          (hchord a (htrap ha') b (htrap hb') t _ hw).mp rfl⟩,rfl⟩
    exact ih.union (hJ ▸ ((hK.inter_right hC).image continuous_snd.snd.snd))

/-- Compact stages cannot attain a nonclosed hull or stabilize at any finite index. -/
theorem strictMono_stage_of_not_isClosed {X : Type*} [TopologicalSpace X] [T2Space X]
    {interp : X → X → I → X} {G : Set X} (hc : ∀ n, IsCompact (stage interp G n))
    (hn : ¬ IsClosed (hull interp G)) :
    StrictMono (stage interp G) := by
  apply strictMono_nat_of_lt_succ
  intro n
  refine lt_of_le_of_ne (stage_mono interp G (Nat.le_succ n)) (fun e => hn ?_)
  rw [hull_eq_stage_of_stable interp G e.symm]
  exact (hc n).isClosed

end KKM.HullStageDescent

namespace KKM.ComplexHyperbolic

open HullStageDescent ComplexHullBoundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

/-- Every finite stage of a finite generating set is compact in global CH. -/
theorem isCompact_stage [FiniteDimensional ℂ E] {G : Set (Point E)} (hG : G.Finite)
    (n : ℕ) : IsCompact (stage chordFraction G n) := by
  apply isCompact_stage_of_distances hG.isCompact (ordinaryHull_closure_isCompact hG) ?_ ?_ n
  · rw [chordFraction_hull_eq_ordinary]
    exact subset_closure
  · intro a _ b _ t w _
    exact ⟨fun e => e ▸ chordFraction_dist a b t,
      fun h => chordFraction_unique t h.1 h.2⟩

/-- From stage two on, attaining the CH² hull at a finite stage is equivalent
to containment in a complex line or a totally real plane. -/
theorem stage_eq_ordinaryHull_iff [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (x y z : Point E) (n : ℕ) (hn : 2 ≤ n) :
    stage chordFraction {x,y,z} n = ordinaryGeodesicHull {x,y,z} ↔
      InComplexLine ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) ∨
        InTotallyRealPlane form ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) := by
  constructor
  · intro he
    apply (three_point_hull_isClosed_iff hd x y z).mp
    rw [← he]
    exact (isCompact_stage (by simp) n).isClosed
  · intro hp
    have hf := (closed_and_fans_of_planar x y z hp).2
    rw [← chordFraction_hull_eq_ordinary] at hf ⊢
    refine Subset.antisymm (subset_iUnion _ n) ?_
    rw [hf]
    exact (fans_subset_stage_two chordFraction _).trans (stage_mono chordFraction _ hn)

/-- Every successive stage is strictly larger for a nonplanar CH² triple. -/
theorem strictMono_stages_of_nonplanar [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (x y z : Point E)
    (hp : ¬ (InComplexLine ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) ∨
      InTotallyRealPlane form ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)))) :
    StrictMono (stage chordFraction {x,y,z}) := by
  apply strictMono_stage_of_not_isClosed (fun n => isCompact_stage (by simp) n)
  rw [chordFraction_hull_eq_ordinary,three_point_hull_isClosed_iff hd x y z]
  exact hp

#print axioms stage_eq_ordinaryHull_iff
#print axioms strictMono_stages_of_nonplanar

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open HullStageDescent ComplexHullBoundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

/-- The two distance equations characterize the interpolated point for
short Fubini–Study chords, including the constant chord. -/
theorem chordInterp_eq_iff_distances {a b w : ℙ ℂ E}
    (hshort : fsDist a b < Real.pi / 2) (t : I) :
    chordInterp a b t = w ↔ fsDist a w = (t : ℝ) * fsDist a b ∧
      fsDist w b = (1 - (t : ℝ)) * fsDist a b := by
  by_cases he : a = b
  · subst b
    rw [chordInterp_same,fsDist_self,mul_zero,mul_zero]
    exact ⟨fun e => e ▸ ⟨fsDist_self _,fsDist_self _⟩,
      fun h => eq_of_fsDist_zero h.1⟩
  let L := fsDist a b
  have hL : 0 < L := lt_of_le_of_ne (fsDist_nonneg _ _)
    (fun h => he (eq_of_fsDist_zero h.symm))
  obtain ⟨V,ho,hend,hparam⟩ := chordInterp_model hL
  let A := unitRep a
  let T := (t : ℝ) * L
  have ht : T ∈ Icc 0 L :=
    ⟨mul_nonneg t.2.1 hL.le,mul_le_of_le_one_left hL.le t.2.2⟩
  have h₀ : ray (circleLift A V ho 0) = a := by rw [circleLift_zero,ray_unitRep]
  have h₁ : ray (circleLift A V ho L) = b := hend
  have hI : chordInterp a b t = ray (circleLift A V ho T) := hparam t
  constructor
  · rintro rfl
    change fsDist a (chordInterp a b t) = T ∧
      fsDist (chordInterp a b t) b = (1 - (t : ℝ)) * L
    rw [hI]
    constructor
    · rw [← h₀,fsDist_circleLift ho (by
        rw [zero_sub,abs_neg,abs_of_nonneg ht.1]
        exact ht.2.trans hshort.le),zero_sub,abs_neg,abs_of_nonneg ht.1]
    · rw [← h₁,fsDist_circleLift ho (by
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
        linarith [ht.1]),abs_of_nonpos (sub_nonpos.mpr ht.2)]
      dsimp only [T]
      ring
  · intro h
    rw [hI]
    symm
    apply eq_circle_of_distances ho hshort ht
    · simpa only [A,ray_unitRep] using h.1
    · rw [h₁,h.2]
      dsimp only [T,L]
      ring

/-- Every finite stage of a finite generating set in a short-convex
projective trapping ball is compact. -/
theorem isCompact_stage [FiniteDimensional ℂ E] {G : Set (ℙ ℂ E)} (hG : G.Finite)
    (o : ℙ ℂ E) {r : ℝ} (hr : r < Real.pi/4)
    (hball : ShortConvex {p | fsDist o p ≤ r}) (hGB : G ⊆ {p | fsDist o p ≤ r})
    (n : ℕ) : IsCompact (stage chordInterp G n) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let S : Set (ℙ ℂ E) := {p | fsDist o p ≤ r}
  have hC : IsClosed S := isClosed_le
    (show Continuous (fun p => dist o p) from continuous_const.dist continuous_id) continuous_const
  have hS : IsCompact S := projective_isCompact.of_isClosed_subset hC (subset_univ S)
  apply isCompact_stage_of_distances hG.isCompact hS
    (chordHull_subset hball (by linarith) (fun _ h => h) hGB) ?_ n
  intro a ha b hb t w _
  have htri := fsDist_triangle a o b
  rw [fsDist_comm a o] at htri
  have ha' : fsDist o a ≤ r := ha
  have hb' : fsDist o b ≤ r := hb
  exact chordInterp_eq_iff_distances (by linarith) t

/-- From stage two on, attaining the hull in the CP² trapping ball at a
finite stage is equivalent to containment in a complex or totally real plane. -/
theorem stage_eq_ordinaryHull_iff [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r}) (n : ℕ) (hn : 2 ≤ n) :
    stage chordInterp {x,y,z} n = hull chordInterp {x,y,z} ↔
      InComplexLine ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) ∨
        InTotallyRealPlane firstSlotForm ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) := by
  constructor
  · intro he
    apply (three_point_hull_isClosed_iff hd x y z o hr hball hG).mp
    rw [← he]
    exact (isCompact_stage (by simp) o hr hball hG n).isClosed
  · intro hp
    have hf := (closed_and_fans_of_planar x y z o hr hball hG hp).2
    refine Subset.antisymm (subset_iUnion _ n) ?_
    rw [hf]
    exact (fans_subset_stage_two chordInterp _).trans (stage_mono chordInterp _ hn)

/-- Every successive stage is strictly larger for a nonplanar CP² triple
under the same trapping-ball hypotheses. -/
theorem strictMono_stages_of_nonplanar [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 3) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r})
    (hp : ¬ (InComplexLine ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) ∨
      InTotallyRealPlane firstSlotForm ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E))) :
    StrictMono (stage chordInterp {x,y,z}) := by
  apply strictMono_stage_of_not_isClosed (fun n => isCompact_stage (by simp) o hr hball hG n)
  rw [three_point_hull_isClosed_iff hd x y z o hr hball hG]
  exact hp

#print axioms stage_eq_ordinaryHull_iff
#print axioms strictMono_stages_of_nonplanar

end KKM.FubiniStudy

