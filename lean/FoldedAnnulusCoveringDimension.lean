import FoldedAnnulus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import KKMSubhullFixedPoint
import KKMCoveringDimension

/-! The folded annulus has Lebesgue covering dimension exactly two. -/

open Set MeasureTheory
open scoped BigOperators

namespace KKM.FoldedAnnulus

open KKM.CoveringDimension KKM.Subhull

noncomputable section

private def planarCoordinates (a b : ℕ) (p : ℝ × ℝ) : ℝ × ℂ × ℂ × ℂ :=
  let t := p.2
  let z := Complex.exp (↑((2*Real.pi)*p.1) * Complex.I)
  (t,(t*(1-t)) • z,(1-t) • z^a,t • z^b)

private theorem dimH_factor_le (a b : ℕ) : dimH (univ : Set (Space a b)) ≤ 2 := by
  have hs : ContDiff ℝ 1 (planarCoordinates a b) := by
    have ht : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
    have hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => (2*Real.pi)*p.1) :=
      contDiff_const.mul contDiff_fst
    have hz : ContDiff ℝ 1 (fun p : ℝ × ℝ => Complex.exp (↑((2*Real.pi)*p.1) * Complex.I)) :=
      ((Complex.ofRealCLM.contDiff.comp hu).mul contDiff_const).cexp
    have hr := (contDiff_const (c := (1:ℝ))).sub ht
    exact ht.prodMk (((ht.mul hr).smul hz).prodMk
      ((hr.smul (hz.pow a)).prodMk (ht.smul (hz.pow b))))
  have himage : range (coordinates a b) ⊆ range (planarCoordinates a b) := by
    rintro z ⟨p,rfl⟩
    obtain ⟨q,hq⟩ := squareMap_surjective a b (project a b p)
    refine ⟨(q.1.1,q.2.1),?_⟩
    exact congrArg Subtype.val hq
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by norm_num [Module.finrank_prod]
  have hdim : dimH (range (planarCoordinates a b)) ≤ 2 := by
    simpa only [hfin,Nat.cast_ofNat] using hs.dimH_range_le
  have hi : Isometry (Subtype.val : Space a b → ℝ × ℂ × ℂ × ℂ) := isometry_subtype_coe
  rw [← hi.dimH_image]
  apply le_trans _ hdim
  apply dimH_mono
  rintro _ ⟨q,_,rfl⟩
  exact himage q.2

private abbrev ModelSquare := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

private abbrev Simplex := stdSimplex ℝ (Fin 3)

private def planeSimplex (p : Simplex) : ModelSquare := (
  ⟨(1+p.1 0)/3,by
    exact ⟨by linarith [p.2.1 0],by linarith [(mem_Icc_of_mem_stdSimplex p.2 0).2]⟩⟩,
  ⟨(1+p.1 1)/3,by
    exact ⟨by linarith [p.2.1 1],by linarith [(mem_Icc_of_mem_stdSimplex p.2 1).2]⟩⟩)

private theorem continuous_planeSimplex : Continuous planeSimplex := by
  exact (((continuous_const.add ((continuous_apply 0).comp continuous_subtype_val)).div_const _).subtype_mk _).prodMk
    (((continuous_const.add ((continuous_apply 1).comp continuous_subtype_val)).div_const _).subtype_mk _)

private def simplexEmbedding (a b : ℕ) (p : Simplex) : Space a b :=
  squareMap a b (planeSimplex p).1 (planeSimplex p).2

set_option maxHeartbeats 800000 in
private theorem simplexEmbedding_closed (a b : ℕ) : Topology.IsClosedEmbedding (simplexEmbedding a b) := by
  have hc : Continuous (simplexEmbedding a b) :=
    (continuous_squareMap a b).comp continuous_planeSimplex
  apply hc.isClosedEmbedding
  intro p q h
  let j (p : Simplex) := planeSimplex p
  have hi (p : Simplex) :
      ((j p).1 : ℝ) ∈ Ioo 0 1 ∧ ((j p).2 : ℝ) ∈ Ioo 0 1 := by
    change (1+p.1 0)/3 ∈ Ioo 0 1 ∧ (1+p.1 1)/3 ∈ Ioo 0 1
    exact ⟨⟨by linarith [p.2.1 0],by linarith [(mem_Icc_of_mem_stdSimplex p.2 0).2]⟩,
      ⟨by linarith [p.2.1 1],by linarith [(mem_Icc_of_mem_stdSimplex p.2 1).2]⟩⟩
  have h' := (squareInteriorHomeomorph a b).injective
    (Subtype.ext (show simplexEmbedding a b p = simplexEmbedding a b q from h) :
      squareInteriorHomeomorph a b ⟨j p,hi p⟩ = squareInteriorHomeomorph a b ⟨j q,hi q⟩)
  have hEq := congrArg Subtype.val h'
  have h0 : p.1 0 = q.1 0 := by
    have hh := congrArg (fun x : ModelSquare => (x.1 : ℝ)) hEq
    change (1+p.1 0)/3 = (1+q.1 0)/3 at hh
    linarith
  have h1 : p.1 1 = q.1 1 := by
    have hh := congrArg (fun x : ModelSquare => (x.2 : ℝ)) hEq
    change (1+p.1 1)/3 = (1+q.1 1)/3 at hh
    linarith
  have hp := p.2.2
  have hq := q.2.2
  rw [Fin.sum_univ_three] at hp hq
  have h2 : p.1 2 = q.1 2 := by linarith
  exact Subtype.ext (funext fun i => by fin_cases i <;> assumption)

private theorem not_dimLE_one (a b : ℕ) : ¬ DimLE (Space a b) 1 := by
  classical
  intro h
  let e := simplexEmbedding a b
  have he := simplexEmbedding_closed a b
  let openCoord (i : Fin 3) : Set Simplex := {p | 0 < p.1 i}
  have ho (i : Fin 3) : IsOpen (openCoord i) :=
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hex (i : Fin 3) : ∃ U : Set (Space a b), IsOpen U ∧ e ⁻¹' U = openCoord i := by
    obtain ⟨U,hU,hpre⟩ := he.isEmbedding.isInducing.isOpen_iff.mp (ho i)
    exact ⟨U,hU,hpre⟩
  choose U hU hpre using hex
  let W (i : Fin 3) : Set (Space a b) := U i ∪ (range e)ᶜ
  have hWp (i : Fin 3) : e ⁻¹' W i = openCoord i := by
    ext p
    change (e p ∈ U i ∨ e p ∉ range e) ↔ p ∈ openCoord i
    rw [show (e p ∈ U i) ↔ p ∈ openCoord i from Set.ext_iff.mp (hpre i) p]
    simp
  have hWcov : (⋃ i, W i) = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x ∈ range e
    · obtain ⟨p,rfl⟩ := hx
      have hpos : ∃ i, 0 < p.1 i := by
        by_contra! hh
        have hz : ∑ i, p.1 i ≤ 0 := Finset.sum_nonpos fun i _ => hh i
        linarith [p.2.2]
      obtain ⟨i,hi⟩ := hpos
      exact mem_iUnion.mpr ⟨i,Set.ext_iff.mp (hWp i) p |>.mpr hi⟩
    · exact mem_iUnion.mpr ⟨0,Or.inr hx⟩
  obtain ⟨κ,_,V,f,hV,hVcov,hVU,horder⟩ :=
    h W (fun i => (hU i).union he.isClosed_range.isOpen_compl) hWcov
  let G (i : Fin 3) : Set Simplex := ⋃ j : κ, ⋃ (_ : f j = i), e ⁻¹' V j
  have hGo (i : Fin 3) : IsOpen (G i) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => (hV j).preimage he.continuous
  have hGc : Covers Face G := by
    intro S hS p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp (Set.ext_iff.mp hVcov (e p) |>.mpr (mem_univ _))
    have hpos : 0 < p.1 (f j) := Set.ext_iff.mp (hWp (f j)) p |>.mp (hVU j hj)
    have hm : f j ∈ S := by
      by_contra hn
      exact (ne_of_gt hpos) (hp (f j) hn)
    exact ⟨f j,hm,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨rfl,hj⟩⟩⟩
  obtain ⟨p,hp⟩ := simplex_principles.2 G hGo hGc Finset.univ Finset.univ_nonempty
  have hx (i : Fin 3) : ∃ j : κ, f j = i ∧ e p ∈ V j := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hp i (Finset.mem_univ i))
    obtain ⟨hi,hj⟩ := mem_iUnion.mp hj
    exact ⟨j,hi,hj⟩
  choose j hj hmem using hx
  let inj : Fin 3 ↪ κ := ⟨j,fun i k heq => (hj i).symm.trans ((congrArg f heq).trans (hj k))⟩
  exact horder inj ⟨e p,hmem⟩

theorem factor_covering_dimension_two (a b : ℕ) :
    DimLE (Space a b) 2 ∧ ¬ DimLE (Space a b) 1 :=
  ⟨dimLE_of_dimH_le (Space a b) 2 (dimH_factor_le a b), not_dimLE_one a b⟩

end
end KKM.FoldedAnnulus
