import HyperbolicProductExclusion
import HyperbolicProductSupport

open Set Matrix
open scoped Matrix unitInterval Topology
open KKM.HullStageDescent KKM.MatrixPowerMean2 KKM.MatrixPowerMeanChord
open KKM.MatrixPowerMeanLowerGraph KKM.MatrixPowerMeanKlein KKM.MatrixPowerMeanCurvature

namespace KKM.HyperbolicProduct
noncomputable section

/-- The finite-stage argument uses the endpoints in the preceding stage,
not just the existence of a possibly constant chord in the hull. -/
theorem contact_mem_generators {G : Set PositiveMatrix} (hG : G.Finite)
    (hne : G.Nonempty) {p : Point}
    (hp : p ∈ hull (chord 0) (chart 0 '' G))
    (hrigid : ∀ P ∈ closedChartHull 0 G, ∀ R ∈ closedChartHull 0 G,
      ∀ τ : I, (τ : ℝ) ∈ Ioo 0 1 → chord 0 P R τ = p → P = R) :
    p ∈ chart 0 '' G := by
  obtain ⟨_,_,_,_,_,hbound,_⟩ := closedChartHull_lower_graph hG hne (s := 0) (by norm_num)
  have hi : ∀ n, p ∈ stage (chord 0) (chart 0 '' G) n → p ∈ chart 0 '' G := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hn
      rcases hn with hn | ⟨P,hP,R,hR,τ,he⟩
      · exact ih hn
      have hPq : P ∈ closedChartHull 0 G := subset_closure (mem_iUnion.mpr ⟨n,hP⟩)
      have hRq : R ∈ closedChartHull 0 G := subset_closure (mem_iUnion.mpr ⟨n,hR⟩)
      rcases τ.2.1.eq_or_lt with h0 | h0
      · have ht : τ = 0 := Subtype.ext h0.symm
        subst τ
        have hh : P = p := (KKM.MatrixPowerMeanDescent.chord_left 0 P R).symm.trans he
        exact ih (hh ▸ hP)
      rcases τ.2.2.eq_or_lt with h1 | h1
      · have ht : τ = 1 := Subtype.ext h1
        subst τ
        have hh : R = p := (KKM.MatrixPowerMeanDescent.chord_right 0 P R).symm.trans he
        exact ih (hh ▸ hR)
      have hPR := hrigid P hPq R hRq τ ⟨h0,h1⟩ he
      subst R
      have hh : P = p := (KKM.MatrixPowerMeanDescent.chord_self 0 P
        (det_baseTrap (hbound P hPq).1) τ).symm.trans he
      exact ih (hh ▸ hP)
  obtain ⟨n,hn⟩ := mem_iUnion.mp hp
  exact hi n hn

/-- The normalized isosceles obstruction. The input symmetries are supplied
by the determinant-sheet normalization of the original triangle. -/
theorem normalized_nonclosed (B C : Mat₂) (L : ℝ)
    (hB : B.PosDef) (hC : C.PosDef) (hBd : B.det = 1) (hCd : C.det = 1)
    (hL : 0 < L) (hMid : baseChord B C (1/2) = axialBase L)
    (hIso : chordLength 1 C = chordLength 1 B)
    (hMirror : klein C = ((klein B).1,-(klein B).2))
    (hAxis : (klein B).1 = Real.tanh L) (hLD : L < chordLength 1 B)
    (_hn : (klein B).2 ≠ 0) :
    ¬ IsClosed (hull (chord 0) ({(1,0),(B,1),(C,1)} : Set Point)) := by
  intro hclosed
  obtain ⟨G,hG,hne,hGS⟩ := normalized_chart_generators hB hC hBd hCd
  obtain ⟨hg,hmin,s,hs,hnon,m,hm,hdf,hSup⟩ :=
    normalized_exists_axial_contact hB hC hBd hCd hL hMid hIso hMirror hAxis hLD hclosed
  let Q := normalizedChartHull B C
  let f := fun x => lowest Q (axialBase x)
  have hQ : closedChartHull 0 G = Q := by
    change closure (hull (chord 0) (chart 0 '' G)) = _
    rw [hGS]
    exact hclosed.closure_eq
  obtain ⟨hIn,hBack⟩ := normalized_contact_cone hGS hB hC hBd hCd hMirror hclosed
    hs hdf hg hmin hSup
  have hp : (axialBase s,f s) ∈ hull (chord 0) (chart 0 '' G) := by
    rw [hGS]
    exact hg s (Ioo_subset_Icc_self hs)
  have hgen := contact_mem_generators hG hne hp (by
    intro P hP R hR τ hτ he
    apply closedHull_chord_contact_eq hG hne hs hm (f := f) ?_ hSup hnon hIn hBack hP hR τ hτ he
    intro z hz h hh
    have hh' : (axialBase z,h) ∈ Q := by
      rw [← hQ]
      exact hh
    exact hmin z hz h hh')
  rw [hGS] at hgen
  have hLR : (axialBase L, (1:ℝ)) ∈ Q := by
    have hqB : (B,1) ∈ Q := mem_iUnion.mpr ⟨0,Or.inr (Or.inl rfl)⟩
    have hqC : (C,1) ∈ Q := mem_iUnion.mpr ⟨0,Or.inr (Or.inr rfl)⟩
    have hh := hull_segmentClosed (chord 0) ({(1,0),(B,1),(C,1)} : Set Point)
      _ hqB _ hqC (⟨1/2,by norm_num,by norm_num⟩ : I)
    change (baseChord B C (1/2), heightChord 0 (chordLength B C) 1 1 (1/2)) ∈ Q at hh
    rw [hMid,heightChord_zero] at hh
    convert hh using 1 ; norm_num
  have hfL : f L ≤ 1 := hmin L (right_mem_Icc.mpr hL.le) 1 hLR
  have hf : f s < 1 := by
    have hh := hSup L (right_mem_Icc.mpr hL.le)
    have hp := mul_pos hm (sub_pos.mpr hs.2)
    change f s + m*(L-s) ≤ f L at hh
    linarith
  have hb : axialBase s ≠ 1 := by
    intro h
    have hh := traceHalf_axialBase s
    rw [h] at hh
    have he : traceHalf (1 : Mat₂) = 1 := by norm_num [traceHalf, Matrix.one_apply]
    rw [he] at hh
    linarith [Real.one_lt_cosh.mpr hs.1.ne']
  have hpgen : (axialBase s,f s) = (1,0) ∨ (axialBase s,f s) = (B,1) ∨
      (axialBase s,f s) = (C,1) := by
    simpa only [mem_insert_iff,mem_singleton_iff] using hgen
  rcases hpgen with h | h | h
  · exact hb (congrArg Prod.fst h)
  · have := congrArg Prod.snd h
    change f s = 1 at this
    linarith
  · have := congrArg Prod.snd h
    change f s = 1 at this
    linarith

#print axioms contact_mem_generators
#print axioms normalized_nonclosed

end
end KKM.HyperbolicProduct
