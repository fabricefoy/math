import HyperbolicProductTransfer
import MatrixPowerMeanKlein

open Set Matrix Filter KKM.MatrixPowerMean2 KKM.MatrixPowerMeanChord
open KKM.MatrixPowerMeanLowerGraph KKM.HullStageDescent
open scoped Matrix Topology unitInterval

namespace KKM.HyperbolicProduct
noncomputable section

set_option maxHeartbeats 200000

/-- Inclusion of a compact matrix trap into the hyperbolic sheet is continuous
for the hyperbolic metric as well as for the matrix coordinates. -/
def trapSheet (G : Set PositiveMatrix) (P : ↥(baseTrap G)) : Sheet :=
  ⟨P.1, positive_baseTrap P.2, det_baseTrap P.2⟩

private theorem continuous_chordLength_left (P : Mat₂) :
    Continuous (fun Q : Mat₂ => chordLength Q P) := by
  have h : Continuous (fun Q : Mat₂ => (Q,P)) := continuous_id.prodMk continuous_const
  change Continuous ((fun z : Mat₂ × Mat₂ => chordLength z.1 z.2) ∘ (fun Q => (Q,P)))
  exact KKM.MatrixPowerMeanKlein.continuous_chordLength.comp h

theorem trapSheet_dist (G : Set PositiveMatrix) (P Q : ↥(baseTrap G)) :
    dist (trapSheet G P) (trapSheet G Q) = chordLength P.val Q.val :=
  sheet_dist _ _

theorem continuous_chordLength_trap (G : Set PositiveMatrix) (P : ↥(baseTrap G)) :
    Continuous (fun Q : ↥(baseTrap G) => chordLength Q.val P.val) := by
  change Continuous ((fun Q : Mat₂ => chordLength Q P.val) ∘
    (Subtype.val : ↥(baseTrap G) → Mat₂))
  exact (continuous_chordLength_left P.val).comp continuous_subtype_val

theorem continuous_trapSheet (G : Set PositiveMatrix) : Continuous (trapSheet G) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  change Tendsto (trapSheet G) (𝓝 P) (𝓝 (trapSheet G P))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : chordLength P.val P.val = 0 := (trapSheet_dist G P P).symm.trans (dist_self _)
  have hc : ContinuousAt (fun Q : ↥(baseTrap G) => chordLength Q.val P.val) P :=
    (continuous_chordLength_trap G P).continuousAt
  have ht : Tendsto (fun Q : ↥(baseTrap G) => chordLength Q.val P.val)
      (𝓝 P) (𝓝 0) := by
    have hh : Tendsto (fun Q : ↥(baseTrap G) => chordLength Q.val P.val)
        (𝓝 P) (𝓝 (chordLength P.val P.val)) := hc
    rw [he] at hh
    exact hh
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with Q hQ
  exact (trapSheet_dist G Q P).trans_lt hQ

def trapPoint (G : Set PositiveMatrix) (z : ↥(baseTrap G) × ℝ) : Product :=
  (trapSheet G z.1, z.2)

theorem continuous_trapPoint (G : Set PositiveMatrix) : Continuous (trapPoint G) := by
  change Continuous ((WithLp.equiv 2 (Sheet × ℝ)).symm ∘
    (fun z : ↥(baseTrap G) × ℝ => (trapSheet G z.1, z.2)))
  exact (WithLp.prod_continuous_equiv_symm 2 Sheet ℝ).comp
    (((continuous_trapSheet G).comp continuous_fst).prodMk continuous_snd)

/-- Compact convex trap in the actual L² product. -/
def productTrap (G : Set PositiveMatrix) (a b : ℝ) : Set Product :=
  {P | P.1.1 ∈ baseTrap G ∧ P.2 ∈ Icc a b}

theorem compact_productTrap (G : Set PositiveMatrix) (hG : G.Finite) (a b : ℝ) :
    IsCompact (productTrap G a b) := by
  letI : CompactSpace ↥(baseTrap G) := isCompact_iff_compactSpace.mp (compact_baseTrap hG)
  have he : productTrap G a b = trapPoint G '' (univ ×ˢ Icc a b) := by
    ext P
    constructor
    · rintro ⟨hp,hh⟩
      exact ⟨(⟨P.1.1,hp⟩,P.2), ⟨mem_univ _,hh⟩, by
        change (trapSheet G ⟨P.1.1,hp⟩,P.2) = (P.1,P.2)
        rfl⟩
    · rintro ⟨⟨P,h⟩,⟨_,hh⟩,rfl⟩
      exact ⟨P.2,hh⟩
  rw [he]
  exact (isCompact_univ.prod isCompact_Icc).image (continuous_trapPoint G)

theorem productTrap_closedUnder (G : Set PositiveMatrix) (a b : ℝ) :
    SegmentClosed (fun P Q (t : I) => productChord P Q t) (productTrap G a b) := by
  intro P hP Q hQ t
  refine ⟨baseTrap_chordClosed G P.1.1 hP.1 Q.1.1 hQ.1 t, ?_⟩
  change (1-(t:ℝ))*P.2+(t:ℝ)*Q.2 ∈ Icc a b
  exact (convex_Icc a b) hP.2 hQ.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)

/-- Every finite-stage hull contained in the compact trap has compact
closure in the actual product metric. -/
theorem compact_product_hull_closure {G : Set PositiveMatrix} (hG : G.Finite)
    {a b : ℝ} {S : Set Product} (hS : S ⊆ productTrap G a b) :
    IsCompact (closure (hull (fun P Q (t : I) => productChord P Q t) S)) := by
  letI : T2Space Product := inferInstance
  have hK := compact_productTrap G hG a b
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal
    (hull_minimal _ _ hS (productTrap_closedUnder G a b)) hK.isClosed)

def forgetHeight (P : Product) : PositiveMatrix := ⟨P.1.val, P.1.property.1⟩

theorem base_mem_trap {G : Set PositiveMatrix} (P : Product) (hP : forgetHeight P ∈ G) :
    P.1.val ∈ baseTrap G := by
  refine ⟨P.1.val, subset_convexHull ℝ _ ⟨forgetHeight P, hP, rfl⟩, ?_⟩
  simp [MatrixPowerMean2.normalize, radius, P.1.property.2]

/-- Finite generator sets have compact hull closure in the actual product. -/
theorem compact_product_hull_closure_of_finite {S : Set Product} (hS : S.Finite) :
    IsCompact (closure (hull (fun P Q (t : I) => productChord P Q t) S)) := by
  let G := forgetHeight '' S
  have hG : G.Finite := hS.image _
  obtain ⟨b,hb⟩ := (hS.image (fun P : Product => P.2)).bddAbove
  obtain ⟨a,ha⟩ := (hS.image (fun P : Product => P.2)).bddBelow
  apply compact_product_hull_closure hG
  intro P hP
  exact ⟨base_mem_trap P ⟨P,hP,rfl⟩, ha ⟨P,hP,rfl⟩, hb ⟨P,hP,rfl⟩⟩

#print axioms compact_product_hull_closure_of_finite
#print axioms compact_product_hull_closure
#print axioms compact_productTrap

end
end KKM.HyperbolicProduct
