import HyperbolicProductMetric
import HullStageDescent

open Set Matrix KKM.MatrixPowerMeanChord KKM.HullStageDescent
open scoped unitInterval

namespace KKM.HyperbolicProduct
noncomputable section

def embed (P : Product) : Point := (P.1.1, P.2)

theorem embed_injective : Function.Injective embed := by
  intro P Q h
  change (P.1.1, P.2) = (Q.1.1, Q.2) at h
  change (P.1, P.2) = (Q.1, Q.2)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x : Point => x.2) h)

theorem embed_chord (P Q : Product) (t : I) :
    embed (productChord P Q t) = chord 0 (embed P) (embed Q) t := by
  apply Prod.ext
  · rfl
  · change (1-(t:ℝ))*P.2+(t:ℝ)*Q.2 =
        heightChord 0 (chordLength P.1.1 Q.1.1) P.2 Q.2 t
    exact (heightChord_zero _ _ _ _).symm

theorem productChord_zero (P Q : Product) : productChord P Q 0 = P := by
  change (sheetChord P.1 Q.1 0, (1-0)*P.2+0*Q.2) = (P.1, P.2)
  apply Prod.ext
  · apply Subtype.ext
    simp [sheetChord, baseChord, MatrixPowerMeanWeights.weight_left,
      MatrixPowerMeanWeights.weight_right]
  · simp

theorem productChord_one (P Q : Product) : productChord P Q 1 = Q := by
  change (sheetChord P.1 Q.1 1, (1-1)*P.2+1*Q.2) = (Q.1, Q.2)
  apply Prod.ext
  · apply Subtype.ext
    simp [sheetChord, baseChord, MatrixPowerMeanWeights.weight_left,
      MatrixPowerMeanWeights.weight_right]
  · simp

/-- Each subarc realizes the ambient product distance. In particular the
restriction to [0,1] is a minimizing constant-speed segment. -/
theorem productChord_minimizes (P Q : Product) :
    productChord P Q 0 = P ∧ productChord P Q 1 = Q ∧
      ∀ t u : I, dist (productChord P Q t) (productChord P Q u) =
        |(t:ℝ)-(u:ℝ)| * dist P Q :=
  ⟨productChord_zero P Q, productChord_one P Q, fun t u => productChord_dist P Q t u⟩

theorem product_hull_image (S : Set Product) :
    embed '' hull (fun P Q (t : I) => productChord P Q t) S =
      hull (chord 0) (embed '' S) :=
  image_hull_of_interpolation _ _ embed (chord 0) embed_chord

end
end KKM.HyperbolicProduct

#print axioms KKM.HyperbolicProduct.productChord_minimizes
#print axioms KKM.HyperbolicProduct.product_hull_image
