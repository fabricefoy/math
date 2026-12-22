import AffineHullTrapping
import QuarticFinslerBox

/-! Projected boxes covered by actual joins of two generator edges. -/

open Set Metric
open scoped NNReal

namespace KKM.AffineSecondStageThickness

open ShortGeodesicChart HullStageDescent AffineHullTrapping QuarticFinslerThickness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : E × E → E} {p : E}

/-- Join the points of the two edges from the common vertex z. -/
noncomputable def edgeJoin (g : ShortExponential A p) (x y z : E) (s u t : ℝ) : E :=
  g.segment (g.segment (z, x) s, g.segment (z, y) u) t

/-- Joint continuity includes the edge endpoints and the join time. -/
theorem edgeJoin_continuousOn (g : ShortExponential A p) {B : Set E}
    (hB : CommonTrap g g B) {x y z : E} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    ContinuousOn (fun w : (ℝ × ℝ) × ℝ => edgeJoin g x y z w.1.1 w.1.2 w.2)
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1) := by
  let S : Set ((ℝ × ℝ) × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1
  have h₁ : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => g.segment (z, x) w.1.1) S :=
    g.segment_continuous.comp (continuousOn_const.prodMk continuous_fst.fst.continuousOn)
      (fun w hw => ⟨(hB (z, x) hz hx).1, hw.1.1⟩)
  have h₂ : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => g.segment (z, y) w.1.2) S :=
    g.segment_continuous.comp (continuousOn_const.prodMk continuous_fst.snd.continuousOn)
      (fun w hw => ⟨(hB (z, y) hz hy).1, hw.1.2⟩)
  exact g.segment_continuous.comp ((h₁.prodMk h₂).prodMk continuous_snd.continuousOn)
    (fun w hw => ⟨(hB (g.segment (z, x) w.1.1, g.segment (z, y) w.1.2)
      ((hB (z, x) hz hx).2.2 _ hw.1.1).1
      ((hB (z, y) hz hy).2.2 _ hw.1.2).1).1, hw.2⟩)

/-- All times on both edges and on their join give points of stage two. -/
theorem edgeJoin_mem_stage (g : ShortExponential A p) {B U : Set E}
    (hB : CommonTrap g g B) (hBU : B ⊆ U) {x y z : E}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) {s u t : ℝ}
    (hs : s ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    edgeJoin g x y z s u t ∈ stage (neighborhoodInterp g U) {x, y, z} 2 := by
  classical
  have he {v w : E} (hv : v ∈ B) (hw : w ∈ B) {q : ℝ} (hq : q ∈ Icc 0 1) :
      neighborhoodInterp g U v w ⟨q, hq⟩ = g.segment (v, w) q := by
    obtain ⟨hd, _, hh⟩ := hB (v, w) hv hw
    have hm : MapsTo (g.segment (v, w)) (Icc 0 1) U :=
      fun d hd => hBU (hh d hd).1
    simp [neighborhoodInterp, hd, hm]
  have h1 {v w : E} (hv : v ∈ B) (hw : w ∈ B)
      (hv' : v ∈ ({x, y, z} : Set E)) (hw' : w ∈ ({x, y, z} : Set E))
      {q : ℝ} (hq : q ∈ Icc 0 1) :
      g.segment (v, w) q ∈ stage (neighborhoodInterp g U) {x, y, z} 1 :=
    Or.inr ⟨v, hv', w, hw', ⟨q, hq⟩, he hv hw hq⟩
  have hx' : x ∈ ({x, y, z} : Set E) := by simp
  have hy' : y ∈ ({x, y, z} : Set E) := by simp
  have hz' : z ∈ ({x, y, z} : Set E) := by simp
  have hxB := ((hB (z, x) hz hx).2.2 s hs).1
  have hyB := ((hB (z, y) hz hy).2.2 u hu).1
  exact Or.inr ⟨_, h1 hz hx hz' hx' hs, _, h1 hz hy hz' hy' hu, ⟨t, ht⟩,
    he hxB hyB ht⟩

/-- The projection of a join of two points on the actual generator edges. -/
noncomputable def edgeProjection (g : ShortExponential A p)
    (π : E → Plane × ℝ) (x y z : E) (σ υ : Plane × ℝ → ℝ)
    (w : Plane × ℝ) : Plane × ℝ :=
  π (edgeJoin g x y z (σ w) (υ w) w.2)

/-- Continuity of the projected family follows from the common trap. -/
theorem edgeProjection_continuousOn (g : ShortExponential A p) {B : Set E}
    (hB : CommonTrap g g B) {x y z : E} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    {π : E → Plane × ℝ} (hπ : Continuous π) {σ υ : Plane × ℝ → ℝ} {S : Set (Plane × ℝ)}
    (hσ : ContinuousOn σ S) (hυ : ContinuousOn υ S)
    (hσ' : ∀ w ∈ S, σ w ∈ Icc 0 1) (hυ' : ∀ w ∈ S, υ w ∈ Icc 0 1)
    (ht : ∀ w ∈ S, w.2 ∈ Icc 0 1) :
    ContinuousOn (edgeProjection g π x y z σ υ) S :=
  hπ.comp_continuousOn ((edgeJoin_continuousOn g hB hx hy hz).comp
    ((hσ.prodMk hυ).prodMk continuous_snd.continuousOn)
    (fun w hw => ⟨⟨hσ' w hw, hυ' w hw⟩, ht w hw⟩))

/-- A horizontal inverse varying continuously in time and the intermediate
value theorem cover the same projected box by actual stage-two joins. -/
theorem projected_edge_box (g : ShortExponential A p)
    {B U : Set E} (hB : CommonTrap g g B) (hBU : B ⊆ U)
    {x y z : E} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (π : E → Plane × ℝ) (σ υ : Plane × ℝ → ℝ)
    (c : Plane) {ρ l h d u : ℝ} (hρ : 0 < ρ) (ht : l ≤ h)
    (hI : Icc l h ⊆ Icc 0 1)
    (hσ : ∀ w ∈ closedBall c ρ ×ˢ Icc l h, σ w ∈ Icc 0 1)
    (hυ : ∀ w ∈ closedBall c ρ ×ˢ Icc l h, υ w ∈ Icc 0 1)
    (hF : ContinuousOn (edgeProjection g π x y z σ υ) (closedBall c ρ ×ˢ Icc l h))
    (hLip : ∀ t ∈ Icc l h, LipschitzOnWith (1/2 : ℝ≥0)
      (fun w => (edgeProjection g π x y z σ υ (w,t)).1-w) (closedBall c ρ))
    (hsmall : ∀ t ∈ Icc l h, ‖(edgeProjection g π x y z σ υ (c,t)).1-c‖ ≤ ρ/4)
    (hl : ∀ w ∈ closedBall c ρ, u ≤ (edgeProjection g π x y z σ υ (w,l)).2)
    (hh : ∀ w ∈ closedBall c ρ, (edgeProjection g π x y z σ υ (w,h)).2 ≤ d) :
    closedBall c (ρ/4) ×ˢ Icc d u ⊆
      π '' stage (neighborhoodInterp g U) {x, y, z} 2 := by
  intro v hv
  obtain ⟨w, hw, he⟩ := prism_subset (edgeProjection g π x y z σ υ) c hρ ht hF
    hLip hsmall hl hh hv
  refine ⟨edgeJoin g x y z (σ w) (υ w) w.2, ?_, he⟩
  exact edgeJoin_mem_stage g hB hBU hx hy hz (hσ w hw) (hυ w hw) (hI hw.2)

end KKM.AffineSecondStageThickness
