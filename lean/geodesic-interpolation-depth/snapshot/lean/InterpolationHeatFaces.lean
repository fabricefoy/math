import InterpolationHeatCells
/-! Endpoint derivatives use the extension of the same closed cell.
Their bounds do not require differentiability across the corner. -/
open scoped Classical Topology
open Real Set
noncomputable section
namespace InterpolationHeat
variable {r start t : ℝ}

/-- The variance limits are affine on each closed mesh cell.
Choose a single face even when t is a mesh endpoint. -/
lemma face_M (v : Cell r start t) (x : Pt) {w : ℝ} (m : ℕ) (s : Set ℝ)
    (hside : (s ⊆ Iic start ∧ w=1) ∨ (s ⊆ Ici start ∧ w=0)) (ht : t ∈ s) :
    HasDerivWithinAt (fun z => U m r start z x)
      (-K m (sqr x) (hi r t)+w*K m (sqr x) (lo r start t)) s t := by
  let L := fun z : ℝ => lo r start t + (-w)*(z-t)
  have hL : HasDerivAt L (-w) t := by
    convert (((hasDerivAt_id' t).sub_const t).const_mul (-w)).const_add (lo r start t) using 1
    simp
  have ht' : L t = lo r start t := by simp [L]
  have hU : HasDerivAt (hi r) (-1) t := ((hasDerivAt_id' t).const_sub 3).add_const (r^2)
  have hd := dtime m (sqr x) (ht'.symm ▸ v.pl : 0 < L t) v.pu hL hU
  rw [ht'] at hd
  have hev : HasDerivAt (fun z => M m (sqr x) (L z) (hi r z))
      (-K m (sqr x) (hi r t)+w*K m (sqr x) (lo r start t)) t := by
    convert hd using 1
    ring
  refine hev.hasDerivWithinAt.congr (fun z hz => ?_) ?_
  · change M m (sqr x) (lo r start z) _ = _
    have he : lo r start z = L z := by
      unfold L lo
      rcases hside with ⟨ha,rfl⟩|⟨ha,rfl⟩
      · rw [max_eq_right (show z ≤ start from ha hz),max_eq_right (show t ≤ start from ha ht)]
        ring
      · rw [max_eq_left (show start ≤ z from ha hz),max_eq_left (show start ≤ t from ha ht)]
        ring
    rw [he]
  · unfold U; rw [ht']

lemma one_sided (v : Cell r start t) (x : Pt) {w : ℝ} (s : Set ℝ)
    (hside : (s ⊆ Iic start ∧ w=1) ∨ (s ⊆ Ici start ∧ w=0)) (ht : t ∈ s) :
    HasDerivWithinAt (fun z => potential z (sqr x) start r) (endV r start t x w) s t ∧
    endV r start t x w ≤ -(half r start t x ⬝ᵥ diag) ∧
    ∀ i, HasDerivWithinAt (fun z => half r start z x i) (endH r start t x w i) s t ∧
      |endH r start t x w i| ≤ 12/r^4 := by
  have hw : w=0 ∨ w=1 := hside.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have h (m : ℕ) := face_M v x m s hside ht
  simp only [pot_eq]
  refine ⟨h 0,endV_le v x hw,fun i => ⟨?_,endH_bound v x hw i⟩⟩
  convert ((h 2).const_mul (2*comp x i)).sub ((h 1).const_mul (diag i)) using 1
  unfold endH
  ring

end InterpolationHeat
