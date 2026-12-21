import ChenTeoDiskTransitionsActual

open Set
open ChenTeo.RodChart
open ChenTeo.DiskGluing

namespace ChenTeo.CollapsedOrbit

private theorem project_regular_iff (p : CutOrbit) :
    project p ∈ range regularInclusion ↔ p.val ∈ regularOrbits := by
  constructor
  · rintro ⟨r,hr⟩
    have h := congrArg radial hr
    change (r.val.2.1,r.val.2.2.1) = (p.val.2.1,p.val.2.2.1) at h
    apply (regular_iff p.val).mpr
    have hx : r.val.2.1 = p.val.2.1 := congrArg (fun q : ℝ × ℝ => q.1) h
    have hy : r.val.2.2.1 = p.val.2.2.1 := congrArg (fun q : ℝ × ℝ => q.2) h
    exact ⟨hx ▸ ((regular_iff r.val).mp r.property).1,hy ▸ ((regular_iff r.val).mp r.property).2⟩
  · intro hp
    refine ⟨⟨p.val,hp⟩,?_⟩
    exact congrArg project (Subtype.ext rfl)

theorem diskChart_regular_iff (c : Cell) (z : Disks) (hz : z ∈ (diskChart c).target) :
    (diskChart c).symm z ∈ range regularInclusion ↔ z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep ((diskChart c).symm z)
  change project p = (diskChart c).symm z at hp
  have hc : p ∈ CellPreimage c := by
    change project p ∈ cellSource c
    rw [hp,← diskChart_source]
    exact (diskChart c).map_target hz
  have hread := diskChart_read c p hc
  rw [hp,(diskChart c).right_inv hz] at hread
  rw [← hp,hread,first_nonzero_iff,second_nonzero_iff,project_regular_iff]
  refine (regular_iff p.val).trans ?_
  have hw : rx c p < widthX ∧ ry c p < widthY := hc
  change radialX c p.val.2.1 < widthX ∧ radialY c p.val.2.2.1 < widthY at hw
  change p.val.2.1 ∈ Ioo (-1 : ℝ) (-(65/72)) ∧ p.val.2.2.1 ∈ Ioo (-(39/25) : ℝ) (-1)
    ↔ 0 < radialX c p.val.2.1 ∧ 0 < radialY c p.val.2.2.1
  cases c <;>
    simp only [radialX,radialY,signX,signY,x₀,y₀,widthX,widthY] at hw ⊢ <;>
    simp only [mem_Ioo] <;>
    constructor <;> intro h
  all_goals
    first
    | rcases h with ⟨⟨ha,hb⟩,hc,hd⟩
      exact ⟨by linarith,by linarith⟩
    | rcases h with ⟨ha,hb⟩
      exact ⟨⟨by linarith [hw.1], by linarith [hw.1]⟩,
        by linarith [hw.2], by linarith [hw.2]⟩

#print axioms diskChart_regular_iff
end ChenTeo.CollapsedOrbit
