import ChenTeoPolarExtension
import KerrThermalFibers

open Set
open KKM.KerrBolt

namespace ChenTeo.PolarExtension

local notation "period" => ChenTeo.RodChart.circumference
abbrev Spectator := ℝ × AddCircle period
abbrev HalfRod := {p : ChenTeo.RodChart.Orbit // (-1 : ℝ) ≤ p.2.1}
abbrev RawDisk := ℂ × Spectator

private theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos

noncomputable def rodCoordinatesHomeomorph : HalfRod ≃ₜ (NNReal × Circle) × Spectator where
  toFun p := ((⟨Real.sqrt (p.1.2.1 + 1),Real.sqrt_nonneg _⟩,
    AddCircle.homeomorphCircle period_pos.ne' p.1.1),p.1.2.2)
  invFun p := ⟨((AddCircle.homeomorphCircle period_pos.ne').symm p.1.2,
    -1 + (p.1.1 : ℝ)^2,p.2),le_add_of_nonneg_right (sq_nonneg _)⟩
  left_inv p := by
    apply Subtype.ext
    simp only [Homeomorph.symm_apply_apply]
    change (p.1.1,-1+(Real.sqrt (p.1.2.1+1))^2,p.1.2.2) = p.1
    rw [Real.sq_sqrt (by linarith [p.2])]
    have he : -1 + (p.1.2.1+1) = p.1.2.1 := by ring
    rw [he]
  right_inv p := by
    simp only [Homeomorph.apply_symm_apply]
    have h : -1 + (p.1.1 : ℝ)^2 + 1 = (p.1.1 : ℝ)^2 := by ring
    refine Prod.ext (Prod.ext (NNReal.eq ?_) rfl) rfl
    change Real.sqrt (-1 + (p.1.1 : ℝ)^2 + 1) = (p.1.1 : ℝ)
    rw [h,Real.sqrt_sq p.1.1.coe_nonneg]
  continuous_toFun := by
    have hv : Continuous (fun p : HalfRod => p.1) := continuous_subtype_val
    have hr : Continuous (fun p : HalfRod =>
        (⟨Real.sqrt (p.1.2.1+1),Real.sqrt_nonneg _⟩ : NNReal)) := by
      apply Continuous.subtype_mk
      exact ((continuous_fst.comp (continuous_snd.comp hv)).add continuous_const).sqrt
    exact (hr.prodMk ((AddCircle.homeomorphCircle period_pos.ne').continuous.comp
      (continuous_fst.comp hv))).prodMk (continuous_snd.comp (continuous_snd.comp hv))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((AddCircle.homeomorphCircle period_pos.ne').symm.continuous.comp
      (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_const.add ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).pow 2)).prodMk continuous_snd)

noncomputable def rodBlowdown (p : HalfRod) : RawDisk :=
  (polarBlowdown (rodCoordinatesHomeomorph p).1,p.1.2.2)

theorem rodBlowdown_quotient : Topology.IsQuotientMap rodBlowdown := by
  have h : IsProperMap rodBlowdown :=
    rodCoordinatesHomeomorph.isProperMap.comp
      (polarBlowdown_proper.prodMap (isProperMap_id : IsProperMap (id : Spectator → Spectator)))
  exact h.isClosedMap.isQuotientMap h.continuous
    ((polarBlowdown_surjective.prodMap Function.surjective_id).comp
      rodCoordinatesHomeomorph.surjective)

/-- Only the first normalized rod circle collapses and only at x = -1. -/
theorem rodBlowdown_eq_iff (p q : HalfRod) :
    rodBlowdown p = rodBlowdown q ↔
      p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.1.2.2 ∧
        (p.1.2.1 = -1 ∨ p.1.1 = q.1.1) := by
  have hr : (rodCoordinatesHomeomorph p).1.1 = (rodCoordinatesHomeomorph q).1.1 ↔
      p.1.2.1 = q.1.2.1 := by
    constructor
    · intro he
      have hh := congrArg (fun (r : NNReal) => (r : ℝ)) he
      change Real.sqrt (p.1.2.1+1) = Real.sqrt (q.1.2.1+1) at hh
      have hh' := congrArg (fun r : ℝ => r^2) hh
      dsimp only at hh'
      rw [Real.sq_sqrt (by linarith [p.property]), Real.sq_sqrt (by linarith [q.property])] at hh'
      linarith
    · intro he
      apply NNReal.eq
      change Real.sqrt (p.1.2.1+1) = Real.sqrt (q.1.2.1+1)
      rw [he]
  have hz : (rodCoordinatesHomeomorph p).1.1 = 0 ↔ p.1.2.1 = -1 := by
    constructor
    · intro he
      have hh := congrArg (fun (r : NNReal) => (r : ℝ)) he
      change Real.sqrt (p.1.2.1+1) = 0 at hh
      have hh' := Real.sq_sqrt (show 0 ≤ p.1.2.1+1 by linarith [p.property])
      rw [hh] at hh'
      linarith
    · intro he
      apply NNReal.eq
      change Real.sqrt (p.1.2.1+1) = 0
      simp [he]
  rw [rodBlowdown,rodBlowdown,Prod.mk.injEq,polarBlowdown_eq_iff,hr,hz]
  change (_ ∧ (_ ∨ AddCircle.homeomorphCircle period_pos.ne' p.1.1 =
    AddCircle.homeomorphCircle period_pos.ne' q.1.1)) ∧ _ ↔ _
  simp only [(AddCircle.homeomorphCircle period_pos.ne').injective.eq_iff]
  tauto

def openRodDisk : Set RawDisk :=
  {p | ‖p.1‖ < Real.sqrt (7/72) ∧ p.2.1 ∈ Ioo (-39/25 : ℝ) (-1)}

theorem openRodDisk_open : IsOpen openRodDisk :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))

theorem rodBlowdown_mem_disk_iff (p : HalfRod) :
    rodBlowdown p ∈ openRodDisk ↔
      p.1.2.1 < -(65/72) ∧ p.1.2.2.1 ∈ Ioo (-39/25 : ℝ) (-1) := by
  have hn := congrArg (fun r : NNReal => (r : ℝ))
    (polarBlowdown_norm (rodCoordinatesHomeomorph p).1)
  change ‖(rodBlowdown p).1‖ = Real.sqrt (p.1.2.1 + 1) at hn
  change ‖(rodBlowdown p).1‖ < Real.sqrt (7/72) ∧
    p.1.2.2.1 ∈ Ioo (-39/25 : ℝ) (-1) ↔ _
  rw [hn, Real.sqrt_lt_sqrt_iff (by linarith [p.property] : 0 ≤ p.1.2.1 + 1)]
  have h : p.1.2.1 + 1 < (7/72 : ℝ) ↔ p.1.2.1 < -(65/72 : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [h]

theorem rodBlowdown_restrict_quotient :
    Topology.IsQuotientMap (openRodDisk.restrictPreimage rodBlowdown) :=
  rodBlowdown_quotient.restrictPreimage_isOpen openRodDisk_open

#print axioms rodBlowdown_mem_disk_iff
#print axioms rodBlowdown_eq_iff
#print axioms rodBlowdown_restrict_quotient
end ChenTeo.PolarExtension
