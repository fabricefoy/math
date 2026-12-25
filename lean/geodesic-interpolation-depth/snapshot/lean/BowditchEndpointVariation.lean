import BowditchNormalVariation

/-! First variation of a chord, differentiated once in its endpoint data. -/

open Filter Set Real
open scoped Topology InnerProductSpace

namespace KKM.BowditchJointEndpoint

open GaussLemma ShortGeodesicChart CovariantJacobi

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private abbrev I := Icc (0 : ℝ) 1

/-- First variation with both ends free. The squared speeds along the family
are constant in chord time, so the derivative of the speed can be evaluated
at any point on the reference chord. -/
theorem phase_first_variation (m : MetricConnection E)
    {F : (E × E) → ℝ → E × E} {D : ℝ → (E × E →L[ℝ] E × E)}
    {z : E × E} {a : ℝ → E × E} {t : ℝ} {da : E × E} {f : ℝ → ℝ}
    (ha : HasDerivAt a da t) (hz : a t = z)
    (hdom : ∀ s ∈ I, (F z s).1 ∈ m.domain)
    (hODE : ∀ s ∈ I, HasDerivWithinAt (F z)
      (spray (christoffelAcceleration m.Γ) (F z s)) I s)
    (hD : ∀ s ∈ I, HasFDerivAt (fun w => F w s) (D s) z)
    (hJ : IsCovariantJacobi m.Γ (F z) (toCovariant m.Γ (F z) (fun s => D s da)))
    (hf : ∀ s ∈ I, f =ᶠ[𝓝 t] fun u => m.g (F (a u) s).1 (F (a u) s).2 (F (a u) s).2) :
    HasDerivAt f (2*(m.g (F z 1).1 (F z 1).2 (D 1 da).1 -
                         m.g (F z 0).1 (F z 0).2 (D 0 da).1)) t := by
  let U (s : ℝ) := (F z s).2
  let Y := toCovariant m.Γ (F z) (fun s => D s da)
  let B (s : ℝ) := m.g (F z s).1 (U s) (Y s).1
  let C (s : ℝ) := m.g (F z s).1 (U s) (Y s).2
  have hP (s : ℝ) (hs : s ∈ I) : HasDerivAt f (2*C s) t := by
    have hd : HasFDerivAt (fun w => F w s) (D s) (a t) := hz.symm ▸ hD s hs
    have H : HasDerivAt (fun u => (F (a u) s).1) (D s da).1 t :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hd.comp_hasDerivAt t ha)
    have K : HasDerivAt (fun u => (F (a u) s).2) (D s da).2 t :=
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hd.comp_hasDerivAt t ha)
    have hg := m.pairing_deriv H.hasDerivWithinAt (hz.symm ▸ hdom s hs) K.hasDerivWithinAt
      (S := univ) K.hasDerivWithinAt
    rw [hasDerivWithinAt_univ,hz] at hg
    have hsym := m.torsion_free (F z s).1 (hdom s hs) (D s da).1 (F z s).2
    apply (hg.congr_of_eventuallyEq (hf s hs)).congr_deriv
    change m.g (F z s).1 ((D s da).2 + m.Γ (F z s).1 (D s da).1 (F z s).2)
      (F z s).2 + _ = _
    rw [hsym, m.symmetric _ (hdom s hs)]
    change C s + C s = _
    ring
  have zeroI : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have oneI : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have hC (s : ℝ) (hs : s ∈ I) : C s = C 0 := by
    linarith only [(hP s hs).unique (hP 0 zeroI)]
  have hB (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt B (C 0) I s := by
    have h := m.pairing_deriv ((hODE s hs).fst) (hdom s hs)
      ((hODE s hs).snd) ((hJ s hs).1)
    rw [← hC s hs]
    simpa only [B,C,U,Y,spray,christoffelAcceleration,neg_add_cancel,sub_add_cancel,
      map_zero,ContinuousLinearMap.zero_apply,zero_add] using h
  have hlinear (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun u => B u-u*C 0) 0 I s := by
    simpa only [id_eq,one_mul,sub_self] using (hB s hs).sub
      (((hasDerivAt_id s).mul_const (C 0)).hasDerivWithinAt (s := I))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hlinear (fun _ _ => le_rfl) 1 oneI
  have he : B 1 - C 0 = B 0 := by
    simpa only [norm_zero,zero_mul,norm_le_zero_iff,sub_eq_zero,one_mul,sub_zero] using h
  have hE : C 0 = B 1 - B 0 := by linarith only [he]
  simpa only [hE,B,U,Y,toCovariant] using hP 0 zeroI

end
end KKM.BowditchJointEndpoint
