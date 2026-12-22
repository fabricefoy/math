import ProfileDirectionContinuity

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence
open KKM.SprayContactSelectionSmooth KKM.PlanarContactSelection

namespace KKM.ProjectiveQuadraticContacts

noncomputable section

def finiteRep (s : ℝ) : UnitPair :=
  ⟨((rep s).val.2,(rep s).val.1), by linarith [(rep s).property]⟩

def finiteDirection (s : ℝ) : Directions := direction (finiteRep s)

theorem finite_value (p q : ℝ → ℝ) (t s : ℝ) :
    directionValue p q t (finiteDirection s) = extendedSlopeKernel p t s := by
  rw [finiteDirection,directionValue_mk]
  simp only [projectiveValue,finiteRep,rep_snd,if_false,rep_slope]

theorem reciprocal_value {p q : ℝ → ℝ} {t u : ℝ}
    (hden : 1-t*u ≠ 0) (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u)) :
    directionValue p q t (chart u) = kernel p q (t,u) := by
  rw [chart,directionValue_mk]
  have hn : d t ((rep u).val.1/(rep u).val.2) ≠ 0 := by simpa only [rep_slope,d] using hden
  simpa only [rep_slope] using projectiveValue_reciprocal (rep_snd u) hn hpq

theorem finite_ne_reciprocal {t u : ℝ} (hden : 1-t*u ≠ 0) :
    finiteDirection t ≠ chart u := by
  intro he
  have hC (z w : UnitPair) (hzw : direction z = direction w) :
      z.val.1*w.val.2 = w.val.1*z.val.2 := by
    rcases direction_eq.mp hzw with h | h
    · rw [h]
    · rw [h]
      simp only [antipode,neg_mul,mul_neg]
  have H := hC (finiteRep t) (rep u) he
  have hn₁ := Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1+t^2)
  have hn₂ := Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1+u^2)
  dsimp [finiteRep,rep] at H
  apply hden
  field_simp [hn₁,hn₂] at H
  have heq : (1 : ℝ) * (√(1 + t^2)*√(1 + u^2)) = (u*t)*(√(1 + t^2)*√(1 + u^2)) := by
    simpa only [one_mul,mul_comm (√(1 + t^2)) (√(1 + u^2))] using
      H.trans (by rw [mul_comm (√(1 + t^2)) (√(1 + u^2))])
  have h1 := mul_right_cancel₀ (mul_ne_zero hn₁ hn₂) heq
  nlinarith only [h1]

private theorem diagonal_value (p q : ℝ → ℝ) (t : ℝ) :
    directionValue p q t (finiteDirection t) = deriv (deriv p) t / 2 := by
  rw [finite_value]
  simp [extendedSlopeKernel,show (2 : ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]

/-- The reciprocal maximum, its diagonal gap and the horizontal test together
test every unoriented direction of the compact projective model. -/
theorem strict_global_of_kernel_tests {p q : ℝ → ℝ} {t u σ : ℝ}
    (hden : 1-t*u ≠ 0)
    (hpq : ∀ u : ℝ, u ≠ 0 → q u = u^2*p (1/u))
    (hK : ∀ v : ℝ, v ≠ u → 1-t*v ≠ 0 → 0 < σ*(kernel p q (t,u)-kernel p q (t,v)))
    (hdiag : 0 < σ*(kernel p q (t,u)-deriv (deriv p) t/2))
    (hhoriz : t ≠ 0 → 0 < σ*(kernel p q (t,u)-slopeKernel p (deriv p) t 0)) :
    ∀ z : Directions, z ≠ chart u →
      0 < σ*(directionValue p q t (chart u)-directionValue p q t z) := by
  rw [reciprocal_value hden hpq]
  intro z hz
  obtain ⟨w,rfl⟩ := (show Function.Surjective direction from Quotient.mk_surjective) z
  rw [directionValue_mk]
  by_cases hb : w.val.2 = 0
  · have ha : w.val.1 ≠ 0 := by
      intro a
      simpa [a,hb] using w.property
    rw [projectiveValue,if_neg ha,hb,zero_div]
    by_cases ht : t = 0
    · subst t
      simpa only [extendedSlopeKernel,if_pos rfl,show (2 : ℕ) = 1+1 by rfl,
        iteratedDeriv_succ,iteratedDeriv_one] using hdiag
    · exact (by simpa only [extendedSlopeKernel,if_neg (Ne.symm ht)] using hhoriz ht)
  · let v := w.val.1/w.val.2
    have hdir : direction w = chart v :=
      same_slope hb (rep_snd v) (rep_slope v).symm
    have hne : v ≠ u := fun h => hz (h ▸ hdir)
    by_cases hP : 1-t*v = 0
    · have ha : w.val.1 ≠ 0 := by
        intro a
        simp [v,a] at hP
      have hSlope : w.val.2/w.val.1 = t := by
        apply (div_eq_iff ha).mpr
        dsimp [v] at hP
        field_simp [hb] at hP
        linarith
      rw [projectiveValue, if_neg ha, hSlope]
      simpa only [extendedSlopeKernel,if_pos rfl,show (2 : ℕ) = 1+1 by rfl,
        iteratedDeriv_succ,iteratedDeriv_one] using hdiag
    · rw [projectiveValue_reciprocal hb (by exact hP) hpq]
      exact hK v hne hP

/-- A strict signed optimizer on the projective direction space gives the
two exact contact lines and strict second derivatives in their slope charts. -/
theorem strict_projective_contact (P : ℝ × ℝ → ℝ)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w)
    {t u σ : ℝ}
    (hp : ContDiff ℝ 3 (fun s : ℝ => P (1,s)))
    (hq : ContDiff ℝ 2 (fun s : ℝ => P (s,1)))
    (hden : 1-t*u ≠ 0) :
    let p := fun s : ℝ => P (1,s)
    let q := fun s : ℝ => P (s,1)
    let c := kernel p q (t,u)
    (∀ z : Directions, z ≠ chart u →
      0 < σ*(directionValue p q t (chart u)-directionValue p q t z)) →
    KKM.SprayContactBranchSmooth.contactPartialU (kernel p q) (t,u) = 0 →
    0 < -σ*fderiv ℝ (KKM.SprayContactBranchSmooth.contactPartialU (kernel p q)) (t,u) (0,1) →
    (∀ w : ℝ × ℝ,
      0 ≤ σ*(KKM.SprayFlatContactSelection.contactQuadratic p t c w-P w) ∧
      (KKM.SprayFlatContactSelection.contactQuadratic p t c w = P w ↔
        w.2 = t*w.1 ∨ w.1 = u*w.2)) ∧
    0 < σ*(2*c-deriv (deriv p) t) ∧
    HasDerivAt (deriv (fun s => KKM.SprayFlatContactSelection.contactQuadratic p t c (1,s)-p s))
      (2*c-deriv (deriv p) t) t ∧
    (∃ D : ℝ, 0 < σ*D ∧
      HasDerivAt (deriv (fun s => KKM.SprayFlatContactSelection.contactQuadratic p t c (s,1)-q s)) D u) := by
  intro p q c hopt hcrit hsec
  have hpq : ∀ v : ℝ, v ≠ 0 → q v = v^2*p (1/v) :=
    fun _ hv => KKM.SprayContactPersistence.profile_reciprocal_chart hP hv
  have hu := reciprocal_value hden hpq
  have hK (v : ℝ) (hne : v ≠ u) (hd : 1-t*v ≠ 0) :
      0 < σ*(c-kernel p q (t,v)) := by
    simpa only [hu,reciprocal_value hd hpq] using
      hopt (chart v) (fun h => hne (chart_injective h))
  have hB := hopt (finiteDirection t) (finite_ne_reciprocal hden)
  rw [hu, diagonal_value] at hB
  have hH (ht : t ≠ 0) : 0 < σ*(c-slopeKernel p (deriv p) t 0) := by
    have hne : finiteDirection 0 ≠ chart u := finite_ne_reciprocal (by norm_num)
    simpa only [hu,finite_value,extendedSlopeKernel,if_neg (Ne.symm ht)] using
      hopt (finiteDirection 0) hne
  refine ⟨KKM.SprayFlatContactSelection.strict_kernel_extremum_gives_contact P hP t u σ hK hH,
    ?_,KKM.SprayFlatContactSelection.contact_base_second_derivative hp t c,?_⟩
  · have hv : σ*(2*c-deriv (deriv p) t) = 2*(σ*(c-deriv (deriv p) t/2)) := by ring
    rw [hv]
    exact mul_pos (by norm_num) hB
  · refine ⟨-(1-t*u)^2*fderiv ℝ (KKM.SprayContactBranchSmooth.contactPartialU (kernel p q)) (t,u) (0,1),
      ?_, KKM.SprayFlatContactSelection.contact_partner_second_derivative (P := P) hp hq hden hcrit⟩
    have h := mul_pos (sq_pos_of_ne_zero hden) hsec
    convert h using 1
    ring

/-- Every signed quadratic support tangent at a finite slope has the
one-parameter form used in the divided-difference argument. -/
theorem signed_quadratic_tangent_form (P : ℝ × ℝ → ℝ) {t σ a b c : ℝ}
    (hσ : σ ≠ 0)
    (hp : DifferentiableAt ℝ (fun s : ℝ => P (1,s)) t)
    (hbase : a+b*t+c*t^2 = P (1,t))
    (h : ∀ w : ℝ × ℝ, 0 ≤ σ*(a*w.1^2+b*w.1*w.2+c*w.2^2-P w)) :
    ∀ w : ℝ × ℝ, a*w.1^2+b*w.1*w.2+c*w.2^2 =
      KKM.SprayFlatContactSelection.contactQuadratic (fun s => P (1,s)) t c w := by
  let F (s : ℝ) := σ*(a+b*s+c*s^2-P (1,s))
  have hmin : IsLocalMin F t := Eventually.of_forall fun s => by
    have H := h (1,s)
    simpa only [F,one_pow,mul_one,hbase, sub_self, mul_zero] using H
  have hder : HasDerivAt F (σ*(b+2*c*t-deriv (fun s => P (1,s)) t)) t := by
    have hb : HasDerivAt (fun s => b*s) b t := by simpa using (hasDerivAt_id t).const_mul b
    have hc : HasDerivAt (fun s => c*s^2) (2*c*t) t := by
      convert ((hasDerivAt_id t).pow 2).const_mul c using 1
      simp
      ring
    exact (((hb.const_add a).add hc).sub hp.hasDerivAt).const_mul σ
  have hd : deriv (fun s : ℝ => P (1,s)) t = b+2*c*t :=
    (sub_eq_zero.mp ((mul_eq_zero.mp (hmin.hasDerivAt_eq_zero hder)).resolve_left hσ)).symm
  intro w
  unfold KKM.SprayFlatContactSelection.contactQuadratic
  dsimp only
  rw [← hbase,hd]
  ring

/-- A signed support with two independent contacts is the only signed
quadratic support through its base which has a further contact. -/
theorem unique_signed_quadratic_contact (P : ℝ × ℝ → ℝ) {t u σ c : ℝ}
    (hσ : σ ≠ 0) (hp : DifferentiableAt ℝ (fun s : ℝ => P (1,s)) t)
    (hden : 1-t*u ≠ 0)
    (hQ : ∀ w : ℝ × ℝ,
      0 ≤ σ*(KKM.SprayFlatContactSelection.contactQuadratic (fun s => P (1,s)) t c w-P w))
    (hsecond : KKM.SprayFlatContactSelection.contactQuadratic (fun s => P (1,s)) t c (u,1) = P (u,1))
    {a b d : ℝ} (hbase : a+b*t+d*t^2 = P (1,t))
    (h : ∀ w : ℝ × ℝ, 0 ≤ σ*(a*w.1^2+b*w.1*w.2+d*w.2^2-P w))
    {z : ℝ × ℝ} (hz : z.2-t*z.1 ≠ 0)
    (hcontact : a*z.1^2+b*z.1*z.2+d*z.2^2 = P z) :
    ∀ w : ℝ × ℝ, a*w.1^2+b*w.1*w.2+d*w.2^2 =
      KKM.SprayFlatContactSelection.contactQuadratic (fun s => P (1,s)) t c w := by
  let Q := KKM.SprayFlatContactSelection.contactQuadratic (fun s => P (1,s)) t
  have hrep := signed_quadratic_tangent_form P hσ hp hbase h
  have hdiff (w : ℝ × ℝ) : Q d w-Q c w = (d-c)*(w.2-t*w.1)^2 := by
    simp only [Q,KKM.SprayFlatContactSelection.contactQuadratic]
    ring
  have h₁ := h (u,1)
  change 0 ≤ σ*(a*(u,1).1^2+b*(u,1).1*(u,1).2+d*(u,1).2^2-P (u,1)) at h₁
  rw [hrep, ← hsecond] at h₁
  change 0 ≤ σ*(Q d (u,1)-Q c (u,1)) at h₁
  rw [hdiff, ← mul_assoc] at h₁
  have hdc := nonneg_of_mul_nonneg_left h₁ (sq_pos_of_ne_zero hden)
  have h₂ := hQ z
  rw [← hcontact,hrep] at h₂
  change 0 ≤ σ*(Q c z-Q d z) at h₂
  rw [← neg_sub,hdiff,mul_neg,← mul_assoc,neg_nonneg] at h₂
  have hcd := nonpos_of_mul_nonpos_left h₂ (sq_pos_of_ne_zero hz)
  have he := (mul_eq_zero.mp (le_antisymm hcd hdc)).resolve_left hσ
  simpa only [sub_eq_zero.mp he] using hrep

#print axioms strict_global_of_kernel_tests
#print axioms strict_projective_contact
#print axioms unique_signed_quadratic_contact

end
end KKM.ProjectiveQuadraticContacts
