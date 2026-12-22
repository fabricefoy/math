import ProjectiveQuadraticContacts

open Set Filter
open scoped Topology ContDiff
open KKM.ProfileChartPersistence KKM.ProjectiveCirclePersistence
open KKM.ProjectiveQuadraticContacts KKM.SprayFlatContactSelection
open KKM.PlanarContactSelection KKM.SprayContactBranchSmooth KKM.SprayContactSelectionSmooth

namespace KKM.SignedQuadraticPair

noncomputable section

def SignedSupport (P : ℝ × ℝ → ℝ) (σ a b c : ℝ) : Prop :=
  ∀ w : ℝ × ℝ, 0 ≤ σ*(a*w.1^2+b*w.1*w.2+c*w.2^2-P w)

/-- A quadratic's exact contacts, signed second-order gaps and uniqueness
when based at either of its two contact directions. -/
structure Pair (P : ℝ × ℝ → ℝ) (σ t u ε : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  support : SignedSupport P σ a b c
  exactContacts : ∀ w : ℝ × ℝ,
    a*w.1^2+b*w.1*w.2+c*w.2^2 = P w ↔ w.2 = t*w.1 ∨ w.1 = u*w.2
  baseGap : ℝ
  partnerGap : ℝ
  baseGap_lower : ε ≤ σ*baseGap
  partnerGap_lower : ε ≤ σ*partnerGap
  baseDeriv : HasDerivAt (deriv (fun s : ℝ => a+b*s+c*s^2-P (1,s))) baseGap t
  partnerDeriv : HasDerivAt (deriv (fun s : ℝ => a*s^2+b*s+c-P (s,1))) partnerGap u
  baseUnique : ∀ a' b' c', SignedSupport P σ a' b' c' →
    a'+b'*t+c'*t^2 = P (1,t) →
    ∀ z : ℝ × ℝ, z.2-t*z.1 ≠ 0 → a'*z.1^2+b'*z.1*z.2+c'*z.2^2 = P z →
      ∀ w : ℝ × ℝ, a'*w.1^2+b'*w.1*w.2+c'*w.2^2 = a*w.1^2+b*w.1*w.2+c*w.2^2
  partnerUnique : ∀ a' b' c', SignedSupport P σ a' b' c' →
    a'*u^2+b'*u+c' = P (u,1) →
    ∀ z : ℝ × ℝ, z.1-u*z.2 ≠ 0 → a'*z.1^2+b'*z.1*z.2+c'*z.2^2 = P z →
      ∀ w : ℝ × ℝ, a'*w.1^2+b'*w.1*w.2+c'*w.2^2 = a*w.1^2+b*w.1*w.2+c*w.2^2

/-- Translate the projective extremum into a quadratic with explicit bounds
at both contacts. Partner uniqueness uses the swapped coordinates. -/
theorem pair_of_projective_gap (P : ℝ × ℝ → ℝ)
    (hP : ∀ w (r : ℝ), P (r • w) = r^2*P w) {σ t u ε : ℝ}
    (hσ : σ ≠ 0) (hε : 0 < ε) (hd : 1-t*u ≠ 0)
    (hp : ContDiff ℝ 3 (fun s : ℝ => P (1,s)))
    (hq : ContDiff ℝ 2 (fun s : ℝ => P (s,1))) :
    let p := fun s : ℝ => P (1,s)
    let q := fun s : ℝ => P (s,1)
    (∀ x, x ≠ chart u → 0 < σ*(directionValue p q t (chart u)-directionValue p q t x)) →
    contactPartialU (kernel p q) (t,u) = 0 →
    ε ≤ 2*σ*(directionValue p q t (chart u)-directionValue p q t (finiteDirection t)) →
    ε ≤ -(1-t*u)^2*σ*fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1) →
    Nonempty (Pair P σ t u ε) := by
  intro p q hopt hcrit hbase hpartner
  let c := kernel p q (t,u)
  let a := p t-deriv p t*t+c*t^2
  let b := deriv p t-2*c*t
  let D := -(1-t*u)^2*fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1)
  let Q := contactQuadratic p t c
  have hpos : 0 < -σ*fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1) := by
    apply pos_of_mul_pos_left _ (sq_pos_of_ne_zero hd).le
    linarith only [hε, hpartner, show (1-t*u)^2*(-σ*fderiv ℝ
      (contactPartialU (kernel p q)) (t,u) (0,1)) =
      -(1-t*u)^2*σ*fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1) by ring]
  obtain ⟨hQ,_,hDb,_⟩ := strict_projective_contact P hP hp hq hd hopt hcrit hpos
  have hDp : HasDerivAt (deriv (fun s : ℝ => Q (s,1)-q s)) D u :=
    contact_partner_second_derivative (P := P) hp hq hd hcrit
  have repr (w : ℝ × ℝ) : Q w = a*w.1^2+b*w.1*w.2+c*w.2^2 := by
    simp only [Q,contactQuadratic,a,b]
    ring
  have qc : Q (u,1) = P (u,1) := ((hQ _).2).mpr (Or.inr (by simp))
  have qb : Q (1,t) = P (1,t) := ((hQ _).2).mpr (Or.inl (by simp))
  refine ⟨{
    a := a
    b := b
    c := c
    support := ?_
    exactContacts := ?_
    baseGap := 2*c-deriv (deriv p) t
    partnerGap := D
    baseGap_lower := ?_
    partnerGap_lower := ?_
    baseDeriv := ?_
    partnerDeriv := ?_
    baseUnique := ?_
    partnerUnique := ?_ }⟩
  · intro w
    rw [← repr w]
    exact (hQ w).1
  · intro w
    rw [← repr w]
    exact (hQ w).2
  · have hqP (s : ℝ) (hs : s ≠ 0) : q s = s^2*p (1/s) :=
      KKM.SprayContactPersistence.profile_reciprocal_chart hP hs
    rw [reciprocal_value hd hqP,finite_value] at hbase
    simp only [extendedSlopeKernel, if_pos rfl, show (2 : ℕ) = 1+1 by rfl,
      iteratedDeriv_succ, iteratedDeriv_one, if_true, iteratedDeriv_zero] at hbase
    change ε ≤ σ*(2*kernel p q (t,u)-deriv (deriv p) t)
    linarith only [hbase,show 2*σ*(kernel p q (t,u)-deriv (deriv p) t / 2) =
      σ*(2*kernel p q (t,u)-deriv (deriv p) t) by ring]
  · change ε ≤ σ * (-(1-t*u)^2*fderiv ℝ (contactPartialU (kernel p q)) (t,u) (0,1))
    convert hpartner using 1
    ring
  · have he : (fun s : ℝ => a+b*s+c*s^2-P (1,s)) = fun s => Q (1,s)-p s := by
      funext s
      rw [repr]
      simp [p]
    rw [he]
    exact hDb
  · have he : (fun s : ℝ => a*s^2+b*s+c-P (s,1)) = fun s => Q (s,1)-q s := by
      funext s
      rw [repr]
      simp [q]
    rw [he]
    exact hDp
  · intro A B C hSup hb' z hz hc' w
    rw [← repr]
    exact unique_signed_quadratic_contact P hσ ((hp.differentiable (by norm_num)).differentiableAt) hd
      (fun w => (hQ w).1) qc hb' hSup hz hc' w
  · let Ps := fun w : ℝ × ℝ => P (w.2,w.1)
    have hS : SignedSupport Ps σ c b a := by
      intro w
      have h := (hQ (w.2,w.1)).1
      change 0 ≤ σ*(Q (w.2,w.1)-P (w.2,w.1)) at h
      rw [repr] at h
      dsimp [Ps]
      convert h using 1
      ring
    have hC : c+b*u+a*u^2 = Ps (1,u) := by
      rw [show Ps (1,u) = Q (u,1) from qc.symm, repr]
      simp only [one_pow, mul_one]
      ring
    have hT := signed_quadratic_tangent_form Ps hσ
      ((hq.differentiable (by norm_num)).differentiableAt) hC hS
    have hSwap (w : ℝ × ℝ) :
        contactQuadratic (fun s => Ps (1,s)) u a w = Q (w.2,w.1) := by
      rw [← hT, repr]
      ring
    intro A B C hSup hb' z hz hc' w
    have hSup' : SignedSupport Ps σ C B A := by
      intro y
      have h := hSup (y.2,y.1)
      dsimp [Ps, SignedSupport] at *
      convert h using 1
      ring
    have hb'' : C+B*u+A*u^2 = Ps (1,u) := by dsimp [Ps]; linarith only [hb']
    have hc'' : C*z.2^2+B*z.2*z.1+A*z.1^2 = Ps (z.2,z.1) := by
      dsimp [Ps]
      linear_combination hc'
    have hEq := unique_signed_quadratic_contact Ps hσ ((hq.differentiable (by norm_num)).differentiableAt)
      (show 1-u*t ≠ 0 by rwa [mul_comm u t])
      (c := a) (fun y => by rw [hSwap]; exact (hQ _).1)
      (by rw [hSwap]; exact qb) hb'' hSup' (z := (z.2,z.1)) hz hc'' (w.2,w.1)
    rw [hSwap, repr] at hEq
    dsimp only at hEq
    linear_combination hEq

#print axioms pair_of_projective_gap

end
end KKM.SignedQuadraticPair
