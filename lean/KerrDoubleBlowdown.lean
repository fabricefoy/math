import KerrThermalFibers

namespace KKM.KerrBolt

/-- Both polar planes use the same proper blowdown; no angular separation
is imposed when either radius is zero. -/
noncomputable def doublePolarBlowdown :
    (NNReal × Circle) × (NNReal × Circle) → ℂ × ℂ :=
  Prod.map polarBlowdown polarBlowdown

theorem doublePolarBlowdown_proper : IsProperMap doublePolarBlowdown :=
  polarBlowdown_proper.prodMap polarBlowdown_proper

theorem doublePolarBlowdown_quotient : Topology.IsQuotientMap doublePolarBlowdown :=
  doublePolarBlowdown_proper.isClosedMap.isQuotientMap
    doublePolarBlowdown_proper.continuous
    (polarBlowdown_surjective.prodMap polarBlowdown_surjective)

theorem doublePolarBlowdown_eq_iff (p q : (NNReal × Circle) × (NNReal × Circle)) :
    doublePolarBlowdown p = doublePolarBlowdown q ↔
      (p.1.1 = q.1.1 ∧ (p.1.1 = 0 ∨ p.1.2 = q.1.2)) ∧
      (p.2.1 = q.2.1 ∧ (p.2.1 = 0 ∨ p.2.2 = q.2.2)) := by
  change (polarBlowdown p.1, polarBlowdown p.2) =
    (polarBlowdown q.1, polarBlowdown q.2) ↔ _
  rw [Prod.mk.injEq, polarBlowdown_eq_iff, polarBlowdown_eq_iff]

#print axioms doublePolarBlowdown_proper
#print axioms doublePolarBlowdown_quotient
#print axioms doublePolarBlowdown_eq_iff

end KKM.KerrBolt
