import SingularShuffleProduct

/-! # The shuffle respects relative chain equivalence -/

open CategoryTheory CategoryTheory.Preadditive
open KKM.RelativeSingular KKM.FoldedAnnulus

namespace KKM.CellularComparison

noncomputable section

/-- Two chains agree modulo an ambient boundary and a chain in the subspace. -/
def RelativeChainEq {X : TopCat.{0}} (A : Set X) {p : ℕ} (c d : Chain X p) : Prop :=
  ∃ (w : Chain X (p+1)) (e : Chain (TopCat.of A) p),
    c = d + boundary (n := p) w + push (inclusion X A) e

/-- The boundary of a relative cycle comes from the subspace. -/
def RelativeChainCycle {X : TopCat.{0}} (A : Set X) {p : ℕ} (c : Chain X (p+1)) : Prop :=
  ∃ e : Chain (TopCat.of A) p, boundary (n := p) c = push (inclusion X A) e

theorem RelativeChainEq.trans {X : TopCat.{0}} {A : Set X} {p : ℕ} {c d e : Chain X p}
    (h : RelativeChainEq A c d) (k : RelativeChainEq A d e) : RelativeChainEq A c e := by
  obtain ⟨w, a, hw⟩ := h
  obtain ⟨v, b, hv⟩ := k
  refine ⟨v+w, b+a, ?_⟩
  rw [hw, hv, boundary_add_chain, push_add_chain]
  abel

private theorem push_comp' {X Y Z : TopCat.{0}} {p : ℕ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : Chain X p) : push g (push f c) = push (f ≫ g) c := by
  simp [push, Category.assoc]

private theorem push_id' {X : TopCat.{0}} {p : ℕ} (c : Chain X p) :
    push (𝟙 X) c = c := by simp [push]

theorem RelativeChainEq.map {X Y : TopCat.{0}} {A : Set X} {B : Set Y} {p : ℕ}
    {c d : Chain X p} (h : RelativeChainEq A c d) (f : PairMap X A Y B) :
    RelativeChainEq B (push f.ambient c) (push f.ambient d) := by
  obtain ⟨w, e, he⟩ := h
  refine ⟨push f.ambient w, push f.boundary e, ?_⟩
  rw [he, push_add_chain, push_add_chain, boundary_push_chain, push_comp', push_comp', f.square]

theorem RelativeChainEq.reindex {X : TopCat.{0}} {A : Set X} {p q : ℕ} (k : p = q)
    {c d : Chain X p} (h : RelativeChainEq A c d) :
    RelativeChainEq A (CellularComparison.regrade k c) (CellularComparison.regrade k d) := by
  subst q
  exact h

/-- The union of the two faces of a product pair. -/
def pairFrontier {X Y : TopCat.{0}} (A : Set X) (B : Set Y) : Set (X × Y) :=
  {xy | xy.1 ∈ A ∨ xy.2 ∈ B}

private def leftFace {X Y : TopCat.{0}} (A : Set X) (B : Set Y) :
    TopCat.of (A × Y) ⟶ TopCat.of (pairFrontier A B) :=
  TopCat.ofHom ⟨fun xy => ⟨(xy.1.1, xy.2), Or.inl xy.1.2⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩

private def rightFace {X Y : TopCat.{0}} (A : Set X) (B : Set Y) :
    TopCat.of (X × B) ⟶ TopCat.of (pairFrontier A B) :=
  TopCat.ofHom ⟨fun xy => ⟨(xy.1, xy.2.1), Or.inr xy.2.2⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

set_option maxHeartbeats 1500000 in
private theorem include_leftFace {X Y : TopCat.{0}} (A : Set X) (B : Set Y)
    {p q : ℕ} (a : Chain (TopCat.of A) p) (d : Chain Y q) :
    push (inclusion (TopCat.of (X × Y)) (pairFrontier A B)) (push (leftFace A B) (cross a d)) =
      cross (push (inclusion X A) a) d := by
  rw [push_comp']
  change push (productMap (inclusion X A) (𝟙 Y)) (cross a d) = _
  rw [cross_natural, push_id']

set_option maxHeartbeats 1500000 in
private theorem include_rightFace {X Y : TopCat.{0}} (A : Set X) (B : Set Y)
    {p q : ℕ} (c : Chain X p) (b : Chain (TopCat.of B) q) :
    push (inclusion (TopCat.of (X × Y)) (pairFrontier A B)) (push (rightFace A B) (cross c b)) =
      cross c (push (inclusion Y B) b) := by
  rw [push_comp']
  change push (productMap (𝟙 X) (inclusion Y B)) (cross c b) = _
  rw [cross_natural, push_id']

private theorem regrade_comp' {X : TopCat.{0}} {p q r : ℕ} (h : p = q) (k : q = r)
    (c : Chain X p) : regrade k (regrade h c) = regrade (h.trans k) c := by
  subst q; subst r; rfl

private theorem boundary_regrade' {X : TopCat.{0}} {p q : ℕ} (h : p = q) (c : Chain X (p+1)) :
    boundary (n := q) (regrade (congrArg (· + 1) h) c) = regrade h (boundary (n := p) c) := by
  subst q
  rfl

private theorem push_regrade' {X Y : TopCat.{0}} {p q : ℕ} (f : X ⟶ Y) (h : p = q)
    (c : Chain X p) : push f (regrade h c) = regrade h (push f c) := by
  subst q
  rfl

set_option maxHeartbeats 2300000 in
/-- Replace the left input modulo relative boundaries when the right input is a relative cycle. -/
theorem RelativeChainEq.cross_left {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    {p q : ℕ} {c c' : Chain X (p+1)} {d : Chain Y (q+1)}
    (h : RelativeChainEq A c c') (hd : RelativeChainCycle B d) :
    RelativeChainEq (pairFrontier A B) (cross c d) (cross c' d) := by
  obtain ⟨w, a, hw⟩ := h
  obtain ⟨b, hb⟩ := hd
  have he : (p+2)+q = (p+1)+(q+1) := by omega
  let t := (-1 : ℤ) ^ (p+2)
  refine ⟨regrade (congrArg (·+1) he) (cross (p := p+2) (q := q+1) w d),
    push (leftFace A B) (cross a d) -
      t • regrade he (push (rightFace A B) (cross (p := p+2) (q := q) w b)), ?_⟩
  rw [hw, cross_add_left, cross_add_left, boundary_regrade', boundary_cross (p := p+1) (q := q),
    regrade_add, regrade_comp', regrade_rfl, regrade_zsmul, hb, push_sub_chain,
    push_zsmul_chain, push_regrade', include_leftFace, include_rightFace]
  abel

set_option maxHeartbeats 2300000 in
/-- Replace the right input modulo relative boundaries when the left input is a relative cycle. -/
theorem RelativeChainEq.cross_right {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    {p q : ℕ} {c : Chain X (p+1)} {d d' : Chain Y (q+1)}
    (hc : RelativeChainCycle A c) (h : RelativeChainEq B d d') :
    RelativeChainEq (pairFrontier A B) (cross c d) (cross c d') := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨w, b, hw⟩ := h
  have he : p+(q+2) = (p+1)+(q+1) := by omega
  let t := (-1 : ℤ) ^ (p+1)
  refine ⟨t • cross (p := p+1) (q := q+2) c w,
    push (rightFace A B) (cross c b) -
      t • regrade he (push (leftFace A B) (cross (p := p) (q := q+2) a w)), ?_⟩
  rw [hw, cross_add_right, cross_add_right, show boundary (t • cross (p := p+1) (q := q+2) c w) =
    t • boundary (cross (p := p+1) (q := q+2) c w) by simp [boundary, zsmul_comp],
    boundary_cross (p := p) (q := q+1), ha, smul_add, smul_smul,
    show t * (-1 : ℤ) ^ (p+1) = 1 by
      dsimp [t]
      rw [← mul_pow]
      norm_num,
    one_smul, push_sub_chain, push_zsmul_chain, push_regrade', include_leftFace, include_rightFace]
  abel

set_option maxHeartbeats 2000000 in
/-- A degree-zero right chain has no boundary contribution. -/
theorem RelativeChainEq.cross_left_zero_right {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    {p : ℕ} {c c' : Chain X (p+1)} (d : Chain Y 0)
    (h : RelativeChainEq A c c') :
    RelativeChainEq (pairFrontier A B) (cross (p := p+1) (q := 0) c d) (cross c' d) := by
  obtain ⟨w, a, hw⟩ := h
  refine ⟨cross (p := p+2) (q := 0) w d, push (leftFace A B) (cross a d), ?_⟩
  rw [hw, cross_add_left, cross_add_left, boundary_cross_zero_right, include_leftFace]

#print axioms RelativeChainEq.cross_left
#print axioms RelativeChainEq.cross_right

end

end KKM.CellularComparison
