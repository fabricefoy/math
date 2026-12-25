import SprayTreeCutoffError

/-! A local obstruction and an exact vertical adjustment test for split replacement. -/

open scoped unitInterval

namespace KKM.SpraySplitReplacement

local notation "SplitTree" => KKM.InterpolationTreeClipping.Tree

noncomputable section

structure Lift where
  x : ℝ
  aux : ℝ
  height : ℝ

def blend (p q : Lift) (t : I) : Lift :=
  ⟨(1-(t:ℝ))*p.x+(t:ℝ)*q.x, (1-(t:ℝ))*p.aux+(t:ℝ)*q.aux,
    (1-(t:ℝ))*p.height+(t:ℝ)*q.height⟩

/-- The full normal displacement constraint implies this necessary constraint. -/
def Permits (L : ℝ) (p q : Lift) : Prop :=
  p.x = q.x ∨ |q.aux-p.aux| ≤ L*|q.x-p.x|

def Allowed (L : ℝ) : SplitTree Lift → Prop
  | .leaf _ => True
  | .join _ l r => Permits L (l.evalJoin blend) (r.evalJoin blend) ∧
    Allowed L l ∧ Allowed L r

def Guard (δ L : ℝ) (p : Lift) : Prop :=
  δ ≤ p.x ∨ p.aux ≤ L*p.x

private theorem mixed_guard {δ L x y a b : ℝ} {t : I}
    (hx : x < δ) (hy : δ ≤ y) (ha : a ≤ L*x)
    (h : x = y ∨ |b-a| ≤ L*|y-x|) :
    (1-(t:ℝ))*a+(t:ℝ)*b ≤ L*((1-(t:ℝ))*x+(t:ℝ)*y) := by
  have hxy := hx.trans_le hy
  have hh := h.resolve_left hxy.ne
  rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at hh
  have hb : b ≤ L*y := by
    linarith only [(le_abs_self (b-a)).trans hh,ha]
  have hL := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.2.2)
  have hR := mul_le_mul_of_nonneg_left hb t.2.1
  linarith only [hL,hR]

theorem blend_guard {δ L : ℝ} {p q : Lift} {t : I}
    (hp : Guard δ L p) (hq : Guard δ L q) (h : Permits L p q) :
    Guard δ L (blend p q t) := by
  by_cases hp' : δ ≤ p.x
  · by_cases hq' : δ ≤ q.x
    · left
      change δ ≤ (1-(t:ℝ))*p.x+(t:ℝ)*q.x
      have hl := mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr t.2.2)
      have hr := mul_le_mul_of_nonneg_left hq' t.2.1
      linarith
    · right
      have hh : q.x = p.x ∨ |p.aux-q.aux| ≤ L*|p.x-q.x| := by
        rcases h with he|he
        · exact Or.inl he.symm
        · exact Or.inr (by simpa only [abs_sub_comm] using he)
      have hm := mixed_guard (lt_of_not_ge hq') hp' (hq.resolve_left hq')
        (t := ⟨1-(t:ℝ), sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩) hh
      dsimp [blend] at hm ⊢
      linarith only [hm]
  · by_cases hq' : δ ≤ q.x
    · exact Or.inr (mixed_guard (lt_of_not_ge hp') hq' (hp.resolve_left hp') h)
    · right
      have hl := mul_le_mul_of_nonneg_left (hp.resolve_left hp') (sub_nonneg.mpr t.2.2)
      have hr := mul_le_mul_of_nonneg_left (hq.resolve_left hq') t.2.1
      dsimp [blend]
      linarith only [hl,hr]

theorem root_guard (T : SplitTree Lift) {δ L : ℝ} (hT : Allowed L T)
    (hLeaves : T.LeavesIn {p | Guard δ L p}) : Guard δ L (T.evalJoin blend) := by
  induction T with
  | leaf p => exact hLeaves
  | join t l r il ir => exact blend_guard (il hT.2.1 hLeaves.1) (ir hT.2.2 hLeaves.2) hT.1

private theorem affine_equality (T : SplitTree Lift) (a b c : ℝ)
    (ht : T.LeavesIn {p | a*p.aux = b*p.x+c*p.height}) :
    a*(T.evalJoin blend).aux = b*(T.evalJoin blend).x+c*(T.evalJoin blend).height := by
  induction T with
  | leaf p => exact ht
  | join t l r il ir =>
    have h₀ := il ht.1
    have h₁ := ir ht.2
    simp only [KKM.InterpolationTreeClipping.Tree.evalJoin,blend]
    linear_combination (1-(t:ℝ))*h₀+(t:ℝ)*h₁

def fork (δ m R k b : ℝ) : Set Lift :=
  {⟨0,0,0⟩, ⟨δ,m,0⟩, ⟨R,k,-b⟩}

private theorem leaves_mono {X : Type*} (T : SplitTree X) {S U : Set X}
    (h : S ⊆ U) (hT : T.LeavesIn S) : T.LeavesIn U := by
  induction T with
  | leaf x => exact h hT
  | join t l r il ir => exact ⟨il hT.1,ir hT.2⟩

/-- Even with an additional lifted point, replacing a steep split can
cost a strictly positive amount of scalar height at the same projection. -/
theorem fork_height_bound (T : SplitTree Lift) {L δ m R k b : ℝ}
    (hδ : 0 < δ) (hδR : δ ≤ R) (hb : 0 < b) (hK : 0 < m*R-δ*k)
    (hT : Allowed L T) (hLeaves : T.LeavesIn (fork δ m R k b))
    (hx : (T.evalJoin blend).x < δ) :
    (T.evalJoin blend).height ≤ -(b*(m-L*δ)*(T.evalJoin blend).x)/(m*R-δ*k) := by
  have hg : T.LeavesIn {p | Guard δ L p} := by
    apply leaves_mono T _ hLeaves
    intro p hp
    simp only [fork,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with hp|hp|hp <;> subst p
    · right; simp
    · exact Or.inl le_rfl
    · exact Or.inl hδR
  have ha : T.LeavesIn {p | (δ*b)*p.aux = (m*b)*p.x+(m*R-δ*k)*p.height} := by
    apply leaves_mono T _ hLeaves
    intro p hp
    simp only [fork,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with hp|hp|hp <;> subst p <;> simp <;> ring
  have hlow := (root_guard T hT hg).resolve_left (not_le.mpr hx)
  have hE := affine_equality T (δ*b) (m*b) (m*R-δ*k) ha
  have hh := mul_le_mul_of_nonneg_left hlow (mul_nonneg hδ.le hb.le)
  apply (le_div_iff₀ hK).2
  linarith only [hh,hE]

theorem normalized_fork_gap (T : SplitTree Lift) {L : ℝ} (hL : 0 < L)
    (hT : Allowed L T) (hLeaves : T.LeavesIn (fork 1 (2*L) 4 0 L))
    (hx : (T.evalJoin blend).x < 1) :
    (T.evalJoin blend).height ≤ -L*(T.evalJoin blend).x/8 := by
  have h := fork_height_bound T (by norm_num) (by norm_num) hL (by nlinarith)
    hT hLeaves hx
  refine h.trans_eq ?_
  field_simp [hL.ne']; ring

private theorem nonpositive_height (T : SplitTree Lift) {S : Set Lift}
    (hT : T.LeavesIn S) (hS : ∀ p ∈ S, p.height ≤ 0) :
    (T.evalJoin blend).height ≤ 0 := by
  induction T with
  | leaf p => exact hS p hT
  | join t l r il ir =>
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) (il hT.1))
      (mul_nonpos_of_nonneg_of_nonpos t.2.1 (ir hT.2))

/-- The scalar loss stays positive even when replacement is allowed to move
the horizontal projection, provided the objective penalizes that motion. -/
theorem normalized_objective_gap (T : SplitTree Lift) {L penalty : ℝ}
    (hL : 0 < L) (hpenalty : 0 ≤ penalty) (hT : Allowed L T)
    (hLeaves : T.LeavesIn (fork 1 (2*L) 4 0 L)) :
    let p := T.evalJoin blend
    p.height-penalty*(p.x-1/2)^2 ≤ -min (L/32) (penalty/16) := by
  let p := T.evalJoin blend
  change p.height-penalty*(p.x-1/2)^2 ≤ -min (L/32) (penalty/16)
  by_cases h : p.x ∈ Set.Icc (1/4:ℝ) (3/4)
  · have hh := normalized_fork_gap T hL hT hLeaves (h.2.trans_lt (by norm_num))
    have hmul := mul_le_mul_of_nonneg_left h.1 hL.le
    have hs := mul_nonneg hpenalty (sq_nonneg (p.x-1/2))
    linarith only [hh,hmul,hs,min_le_left (L/32) (penalty/16)]
  · have hs : 1/16 ≤ (p.x-1/2)^2 := by
      rcases not_and_or.mp h with hlo|hhi
      · have H := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/4)
          (show (1:ℝ)/4 ≤ 1/2-p.x by linarith [lt_of_not_ge hlo]) 2
        nlinarith only [H]
      · have H := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/4)
          (show (1:ℝ)/4 ≤ p.x-1/2 by linarith [lt_of_not_ge hhi]) 2
        nlinarith only [H]
    have hh : p.height ≤ 0 := by
      apply nonpositive_height T hLeaves
      intro y hy
      simp only [fork,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with hy|hy|hy <;> subst y <;> simp [hL.le]
    have hpen := mul_le_mul_of_nonneg_left hs hpenalty
    linarith only [hh,hpen,min_le_right (L/32) (penalty/16)]

/-- The gap persists when the horizontal quadratic shear allows a larger ratio. -/
theorem sheared_fork_gap (T : SplitTree Lift) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hT : Allowed (5*L/4) T) (hLeaves : T.LeavesIn (fork δ (2*L*δ) (4*δ) 0 (L*δ)))
    (hx : (T.evalJoin blend).x = δ/2) :
    (T.evalJoin blend).height ≤ -(3*L*δ)/64 := by
  have hK : 0 < (2*L*δ)*(4*δ)-δ*0 := by
    simp only [mul_zero,sub_zero]
    positivity
  have h := fork_height_bound T hδ (by linarith) (mul_pos hL hδ)
    hK hT hLeaves (by rw [hx]; linarith)
  rw [hx] at h
  refine h.trans_eq ?_
  field_simp [hL.ne',hδ.ne']; ring

/-- The distance between two compact intervals of available auxiliary heights. -/
def intervalGap (a b c d : ℝ) : ℝ := max 0 (max (c-b) (a-d))

theorem intervalGap_le_abs {a b c d x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) :
    intervalGap a b c d ≤ |x-y| := by
  unfold intervalGap
  apply max_le (abs_nonneg _)
  apply max_le
  · have h := neg_abs_le (x-y)
    linarith only [h,hx.2,hy.1]
  · have h := le_abs_self (x-y)
    linarith only [h,hx.1,hy.2]

theorem intervalGap_attained {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d, |x-y| = intervalGap a b c d := by
  by_cases hbc : b < c
  · refine ⟨b,⟨hab,le_rfl⟩,c,⟨le_rfl,hcd⟩,?_⟩
    rw [abs_of_neg (sub_neg.mpr hbc),intervalGap,
      max_eq_left (show a-d ≤ c-b by linarith),max_eq_right (sub_nonneg.mpr hbc.le)]
    ring
  by_cases hda : d < a
  · refine ⟨a,⟨le_rfl,hab⟩,d,⟨hcd,le_rfl⟩,?_⟩
    rw [abs_of_pos (sub_pos.mpr hda),intervalGap,
      max_eq_right (show c-b ≤ a-d by linarith),max_eq_right (sub_nonneg.mpr hda.le)]
  · have h₁ : max a c ∈ Set.Icc a b := ⟨le_max_left _ _,max_le hab (le_of_not_gt hbc)⟩
    have h₂ : max a c ∈ Set.Icc c d := ⟨le_max_right _ _,max_le (le_of_not_gt hda) hcd⟩
    exact ⟨max a c,h₁,max a c,h₂,by
      rw [sub_self,abs_zero,intervalGap,max_eq_left
        (max_le (sub_nonpos.mpr (le_of_not_gt hbc)) (sub_nonpos.mpr (le_of_not_gt hda)))]⟩

/-- Vertical adjustments at the two scalar heights can meet the ratio
constraint exactly when the minimum squared normal jump meets it. -/
theorem vertical_adjustment_iff {a b c d dh B : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    (∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d, (x-y)^2+dh^2 ≤ B) ↔
      (intervalGap a b c d)^2+dh^2 ≤ B := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    have hg : 0 ≤ intervalGap a b c d := le_max_left _ _
    have he := pow_le_pow_left₀ hg (intervalGap_le_abs hx hy) 2
    rw [sq_abs] at he
    linarith only [he,h]
  · intro h
    obtain ⟨x,hx,y,hy,he⟩ := intervalGap_attained hab hcd
    exact ⟨x,hx,y,hy,by simpa only [← he,sq_abs] using h⟩

/-- Preserve the full normal output by imposing the original weighted
auxiliary height as well as the scalar height. -/
theorem preserve_auxiliary_iff {a b c d t m dh B : ℝ} :
    (∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d,
      (1-t)*x+t*y = m ∧ (y-x)^2+dh^2 ≤ B) ↔
    ∃ e : ℝ, m-t*e ∈ Set.Icc a b ∧ m+(1-t)*e ∈ Set.Icc c d ∧ e^2+dh^2 ≤ B := by
  constructor
  · rintro ⟨x,hx,y,hy,hm,hB⟩
    have h₀ : m-t*(y-x) = x := by rw [← hm]; ring
    have h₁ : m+(1-t)*(y-x) = y := by rw [← hm]; ring
    exact ⟨y-x,by simpa only [h₀] using hx,by simpa only [h₁] using hy,hB⟩
  · rintro ⟨e,h₀,h₁,hB⟩
    refine ⟨m-t*e,h₀,m+(1-t)*e,h₁,by ring,?_⟩
    rw [show (m+(1-t)*e)-(m-t*e) = e by ring]
    exact hB

/-- The Euclidean normal displacement ratio on the horizontal line. -/
def NormPermits (L : ℝ) (p q : Lift) : Prop :=
  p.x = q.x ∨ (q.aux-p.aux)^2+(q.height-p.height)^2 ≤ L^2*(q.x-p.x)^2

theorem permits_of_normPermits {L : ℝ} (hL : 0 ≤ L) {p q : Lift}
    (h : NormPermits L p q) : Permits L p q := by
  rcases h with he|he
  · exact Or.inl he
  right
  apply le_of_sq_le_sq _ (mul_nonneg hL (abs_nonneg _))
  rw [sq_abs,mul_pow,sq_abs]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans he

theorem normalized_bridges {L : ℝ} (hL : 0 < L) :
    let A : Lift := ⟨0,0,0⟩
    let B : Lift := ⟨1,2*L,0⟩
    let C : Lift := ⟨4,0,-L⟩
    NormPermits L A C ∧ NormPermits L B C ∧ ¬ NormPermits L A B := by
  dsimp only
  unfold NormPermits
  constructor
  · right
    dsimp
    nlinarith [sq_nonneg L]
  constructor
  · right
    dsimp
    nlinarith [sq_nonneg L]
  · rintro (h|h)
    · norm_num at h
    · dsimp at h
      nlinarith [sq_pos_of_pos hL]

private def harmonicCos (x y : ℝ) : ℝ :=
  (x^4-6*x^2*y^2+y^4)/(x^2+y^2)

private def harmonicSin (x y : ℝ) : ℝ :=
  4*x*y*(x^2-y^2)/(x^2+y^2)

/-- The determinant of the three harmonic fan values at the thin triangle
barycenter. In the harmonic coordinates the two side fans are reflections. -/
theorem thin_triangle_fan_determinant :
    let a := (1/6)*harmonicCos (-1) (1/4)+(2/9)*harmonicCos (3/2) (1/8)
    let b := (1/6)*harmonicSin (-1) (1/4)+(2/9)*harmonicSin (3/2) (1/8)
    let c := (1/6)*harmonicCos 2 0+(2/9)*harmonicCos 0 (-1/4)
    2*b*(c-a) = (200704/54686025 : ℝ) := by
  norm_num [harmonicCos,harmonicSin]

end
end KKM.SpraySplitReplacement

#print axioms KKM.SpraySplitReplacement.fork_height_bound
#print axioms KKM.SpraySplitReplacement.normalized_fork_gap
#print axioms KKM.SpraySplitReplacement.vertical_adjustment_iff
#print axioms KKM.SpraySplitReplacement.normalized_bridges
#print axioms KKM.SpraySplitReplacement.thin_triangle_fan_determinant
#print axioms KKM.SpraySplitReplacement.normalized_objective_gap
#print axioms KKM.SpraySplitReplacement.preserve_auxiliary_iff
#print axioms KKM.SpraySplitReplacement.sheared_fork_gap
