import CoupledQuarticHull
import CoupledQuarticMinimization
import FinslerAbsolutelyContinuous

/-! The four-dimensional coupled quartic example for length-minimizing hulls. -/

open Set Filter Metric
open scoped Topology unitInterval

namespace KKM.CoupledQuarticSpray

open KKM.ShortGeodesicChart KKM.HullInterpolation
open KKM.FinslerAction (Curve ACCurve)
open private energy_cont energy_smul from CoupledQuarticMinimization
open private shortInterp from EinsteinRankOneDescent

noncomputable section

/-- Length minimization among absolutely continuous paths in the chart. -/
def CoupledACMinimizingIn (a : ℝ) (U : Set Point) {p q : Point} (c : ACCurve p q) : Prop :=
  range c.position ⊆ U ∧
    ∀ e : ACCurve p q, range e.position ⊆ U → c.length (energy a) ≤ e.length (energy a)

/-- The actual quartic short chord has least length among absolutely
continuous competitors in the fixed ball. Equality determines its image. -/
theorem actual_quartic_short_chords_minimize_ac_with_coercivity (a : ℝ)
    (g : ShortExponential (acceleration a) 0) {D : ℝ} (hD : 0 < D) :
    ∃ d > (0 : ℝ), d ≤ D ∧ (∀ x ∈ ball (0 : Point) d, ∀ v, speedSq v/4 ≤ energy a x v) ∧
      ∀ᶠ ab : Phase in 𝓝 ((0 : Point),(0 : Point)),
      ab ∈ g.segmentDomain ∧
      ∃ c : Curve ab.1 ab.2, CoupledACMinimizingIn a (ball 0 d) c.toAC ∧
        range c.position = (g.segment ab) '' Icc (0 : ℝ) 1 ∧
        ∀ e : ACCurve ab.1 ab.2, CoupledACMinimizingIn a (ball 0 d) e →
          range e.position = range c.position := by
  obtain ⟨d,hd,hdD,hcoer,h⟩ := actual_quartic_short_chords_with_image_estimate_and_coercivity a g hD
  refine ⟨d,hd,hdD,hcoer,?_⟩
  filter_upwards [h] with ab hab
  obtain ⟨hdom,c,hmin,hr,_,hest⟩ := hab
  have H (e : ACCurve ab.1 ab.2) (he : range e.position ⊆ ball 0 d) :=
    KKM.FinslerAction.length_minimizer_for_AC_of_image_estimate c
      (energy_cont a) (energy_smul a) (fun v hv => ⟨hmin.2 v hv,hest v hv⟩) e he
  refine ⟨hdom,c,⟨hmin.1,fun e he => (H e he).1⟩,hr,fun e he => ?_⟩
  exact ((H e he.1).2 (le_antisymm (H e he.1).1 (he.2 c.toAC hmin.1))).symm

theorem actual_quartic_short_chords_minimize_ac (a : ℝ)
    (g : ShortExponential (acceleration a) 0) :
    ∃ d > (0 : ℝ), ∀ᶠ ab : Phase in 𝓝 ((0 : Point),(0 : Point)),
      ab ∈ g.segmentDomain ∧
      ∃ c : Curve ab.1 ab.2, CoupledACMinimizingIn a (ball 0 d) c.toAC ∧
        range c.position = (g.segment ab) '' Icc (0 : ℝ) 1 ∧
        ∀ e : ACCurve ab.1 ab.2, CoupledACMinimizingIn a (ball 0 d) e →
          range e.position = range c.position := by
  obtain ⟨d,hd,_,_,h⟩ := actual_quartic_short_chords_minimize_ac_with_coercivity a g zero_lt_one
  exact ⟨d,hd,h⟩

private def minimizingStage {X : Type*} (join : X → X → Set X) (S : Set X) : ℕ → Set X
  | 0 => S
  | n+1 => minimizingStage join S n ∪
    {x | ∃ p ∈ minimizingStage join S n, ∃ q ∈ minimizingStage join S n, x ∈ join p q}

/-- Ordinary finite stages with continuously differentiable competitors. -/
def coupledMinimizingStage (a : ℝ) (U S : Set Point) : ℕ → Set Point :=
  minimizingStage (fun p q => {x | ∃ c : Curve p q,
    CoupledMinimizingIn a U c ∧ x ∈ range c.position}) S

def coupledMinimizingHull (a : ℝ) (U S : Set Point) : Set Point :=
  ⋃ n, coupledMinimizingStage a U S n

/-- Ordinary finite stages with absolutely continuous competitors. -/
def coupledACMinimizingStage (a : ℝ) (U S : Set Point) : ℕ → Set Point :=
  minimizingStage (fun p q => {x | ∃ c : ACCurve p q,
    CoupledACMinimizingIn a U c ∧ x ∈ range c.position}) S

def coupledACMinimizingHull (a : ℝ) (U S : Set Point) : Set Point :=
  ⋃ n, coupledACMinimizingStage a U S n

private theorem minimizing_stage_eq_short (g : ShortExponential (acceleration a) 0)
    {G : Set Point} {join : Point → Point → Set Point}
    (hmin : ∀ p ∈ shortHull g G, ∀ q ∈ shortHull g G,
      (p,q) ∈ g.segmentDomain ∧ join p q = g.segment (p,q) '' Icc (0 : ℝ) 1) :
    ∀ n, minimizingStage join G n = KKM.HullStageDescent.stage (shortInterp g) G n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs {p : Point} (hp : p ∈ KKM.HullStageDescent.stage (shortInterp g) G n) :
        p ∈ shortHull g G := mem_iUnion.mpr ⟨n,hp⟩
    ext x
    simp only [minimizingStage,KKM.HullStageDescent.stage,mem_union,mem_setOf_eq,ih]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨p,hp,q,hq,hx⟩
      obtain ⟨hab,he⟩ := hmin p (hs hp) q (hs hq)
      rw [he] at hx
      obtain ⟨t,ht,hx⟩ := hx
      exact ⟨p,hp,q,hq,⟨t,ht⟩,by simpa [shortInterp,hab] using hx⟩
    · rintro ⟨p,hp,q,hq,t,hx⟩
      obtain ⟨hab,he⟩ := hmin p (hs hp) q (hs hq)
      refine ⟨p,hp,q,hq,?_⟩
      rw [he]
      exact ⟨t,t.property,by simpa [shortInterp,hab] using hx⟩

private theorem minimizing_hull_nonclosed {a : ℝ} (ha : 0 < a)
    (g : ShortExponential (acceleration a) 0) {d : ℝ}
    {join : Point → Point → Set Point}
    (hmin : ∀ᶠ ab : Phase in 𝓝 ((0 : Point),(0 : Point)),
      (ab ∈ g.segmentDomain ∧ join ab.1 ab.2 = g.segment ab '' Icc (0 : ℝ) 1) ∧
        ab.1 ∈ ball 0 d) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ : ℝ),
      (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧ B 0*C 1-B 1*C 0 ≠ 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := ⋃ n, minimizingStage join {0,r • B,r • C} n
        IsCompact (closure H) ∧ closure H ⊆ ball 0 d ∧ ¬ IsClosed H ∧
        ∃ x ∈ closure H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (closure H) x ∧ x ∉ H := by
  obtain ⟨B,C,ℓ₀,ℓ₁,hBC,hind,hn⟩ := quartic_short_hulls_unattained ha g
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hmin
  let S : Set Point := {0,B,C}
  have hS : S.Finite := by simp [S]
  have hhor : ∀ x ∈ S, x 2=0 ∧ x 3=0 := by
    intro x hx
    simp only [S,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact ⟨hBC.1,hBC.2.1⟩
    · exact ⟨hBC.2.2.1,hBC.2.2.2⟩
  obtain ⟨_,_,R,_,ht⟩ := quartic_trap_normal_slab_and_chords a g hS.isBounded hhor
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, R*r < ε := by
    have H : Tendsto (fun r : ℝ => R*r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul R
    exact H.eventually_lt_const hε
  refine ⟨B,C,ℓ₀,ℓ₁,hBC,hind,?_⟩
  filter_upwards [hn,ht,hsmall] with r hr htr hs
  let G : Set Point := {0,r • B,r • C}
  have he : (r • ·) '' S=G := by simp [S,G,image_insert_eq,image_singleton]
  change _ ∧ _ ∧ ∀ p ∈ closure (shortHull g ((r • ·) '' S)), _ at htr
  rw [he] at htr
  have hmatch := minimizing_stage_eq_short (G := G) g
    (fun x hx y hy => (hball (by
      simp only [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff]
      exact ⟨(htr.2.2 x (subset_closure hx)).2.2.trans_lt hs,
        (htr.2.2 y (subset_closure hy)).2.2.trans_lt hs⟩)).1)
  have hHull : (⋃ n, minimizingStage join G n) = shortHull g G := by
    unfold shortHull KKM.HullStageDescent.hull
    exact iUnion_congr hmatch
  dsimp only
  rw [hHull]
  obtain ⟨hc,⟨x,hx,hm⟩,hnever⟩ := hr
  have hmiss := hnever x hx hm
  have hinside : closure (shortHull g G) ⊆ ball 0 d := by
    intro y hy
    have hh : (y,y) ∈ ball ((0 : Point),(0 : Point)) ε := by
      simp only [mem_ball,Prod.dist_eq,dist_zero_right,max_self]
      exact (htr.2.2 y hy).2.2.trans_lt hs
    exact (hball hh).2
  exact ⟨hc,hinside,fun hcl => hmiss (hcl.closure_eq ▸ hx),x,hx,hm,hmiss⟩

/-- The ordinary length-minimizing hull of a fixed horizontal triple is
nonclosed at every sufficiently small positive scale. -/
theorem coupled_quartic_minimizing_hull_nonclosed {a : ℝ} (ha : 0 < a) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ d : ℝ), 0 < d ∧
      (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧ B 0*C 1-B 1*C 0 ≠ 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := coupledMinimizingHull a (ball 0 d) {0,r • B,r • C}
        IsCompact (closure H) ∧ closure H ⊆ ball 0 d ∧ ¬ IsClosed H ∧
        ∃ x ∈ closure H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (closure H) x ∧ x ∉ H := by
  obtain ⟨g⟩ := exists_actual_quartic_shortExponential a
  obtain ⟨d,hd,hmin⟩ := actual_quartic_short_chords_minimize a g
  let join (p q : Point) := {x | ∃ c : Curve p q,
    CoupledMinimizingIn a (ball 0 d) c ∧ x ∈ range c.position}
  obtain ⟨B,C,ℓ₀,ℓ₁,hhor,hind,H⟩ := minimizing_hull_nonclosed ha g (d := d) (join := join) (by
    filter_upwards [hmin] with ab hab
    obtain ⟨hdom,c,hc,hr,hu⟩ := hab
    refine ⟨⟨hdom,?_⟩,hc.1 ⟨KKM.QuarticFinslerThickness.t₀,c.start⟩⟩
    rw [← hr]
    ext x
    exact ⟨fun ⟨e,he,hx⟩ => hu e he ▸ hx,fun hx => ⟨c,hc,hx⟩⟩)
  exact ⟨B,C,ℓ₀,ℓ₁,d,hd,hhor,hind,H⟩

/-- The same nonclosedness conclusion holds for the ordinary hull defined
using all absolutely continuous length competitors in the fixed ball. -/
theorem coupled_quartic_ac_minimizing_hull_nonclosed_with_coercivity {a D : ℝ}
    (ha : 0 < a) (hD : 0 < D) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ d : ℝ), 0 < d ∧ d ≤ D ∧
      (∀ x ∈ ball (0 : Point) d, ∀ v, speedSq v/4 ≤ energy a x v) ∧
      (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧ B 0*C 1-B 1*C 0 ≠ 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := coupledACMinimizingHull a (ball 0 d) {0,r • B,r • C}
        IsCompact (closure H) ∧ closure H ⊆ ball 0 d ∧ ¬ IsClosed H ∧
        ∃ x ∈ closure H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (closure H) x ∧ x ∉ H := by
  obtain ⟨g⟩ := exists_actual_quartic_shortExponential a
  obtain ⟨d,hd,hdD,hcoer,hmin⟩ := actual_quartic_short_chords_minimize_ac_with_coercivity a g hD
  let join (p q : Point) := {x | ∃ c : ACCurve p q,
    CoupledACMinimizingIn a (ball 0 d) c ∧ x ∈ range c.position}
  obtain ⟨B,C,ℓ₀,ℓ₁,hhor,hind,H⟩ := minimizing_hull_nonclosed ha g (d := d) (join := join) (by
    filter_upwards [hmin] with ab hab
    obtain ⟨hdom,c,hc,hr,hu⟩ := hab
    refine ⟨⟨hdom,?_⟩,hc.1 ⟨KKM.QuarticFinslerThickness.t₀,c.start⟩⟩
    rw [← hr]
    ext x
    exact ⟨fun ⟨e,he,hx⟩ => hu e he ▸ hx,fun hx => ⟨c.toAC,hc,hx⟩⟩)
  exact ⟨B,C,ℓ₀,ℓ₁,d,hd,hdD,hcoer,hhor,hind,H⟩

theorem coupled_quartic_ac_minimizing_hull_nonclosed {a : ℝ} (ha : 0 < a) :
    ∃ (B C : Point) (ℓ₀ ℓ₁ d : ℝ), 0 < d ∧
      (B 2 = 0 ∧ B 3 = 0 ∧ C 2 = 0 ∧ C 3 = 0) ∧ B 0*C 1-B 1*C 0 ≠ 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let H := coupledACMinimizingHull a (ball 0 d) {0,r • B,r • C}
        IsCompact (closure H) ∧ closure H ⊆ ball 0 d ∧ ¬ IsClosed H ∧
        ∃ x ∈ closure H, IsMaxOn (quarticObjective a r ℓ₀ ℓ₁) (closure H) x ∧ x ∉ H := by
  obtain ⟨B,C,ℓ₀,ℓ₁,d,hd,_,_,hhor,hind,H⟩ :=
    coupled_quartic_ac_minimizing_hull_nonclosed_with_coercivity ha zero_lt_one
  exact ⟨B,C,ℓ₀,ℓ₁,d,hd,hhor,hind,H⟩

end
end KKM.CoupledQuarticSpray
