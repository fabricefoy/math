import InterpolationHeatCells
/-! The finite ordered scan supplies the corrected heat test. The input is the normalized mark before subtracting its predictable mean. -/

open scoped Classical
open Real Set InterpolationHeat
noncomputable section

namespace InterpolationHeat
def unitVec (i : Bool) : Pt := fun a => if i=a then 1 else 0

lemma first_pairing (r start t : ℝ) (x d : Pt) (E : Tensor) :
    first r start t x d E = (fun a => first r start t x (unitVec a) E) ⬝ᵥ d := by
  simp [first,third,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,unitVec,crossV,proj]
  ring
end InterpolationHeat

namespace InterpolationOrderedPair.Law
variable {G I : Type} [Fintype G] [Fintype I] [Inhabited I] (P : Law G I)
variable (D : Input G I)

/-- Neither initial mark is redrawn after the fork test. -/
theorem two_zero (j : ℕ) (hj : j < 2) (x : P.Sample) :
    P.stepVec D j x = 0 ∧ P.cov D j x = 0 := by
  constructor <;> funext i <;> simp [stepVec,draw,masked,cov,moment,hj]

theorem first_two (x : P.Sample) :
    P.posn D 2 x = 0 ∧ P.cum D 2 x = 0 ∧
      P.diff D 2 x = -(P.clock 2 • diag) := by
  have a := P.two_zero D 0 (by decide) x
  have b := P.two_zero D 1 (by decide) x
  simp [posn,cum,diff,Finset.sum_range_succ,a,b]

def gapSq (j : ℕ) (x : P.Sample) := sqr (P.posn D j x)
def coeff (r start : ℝ) (j : ℕ) (x : P.Sample) :=
  half r start (P.clock j) (P.posn D j x)
def linear (r start : ℝ) (j : ℕ) (x : P.Sample) :=
  first r start (P.clock (j+1)) (P.posn D j x) (P.stepVec D j x) (P.diff D (j+1) x)
def timeStep (P : Law G I) : ℝ := 1 / P.cap
omit [Inhabited I] in
theorem tick_time (j : ℕ) : P.clock (j+1) = P.clock j + P.timeStep := by
  simp [clock,timeStep,add_div]
omit [Inhabited I] in
theorem before_time {i j : ℕ} (h : i ≤ j) : P.clock i ≤ P.clock j := by
  unfold clock; gcongr
omit [Inhabited I] in
theorem timer {i : ℕ} (hi : i ≤ 2*P.cap) : 0 ≤ P.clock i ∧ P.clock i ≤ 2 := by
  have hn : (i:ℝ) ≤ 2*P.cap := by exact_mod_cast hi
  unfold clock
  refine ⟨by positivity,?_⟩
  by_cases h : P.cap = 0
  · simp [h]
  exact (div_le_iff₀ (by positivity)).mpr hn
theorem posn_next (j : ℕ) (x : P.Sample) :
    P.posn D (j+1) x = P.posn D j x+P.stepVec D j x := Finset.sum_range_succ _ _
theorem diff_next (j : ℕ) (x : P.Sample) :
    P.diff D (j+1) x - P.diff D j x = P.cov D j x - P.timeStep • diag := by
  unfold diff cum
  rw [Finset.sum_range_succ,P.tick_time,add_smul]
  abel

theorem scan_center (ho : P.StrictStart) (T : PrefixTests G I) (r start c : ℝ) :
    Centered (P.weights T) P.past (fun j x => P.linear D r start j x +
      P.coeff D r start j x ⬝ᵥ (outer (P.stepVec D j x)-P.cov D j x) +
      c*(sqr (P.stepVec D j x) - (tr (P.cum D (j+1) x)-tr (P.cum D j x)))) (2*P.cap) := by
  let L := fun j x a => first r start (P.clock (j+1)) (P.posn D j x) (unitVec a) (P.diff D (j+1) x)
  have hp : ∀ j < 2*P.cap, ∀ x y, P.past j x y →
      L j x = L j y ∧ P.coeff D r start j x = P.coeff D r start j y := by
    intro j hj x y h
    obtain ⟨a,b⟩ := P.adapted D h
    simp only [L,coeff,a,b,and_self]
  have he j x : P.linear D r start j x = L j x ⬝ᵥ P.stepVec D j x :=
    first_pairing _ _ _ _ _ _
  simp only [he]
  exact P.ordered_noise ho T D L _ c hp

/-- Contact at any admissible scan time, including the last padded tick. -/
def lateDisk (k : ℕ) (r : ℝ) (y : Pair G I) : Prop :=
  ∃ j ≤ 2*P.cap, k ≤ j ∧
    sqr (∑ i ∈ Finset.range j, fun a => P.masked i (D a) (P.observe i y)
      (P.readAt (P.observe i y) y)) ≤ r^2

def badCov (b : ℝ) (y : Pair G I) : Prop :=
  ¬ ∀ j ≤ 2*P.cap,
    entry ((∑ i ∈ Finset.range j, fun a : Bool × Bool =>
      let x := P.observe i y
      if i < 2 then 0 else ∑ k, P.prob x.root (P.front x) k *
        (P.center x (D a.1) k * P.center x (D a.2) k)) - P.clock j • diag) ≤ b

omit [Inhabited I] in
theorem related (T : PrefixTests G I) (E : Event G I) :
    ∑ x, P.weights T x * flag (E (P.pairOf x)) =
      P.restricted T (fun y => if E y then 1 else 0) := P.expectation T (fun y => flag (E y))

/-- Apply the heat bound on the launch restriction before testing bracket success. -/
theorem good_center (T : PrefixTests G I) (ho : P.StrictStart)
    {k : ℕ} {ε r b : ℝ}
    (hm : 0 < P.mass (qualified T)) (he : 0 < ε) (he' : ε ≤ 1/8)
    (hε : ε ≤ P.clock k) (hk : k ≤ 2*P.cap)
    (radius : r = exp (-24)*ε^5) (hb : b ≤ r^4/10^8) (hb' : 0 ≤ b)
    (hn : P.timeStep ≤ r^4/10^8)
    (hjump : ∀ j < 2*P.cap, ∀ x, √(sqr (P.stepVec D j x)) ≤ r^3/10^8) :
    P.restricted T (fun x => if P.badCov D b x then 1 else 0) ≤ 1/64 →
    P.restricted T (fun x => if P.lateDisk D k r x then 1 else 0) ≤ 1/8 := by
  intro hbad
  have hd : 0 < P.timeStep := by
    have := ho.1; unfold timeStep; positivity
  have hr : 0 < r := by rw [radius]; positivity
  have hr' : r ≤ 1 := by rw [radius]; exact (radius_choice he (by linarith)).2.1
  have hc : P.timeStep ≤ 1 := by linarith [pow_le_one₀ hr.le hr' (n:=4)]
  rw [← P.related T (P.lateDisk D k r)]
  rw [← P.related T (P.badCov D b)] at hbad
  refine heat_test (P.weights T) P.past (P.gapSq D) (P.deficit D)
    (fun i x => tr (P.cum D i x)) (P.linear D r (P.clock k))
    (fun j x => sqr (P.stepVec D j x)) (P.coeff D r (P.clock k)) (P.diff D)
    (fun j x => outer (P.stepVec D j x)) (P.cov D) P.clock (2*P.cap) k (P.clock k) ε r b
    (r^3/10^8) P.timeStep (P.weights_pos T hm) (P.weights_total T hm) he (by linarith)
    hε (P.timer hk).2 radius le_rfl hb hn (fun _ hi => P.timer hi)
    (fun _ _ hi => P.before_time hi) (by simp [clock]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (P.scan_center D ho T _ _ _) ?_ hbad
  · intro x; simp [gapSq,posn,sqr]
  · intro x; simp [diff,cum,clock]
  · intro x; simpa [deficit,diff,cum,clock,entry] using hb'
  · intro x; simp [tr,cum]
  · exact fun x i _ => P.trace_bound D i x
  · intro x i hi h
    exact disk_corr ⟨hr,(P.timer hk).2,(P.timer hi).2⟩ h _
  · intro j _ x y h i hi
    exact ⟨congrArg sqr (P.adapted D (P.prior h hi)).1,
      congrArg entry (P.adapted D (P.prior h hi)).2⟩
  · intro j hj z hz
    let a := P.clock k
    let t := P.clock j
    let δ := P.timeStep
    let X := P.posn D j z
    let D' := P.stepVec D j z
    let B := P.diff D (j+1) z
    have v : Cell r a t := ⟨hr,(P.timer hk).2,(P.timer hj.le).2⟩
    have hu : t+δ ≤ 2 := by rw [show t+δ=P.clock (j+1) from (P.tick_time j).symm]; exact (P.timer hj).2
    have v' : Cell r a (t+δ) := ⟨hr,v.start_le,hu⟩
    have heB : entry B ≤ b := le_of_not_gt (fun hh => hz j (by omega) (Or.inr hh))
    have ha : a = k*δ := by unfold a δ clock timeStep; ring
    have ht : t = j*δ := by unfold t δ clock timeStep; ring
    let slope := fun u => (endV r a (travel t δ u) X (speed (travel t δ u) a)-
      endH r a (travel t δ u) X (speed (travel t δ u) a) ⬝ᵥ B)*δ
    dsimp only
    simp only [gapSq,coeff,linear,P.tick_time j,P.posn_next D j z]
    refine ⟨fun u => shade r a (t+δ) (ray X D' u) B,
      fun u => first r a (t+δ) (ray X D' u) D' B,
      fun u => second r a (t+δ) (ray X D' u) D' B,
      fun u => shade r a (travel t δ u) X B,slope,
      fun u _ => segment_first v' X D' B u,
      fun u _ => segment_second v' X D' B u,
      fun u h => spatial_cost v D' heB (hjump j hj z) hu hd hc X h,
      time_path v X B hd hu,fun u h => cell_chain v X B hd hu ha ht h,?_,?_,?_,?_,?_⟩
    · intro u h
      have hw : speed (travel t δ u) a = 0 ∨ speed (travel t δ u) a = 1 := by
        unfold speed; split <;> simp
      have hh := time_slope v X heB hd hc hu (Ioo_subset_Icc_self h) hw
      simp only [P.diff_next D j z,bracket_shift]
      change slope u ≤ 10^5*((b+δ)/r^4)*(t+δ-t) - half r a t X ⬝ᵥ P.cov D j z +
        (half r a t X ⬝ᵥ P.cov D j z - δ*(half r a t X ⬝ᵥ diag))
      exact hh.trans (le_of_eq (by ring))
    · simp [travel,shade,t,X,a,B]
    · simp [travel,ray_zero,t,X,a,B,δ]
    · simp [ray_one,shade,X,D',t,a,B,δ]
    · simp [ray_zero,X,D',t,a,B,δ]

/-- A small uncentred mark yields a small realized jump, including the two masks. -/
theorem draw_size {h : ℝ} (hh : 0 ≤ h)
    (hD : ∀ z i, √(sqr (fun a => D a z i)) ≤ h/2) (j : ℕ) (x : P.Sample) :
    √(sqr (P.stepVec D j x)) ≤ h := by
  let z := P.observe j (P.pairOf x)
  let i := P.readAt z (P.pairOf x)
  let w := P.prob z.root (P.front z)
  let c := fun a => ∑ k, w k * D a z k
  have hw : ∑ k, w k = 1 := P.norm _ _
  have pos (k : I) : 0 ≤ w k := P.nonneg _ _ _
  have aux (k : I) : 0 ≤ (h/2)^2 - (D false z k^2 + D true z k^2) := by
    exact sub_nonneg.mpr ((Real.sqrt_le_iff.mp (hD z k)).2)
  have av : c false^2+c true^2 ≤ (h/2)^2 := by
    have hh' := Finset.sum_nonneg (s:=Finset.univ) (fun k _ =>
      mul_nonneg (pos k) (add_nonneg (aux k)
        (add_nonneg (sq_nonneg (D false z k-c false)) (sq_nonneg (D true z k-c true)))))
    have calc' (a : Bool) : (∑ k, w k*D a z k*c a)= c a*c a := by
      rw [← Finset.sum_mul]
    simp only [show ∀ k, w k*((h/2)^2-(D false z k^2 + D true z k^2)+
      ((D false z k-c false)^2+(D true z k-c true)^2)) =
      w k*((h/2)^2+c false^2+c true^2) - 2*(w k*D false z k*c false) -
        2*(w k*D true z k*c true) from fun k => by ring,Finset.sum_sub_distrib,
        ← Finset.mul_sum,calc',← Finset.sum_mul,hw] at hh'
    linarith
  by_cases h₂ : j < 2
  · simpa [sqr,stepVec,draw,masked,h₂] using hh
  apply Real.sqrt_le_iff.mpr
  refine ⟨hh,?_⟩
  simp only [sqr,stepVec,draw,masked,h₂,if_false]
  change (D false z i-c false)^2+(D true z i-c true)^2 ≤ _
  linarith [aux i,sq_nonneg (D false z i+c false),sq_nonneg (D true z i+c true)]

def bracketFail (b : ℝ) (y : Pair G I) : Prop :=
  ∃ j ≤ 2*P.cap,
    let E := (∑ i ∈ Finset.range j, fun a : Bool × Bool =>
      let x := P.observe i y
      if i < 2 then 0 else ∑ k, P.prob x.root (P.front x) k *
        (P.center x (D a.1) k * P.center x (D a.2) k)) - P.clock j • diag
    b < √(∑ a, (E a)^2)

lemma disk_bad (b : ℝ) (x : Pair G I) :
    P.badCov D b x → P.bracketFail D b x := by
  unfold badCov bracketFail
  push_neg
  intro h
  obtain ⟨i,hi,hv⟩ := h
  refine ⟨i,hi,?_⟩
  dsimp only
  refine lt_of_lt_of_le hv ?_
  generalize (∑ j ∈ Finset.range i, _) - P.clock i • diag = B
  have each' (a : Bool × Bool) : |B a| ≤ √(∑ z, B z ^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (f:=fun z => B z ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact max_le (max_le (each' _) (each' _)) (max_le (each' _) (each' _))

omit [Inhabited I] in
theorem restrict_mono (T : PrefixTests G I) (hm : 0 < P.mass (qualified T))
    {E F : Event G I} (h : ∀ x, E x → F x) :
    P.restricted T (fun x => if E x then 1 else 0) ≤
      P.restricted T (fun x => if F x then 1 else 0) := by
  unfold restricted
  apply div_le_div_of_nonneg_right _ hm.le
  apply P.mean_le
  intro x
  by_cases hh : E x
  · simp [hh,h x hh]
  · by_cases hh' : F x <;> by_cases hq : qualified T x <;> simp [hh,hh',hq]

/-- This conclusion has the two event tests used by fork_exclusion.
The bracket failure test is in Frobenius norm on the original clock. -/
theorem scan_hgauss (T : PrefixTests G I) (ho : P.StrictStart)
    {k : ℕ} {ε r b : ℝ} (hm : 0 < P.mass (qualified T))
    (he : 0 < ε) (he' : ε ≤ 1/8) (hε : ε ≤ P.clock k) (hk : k ≤ 2*P.cap)
    (radius : r = exp (-24)*ε^5) (hb : b ≤ r^4/10^8) (hb' : 0 ≤ b)
    (hn : P.timeStep ≤ r^4/10^8)
    (hD : ∀ z i, √(sqr (fun a => D a z i)) ≤ (r^3/10^8)/2) :
    P.restricted T (fun x => if P.bracketFail D b x then 1 else 0) ≤ 1/64 →
    P.restricted T (fun x => if P.lateDisk D k r x then 1 else 0) ≤ 1/8 := by
  intro bad
  have hr : 0 < r := by rw [radius]; positivity
  exact P.good_center D T ho hm he he' hε hk radius hb hb' hn
    (fun j _ x => P.draw_size D (by positivity) hD j x)
    ((P.restrict_mono T hm (P.disk_bad D b)).trans bad)

/-- Canonical losses for a fixed scan. The other five tests and the legal
assignment remain the caller's data. -/
def attach_disk (B : Losses G I) (k : ℕ) (r : ℝ) : Losses G I :=
  { B with gaussian := P.lateDisk D k r }

theorem fork_heat (T : PrefixTests G I) (B : Losses G I)
    (ho : P.StrictStart) {k : ℕ} {ε r b : ℝ}
    {bRoot β : ℝ} (hbRoot : 0 < bRoot) (hβ : 0 < β) (hu : β ≤ 1/2)
    (hrank : bRoot ≤ P.launchMass T.good)
    (hbranch : ∀ g, T.good g → β ≤ P.branch T.tag g ∧ P.branch T.tag g ≤ 1-β)
    (he : 0 < ε) (he' : ε ≤ 1/8) (hε : ε ≤ P.clock k) (hk : k ≤ 2*P.cap)
    (radius : r = exp (-24)*ε^5) (hb : b ≤ r^4/10^8) (hb' : 0 ≤ b)
    (hn : P.timeStep ≤ r^4/10^8)
    (hD : ∀ z i, √(sqr (fun a => D a z i)) ≤ (r^3/10^8)/2) :
    P.restricted T (fun x => if P.bracketFail D b x then 1 else 0) ≤ 1/64 →
    P.restricted T (fun x => if (P.attach_disk D B k r).gaussian x then 1 else 0) ≤ 1/8 := by
  have hm : 0 < P.mass (qualified T) := (mul_pos hbRoot hβ).trans_le
    ((mul_le_mul_of_nonneg_right hrank hβ.le).trans
      (P.fork_mass T.good T.tag ho.1 hβ.le hu hbranch))
  exact P.scan_hgauss D T ho hm he he' hε hk radius hb hb' hn hD

end InterpolationOrderedPair.Law
