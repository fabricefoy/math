import InterpolationOrderedPair

/-! Opposite first branches. The order hypothesis below concerns the first
mark only. A terminal mark retains its branch and is ordered after launch.
No new scan order is chosen after conditioning. -/
noncomputable section
open scoped Classical
namespace InterpolationOrderedPair
namespace Law
variable {G I : Type*} [Fintype G] [Fintype I] (P : Law G I)

def StrictStart : Prop :=
  0 < P.cap ∧ ∀ g i, P.order g [] < P.order g [i]

theorem both_marks (ho : P.StrictStart) (g : G) (i j : I) :
    P.push (P.push (start g) i) j = ⟨g,[i],[j]⟩ := by
  have h := ho.1
  simp [push, pick, start, h.ne', h, not_le.mpr (ho.2 g i)]

variable [Inhabited I]

/- A non-increasing first mark can make the second draw come from
the same head. The unrestricted Law type alone does not imply exposure. -/
omit [Inhabited I] in
theorem tie_control (hc : 2 ≤ P.cap) (g : G) (i j : I)
    (ht : P.order g [i] ≤ P.order g []) :
    (P.push (P.push (start g) i) j).right = [] := by
  have h : 0 < P.cap := by omega
  have h' : 1 < P.cap := by omega
  simp [push, pick, start, ht, h, h']

theorem first_pair (ho : P.StrictStart) (y : Pair G I) :
    P.observe 2 y = ⟨y.root, [y.left.headD default], [y.right.headD default]⟩ := by
  have h := ho.1
  have hfirst : P.pick (start y.root) = true := by simp [pick,start,h]
  have hsecond (i : I) : P.pick (P.push (start y.root) i) = false := by
    simp [pick, push, start, h.ne', h, not_le.mpr (ho.2 y.root i)]
  unfold observe
  simp only [expose, P.both_marks ho]
  simp only [readAt, hsecond, hfirst, Bool.false_eq_true, ↓reduceIte]
  simp [push, start, pick, h]
  cases y.left <;> cases y.right <;> simp

def firstData (x : Pair G I) := (x.root, x.left.head?, x.right.head?)

theorem stableHeads (y x : Pair G I) (j : ℕ) (hl : x.left ≠ []) (hr : x.right ≠ []) :
    firstData (P.expose y j x) = firstData x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [expose, ih]
    all_goals
      obtain ⟨a,l,h⟩ := List.exists_cons_of_ne_nil hl
      obtain ⟨b,r,k⟩ := List.exists_cons_of_ne_nil hr
      unfold push
      split <;> simp [firstData,h,k]

/-- Both marks are determined by the ordered past from time two on.
This includes paths padded after the first draw. -/
theorem two_measurable (ho : P.StrictStart) (j : ℕ) (hj : 2 ≤ j)
    (y : Pair G I) (hl : y.left ≠ []) (hr : y.right ≠ []) :
    firstData (P.observe j y) = firstData y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  have split (a b : ℕ) (x : Pair G I) :
      P.expose y (a+b) x = P.expose y b (P.expose y a x) := by
    induction a generalizing x with
    | zero => simp [expose]
    | succ a ih => rw [Nat.succ_add, expose, ih]; rfl
  unfold observe
  rw [split]
  change firstData (P.expose y j (P.observe 2 y)) = _
  rw [P.first_pair ho]
  rw [P.stableHeads _ _ _ (by simp) (by simp)]
  obtain ⟨a,l,h⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨b,r,k⟩ := List.exists_cons_of_ne_nil hr
  simp [firstData,h,k]

omit [Inhabited I] in
theorem run_agree (n : ℕ) (x : Pair G I) (f h : Test G I)
    (eq : ∀ y, x.left <+: y.left → x.right <+: y.right → f y = h y) :
    P.run n x f = P.run n x h := by
  induction n generalizing x with
  | zero => exact eq x (by simp) (by simp)
  | succ n ih =>
    simp only [run, next]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (ih _ ?_)
    intro y hl hr
    apply eq
    · apply List.IsPrefix.trans _ hl
      unfold push
      split <;> simp
    · apply List.IsPrefix.trans _ hr
      unfold push
      split <;> simp

omit [Inhabited I] in
theorem completed_agree (ho : P.StrictStart) (f h : Test G I)
    (eq : ∀ y, y.left ≠ [] → y.right ≠ [] → f y = h y) :
    P.mean (2*P.cap) f = P.mean (2*P.cap) h := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ 2*P.cap by have := ho.1; omega)
  unfold mean
  refine Finset.sum_congr rfl fun g _ => congrArg (P.launch g * ·) ?_
  rw [hk, Nat.add_comm, run, run, next, next]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [run, run, next, next]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [P.both_marks ho]
  apply run_agree
  rintro y ⟨l,hl⟩ ⟨r,hr⟩
  apply eq y <;> simp [← hl, ← hr]

def qualified (T : PrefixTests G I) := onRoot T.good (fork T.tag)

def restricted (T : PrefixTests G I) (f : Test G I) :=
  P.mean (2*P.cap) (fun y => if qualified T y then f y else 0) / P.mass (qualified T)

omit [Inhabited I] in
theorem restriction_one (T : PrefixTests G I) (hm : 0 < P.mass (qualified T)) :
    P.restricted T (fun _ => 1) = 1 := div_self hm.ne'

/-- The finite conditional expectation identity with an arbitrary test
of both revealed prefixes. Only the initial pair is fixed by H. -/
theorem postfork (ho : P.StrictStart) (T : PrefixTests G I) (j : ℕ)
    (hj : 2 ≤ j) (hc : j < 2*P.cap) (f : Pair G I → I → ℝ) :
    P.restricted T (fun y => f (P.observe j y) (P.readAt (P.observe j y) y)) =
      P.restricted T (fun y => ∑ i, P.prob (P.observe j y).root
        (P.front (P.observe j y)) i * f (P.observe j y) i) := by
  let F (x : Pair G I) (i : I) := if qualified T x then f x i else 0
  let V (x : Pair G I) := ∑ i, P.prob x.root (P.front x) i * F x i
  have same (y : Pair G I) (hl : y.left ≠ []) (hr : y.right ≠ []) :
      qualified T (P.observe j y) ↔ qualified T y := by
    have hh := P.two_measurable ho j hj y hl hr
    exact (congrArg (fun z : G × Option I × Option I =>
      T.good z.1 ∧ T.tag z.1 z.2.1 ≠ T.tag z.1 z.2.2) hh).to_iff
  have aux : P.mean (2*P.cap) (fun y => F (P.observe j y) (P.readAt (P.observe j y) y)) =
      P.mean (2*P.cap) (fun y => V (P.observe j y)) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ 2*P.cap from hc)
    have ht := P.path_tick (fun _ => True) j k F
    have hv := P.path_tick (fun _ => True) j k (fun x _ => V x)
    have he : P.tick (fun _ => True) j F = P.tick (fun _ => True) j (fun x _ => V x) := by
      simp only [tick, ← Finset.sum_mul, P.norm, one_mul]
      rfl
    rw [he, ← hv] at ht
    have total : P.launchMass (fun _ => True) = 1 := by simp [launchMass,P.total]
    rw [hk]
    simpa only [given, if_true, total, div_one] using ht
  unfold restricted
  apply congrArg (· / P.mass (qualified T))
  refine Eq.trans (P.completed_agree ho _ _ ?_) (aux.trans (P.completed_agree ho _ _ ?_))
  · intro y hl hr
    simp only [F, same y hl hr]
  · intro y hl hr
    by_cases h : qualified T y <;> simp [V, F, same y hl hr, h]


/-- Coordinates of the innovation on the original clock. The initial
marks still occur in the state used at every later time. -/
def masked (j : ℕ) (D : Pair G I → I → ℝ) (x : Pair G I) (i : I) :=
  if j < 2 then 0 else P.center x D i

theorem masked_drift (ho : P.StrictStart) (T : PrefixTests G I) (j : ℕ)
    (hc : j < 2*P.cap) (H : Test G I) (D : Pair G I → I → ℝ) :
    P.restricted T (fun y => H (P.observe j y) *
      P.masked j D (P.observe j y) (P.readAt (P.observe j y) y)) = 0 := by
  by_cases h : j < 2
  · simp [restricted, masked, h, mean, run_const]
  rw [P.postfork ho T j (by omega) hc (fun x i => H x * P.masked j D x i)]
  have z (x : Pair G I) : ∑ i, P.prob x.root (P.front x) i *
      (H x * P.masked j D x i) = 0 := by
    simp only [masked, h, if_false, center, mul_left_comm (P.prob _ _ _) (H x),
      ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      P.norm, one_mul, sub_self, mul_zero]
  simp [restricted, z, mean, run_const]

/-- The two predictable covariance terms disappear on the very same
ticks as the two positions, including when a jump is a padding mark. -/
theorem masked_bracket (ho : P.StrictStart) (T : PrefixTests G I) (j : ℕ)
    (hc : j < 2*P.cap) (H : Test G I) (D Y : Pair G I → I → ℝ) :
    P.restricted T (fun y =>
      let x := P.observe j y
      let i := P.readAt x y
      H x * (P.masked j D x i * P.masked j Y x i)) =
    P.restricted T (fun y =>
      let x := P.observe j y
      if j < 2 then 0 else H x * ∑ i, P.prob x.root (P.front x) i *
        (P.center x D i * P.center x Y i)) := by
  by_cases h : j < 2
  · simp [masked,h]
  rw [P.postfork ho T j (by omega) hc (fun x i =>
    H x * (P.masked j D x i * P.masked j Y x i))]
  simp only [masked, h, if_false, mul_left_comm (P.prob _ _ _) (H _), ← Finset.mul_sum]

/-- Even the initial zero increments keep their clock positions. -/
theorem two_removed {V : Type*} [NormedAddCommGroup V] (D : ℕ → V)
    (j : ℕ) {h : ℝ} (hh : 0 ≤ h) (hd : ∀ i < j, ‖D i‖ ≤ h) :
    ‖(∑ i ∈ Finset.range j, D i) -
      (∑ i ∈ Finset.range j, if i < 2 then 0 else D i)‖ ≤ 2*h := by
  rw [← Finset.sum_sub_distrib]
  simp only [show ∀ i, D i - (if i < 2 then 0 else D i) =
    (if i < 2 then D i else 0) by intro i; split <;> simp]
  rw [← Finset.sum_filter]
  let s := (Finset.range j).filter (fun i => i < 2)
  have hs : s.card ≤ 2 := by
    apply (Finset.card_le_card (show s ⊆ Finset.range 2 from
      fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)).trans
    simp
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi =>
    hd i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hh))

theorem clock_error {h r b₀ : ℝ} (hh : 0 ≤ h) (hr : h ≤ r/4)
    (hb : h ≤ Real.sqrt b₀/2) (hp : 0 ≤ b₀) :
    2*h + r/2 ≤ r ∧ 2*h^2 + b₀/2 ≤ b₀ := by
  constructor
  · linarith
  · nlinarith [Real.sq_sqrt hp]


omit [Inhabited I] in
theorem exact_transfer (T : PrefixTests G I) (E : Event G I) :
    P.restricted T (fun x => if E x then 1 else 0) =
      P.mass (fun x => qualified T x ∧ E x) / P.mass (qualified T) := by
  unfold restricted mass
  congr 1
  apply congrArg (P.mean _)
  funext x
  by_cases h : qualified T x <;> simp [h]

omit [Inhabited I] in
theorem rejection (T : PrefixTests G I) (B : Losses G I)
    {β b : ℝ} (hm : b*β ≤ P.mass (qualified T))
    (hpos : 0 < P.mass (qualified T))
    (hg : P.restricted T (fun x => if B.gaussian x then 1 else 0) ≤ 1/8)
    (hj : P.mass B.jump ≤ b*β/32) (hd : P.mass B.drift ≤ b*β/32)
    (he : P.mass B.early ≤ b*β/16) (hx : P.mass B.box ≤ b*β/16)
    (ht : P.mass B.exit ≤ b*β/16) :
    P.mass (fun x => qualified T x ∧ B.any x) ≤ P.mass (qualified T)/8 + 4*(b*β/16) ∧
    P.mass (fun x => qualified T x ∧ B.any x) ≤ 3*P.mass (qualified T)/8 := by
  have cost : P.mass (fun x => qualified T x ∧ B.gaussian x) ≤ P.mass (qualified T)/8 := by
    rw [exact_transfer, div_le_iff₀ hpos] at hg
    linarith
  have hu := P.mass_le (E := fun x => qualified T x ∧ B.any x)
    (F := fun x => (qualified T x ∧ B.gaussian x) ∨ B.jump x ∨ B.drift x ∨ B.early x ∨
      B.box x ∨ B.exit x) (by unfold Losses.any; tauto)
  have hl := hu.trans ((P.union_le _ _).trans (add_le_add cost
    ((P.union_le _ _).trans (add_le_add hj ((P.union_le _ _).trans (add_le_add hd
      ((P.union_le _ _).trans (add_le_add he ((P.union_le _ _).trans (add_le_add hx ht))))))))))
  constructor <;> linarith

omit [Inhabited I] in
theorem scan_accept (T : PrefixTests G I) (B : Losses G I) (k : ℕ)
    {b β p₀ : ℝ} (hb : 0 < b) (hβ : 0 < β) (hu : β ≤ 1/2)
    (hc : 0 < P.cap) (hrank : b ≤ P.launchMass T.good)
    (hbranch : ∀ g, T.good g → β ≤ P.branch T.tag g ∧ P.branch T.tag g ≤ 1-β)
    (bad : Event G I) (hp : 0 ≤ p₀)
    (herr : P.mass (fun x => qualified T x ∧ bad x) ≤ b*β*p₀/2)
    (hgauss : P.restricted T (fun x => if bad x then 1 else 0) ≤ p₀ →
      P.restricted T (fun x => if B.gaussian x then 1 else 0) ≤ 1/8)
    (hj : P.mass B.jump ≤ b*β/32) (hd : P.mass B.drift ≤ b*β/32)
    (he : P.mass B.early ≤ b*β/16) (hx : P.mass B.box ≤ b*β/16)
    (ht : P.mass B.exit ≤ b*β/16)
    (cover : ∀ x, qualified T x → ¬ T.keep k x → B.any x) :
    let μ := P.mass (qualified T)
    b*β ≤ μ ∧ P.mass (fun x => qualified T x ∧ B.any x) ≤ 3*μ/8 ∧
    5*μ/16 ≤ P.mass (oriented T k) ∧ 5*μ/16 ≤ P.mass (fun x => oriented T k x.swap) := by
  have hm := (mul_le_mul_of_nonneg_right hrank hβ.le).trans
    (P.fork_mass T.good T.tag hc hβ.le hu hbranch)
  change b*β ≤ P.mass (qualified T) at hm
  have hpos := (mul_pos hb hβ).trans_le hm
  have hcond : P.restricted T (fun x => if bad x then 1 else 0) ≤ p₀ := by
    rw [exact_transfer, div_le_iff₀ hpos]
    exact herr.trans (by nlinarith [mul_le_mul_of_nonneg_right hm hp, mul_nonneg hpos.le hp])
  have hr := (P.rejection T B hm hpos (hgauss hcond) hj hd he hx ht).2
  have ho : P.mass (qualified T) ≤
      P.mass (oriented T k) + P.mass (fun x => oriented T k x.swap) +
        P.mass (fun x => qualified T x ∧ B.any x) := by
    refine (P.mass_le (F := fun x => (oriented T k x ∨ oriented T k x.swap) ∨
      (qualified T x ∧ B.any x)) ?_).trans ((P.union_le _ _).trans
        (add_le_add (P.union_le _ _) le_rfl))
    rintro x ⟨hg, hx⟩
    by_cases ha : T.keep k x
    · rcases T.distinct k x ha with h | h
      · exact Or.inl (Or.inl ⟨hg, hx, ha, h⟩)
      · exact Or.inl (Or.inr ⟨hg, Ne.symm hx, T.symmetric k x ha, h⟩)
    · exact Or.inr ⟨⟨hg,hx⟩, cover x ⟨hg,hx⟩ ha⟩
  rw [P.swap_mass] at ho
  dsimp only
  rw [P.swap_mass]
  exact ⟨hm,hr,by linarith,by linarith⟩

end Law

open Real


/-- Taking logarithms of the actual recipe reduces its polynomial part
to affine inequalities. L = log(2A); fixed additive constants are
represented separately. -/
theorem degree_bound {L G eps inner outer radius grid dim smooth fourier
    freq height : ℝ}
    (hl : 0 ≤ L) (hG : 0 ≤ G) (hg : eps ≤ 67*L + G)
    (hi : inner ≤ eps/2 + G) (ho : outer ≤ G)
    (hr : radius ≤ 513*inner + 512*outer + G)
    (hd : grid ≤ 4*radius + G) (hdim : dim ≤ grid + G)
    (hv : smooth ≤ radius + dim/2 + G)
    (hf : fourier ≤ dim + L + G)
    (hk : freq ≤ smooth + fourier/2 + G)
    (hh : height ≤ dim/2 + freq + G) :
    2*height ≤ 252000*L + 100000*G := by
  linarith only [hl,hG,hg,hi,ho,hr,hd,hdim,hv,hf,hk,hh]

/-- A geometric list of single-exponential factors costs two exponentials
in total. The number of scales is a natural number, not a fixed power. -/
theorem double_scale {x F n B S : ℝ} {P : ℕ}
    (hx : 1 ≤ x) (hf : 0 ≤ F) (hn : 0 ≤ n) (hb : 0 ≤ B)
    (hF : F ≤ exp x) (hbase : n ≤ exp x) (hratio : B ≤ exp x)
    (hcount : (P:ℝ) ≤ exp x) (hs : S ≤ F * (n*B^P)) :
    S ≤ exp (exp (3*x)) := by
  have hz : 1 ≤ exp x := by linarith [Real.add_one_le_exp x]
  apply hs.trans
  calc
    _ ≤ exp x * (exp x * exp x ^ P) := by gcongr
    _ = exp (((P:ℝ)+2)*x) := by
      rw [add_mul, exp_add, Real.exp_nat_mul, two_mul, exp_add]
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h : exp x + 2 ≤ exp x * exp x := by
        nlinarith [Real.add_one_le_exp x]
      rw [show 3*x=x+x+x by ring, Real.exp_add, Real.exp_add]
      exact mul_le_mul ((show (P : ℝ) + 2 ≤ exp x + 2 by linarith).trans h)
        (by linarith [Real.add_one_le_exp x]) (by linarith) (by positivity)

def ratePower : ℕ := 252000

theorem double_inverse {K s N : ℝ} (hk : 1 ≤ K) (hs : 0 < s)
    (hlarge : exp (exp K) ≤ s)
    (exclude : ∀ A : ℝ, 1 ≤ A → exp (exp (K * A ^ ratePower)) ≤ s →
        A*s^3 < N) :
    (log (log s) / K) ^ ((ratePower : ℝ)⁻¹) * s^3 < N := by
  let u := log (log s) / K
  have hp : 0 < K := by linarith
  have hl := Real.log_le_log (Real.exp_pos _) hlarge
  rw [Real.log_exp] at hl
  have hl' := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at hl'
  have hu : 1 ≤ u := (one_le_div hp).mpr hl'
  have hpow : ratePower ≠ 0 := by decide
  have hA := Real.one_le_rpow hu (show 0 ≤ (ratePower : ℝ)⁻¹ by positivity)
  apply exclude _ hA
  rw [Real.rpow_inv_natCast_pow (by linarith : 0 ≤ u) hpow]
  unfold u
  rw [mul_div_cancel₀ _ hp.ne', Real.exp_log ((Real.exp_pos _).trans_le hl),
    Real.exp_log hs]

/-- The four level-one bounds and the witness exclusion remain visible. -/
theorem fork_rate {K s N : ℝ} (hk : 1 ≤ K) (hs : 0 < s)
    (hlarge : exp (exp (3*K)) ≤ s)
    (S F base B : ℝ → ℝ) (P : ℝ → ℕ)
    (hf : ∀ A, 1 ≤ A → 0 ≤ F A) (hn : ∀ A, 1 ≤ A → 0 ≤ base A)
    (hb : ∀ A, 1 ≤ A → 0 ≤ B A)
    (hlevel : ∀ A, 1 ≤ A → ∀ z ∈ [F A, base A, B A, (P A : ℝ)],
      z ≤ exp (K*A^ratePower))
    (hrecipe : ∀ A, 1 ≤ A → S A ≤ F A * (base A * B A ^ P A))
    (hexcl : ∀ A, 1 ≤ A → S A ≤ s → A*s^3 < N) :
    (log (log s) / (3*K)) ^ ((ratePower : ℝ)⁻¹) * s^3 < N := by
  apply double_inverse (by linarith : 1 ≤ 3*K) hs hlarge
  intro A ha h
  have hu := hlevel A ha
  have hx := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (n := ratePower) ha)
  apply hexcl A ha
  rw [mul_assoc] at h
  exact (double_scale (P := P A) hx (hf A ha) (hn A ha) (hb A ha)
    (hu _ (by simp)) (hu _ (by simp)) (hu _ (by simp)) (hu _ (by simp))
    (hrecipe A ha)).trans h

open InterpolationReverseFlow
open scoped Classical
theorem fork_margin {m b β a C B α n L : ℝ} (hm : b ≤ m)
    (hb : 0 < b) (ha : 0 < a) (hc : 0 < C) (hB : 0 ≤ B)
    (hβ : 0 < β) (hn : 1 ≤ n) (hα' : 0 ≤ α) (hr : L ≤ 2*α*Real.sqrt n)
    (hα : α ≤ b*β*a/(100*C*(B+1))) :
    L/a * (C*(B*Real.sqrt n+1)) < n/2 * (5*m*β/16) := by
  have hn' : 0 < n := by linarith
  have hA := (le_div_iff₀ (by positivity : 0 < 100*C*(B+1))).mp hα
  have hn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  calc
    _ ≤ 2*α*Real.sqrt n/a * (C*((B+1)*Real.sqrt n)) := by
      apply mul_le_mul (div_le_div_of_nonneg_right hr ha.le) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ hc.le
      nlinarith
    _ = 2*(α*(100*C*(B+1)))*n/(100*a) := by
      rw [show 2*α*Real.sqrt n/a * (C*((B+1)*Real.sqrt n)) =
        2*(α*(100*C*(B+1)))*(Real.sqrt n)^2/(100*a) by ring, Real.sq_sqrt hn'.le]
    _ ≤ 2*(b*β*a)*n/(100*a) := by gcongr
    _ = b*β*n/50 := by field_simp; ring
    _ < _ := by nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hβ.le hn'.le),
      show 0 < b*β*n by positivity]




theorem fork_exclusion [Fintype I] {V E : Type*} [LinearOrder V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (load : V → ℝ) (flow : E → ℝ)
    (G : Finset V) (lengths : Finset ℕ) (L : ℕ)
    (near : V → V → Bool) (assignments : V → E → Finset (TraceOwnershipPrefix V E))
    (accept : V → E → TraceOwnershipPrefix V E → ℝ) {a : ℝ}
    (ha : 0 < a) (hG : G.Nonempty) (horder : ∀ e, tail e < head e)
    (hpos : ∀ v, 0 < load v) (hflow : ∀ e, 0 ≤ flow e)
    (hload : ∀ v ∈ G, a ≤ load v)
    (hconserve : ∀ v, (Finset.univ.filter (fun e => head e = v)).Nonempty →
      ∑ e ∈ Finset.univ.filter (fun e => head e = v), flow e = load v)
    (P : Law G I) (T : Law.PrefixTests G I) (B : Law.Losses G I)
    {b β p₀ : ℝ} (hb : 0 < b) (hβ : 0 < β) (hu : β ≤ 1/2)
    (hc : 0 < P.cap) (hrank : b ≤ P.launchMass T.good)
    (hbranch : ∀ g, T.good g → β ≤ P.branch T.tag g ∧ P.branch T.tag g ≤ 1-β)
    (bad : Law.Event G I) (hp : 0 ≤ p₀)
    (herr : P.mass (fun x => Law.qualified T x ∧ bad x) ≤ b*β*p₀/2)
    (hgauss : P.restricted T (fun x => if bad x then 1 else 0) ≤ p₀ →
      P.restricted T (fun x => if B.gaussian x then 1 else 0) ≤ 1/8)
    (hj : P.mass B.jump ≤ b*β/32) (hd : P.mass B.drift ≤ b*β/32)
    (he : P.mass B.early ≤ b*β/16) (hx : P.mass B.box ≤ b*β/16)
    (ht : P.mass B.exit ≤ b*β/16)
    (cover : ∀ k ∈ lengths, ∀ x, Law.qualified T x → ¬ T.keep k x → B.any x) :
    let cuts (o : V) := Finset.univ.filter (fun e => tail e < o ∧ o ≤ head e ∧ near o (head e))
    let traceLength (j : TraceOwnershipPrefix V E) :=
      j.reference.countP (fun e => decide (head e ∈ G))
    let W := ∑ o ∈ G, load o
    (∀ o ∈ G, ∀ e ∈ cuts o, ∀ j ∈ assignments o e,
      j.fork ∈ G ∧ EdgePath tail head j.fork j.reference o ∧
      EdgePath tail head j.fork j.alternate (tail e) ∧ traceLength j ∈ lengths ∧
      (G ∩ (o :: j.reference.reverse.map tail).toFinset ∩
        (tail e :: j.alternate.reverse.map tail).toFinset).card ≤ L ∧
      accept o e j ≤ 1) →
    (∑ k ∈ lengths, P.mass (Law.oriented T k)) ≤
    (∑ k ∈ lengths, ∑ o ∈ G, ∑ e ∈ cuts o,
      ∑ j ∈ (assignments o e).filter (fun j => traceLength j = k),
        (load j.fork * pathWeight (fun d => flow d / load (tail d)) j.reference *
          (pathWeight (fun d => flow d / load (tail d)) j.alternate *
            (flow e / load (tail e))) * accept o e j) / W) →
    ∀ C B₁ α : ℝ, 0 < C → 0 ≤ B₁ → 0 ≤ α → 0 < β → (P.cap : ℝ)/2 ≤ (lengths.card : ℝ) →
    (L : ℝ) ≤ 2*α*Real.sqrt (P.cap : ℝ) →
    α ≤ b*β*a/(100*C*(B₁+1)) →
    (∑ o ∈ G, (load o / W) * ∑ e ∈ cuts o, flow e) ≤
      C*(B₁*Real.sqrt (P.cap : ℝ)+1) → False := by
  classical
  dsimp only
  intro valid charge C B₁ α hC hB hα hβ hn hr hsmall capacity
  have hN : 1 ≤ (P.cap : ℝ) := by exact_mod_cast hc
  have small := fork_margin (le_refl b) hb ha hC hB hβ hN hα hr hsmall
  have upper := trace_original_edge_ownership_sum tail head load flow G lengths L near
    assignments accept ha hG horder hpos hflow hload hconserve valid
  have lower : (lengths.card : ℝ) * (5*b*β/16) ≤
      ∑ k ∈ lengths, P.mass (Law.oriented T k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk =>
      (show 5*b*β/16 ≤ 5*P.mass (Law.qualified T)/16 from by
        have hm := (mul_le_mul_of_nonneg_right hrank hβ.le).trans
          (P.fork_mass T.good T.tag hc hβ.le hu hbranch)
        unfold Law.qualified
        linarith).trans
        (P.scan_accept T B k hb hβ hu hc hrank hbranch bad hp herr hgauss hj hd he hx ht
          (cover k hk)).2.2.1
  have hcap := upper.trans (mul_le_mul_of_nonneg_left capacity
    (div_nonneg (Nat.cast_nonneg _) ha.le))
  have hprice : 0 ≤ 5*b*β/16 := by
    have := hb
    positivity
  exact (not_lt_of_ge (lower.trans (charge.trans hcap)))
    (small.trans_le (mul_le_mul_of_nonneg_right hn hprice))

end InterpolationOrderedPair

