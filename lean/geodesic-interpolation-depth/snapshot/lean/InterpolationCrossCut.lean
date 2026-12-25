import InterpolationMeshProbability

open scoped BigOperators

namespace InterpolationCrossCut

/-- Number of reserved blocks needed for an excursion of this duration. -/
def charge (m t : ℕ) : ℕ := (t+m-1)/m

theorem charge_covers {m t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    t ≤ m*charge m t := by
  unfold charge
  have h := Nat.mod_add_div (t+m-1) m
  have hm' := Nat.mod_lt (t+m-1) hm
  omega

theorem charge_upper {m t : ℕ} (hm : 0 < m) :
    m*charge m t ≤ t+m := by
  unfold charge
  have h := Nat.mod_add_div (t+m-1) m
  omega

theorem charge_positive {m t : ℕ} (hm : 0 < m) (ht : 0 < t) : 0 < charge m t := by
  have hc := charge_covers hm ht
  by_contra! h
  have hz : charge m t = 0 := by omega
  simp [hz] at hc
  omega

/-- A returning edge consumes one unit of rank even when it skips blocks. -/
theorem return_rank {m j t : ℕ} (hm : 0 < m) :
    m*j+t+1 ≤ m*(j+charge m (t+1)) := by
  rw [Nat.mul_add]
  have hc : t+1 ≤ m*charge m (t+1) := charge_covers hm (by omega)
  omega

theorem deadline_rank {m j t : ℕ} (hj : j ≤ m) (ht : t ≤ m*(m-j)) :
    m*j+t ≤ m*m := by
  have he : m*j+m*(m-j) = m*m := by rw [← Nat.mul_add, Nat.add_sub_of_le hj]
  omega

def interior (m : ℤ) (x : ℤ) : Prop := 0 < x ∧ x < m
instance (m x : ℤ) : Decidable (interior m x) := inferInstanceAs (Decidable (0 < x ∧ x < m))

noncomputable def farExit (m : ℤ) : ℕ → ℤ → ℝ
  | 0, x => if x=m then 1 else 0
  | n+1, x => if interior m x then (farExit m n (x-1)+farExit m n (x+1))/2
    else if x=m then 1 else 0

noncomputable def stoppedDuration (m : ℤ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | n+1, x => if interior m x then 1+(stoppedDuration m n (x-1)+
      stoppedDuration m n (x+1))/2 else 0

/-- Upper bound on the far exit probability before any finite deadline. -/
theorem farExit_le (m : ℤ) (hm : 0 < m) (n : ℕ) (x : ℤ)
    (hx : 0 ≤ x ∧ x ≤ m) : farExit m n x ≤ (x : ℝ)/m := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hboundary (y : ℤ) (hy : 0 ≤ y) : (if y=m then (1 : ℝ) else 0) ≤ (y : ℝ)/m := by
    split
    · rename_i he
      rw [he, div_self hmr.ne']
    · exact div_nonneg (by exact_mod_cast hy) hmr.le
  induction n generalizing x with
  | zero => exact hboundary x hx.1
  | succ n ih =>
    rw [farExit]
    split
    · rename_i hinside
      have hl := ih (x-1) (by unfold interior at hinside; omega)
      have hr := ih (x+1) (by unfold interior at hinside; omega)
      push_cast at hl hr
      calc
        _ ≤ (((x : ℝ)-1)/m+((x : ℝ)+1)/m)/2 := by linarith
        _ = _ := by ring
    · exact hboundary x hx.1

/-- Upper bound on the expected truncated duration, by the quadratic exit potential. -/
theorem stoppedDuration_le (m : ℤ) (n : ℕ) (x : ℤ) (hx : 0 ≤ x ∧ x ≤ m) :
    stoppedDuration m n x ≤ (x : ℝ)*((m : ℝ)-x) := by
  have hnonneg (y : ℤ) (hy : 0 ≤ y ∧ y ≤ m) : 0 ≤ (y : ℝ)*((m : ℝ)-y) :=
    mul_nonneg (by exact_mod_cast hy.1) (sub_nonneg.mpr (by exact_mod_cast hy.2))
  induction n generalizing x with
  | zero => exact hnonneg x hx
  | succ n ih =>
    rw [stoppedDuration]
    split
    · rename_i hinside
      have hl := ih (x-1) (by unfold interior at hinside; omega)
      have hr := ih (x+1) (by unfold interior at hinside; omega)
      push_cast at hl hr
      calc
        _ ≤ 1+(((x : ℝ)-1)*((m : ℝ)-((x : ℝ)-1))+
            ((x : ℝ)+1)*((m : ℝ)-((x : ℝ)+1)))/2 := by linarith
        _ = _ := by ring
    · exact hnonneg x hx

theorem excursion_moments (m : ℤ) (hm : 1 ≤ m) (n : ℕ) :
    farExit m n 1 ≤ 1/(m : ℝ) ∧ 1+stoppedDuration m n 1 ≤ (m : ℝ) := by
  constructor
  · simpa using farExit_le m (by omega) n 1 ⟨by decide, hm⟩
  · have h := stoppedDuration_le m n 1 ⟨by decide, hm⟩
    norm_num at h
    linarith

/-- The marked square sum is large when a fixed mass completes many returns
through a linearly sized set of distinct gates. -/
theorem return_collision_square {G : Type*} (gates : Finset G) (h : G → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (hcard : (gates.card : ℝ) ≤ 2*m)
    (hvisit : m/64 ≤ ∑ g ∈ gates, h g) :
    m ≤ 8192 * (∑ g ∈ gates, (h g)^2) := by
  have hnonneg : 0 ≤ ∑ g ∈ gates, (h g)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hzero : m = 0
  · rw [hzero]; positivity
  have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hzero)
  have hsq : (m/64)^2 ≤ (∑ g ∈ gates, h g)^2 := by
    exact pow_le_pow_left₀ (by positivity) hvisit _
  have hcs : (∑ g ∈ gates, h g)^2 ≤ (gates.card : ℝ)*(∑ g ∈ gates, (h g)^2) := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq gates (fun _ => (1 : ℝ)) h)
  have hu := hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right hcard hnonneg))
  apply (mul_le_mul_iff_of_pos_left hm').mp
  nlinarith only [hu]


/-- Average over all equally likely finite coin words of a prescribed length. -/
noncomputable def coinAverage (f : List Bool → ℝ) : ℕ → ℝ
  | 0 => f []
  | n+1 => (coinAverage (fun w => f (false::w)) n+
      coinAverage (fun w => f (true::w)) n)/2

theorem coinAverage_const (c : ℝ) (n : ℕ) : coinAverage (fun _ => c) n = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coinAverage, ih]; ring

def stoppedEndpoint (m : ℤ) (x : ℤ) : List Bool → ℤ
  | [] => x
  | b::w => if interior m x then stoppedEndpoint m (if b then x+1 else x-1) w else x

def elapsed (m : ℤ) (x : ℤ) : List Bool → ℕ
  | [] => 0
  | b::w => if interior m x then elapsed m (if b then x+1 else x-1) w+1 else 0

theorem coinAverage_add_const (f : List Bool → ℝ) (c : ℝ) (n : ℕ) :
    coinAverage (fun w => f w+c) n = coinAverage f n+c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [coinAverage, ih]; ring

/-- The exit estimate is for exactly the finite fair-word law used by the nominal split. -/
theorem farExit_coin (m x : ℤ) (n : ℕ) :
    coinAverage (fun w => if stoppedEndpoint m x w=m then 1 else 0) n = farExit m n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases ha : interior m x
    · simp [coinAverage, stoppedEndpoint, farExit, ha, ih]
    · simp [coinAverage, stoppedEndpoint, farExit, ha, coinAverage_const]

theorem stoppedDuration_coin (m x : ℤ) (n : ℕ) :
    coinAverage (fun w => (elapsed m x w : ℝ)) n = stoppedDuration m n x := by
  induction n generalizing x with
  | zero => simp [coinAverage, elapsed, stoppedDuration]
  | succ n ih =>
    by_cases ha : interior m x
    · simp [coinAverage, elapsed, stoppedDuration, ha, coinAverage_add_const, ih]
      ring
    · simp [coinAverage, elapsed, stoppedDuration, ha, coinAverage_const]

theorem coinAverage_mono {f g : List Bool → ℝ} (n : ℕ) (h : ∀ w, f w ≤ g w) :
    coinAverage f n ≤ coinAverage g n := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    simp only [coinAverage]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih fun w => h (false::w)) (ih fun w => h (true::w))) (by norm_num)

theorem coinAverage_add (f g : List Bool → ℝ) (n : ℕ) :
    coinAverage (fun w => f w+g w) n = coinAverage f n+coinAverage g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [coinAverage, ih]; ring

theorem coinAverage_mul (f : List Bool → ℝ) (c : ℝ) (n : ℕ) :
    coinAverage (fun w => c*f w) n = c*coinAverage f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [coinAverage, ih]; ring

/-- Finite product of k fair-word laws, with b bits per excursion. -/
noncomputable def roundAverage (b : ℕ) (f : List (List Bool) → ℝ) : ℕ → ℝ
  | 0 => f []
  | k+1 => coinAverage (fun w => roundAverage b (fun ws => f (w::ws)) k) b

theorem roundAverage_mono (b k : ℕ) {f g : List (List Bool) → ℝ}
    (h : ∀ ws, f ws ≤ g ws) : roundAverage b f k ≤ roundAverage b g k := by
  induction k generalizing f g with
  | zero => exact h []
  | succ k ih => unfold roundAverage; exact coinAverage_mono b fun w => ih fun ws => h (w::ws)

theorem roundAverage_const (b k : ℕ) (c : ℝ) : roundAverage b (fun _ => c) k = c := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [roundAverage, ih, coinAverage_const]

theorem roundAverage_add (b k : ℕ) (f g : List (List Bool) → ℝ) :
    roundAverage b (fun ws => f ws+g ws) k = roundAverage b f k+roundAverage b g k := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [roundAverage, ih, coinAverage_add]

theorem roundAverage_mul (b k : ℕ) (f : List (List Bool) → ℝ) (c : ℝ) :
    roundAverage b (fun ws => c*f ws) k = c*roundAverage b f k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [roundAverage, ih, coinAverage_mul]

theorem roundAverage_total (b k : ℕ) (f : List Bool → ℝ) :
    roundAverage b (fun ws => (ws.map f).sum) k = k*coinAverage f b := by
  induction k with
  | zero => simp [roundAverage]
  | succ k ih =>
    simp only [roundAverage, List.map_cons, List.sum_cons, roundAverage_add, roundAverage_const,
      ih, coinAverage_add_const, Nat.cast_succ]
    ring

def excursionCost (M : ℕ) (w : List Bool) : ℕ := charge M (1+elapsed M 1 w)

def excursionExit (M : ℕ) (w : List Bool) : ℕ := if stoppedEndpoint M 1 w=M then 1 else 0

private theorem cast_list_total (f : List Bool → ℕ) (ws : List (List Bool)) :
    (↑(ws.map f).sum : ℝ) = (ws.map (fun w => (f w : ℝ))).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [ih]

theorem mean_excursion_cost (M b : ℕ) (hM : 0 < M) :
    coinAverage (fun w => (excursionCost M w : ℝ)) b ≤ 2 := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have ha := (excursion_moments (m := M) (by exact_mod_cast hM) b).2
  have hstep (w : List Bool) : (excursionCost M w : ℝ) ≤
      ((elapsed M 1 w : ℝ)+1)/M+1 := by
    have hz := charge_upper (t := 1+elapsed M 1 w) hM
    change M*excursionCost M w ≤ 1+elapsed M 1 w+M at hz
    have hz' : (M : ℝ)*(excursionCost M w : ℝ) ≤ 1+(elapsed M 1 w : ℝ)+M := by
      exact_mod_cast hz
    calc
      _ ≤ (((elapsed M 1 w : ℝ)+1)+M)/M := (le_div_iff₀ hMr).mpr (by linarith)
      _ = _ := by rw [add_div, div_self hMr.ne']
  refine (coinAverage_mono b hstep).trans ?_
  have hcform (w : List Bool) : ((elapsed M 1 w : ℝ)+1)/M+1 =
      (M : ℝ)⁻¹*(elapsed M 1 w : ℝ)+(M : ℝ)⁻¹+1 := by
    rw [add_div, div_eq_inv_mul, one_div]
  simp_rw [hcform, coinAverage_add_const, coinAverage_mul, stoppedDuration_coin]
  have hb : (1+stoppedDuration M b 1)/(M : ℝ) ≤ 1 :=
    (div_le_iff₀ hMr).mpr (by simpa using ha)
  rw [div_eq_inv_mul, mul_add, mul_one] at hb
  linarith

theorem mean_excursion_exit (M b : ℕ) (hM : 0 < M) :
    coinAverage (fun w => (excursionExit M w : ℝ)) b ≤ 1/(M : ℝ) := by
  simp only [excursionExit, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [farExit_coin]
  exact (excursion_moments (m := M) (by exact_mod_cast hM) b).1

/-- A finite product of bounded fair excursions completes its first k returns
within the rounded charge budget with probability at least thirteen sixteenths. -/
theorem fair_rounds_success (M b k : ℕ) (hM : 0 < M) (hk : 16*k ≤ M) :
    (13/16 : ℝ) ≤ roundAverage b
      (fun ws => if (ws.map (excursionExit M)).sum = 0 ∧
        (ws.map (excursionCost M)).sum < M then 1 else 0) k := by
  let A (ws : List (List Bool)) := ((ws.map (excursionExit M)).sum : ℝ)
  let C (ws : List (List Bool)) := ((ws.map (excursionCost M)).sum : ℝ)
  let G (ws : List (List Bool)) : ℝ := if (ws.map (excursionExit M)).sum = 0 ∧
    (ws.map (excursionCost M)).sum < M then 1 else 0
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hkr : 16*(k : ℝ) ≤ M := by exact_mod_cast hk
  have hA : roundAverage b A k ≤ 1/16 := by
    simp only [A, cast_list_total, roundAverage_total]
    have h := mul_le_mul_of_nonneg_left (mean_excursion_exit M b hM) (Nat.cast_nonneg k)
    rw [mul_one_div] at h
    exact h.trans ((div_le_iff₀ hm).mpr (by linarith))
  have hC : roundAverage b C k ≤ (M : ℝ)/8 := by
    simp only [C, cast_list_total, roundAverage_total]
    have h := mul_le_mul_of_nonneg_left (mean_excursion_cost M b hM) (Nat.cast_nonneg k)
    linarith
  have hpt (ws : List (List Bool)) : (1 : ℝ) ≤ G ws + A ws + (M : ℝ)⁻¹*C ws := by
    have ha : 0 ≤ A ws := Nat.cast_nonneg _
    have hc : 0 ≤ (M : ℝ)⁻¹*C ws := mul_nonneg (inv_nonneg.mpr hm.le) (Nat.cast_nonneg _)
    by_cases hg : (ws.map (excursionExit M)).sum = 0 ∧ (ws.map (excursionCost M)).sum < M
    · simp only [G, if_pos hg]
      linarith
    · rw [show G ws = 0 by simp [G, hg]]
      by_cases hzero : (ws.map (excursionExit M)).sum = 0
      · have hn : M ≤ (ws.map (excursionCost M)).sum :=
          le_of_not_gt (fun ht => hg ⟨hzero,ht⟩)
        have ht : (M : ℝ) ≤ C ws := by dsimp [C]; exact_mod_cast hn
        have hr : (1 : ℝ) ≤ (M : ℝ)⁻¹*C ws := by
          rw [inv_mul_eq_div, le_div_iff₀ hm, one_mul]
          exact ht
        linarith
      · have hpos : 1 ≤ (ws.map (excursionExit M)).sum := by omega
        have hr : (1 : ℝ) ≤ A ws := by dsimp [A]; exact_mod_cast hpos
        linarith
  have h := roundAverage_mono b k hpt
  simp only [roundAverage_const, roundAverage_add, roundAverage_mul] at h
  have hC' := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hm.le)
  have he : (M : ℝ)⁻¹*(M/8) = 1/8 := by field_simp
  rw [he] at hC'
  change _ ≤ roundAverage b G k
  linarith


/-- Return labels along a successful sequence of excursions. -/
def returnIndices (j : ℕ) : List ℕ → List ℕ
  | [] => []
  | c::cs => (j+c)::returnIndices (j+c) cs

theorem returnIndices_length (j : ℕ) (cs : List ℕ) :
    (returnIndices j cs).length = cs.length := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih => simp [returnIndices, ih]

theorem returnIndices_order (j : ℕ) (cs : List ℕ) (h : ∀ c ∈ cs, 0 < c) :
    (returnIndices j cs).Pairwise (· < ·) ∧
    ∀ i ∈ returnIndices j cs, j < i ∧ i ≤ j+cs.sum := by
  induction cs generalizing j with
  | nil => simp [returnIndices]
  | cons c cs ih =>
    have hc := h c (by simp)
    obtain ⟨hpair, hmem⟩ := ih (j+c) (fun d hd => h d (by simp [hd]))
    constructor
    · exact List.pairwise_cons.mpr ⟨fun i hi => (hmem i hi).1, hpair⟩
    · intro i hi
      simp only [returnIndices, List.mem_cons, List.sum_cons] at hi ⊢
      rcases hi with rfl | hi
      · omega
      · obtain ⟨hl, hu⟩ := hmem i hi
        omega

theorem returnIndices_valid (M : ℕ) (hM : 0 < M) (ws : List (List Bool))
    (hbudget : (ws.map (excursionCost M)).sum < M) :
    let ids := returnIndices 0 (ws.map (excursionCost M))
    ids.Nodup ∧ ids.length = ws.length ∧ ∀ j ∈ ids, 0 < j ∧ j < M := by
  obtain ⟨hpair, hs⟩ := returnIndices_order 0 (ws.map (excursionCost M)) (by
    intro c hc
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
    exact charge_positive hM (by omega))
  exact ⟨hpair.imp (fun hl => ne_of_lt hl), by rw [returnIndices_length, List.length_map],
    fun j hj => ⟨(hs j hj).1, ((hs j hj).2.trans_lt (by simpa using hbudget))⟩⟩


theorem roundAverage_mono_length (b k : ℕ) {f g : List (List Bool) → ℝ}
    (h : ∀ ws, ws.length = k → f ws ≤ g ws) : roundAverage b f k ≤ roundAverage b g k := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    simp only [roundAverage]
    exact coinAverage_mono b fun w => ih fun ws hws => h (w::ws) (by simp [hws])

theorem roundAverage_sum {ι : Type*} (s : Finset ι) (b k : ℕ)
    (f : ι → List (List Bool) → ℝ) :
    roundAverage b (fun w => ∑ i ∈ s, f i w) k = ∑ i ∈ s, roundAverage b (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [roundAverage_const]
  | insert i s hi ih => simp [hi, roundAverage_add, ih]

def goodRounds (M : ℕ) (ws : List (List Bool)) : Prop :=
  (ws.map (excursionExit M)).sum = 0 ∧ (ws.map (excursionCost M)).sum < M

instance (M : ℕ) (ws : List (List Bool)) : Decidable (goodRounds M ws) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Only successful words are credited. All of their return labels lie below M. -/
def creditedReturns (M : ℕ) (ws : List (List Bool)) : List ℕ :=
  if goodRounds M ws then returnIndices 0 (ws.map (excursionCost M)) else []

theorem credited_count (M : ℕ) (hM : 0 < M) (ws : List (List Bool)) :
    (∑ j ∈ Finset.range M, if j ∈ creditedReturns M ws then (1 : ℝ) else 0) =
      if goodRounds M ws then (ws.length : ℝ) else 0 := by
  by_cases hg : goodRounds M ws
  · have hbound : (ws.map (excursionCost M)).sum < M := hg.2
    obtain ⟨hn, hl, hj⟩ := returnIndices_valid M hM ws hbound
    let ids := returnIndices 0 (ws.map (excursionCost M))
    have he : (Finset.range M).filter (fun j => j ∈ ids) = ids.toFinset := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      exact ⟨And.right, fun hm => ⟨(hj j hm).2, hm⟩⟩
    simp only [creditedReturns, if_pos hg]
    rw [← Finset.sum_filter]
    change (∑ j ∈ (Finset.range M).filter (fun j => j ∈ ids), (1 : ℝ)) = (ws.length : ℝ)
    rw [he]
    have hn' : ids.Nodup := hn
    have hl' : ids.length = ws.length := hl
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, List.toFinset_card_of_nodup hn', hl']
  · simp [creditedReturns, hg]

/-- Expected large-turn return visits, counted by distinct anchor index on
the finite nominal word law. -/
theorem credited_return_mass (M b k : ℕ) (hM : 0 < M) (hk : 16*k ≤ M) :
    (k : ℝ)*(13/16) ≤ ∑ j ∈ Finset.range M,
      roundAverage b (fun ws => if j ∈ creditedReturns M ws then (1 : ℝ) else 0) k := by
  rw [← roundAverage_sum]
  have h := fair_rounds_success M b k hM hk
  have h' : (k : ℝ)*(13/16) ≤ (k : ℝ)*roundAverage b
      (fun ws => if goodRounds M ws then 1 else 0) k :=
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)
  refine h'.trans ?_
  rw [← roundAverage_mul]
  apply roundAverage_mono_length b k
  intro ws hws
  rw [credited_count M hM ws, hws]
  split <;> simp_all


/-- Splicing the finite return law in with nominal mass one half gives the
square bound on any gate weights that dominate its credited visits. -/
theorem splice_collision_square {G : Type*} (M b : ℕ) (hM : 64 ≤ M)
    (gates : Finset G) (h : G → ℝ) (hcard : (gates.card : ℝ) ≤ 2*(M : ℝ))
    (hsplice : (1/2 : ℝ)*(∑ j ∈ Finset.range M,
      roundAverage b (fun ws => if j ∈ creditedReturns M ws then (1 : ℝ) else 0) (M/16))
      ≤ ∑ g ∈ gates, h g) :
    (M : ℝ) ≤ 8192*(∑ g ∈ gates, (h g)^2) := by
  have h₀ := Nat.mod_add_div M 16
  have h₁ := Nat.mod_lt M (by decide : 0 < 16)
  have hk : 16*(M/16) ≤ M := by omega
  have hl : 3*M ≤ 64*(M/16) := by omega
  have hl' : (3 : ℝ)*(M : ℝ) ≤ 64*((M/16 : ℕ) : ℝ) := by exact_mod_cast hl
  have hmass := mul_le_mul_of_nonneg_left (credited_return_mass M b (M/16) (by omega) hk)
    (by norm_num : 0 ≤ (1/2 : ℝ))
  apply return_collision_square gates h M (by positivity) hcard
  have hsum := hmass.trans hsplice
  linarith


/-- The successful words fit the actual deadlines, not just the total time. -/
def FitsDeadlines (M : ℕ) (j : ℕ) : List ℕ → Prop
  | [] => True
  | t::ts => t ≤ M*(M-j) ∧ j+charge M t < M ∧ FitsDeadlines M (j+charge M t) ts

theorem credited_path_fits (M j : ℕ) (ts : List ℕ) (hM : 0 < M)
    (ht : ∀ t ∈ ts, 0 < t) (h : j+(ts.map (charge M)).sum < M) :
    FitsDeadlines M j ts := by
  induction ts generalizing j with
  | nil => trivial
  | cons t ts ih =>
    have h' : (j+charge M t)+(ts.map (charge M)).sum < M := by
      simp only [List.map_cons, List.sum_cons] at h
      omega
    have hcredit : charge M t ≤ M-j := by omega
    exact ⟨(charge_covers hM (ht t (by simp))).trans (Nat.mul_le_mul_left _ hcredit),
      by omega, ih (j+charge M t) (fun u hu => ht u (by simp [hu])) h'⟩

end InterpolationCrossCut
