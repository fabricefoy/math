import InterpolationDepthLogFree

/-! Finite interpolation with greedy pruning and counted oracle calls. -/

open Set Metric EMetric
open scoped unitInterval

namespace KKM.InterpolationTreeClipping.Oracle

open HullStageDescent

variable {X : Type*} [MetricSpace X]

/-- Each separated list in the trapping set has at most P entries. -/
def PackingBound (Q : Set X) (η : ℝ) (P : ℕ) : Prop :=
  ∀ A : List X, (∀ x ∈ A, x ∈ Q) → A.Pairwise (fun x y => η < dist x y) → A.length ≤ P

/-- Retain the first point seen in each greedy test. Charge for scanning
the full retained list even when a comparison stops the scan early. -/
def prune (near : X → X → Bool) (kept : List X) : List X → List X × ℕ
  | [] => (kept, 0)
  | x :: xs =>
    let next := if kept.any (near x) then kept else x :: kept
    let rest := prune near next xs
    (rest.1, kept.length + rest.2)

omit [MetricSpace X] in
private theorem prune_keeps (near : X → X → Bool) (xs kept : List X)
    {v : X} (hv : v ∈ kept) : v ∈ (prune near kept xs).1 := by
  induction xs generalizing kept with
  | nil => exact hv
  | cons x xs ih =>
    simp only [prune]
    split
    · exact ih _ hv
    · exact ih _ (List.mem_cons_of_mem _ hv)

omit [MetricSpace X] in
private theorem mem_of_mem_prune (near : X → X → Bool) (xs kept : List X)
    {v : X} (hv : v ∈ (prune near kept xs).1) : v ∈ kept ++ xs := by
  induction xs generalizing kept with
  | nil => simpa [prune] using hv
  | cons x xs ih =>
    by_cases hx : kept.any (near x) = true
    · have h := ih kept (by simpa [prune, hx] using hv)
      exact (List.mem_append.1 h).elim
        (fun hmem => List.mem_append_left _ hmem)
        (fun hmem => List.mem_append_right _ (List.mem_cons_of_mem _ hmem))
    · have h := ih (x :: kept) (by simpa [prune, hx] using hv)
      simp only [List.mem_append, List.mem_cons] at h ⊢
      tauto

private theorem prune_spec {near : X → X → Bool} {η : ℝ} {Q : Set X} {P : ℕ}
    (hη : 0 ≤ η) (hnear : ∀ x y, near x y = true ↔ dist x y ≤ η)
    (hpack : PackingBound Q η P) (xs kept : List X)
    (hxs : ∀ x ∈ xs, x ∈ Q) (hkept : ∀ x ∈ kept, x ∈ Q)
    (hsep : kept.Pairwise (fun x y => η < dist x y)) :
    let R := prune near kept xs
    (∀ v ∈ R.1, v ∈ kept ++ xs) ∧ R.1.Pairwise (fun x y => η < dist x y) ∧
      (∀ v ∈ kept ++ xs, ∃ w ∈ R.1, dist v w ≤ η) ∧ R.2 ≤ xs.length * P := by
  induction xs generalizing kept with
  | nil =>
    refine ⟨by simp [prune], hsep, ?_, by simp [prune]⟩
    intro v hv
    exact ⟨v, by simpa [prune] using hv, by simpa using hη⟩
  | cons x xs ih =>
    have hx := hxs x (List.mem_cons_self)
    have htail : ∀ y ∈ xs, y ∈ Q := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have hlen := hpack kept hkept hsep
    by_cases han : kept.any (near x) = true
    · obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp han
      obtain ⟨hsub, hsep', hcover, htests⟩ := ih kept htail hkept hsep
      simp only [prune, han, if_true]
      refine ⟨?_, hsep', ?_, ?_⟩
      · intro v hv
        simpa only [List.mem_append, List.mem_cons] using
          (List.mem_append.mp (hsub v hv)).imp id Or.inr
      · intro v hv
        rcases List.mem_append.1 hv with hk | hv
        · exact hcover v (List.mem_append_left _ hk)
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨y, prune_keeps near xs kept hy, (hnear _ _).1 hxy⟩
        · exact hcover v (List.mem_append_right _ hv)
      · simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hlen htests
    · have hsep_next : (x :: kept).Pairwise (fun x y => η < dist x y) := by
        refine List.pairwise_cons.2 ⟨fun y hy => lt_of_not_ge ?_, hsep⟩
        intro h
        exact han (List.any_eq_true.2 ⟨y, hy, (hnear _ _).2 h⟩)
      have hin : ∀ y ∈ x :: kept, y ∈ Q := by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact hkept y hy
      obtain ⟨hsub, hsep', hcover, htests⟩ := ih (x :: kept) htail hin hsep_next
      simp only [prune, han, if_false]
      have hmem (v : X) : v ∈ (x :: kept) ++ xs ↔ v ∈ kept ++ (x :: xs) := by
        simp only [List.mem_append, List.mem_cons]
        tauto
      refine ⟨fun v hv => (hmem v).1 (hsub v hv), hsep',
        fun v hv => hcover v ((hmem v).2 hv), ?_⟩
      simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hlen htests

/-- The grid includes both endpoints and has spacing 1/J. -/
noncomputable def gridPoint {J : ℕ} (hJ : 0 < J) (i : Fin (J + 1)) : I :=
  ⟨(i : ℝ) / (J : ℝ), by
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    exact_mod_cast Nat.le_of_lt_succ i.isLt⟩

private theorem grid_round_down {J : ℕ} (hJ : 0 < J) (t : I) :
    ∃ i : Fin (J + 1), (gridPoint hJ i : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) - (gridPoint hJ i : ℝ) ≤ 1 / (J : ℝ) := by
  let a := (t : ℝ) * (J : ℝ)
  have ha : 0 ≤ a := mul_nonneg t.2.1 (Nat.cast_nonneg _)
  have hle := Nat.floor_le ha
  have hlt := Nat.lt_floor_add_one a
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have haJ : a ≤ (J : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 hJr.le
  have hi : ⌊a⌋₊ < J + 1 := Nat.lt_succ_of_le (by exact_mod_cast hle.trans haJ)
  refine ⟨⟨⌊a⌋₊, hi⟩, (div_le_iff₀ hJr).2 hle, ?_⟩
  change (t : ℝ) - (⌊a⌋₊ : ℝ) / (J : ℝ) ≤ 1 / (J : ℝ)
  apply (le_div_iff₀ hJr).2
  rw [sub_mul, div_mul_cancel₀ _ hJr.ne']
  change a - (⌊a⌋₊ : ℝ) ≤ 1
  linarith only [hlt]

/-- Each candidate has a certificate consisting of two retained parents
and a grid index. A repeated candidate is still charged as a join. -/
noncomputable def candidates (g : Interpolation X) {J : ℕ} (hJ : 0 < J) (A : List X) :
    List X :=
  A.flatMap (fun x => A.flatMap (fun y =>
    (List.finRange (J + 1)).map (fun i => g.interp x y (gridPoint hJ i))))

theorem mem_candidates {g : Interpolation X} {J : ℕ} {hJ : 0 < J} {A : List X} {z : X} :
    z ∈ candidates g hJ A ↔
      ∃ x ∈ A, ∃ y ∈ A, ∃ i, g.interp x y (gridPoint hJ i) = z := by
  simp [candidates, List.mem_flatMap, List.mem_map]

theorem length_candidates (g : Interpolation X) {J : ℕ} (hJ : 0 < J) (A : List X) :
    (candidates g hJ A).length = A.length ^ 2 * (J + 1) := by
  simp [candidates, List.length_flatMap, Nat.pow_two, Nat.mul_assoc]

/-- Evaluate all grid joins at each level and prune them. The two counts
are join calls and an upper bound on the number of distance tests. -/
noncomputable def approximate (g : Interpolation X) (near : X → X → Bool)
    {J : ℕ} (hJ : 0 < J) (S : List X) : ℕ → List X × ℕ × ℕ
  | 0 => (S, 0, 0)
  | m + 1 =>
    let A := approximate g near hJ S m
    let C := candidates g hJ A.1
    let R := prune near [] C
    (R.1, A.2.1 + C.length, A.2.2 + R.2)

/-- A retained point at a successor level has two parents from the
previous retained list and the grid index of its generating query. -/
theorem retained_point_has_parents {g : Interpolation X} {J : ℕ} {hJ : 0 < J}
    {near : X → X → Bool} {S : List X} {m : ℕ} {z : X}
    (hz : z ∈ (approximate g near hJ S (m+1)).1) :
    ∃ x ∈ (approximate g near hJ S m).1, ∃ y ∈ (approximate g near hJ S m).1,
      ∃ i, g.interp x y (gridPoint hJ i) = z := by
  apply mem_candidates.mp
  have h := mem_of_mem_prune near (candidates g hJ (approximate g near hJ S m).1) []
    (by simpa only [approximate] using hz)
  simpa only [List.nil_append] using h

private theorem subsegment_distance (g : Interpolation X) (hs : EndpointSpeed g)
    (x y : X) (s t : I) (hst : s ≤ t) :
    dist (g.interp x y s) (g.interp x y t) = ((t : ℝ) - (s : ℝ)) * dist x y := by
  by_cases hs₁ : (s : ℝ) = 1
  · have he : t = s := Subtype.ext (by linarith only [t.2.2, hs₁,
      (show (s : ℝ) ≤ (t : ℝ) from hst)])
    subst t
    simp
  have hsn : 0 < 1 - (s : ℝ) := sub_pos.mpr (lt_of_le_of_ne s.2.2 hs₁)
  let u : I := ⟨((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ)), by
    refine ⟨div_nonneg (sub_nonneg.mpr hst) hsn.le, (div_le_one hsn).2 ?_⟩
    linarith only [t.2.2]⟩
  have hsub := g.subsegment x y s.2 (show (1 : ℝ) ∈ Icc 0 1 by simp) s.2.2 u.2
  rw [g.right] at hsub
  have he : (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * 1 = (t : ℝ) := by
    dsimp [u]
    field_simp
    ring
  rw [he] at hsub
  have hu := (hs (g.interp x y s) y u).1
  change dist (g.point (g.point x y s) y u) (g.interp x y s) =
    (u : ℝ) * dist (g.interp x y s) y at hu
  rw [hsub, (hs x y s).2] at hu
  change dist (g.interp x y t) (g.interp x y s) = _ at hu
  rw [dist_comm (g.interp x y s), hu]
  dsimp [u]
  rw [← mul_assoc, div_mul_cancel₀ _ hsn.ne']

/-- Each level adds at most two mesh widths of error. The bounds count
every generated candidate and allow every greedy test to scan the whole retained list. -/
theorem approximation_spec {g : Interpolation X} {K D η : ℝ} {J P : ℕ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g)
    (hη : 0 ≤ η) (hJ : 0 < J) (hmesh : D / (J : ℝ) ≤ η)
    (near : X → X → Bool) (hnear : ∀ x y, near x y = true ↔ dist x y ≤ η)
    (S : List X) (hdiam : ∀ x ∈ hull g.interp {z | z ∈ S},
      ∀ y ∈ hull g.interp {z | z ∈ S}, dist x y ≤ D)
    (hpack : PackingBound (hull g.interp {z | z ∈ S}) η P) (m : ℕ) :
    let A := approximate g near hJ S m
    let H := stage g.interp {z | z ∈ S} m
    (∀ x ∈ A.1, x ∈ H) ∧
    (∀ z ∈ H, ∃ x ∈ A.1, dist z x ≤ 2 * (m : ℝ) * η) ∧
    A.1.length ≤ S.length + P ∧
    A.2.1 ≤ m * ((S.length + P) ^ 2 * (J + 1)) ∧
    A.2.2 ≤ m * ((S.length + P) ^ 2 * (J + 1)) * P := by
  induction m with
  | zero =>
    refine ⟨fun x hx => hx, fun z hz => ⟨z, hz, by simp⟩, ?_, by simp [approximate], by simp [approximate]⟩
    exact Nat.le_add_right _ _
  | succ m ih =>
    let A := approximate g near hJ S m
    let C := candidates g hJ A.1
    let B := prune near [] C
    obtain ⟨hA, hcover, hlen, hjoins, htests⟩ := ih
    change ∀ x ∈ A.1, x ∈ stage g.interp {z | z ∈ S} m at hA
    change ∀ z ∈ stage g.interp {z | z ∈ S} m, ∃ x ∈ A.1, _ at hcover
    have hC : ∀ z ∈ C, z ∈ stage g.interp {z | z ∈ S} (m + 1) := by
      intro z hz
      obtain ⟨x, hx, y, hy, i, rfl⟩ := mem_candidates.1 hz
      exact Or.inr ⟨x, hA x hx, y, hA y hy, gridPoint hJ i, rfl⟩
    have hCH : ∀ z ∈ C, z ∈ hull g.interp {z | z ∈ S} := fun z hz =>
      mem_iUnion.2 ⟨m + 1, hC z hz⟩
    obtain ⟨hsub, hsep, hgreedy, hgreedyTests⟩ :=
      prune_spec hη hnear hpack C [] hCH (by simp) (by simp)
    simp only [List.nil_append] at hsub hgreedy
    have hB : ∀ x ∈ B.1, x ∈ stage g.interp {z | z ∈ S} (m + 1) :=
      fun x hx => hC x (hsub x hx)
    have hBlen : B.1.length ≤ P := hpack _ (fun x hx => hCH x (hsub x hx)) hsep
    have hcount : C.length ≤ (S.length + P) ^ 2 * (J + 1) := by
      dsimp only [C]
      rw [length_candidates]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlen _)
    change (∀ x ∈ B.1, x ∈ stage g.interp {z | z ∈ S} (m + 1)) ∧ _ ∧
      B.1.length ≤ _ ∧ A.2.1 + C.length ≤ _ ∧ A.2.2 + B.2 ≤ _
    refine ⟨hB, ?_, hBlen.trans (Nat.le_add_left _ _), ?_, ?_⟩
    · intro z hz
      have hrep : ∃ x ∈ stage g.interp {z | z ∈ S} m,
          ∃ y ∈ stage g.interp {z | z ∈ S} m, ∃ t : I, g.interp x y t = z := by
        rcases hz with hz | hz
        · exact ⟨z, hz, z, hz, 0, g.left z z⟩
        · exact hz
      obtain ⟨x, hx, y, hy, t, rfl⟩ := hrep
      obtain ⟨x', hx', hxerr⟩ := hcover x hx
      obtain ⟨y', hy', hyerr⟩ := hcover y hy
      obtain ⟨i, hi, hierr⟩ := grid_round_down hJ t
      let z' := g.interp x' y' (gridPoint hJ i)
      have hz'C : z' ∈ C := mem_candidates.2 ⟨x', hx', y', hy', i, rfl⟩
      obtain ⟨w, hw, herr⟩ := hgreedy z' hz'C
      have hpair := paired_dist_le hc hs x y x' y' t
      have h₁ := mul_le_mul_of_nonneg_left hxerr (sub_nonneg.mpr t.2.2)
      have h₂ := mul_le_mul_of_nonneg_left hyerr t.2.1
      have hpert : dist (g.interp x y t) (g.interp x' y' t) ≤ 2 * (m : ℝ) * η :=
        hpair.trans (by linarith only [h₁, h₂])
      have hlen' := hdiam x' (mem_iUnion.2 ⟨m, hA x' hx'⟩) y' (mem_iUnion.2 ⟨m, hA y' hy'⟩)
      have hgrid : dist (g.interp x' y' t) z' ≤ η := by
        dsimp only [z']
        rw [dist_comm, subsegment_distance g hs x' y' _ _ hi]
        refine (mul_le_mul hierr hlen' dist_nonneg (by positivity)).trans ?_
        simpa only [one_div, mul_comm, div_eq_mul_inv, mul_one] using hmesh
      have ht₁ := dist_triangle (g.interp x y t) (g.interp x' y' t) z'
      have ht₂ := dist_triangle (g.interp x y t) z' w
      refine ⟨w, hw, ?_⟩
      push_cast
      linarith only [hpert, hgrid, herr, ht₁, ht₂]
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hjoins hcount
    · rw [Nat.succ_mul, Nat.add_mul]
      exact Nat.add_le_add htests (hgreedyTests.trans (Nat.mul_le_mul_right _ hcount))

universe u

/-- The counted algorithm for any constant satisfying the depth estimate. -/
theorem logFree_oracle_approximation_of_depth {C κ : ℝ}
    (hdepth : ∀ {Y : Type u} [MetricSpace Y] {g : Interpolation Y} {S : Set Y} {K : ℝ},
      0 ≤ K → SquareComparison g K → EndpointSpeed g → IsCompact S →
      K * (Metric.diam S) ^ 2 ≤ κ → ∀ m : ℕ,
        hausdorffDist (stage g.interp S m) (closure (hull g.interp S)) ≤
          min (Metric.diam S) (C * Metric.diam S / Real.sqrt ((m : ℝ) + 1))) :
    ∀ {Y : Type u} [MetricSpace Y] {g : Interpolation Y} {K : ℝ},
      0 ≤ K → SquareComparison g K → EndpointSpeed g →
      ∀ (S : List Y) (ε : ℝ),
        let G : Set Y := {z | z ∈ S}
        let D := Metric.diam G
        K * D ^ 2 ≤ κ → 0 < ε → ε < D →
        let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
        let η := ε / (4 * (m : ℝ))
        let J := ⌈D / η⌉₊
        ∃ hJ : 0 < J, ∀ (near : Y → Y → Bool),
          (∀ x y, near x y = true ↔ dist x y ≤ η) →
          ∀ P : ℕ, PackingBound (hull g.interp G) η P →
            let A := approximate g near hJ S m
            hausdorffDist {z | z ∈ A.1} (closure (hull g.interp G)) ≤ ε ∧
              A.2.1 ≤ m * ((S.length + P) ^ 2 * (J + 1)) ∧
              A.2.2 ≤ m * ((S.length + P) ^ 2 * (J + 1)) * P := by
  intro Y _ g K hK hc hs S ε
  dsimp only
  intro hcurv hε hεD
  let G : Set Y := {z | z ∈ S}
  let D := Metric.diam G
  let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
  let η := ε / (4 * (m : ℝ))
  let J := ⌈D / η⌉₊
  have hD : 0 < D := hε.trans hεD
  have hm : 0 < (m : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.succ_pos _)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hceil : D / η ≤ (J : ℝ) := Nat.le_ceil _
  have hJr : 0 < (J : ℝ) := (div_pos hD hη).trans_le hceil
  have hJ : 0 < J := Nat.cast_pos.mp hJr
  refine ⟨hJ, ?_⟩
  intro near hnear P hpack
  let Q := closure (hull g.interp G)
  let H := stage g.interp G m
  let A := approximate g near hJ S m
  have hG : G.Finite := List.finite_toSet S
  have hGne : G.Nonempty := by
    by_contra! h
    have hzero : D = 0 := by simp [D, h]
    linarith only [hD, hzero]
  have hQdiam : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ D :=
    closure_hull_dist_le (fun _ hx _ hy => dist_le_diam_of_mem hG.isBounded hx hy)
  have hQbounded : Bornology.IsBounded Q := isBounded_iff.2 ⟨D, hQdiam⟩
  have hHQ : H ⊆ Q := fun _ hx => subset_closure (mem_iUnion.2 ⟨m, hx⟩)
  have hHne : H.Nonempty := hGne.mono (stage_mono _ _ (Nat.zero_le _))
  have hfin : hausdorffEdist H Q ≠ ⊤ :=
    hausdorffEdist_ne_top_of_nonempty_of_bounded hHne (hHne.mono hHQ)
      (hQbounded.subset hHQ) hQbounded
  have hmesh : D / (J : ℝ) ≤ η := by
    apply (div_le_iff₀ hJr).2
    rw [mul_comm]
    exact (div_le_iff₀ hη).1 hceil
  obtain ⟨hA, hcover, _, hjoins, htests⟩ := approximation_spec
    hc hs hη.le hJ hmesh near hnear S
    (fun _ hx _ hy => hQdiam _ (subset_closure hx) _ (subset_closure hy)) hpack m
  have hdepth' : hausdorffDist H Q < ε / 2 := by
    apply (hdepth hK hc hs hG.isCompact hcurv m).trans_lt
    apply (min_le_right _ _).trans_lt
    have hpow : (2 * C * D / ε) ^ 2 < (m : ℝ) + 1 := by
      have h := Nat.le_ceil ((2 * C * D / ε) ^ 2)
      dsimp [m]
      push_cast
      linarith only [h]
    have hstrict := Real.lt_sqrt_of_sq_lt hpow
    have hnum := (div_lt_iff₀ hε).1 hstrict
    apply (div_lt_iff₀ (by positivity)).2
    change C * D < _
    linarith only [hnum]
  have herr : 2 * (m : ℝ) * η = ε / 2 := by
    dsimp only [η]
    field_simp
    ring
  refine ⟨?_, hjoins, htests⟩
  change hausdorffDist {z | z ∈ A.1} Q ≤ ε
  refine hausdorffDist_le_of_infDist hε.le ?_ ?_
  · intro x hx
    rw [infDist_zero_of_mem (hHQ (hA x hx))]
    exact hε.le
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := exists_dist_lt_of_hausdorffDist_lt' hz hdepth' hfin
    obtain ⟨w, hw, hyw⟩ := hcover y hy
    have hd := dist_triangle z y w
    rw [herr] at hyw
    rw [dist_comm y z] at hzy
    exact (infDist_le_dist_of_mem (show w ∈ {z | z ∈ A.1} from hw)).trans
      (by linarith only [hd, hzy, hyw])

/-- Pick the depth and grid size from the logarithm-free bound, and count the
oracle calls using any available packing bound for the ordinary hull. -/
theorem logFree_oracle_approximation_of_squareComparison (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Y : Type*} [MetricSpace Y] {g : Interpolation Y} {K : ℝ},
      0 ≤ K → SquareComparison g K → EndpointSpeed g →
      ∀ (S : List Y) (ε : ℝ),
        let G : Set Y := {z | z ∈ S}
        let D := Metric.diam G
        K * D ^ 2 ≤ κ → 0 < ε → ε < D →
        let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
        let η := ε / (4 * (m : ℝ))
        let J := ⌈D / η⌉₊
        ∃ hJ : 0 < J, ∀ (near : Y → Y → Bool),
          (∀ x y, near x y = true ↔ dist x y ≤ η) →
          ∀ P : ℕ, PackingBound (hull g.interp G) η P →
            let A := approximate g near hJ S m
            hausdorffDist {z | z ∈ A.1} (closure (hull g.interp G)) ≤ ε ∧
              A.2.1 ≤ m * ((S.length + P) ^ 2 * (J + 1)) ∧
              A.2.2 ≤ m * ((S.length + P) ^ 2 * (J + 1)) * P := by
  obtain ⟨C, hC, hdepth⟩ := hausdorff_depth_logFree_of_squareComparison κ hκ
  exact ⟨C, hC, logFree_oracle_approximation_of_depth hdepth⟩

theorem logFree_oracle_approximation (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Y : Type*} [MetricSpace Y] {g : Interpolation Y} {K : ℝ},
      0 ≤ K → CatZeroVertexComparison g → CbbVertexComparison g K → EndpointSpeed g →
      ∀ (S : List Y) (ε : ℝ),
        let G : Set Y := {z | z ∈ S}
        let D := Metric.diam G
        K * D ^ 2 ≤ κ → 0 < ε → ε < D →
        let m := ⌈(2 * C * D / ε) ^ 2⌉₊ + 1
        let η := ε / (4 * (m : ℝ))
        let J := ⌈D / η⌉₊
        ∃ hJ : 0 < J, ∀ (near : Y → Y → Bool),
          (∀ x y, near x y = true ↔ dist x y ≤ η) →
          ∀ P : ℕ, PackingBound (hull g.interp G) η P →
            let A := approximate g near hJ S m
            hausdorffDist {z | z ∈ A.1} (closure (hull g.interp G)) ≤ ε ∧
              A.2.1 ≤ m * ((S.length + P) ^ 2 * (J + 1)) ∧
              A.2.2 ≤ m * ((S.length + P) ^ 2 * (J + 1)) * P := by
  obtain ⟨C, hC, h⟩ := logFree_oracle_approximation_of_squareComparison κ hκ
  exact ⟨C, hC, fun hK hcat hcbb hs =>
    h hK (squareComparison_of_triangleComparison hK hcat hcbb) hs⟩

/-- A coordinate map into a box supplies the packing bound by assigning
one point to each occupied grid cell. -/
theorem packingBound_of_coordinates {Q : Set X} {η D L r : ℝ} {n : ℕ}
    (v : X → Fin n → ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hbox : ∀ x ∈ Q, ∀ j, |v x j| ≤ D)
    (hmetric : ∀ x ∈ Q, ∀ y ∈ Q,
      dist x y ≤ L * ∑ j, |v x j - v y j|)
    (hmesh : L * ((n : ℝ) * r) ≤ η) :
    PackingBound Q η ((⌈2 * D / r⌉₊ + 1) ^ n) := by
  intro A hA hsep
  let N := ⌈2 * D / r⌉₊
  let f (i : Fin A.length) (j : Fin n) := (v (A.get i) j + D) / r
  have hf₀ (i j) : 0 ≤ f i j := by
    apply div_nonneg _ hr.le
    have h := (abs_le.mp (hbox _ (hA _ (List.get_mem A i)) j)).1
    linarith only [h]
  have hfN (i j) : ⌊f i j⌋₊ < N + 1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.cast_le (α := ℝ)).mp
    apply (Nat.floor_le (hf₀ i j)).trans
    have hv := (abs_le.mp (hbox _ (hA _ (List.get_mem A i)) j)).2
    have h := (div_le_div_iff_of_pos_right hr).2 (show v (A.get i) j + D ≤ 2 * D by
      linarith only [hv])
    exact h.trans (Nat.le_ceil _)
  let cell (i : Fin A.length) (j : Fin n) : Fin (N + 1) := ⟨⌊f i j⌋₊, hfN i j⟩
  have hclose {i k : Fin A.length} (he : cell i = cell k) : dist (A.get i) (A.get k) ≤ η := by
    have hrange (j : Fin n) : |v (A.get i) j - v (A.get k) j| ≤ r := by
      have hfloor : ⌊f i j⌋₊ = ⌊f k j⌋₊ := congrArg Fin.val (congrFun he j)
      have hi₁ := Nat.floor_le (hf₀ i j)
      have hi₂ := Nat.lt_floor_add_one (f i j)
      have hk₁ := Nat.floor_le (hf₀ k j)
      have hk₂ := Nat.lt_floor_add_one (f k j)
      rw [hfloor] at hi₁ hi₂
      have hf : f i j - f k j = (v (A.get i) j - v (A.get k) j) / r := by
        dsimp only [f]
        rw [← sub_div]
        congr 1
        ring
      have hlo : -1 ≤ f i j - f k j := by linarith only [hi₁, hk₂]
      have hhi : f i j - f k j ≤ 1 := by linarith only [hi₂, hk₁]
      rw [hf, neg_le_iff_add_nonneg] at hlo
      rw [hf] at hhi
      have h₁ := (div_le_iff₀ hr).1 hhi
      have h₂ := mul_le_mul_of_nonneg_right hlo hr.le
      rw [zero_mul, add_mul, div_mul_cancel₀ _ hr.ne'] at h₂
      exact abs_le.2 ⟨by linarith only [h₂], by simpa only [one_mul] using h₁⟩
    calc
      _ ≤ L * ∑ j, |v (A.get i) j - v (A.get k) j| :=
        hmetric _ (hA _ (List.get_mem A i)) _ (hA _ (List.get_mem A k))
      _ ≤ L * ((n : ℝ) * r) := by
        apply mul_le_mul_of_nonneg_left _ hL
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hrange j) :
            (∑ j, |v (A.get i) j - v (A.get k) j|) ≤ ∑ _j : Fin n, r)
      _ ≤ η := hmesh
  have hinj : Function.Injective cell := by
    intro i k he
    rcases lt_trichotomy i k with hik | rfl | hki
    · exact False.elim ((not_lt_of_ge (hclose he)) (List.pairwise_iff_get.1 hsep _ _ hik))
    · rfl
    · exact False.elim ((not_lt_of_ge (hclose he.symm)) (List.pairwise_iff_get.1 hsep _ _ hki))
  simpa [N, Fintype.card_fun] using Fintype.card_le_of_injective cell hinj

/-- A direct packing budget with polynomial dependence on the inverse mesh. -/
theorem packingBound_at_mesh {Q : Set X} {η D L : ℝ} {n : ℕ}
    (v : X → Fin n → ℝ) (hη : 0 < η) (hL : 0 < L)
    (hbox : ∀ x ∈ Q, ∀ j, |v x j| ≤ D)
    (hmetric : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ L * ∑ j, |v x j - v y j|) :
    PackingBound Q η ((⌈2 * D * (L * ((n : ℝ) + 1)) / η⌉₊ + 1) ^ n) := by
  let r := η / (L * ((n : ℝ) + 1))
  have hden : 0 < L * ((n : ℝ) + 1) := by positivity
  have hr : 0 < r := div_pos hη hden
  have hmesh : L * ((n : ℝ) * r) ≤ η := by
    have h := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) hr.le
    apply (mul_le_mul_of_nonneg_left h hL.le).trans
    rw [← mul_assoc]
    exact (mul_div_cancel₀ η hden.ne').le
  have h := packingBound_of_coordinates v hr hL.le hbox hmetric hmesh
  simpa only [r, div_div_eq_mul_div] using h

-- Equality at the mesh is discarded, and a repeated candidate is charged.
example : prune (fun x y : ℕ => decide (max x y - min x y ≤ 1)) [] [0, 1, 3, 3] =
    ([3, 0], 4) := by decide

end KKM.InterpolationTreeClipping.Oracle

#print axioms KKM.InterpolationTreeClipping.Oracle.approximation_spec
#print axioms KKM.InterpolationTreeClipping.Oracle.logFree_oracle_approximation
#print axioms KKM.InterpolationTreeClipping.Oracle.packingBound_of_coordinates
#print axioms KKM.InterpolationTreeClipping.Oracle.packingBound_at_mesh
