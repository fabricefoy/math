import BowditchNormalAtlas

/-! Visual hull containment using only radial convergence and thin finite triangles. -/

open Set Metric Filter
open MeasureTheory
open scoped Topology unitInterval ENNReal

namespace KKM.BowditchVisual

open HullStageDescent InterpolationTreeClipping
open BowditchLimit

variable {X : Type*} [MetricSpace X]

def RayFrom (o : X) (α : ℝ → X) : Prop :=
  α 0 = o ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (α s) (α t) = |s - t|

def SameEnd (α β : ℝ → X) : Prop :=
  ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → dist (α t) (β t) ≤ M

def segment (g : Interpolation X) (a b : X) : Set X := range (g.interp a b)

def ConstantSpeed (g : Interpolation X) : Prop :=
  ∀ (a b : X) (s t : I), dist (g.interp a b s) (g.interp a b t) =
    |(s : ℝ) - (t : ℝ)| * dist a b

variable {g : Interpolation X} (hs : ConstantSpeed g) (hc : LowerSquareComparison g)

private theorem zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
private theorem one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

include hs in
theorem endpointSpeed : EndpointSpeed g := by
  intro a b t
  have h₀ := hs a b t 0
  have h₁ := hs a b t 1
  have hL : g.interp a b 0 = a := g.left a b
  have hR : g.interp a b 1 = b := g.right a b
  rw [hL] at h₀
  rw [hR] at h₁
  constructor
  · change dist (g.interp a b t) a = |(t : ℝ) - 0| * dist a b at h₀
    simpa only [sub_zero, abs_of_nonneg t.2.1] using h₀
  · change dist (g.interp a b t) b = |(t : ℝ) - 1| * dist a b at h₁
    simpa only [abs_of_nonpos (sub_nonpos.mpr t.2.2), neg_sub] using h₁

include hc in
theorem interp_eq_of_distances {a b x : X} {t : I}
    (ha : dist x a = (t : ℝ) * dist a b) (hb : dist x b = (1 - (t : ℝ)) * dist a b) :
    g.interp a b t = x := by
  have h := hc x a b t
  unfold splitCost at h
  rw [dist_comm a x, dist_comm b x, ha, hb] at h
  exact dist_eq_zero.mp (le_antisymm (by nlinarith only [h]) dist_nonneg)

private noncomputable def step (g : Interpolation X) (a b : X) (t : ℝ) : X :=
  g.point a b (t / dist a b)

private theorem fraction_mem {t L : ℝ} (ht : 0 ≤ t) (hL : t ≤ L) :
    t / L ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le (ht.trans hL) with h | h
  · simp [← h, zero_le_one]
  · exact ⟨div_nonneg ht h.le, (div_le_one h).mpr hL⟩

private theorem step_mem {a b : X} {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ dist a b) :
    step g a b t ∈ segment g a b := ⟨⟨_, fraction_mem ht hb⟩, rfl⟩

include hs in
private theorem step_dist {a b : X} (h : 0 < dist a b) {s t : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ dist a b) (ht₀ : 0 ≤ t) (ht₁ : t ≤ dist a b) :
    dist (step g a b s) (step g a b t) = |s - t| := by
  have hd := hs a b ⟨_, fraction_mem hs₀ hs₁⟩ ⟨_, fraction_mem ht₀ ht₁⟩
  change dist (step g a b s) (step g a b t) =
    |s / dist a b - t / dist a b| * dist a b at hd
  rwa [← sub_div, abs_div, abs_of_pos h, div_mul_cancel₀ _ h.ne'] at hd

include hs in
private theorem step_ends {a b : X} (h : 0 < dist a b) {t : ℝ}
    (ht : 0 ≤ t) (hb : t ≤ dist a b) :
    dist (step g a b t) a = t ∧ dist (step g a b t) b = dist a b - t := by
  have hd := endpointSpeed hs a b ⟨_, fraction_mem ht hb⟩
  change dist (step g a b t) a = t / dist a b * dist a b ∧
    dist (step g a b t) b = (1 - t / dist a b) * dist a b at hd
  rwa [sub_mul, one_mul, div_mul_cancel₀ _ h.ne'] at hd

include hc in
private theorem step_ray {o : X} {α : ℝ → X} (hα : RayFrom o α) {s t : ℝ}
    (hs₀ : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) : step g o (α t) s = α s := by
  have hor (u : ℝ) (hu : 0 ≤ u) : dist o (α u) = u := by
    rw [← hα.1, hα.2 0 u le_rfl hu, zero_sub, abs_neg, abs_of_nonneg hu]
  have hD : dist o (α t) = t := hor t ht.le
  have hi : s / dist o (α t) ∈ Icc (0 : ℝ) 1 := fraction_mem hs₀ (hD.symm ▸ hst)
  apply interp_eq_of_distances hc (t := ⟨_, hi⟩)
  · change dist (α s) o = s / dist o (α t) * dist o (α t)
    rw [hD, div_mul_cancel₀ _ ht.ne', dist_comm, hor s hs₀]
  · change dist (α s) (α t) = (1 - s / dist o (α t)) * dist o (α t)
    rw [hα.2 s t hs₀ ht.le, hD, sub_mul, one_mul, div_mul_cancel₀ _ ht.ne',
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]

include hs in
private theorem step_initial {p x : X} (h : 0 < dist p x)
    {s t : ℝ} (ht : 0 < t) (htx : t ≤ dist p x) (hs₀ : 0 ≤ s) (hst : s ≤ t) :
    step g p (step g p x t) s = step g p x s := by
  have hd := (step_ends hs h ht.le htx).1
  rw [dist_comm] at hd
  change g.point p (g.point p x (t / dist p x)) (s / dist p (step g p x t)) =
    g.point p x (s / dist p x)
  rw [hd]
  have he := g.subsegment p x zero_mem (fraction_mem ht.le htx)
    (div_nonneg ht.le h.le) (fraction_mem hs₀ hst)
  rw [g.left, mul_zero, zero_add] at he
  rw [he]
  congr 1
  field_simp

include hs hc in
/-- When the lengths differ, using the same distance from the initial points
costs an additional term proportional to that distance divided by the first length. -/
private theorem step_compare {a b c d : X} (h₁ : 0 < dist a b) (h₂ : 0 < dist c d)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ dist a b) (ht₂ : t ≤ dist c d) :
    dist (step g a b t) (step g c d t) ≤
      dist a c + 2 * (t / dist a b) * (dist a c + dist b d) := by
  let s := t / dist a b
  let u := t / dist c d
  let w := g.interp c d ⟨s, fraction_mem ht ht₁⟩
  have hs₀ : 0 ≤ s := div_nonneg ht h₁.le
  have hs₁ : s ≤ 1 := (fraction_mem ht ht₁).2
  have he := paired_dist_le_of_lower hc (endpointSpeed hs) a b c d ⟨s, fraction_mem ht ht₁⟩
  change dist (step g a b t) w ≤ (1 - s) * dist a c + s * dist b d at he
  have hw := hs c d ⟨s, fraction_mem ht ht₁⟩ ⟨u, fraction_mem ht ht₂⟩
  change dist w (step g c d t) = |s - u| * dist c d at hw
  have heq : (s - u) * dist c d = s * (dist c d - dist a b) := by
    rw [sub_mul, show u * dist c d = t from div_mul_cancel₀ _ h₂.ne', mul_sub,
      show s * dist a b = t from div_mul_cancel₀ _ h₁.ne']
  rw [← abs_of_pos h₂, ← abs_mul, heq, abs_mul, abs_of_nonneg hs₀] at hw
  have hab : |dist c d - dist a b| ≤ dist a c + dist b d := by
    rw [abs_le]
    constructor
    · linarith [dist_triangle a c b, dist_triangle c d b, dist_comm d b]
    · linarith [dist_triangle c a d, dist_triangle a b d, dist_comm c a]
  have hmul := mul_le_mul_of_nonneg_left hab hs₀
  have hnon := mul_nonneg hs₀ (dist_nonneg (x := a) (y := c))
  calc
    _ ≤ dist (step g a b t) w + dist w (step g c d t) := dist_triangle _ _ _
    _ ≤ _ := by nlinarith only [he, hw, hmul, hnon]

private theorem ray_dist_origin {o : X} {α : ℝ → X} (hα : RayFrom o α)
    {t : ℝ} (ht : 0 ≤ t) : dist o (α t) = t := by
  rw [← hα.1, hα.2 0 t le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]

include hs hc in
private theorem ray_separation {o : X} {α β : ℝ → X} (ha : RayFrom o α) (hb : RayFrom o β)
    (hne : ∃ t : ℝ, 0 ≤ t ∧ α t ≠ β t) (D : ℝ) :
    ∃ R : ℝ, 0 < R ∧ D < dist (α R) (β R) := by
  obtain ⟨t, ht, hne'⟩ := hne
  have ht' : 0 < t := lt_of_le_of_ne ht (by
    intro he
    subst t
    exact hne' (ha.1.trans hb.1.symm))
  have hd := dist_pos.mpr hne'
  let R := max (t + 1) (t * (D + 1) / dist (α t) (β t))
  have htR : t ≤ R := le_of_lt ((lt_add_one _).trans_le (le_max_left _ _))
  have hR := ht'.trans_le htR
  let u : I := ⟨t / R, fraction_mem ht htR⟩
  have h := paired_dist_le_of_lower hc (endpointSpeed hs) o (α R) o (β R) u
  have hα : g.interp o (α R) u = α t := by
    have he := step_ray hc ha ht htR hR
    simpa only [step, ray_dist_origin ha hR.le, Interpolation.interp, u] using he
  have hβ : g.interp o (β R) u = β t := by
    have he := step_ray hc hb ht htR hR
    simpa only [step, ray_dist_origin hb hR.le, Interpolation.interp, u] using he
  rw [hα, hβ, dist_self, mul_zero, zero_add] at h
  change dist (α t) (β t) ≤ t / R * dist (α R) (β R) at h
  have hlo : t * (D + 1) ≤ R * dist (α t) (β t) :=
    (div_le_iff₀ hd).mp (le_max_right _ _)
  have hhi := mul_le_mul_of_nonneg_right h hR.le
  rw [mul_right_comm, div_mul_cancel₀ _ hR.ne'] at hhi
  exact ⟨R, hR, by nlinarith only [hlo, hhi, ht']⟩

include hs hc in
/-- At a finite base point the ray to a specified end is unique. -/
theorem ray_eq_of_sameEnd {p : X} {a b ξ : ℝ → X}
    (ha : RayFrom p a) (hb : RayFrom p b) (hξa : SameEnd a ξ) (hξb : SameEnd b ξ)
    {t : ℝ} (ht : 0 ≤ t) : a t = b t := by
  by_contra hne
  obtain ⟨A, hA⟩ := hξa
  obtain ⟨B, hB⟩ := hξb
  obtain ⟨R, hR, hd⟩ := ray_separation hs hc ha hb ⟨t, ht, hne⟩ (A + B)
  have h := (dist_triangle (a R) (ξ R) (b R)).trans
    (add_le_add (hA R hR.le) ((dist_comm _ _).trans_le (hB R hR.le)))
  exact (not_lt_of_ge h) hd

private theorem distance_from_ray_tendsto {p o : X} {α : ℝ → X}
    (hα : RayFrom o α) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => dist p (α (T n))) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro R
  filter_upwards [hT.eventually (eventually_ge_atTop (max 0 (R + dist o p)))] with n hn
  have hT₀ := (le_max_left _ _).trans hn
  linarith only [dist_triangle o p (α (T n)), ray_dist_origin hα hT₀, (le_max_right _ _).trans hn]

include hs hc in
private theorem step_along_ray_compare {p o : X} {α : ℝ → X} (hα : RayFrom o α)
    {t U V : ℝ} (ht : 0 ≤ t) (hU : dist o p + t < U) (hUV : U ≤ V) :
    dist (step g p (α U) t) (step g p (α V) t) ≤
      2 * (t / dist p (α U)) * dist o p := by
  have hu : 0 < U := by linarith [dist_nonneg (x := o) (y := p)]
  have hv := hu.trans_le hUV
  have ha : U ≤ dist o p + dist p (α U) :=
    (ray_dist_origin hα hu.le).symm.trans_le (dist_triangle _ _ _)
  have hb : V ≤ dist o p + dist p (α V) :=
    (ray_dist_origin hα hv.le).symm.trans_le (dist_triangle _ _ _)
  have hA : t < dist p (α U) := by linarith
  have hB : t < dist p (α V) := by linarith
  let u : I := ⟨U / V, fraction_mem hu.le hUV⟩
  let z := g.interp p (α V) u
  have hz : z = step g p (α V) ((u : ℝ) * dist p (α V)) := by
    change g.point p (α V) (u : ℝ) = g.point p (α V) ((u : ℝ) * dist p (α V) / dist p (α V))
    rw [mul_div_cancel_right₀ _ (ht.trans_lt hB).ne']
  let d' := (u : ℝ) * dist p (α V)
  have hdle : d' ≤ dist p (α V) := by
    exact mul_le_of_le_one_left dist_nonneg u.2.2
  have hlow : U - dist o p ≤ d' := by
    have hmul := mul_le_mul_of_nonneg_left hb u.2.1
    have huV : (u : ℝ) * V = U := div_mul_cancel₀ _ hv.ne'
    have hum := mul_le_of_le_one_left (show 0 ≤ dist o p from dist_nonneg) u.2.2
    rw [huV, mul_add] at hmul
    dsimp [d']
    linarith only [hmul, hum]
  have htd : t < d' := by linarith
  have hpz : dist p z = d' := by rw [dist_comm]; exact (endpointSpeed hs p (α V) u).1
  have hbase : g.interp o (α V) u = α U := by
    have hstep := step_ray hc hα hu.le hUV hv
    simpa only [step, Interpolation.interp, ray_dist_origin hα hv.le, u] using hstep
  have hnear : dist (α U) z ≤ dist o p := by
    have h := paired_dist_le_of_lower hc (endpointSpeed hs) o (α V) p (α V) u
    rw [hbase, dist_self, mul_zero, add_zero] at h
    exact h.trans (mul_le_of_le_one_left dist_nonneg (by linarith [u.2.1]))
  have hcmp := step_compare hs hc (a := p) (b := α U) (c := p) (d := z)
    (ht.trans_lt hA) (by rw [hpz]; exact ht.trans_lt htd) ht hA.le (by rw [hpz]; exact htd.le)
  rw [dist_self, zero_add, zero_add, hz, step_initial hs (ht.trans_lt hB)
    (ht.trans_lt htd) hdle ht htd.le] at hcmp
  rw [hz] at hnear
  exact hcmp.trans (mul_le_mul_of_nonneg_left hnear (by positivity))

include hs hc in
/-- Unit-speed samples toward a point escaping along a ray converge from any
fixed base. The comparison of two truncations has error proportional to
the reciprocal of the shorter chord length. -/
theorem ray_limit [CompleteSpace X] {p o : X} {α : ℝ → X} (hα : RayFrom o α)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    ∃ β, RayFrom p β ∧ SameEnd β α ∧ ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n => step g p (α (T n)) t) atTop (𝓝 (β t)) := by
  have hL := distance_from_ray_tendsto (p := p) hα hT
  have hex (t : ℝ) (ht : 0 ≤ t) :
      ∃ x, Tendsto (fun n => step g p (α (T n)) t) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let B := 2 * t * dist o p
    have hB : 0 ≤ B := by positivity
    have he : ∀ᶠ n in atTop, dist o p + t < T n ∧ B / ε < dist p (α (T n)) :=
      (hT.eventually (eventually_gt_atTop _)).and (hL.eventually (eventually_gt_atTop _))
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    refine ⟨N, fun n hn m hm => ?_⟩
    have aux (i j : ℕ) (hi : N ≤ i) (hh : T i ≤ T j) :
        dist (step g p (α (T i)) t) (step g p (α (T j)) t) < ε := by
      have he₁ := step_along_ray_compare hs hc hα ht (hN i hi).1 hh
      have hpos : 0 < dist p (α (T i)) := (div_nonneg hB hε.le).trans_lt (hN i hi).2
      apply he₁.trans_lt
      have hineq := (div_lt_iff₀ hε).mp (hN i hi).2
      rw [show 2 * (t / dist p (α (T i))) * dist o p = B / dist p (α (T i)) by
        dsimp [B]; ring]
      exact (div_lt_iff₀ hpos).mpr (by simpa only [mul_comm] using hineq)
    rcases le_total (T n) (T m) with h | h
    · exact aux n m hn h
    · rw [dist_comm]
      exact aux m n hm h
  let β (t : ℝ) := if ht : 0 ≤ t then Classical.choose (hex t ht) else p
  have hβ (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => step g p (α (T n)) t) atTop (𝓝 (β t)) := by
    simpa only [β, dif_pos ht] using Classical.choose_spec (hex t ht)
  refine ⟨β, ⟨?_, ?_⟩, ?_, hβ⟩
  · have heq : (fun n => step g p (α (T n)) 0) = fun _ => p := by
      funext n
      simp [step, g.left]
    have h := hβ 0 le_rfl
    rw [heq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro s t hs₀ ht₀
    have hlim := (hβ s hs₀).dist (hβ t ht₀)
    have he : (fun n => dist (step g p (α (T n)) s) (step g p (α (T n)) t)) =ᶠ[atTop]
        fun _ => |s - t| := by
      filter_upwards [hL.eventually (eventually_gt_atTop (max s t))] with n hn
      exact step_dist hs (hs₀.trans_lt ((le_max_left _ _).trans_lt hn))
        hs₀ ((le_max_left _ _).trans hn.le) ht₀ ((le_max_right _ _).trans hn.le)
    exact tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds
  · refine ⟨3 * dist p o, fun t ht => ?_⟩
    apply le_of_tendsto ((hβ t ht).dist tendsto_const_nhds)
    filter_upwards [hL.eventually (eventually_gt_atTop t),
      hT.eventually (eventually_gt_atTop t)] with n hn htn
    have htn₀ := ht.trans_lt htn
    have hd := ray_dist_origin hα htn₀.le
    have h := step_compare hs hc (ht.trans_lt hn) (hd.symm ▸ htn₀) ht hn.le (hd.symm ▸ htn.le)
    rw [step_ray hc hα ht htn.le htn₀, dist_self, add_zero] at h
    have hh := mul_le_mul_of_nonneg_right ((fraction_mem ht hn.le).2) (dist_nonneg (x := p) (y := o))
    exact h.trans (by linarith only [hh])

include hs hc in
/-- The same ray limit is obtained when initial points converge to its base. -/
private theorem tendsto_step_of_base_tendsto {p o : X} {α β : ℝ → X}
    (hα : RayFrom o α) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {p' : ℕ → X} (hp : Tendsto p' atTop (𝓝 p))
    (hβ : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => step g p (α (T n)) t) atTop (𝓝 (β t)))
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => step g (p' n) (α (T n)) t) atTop (𝓝 (β t)) := by
  have hL := distance_from_ray_tendsto (p := p) hα hT
  have hclose := hp.dist (tendsto_const_nhds (x := p))
  have hL' : ∀ᶠ n in atTop, t < dist (p' n) (α (T n)) := by
    filter_upwards [hL.eventually (eventually_gt_atTop (t + 1)),
      hclose.eventually (Iio_mem_nhds (show dist p p < 1 by simp))] with n hn hd
    linarith [dist_triangle p (p' n) (α (T n)), dist_comm p (p' n)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hL', hL.eventually (eventually_gt_atTop t),
    (Metric.tendsto_nhds.mp (hβ t ht)) (ε / 2) (half_pos hε),
    hclose.eventually (Iio_mem_nhds (show dist p p < ε / 6 by simpa using hε))] with n hn hn' hnear hclose'
  have h := step_compare hs hc (ht.trans_lt hn) (ht.trans_lt hn') ht hn.le hn'.le
  rw [dist_self, add_zero] at h
  have hfrac := mul_le_mul_of_nonneg_right (fraction_mem ht hn.le).2
    (dist_nonneg (x := p' n) (y := p))
  have htri := dist_triangle (step g (p' n) (α (T n)) t) (step g p (α (T n)) t) (β t)
  linarith only [h, hfrac, htri, hnear, hclose']

/-- Only the thinness of finite triangles is used to locate the connecting chords. -/
def ThinTriangles (g : Interpolation X) (δ : ℝ) : Prop :=
  ∀ (o x y z : X), z ∈ segment g o x →
    (∃ w ∈ segment g o y, dist z w ≤ δ) ∨
    (∃ w ∈ segment g x y, dist z w ≤ δ)

include hc in
theorem chord_meets_ball {o : X} {α β : ℝ → X} (ha : RayFrom o α) (hb : RayFrom o β)
    {δ R T : ℝ} (hthin : ThinTriangles g δ) (hR : 0 < R) (hRT : R ≤ T)
    (hsep : 2 * δ < dist (α R) (β R)) :
    ∃ z ∈ segment g (α T) (β T), z ∈ closedBall o (R + δ) := by
  have hT := hR.trans_le hRT
  have hz : α R ∈ segment g o (α T) := by
    rw [← step_ray hc ha hR.le hRT hT]
    exact step_mem hR.le (by rwa [ray_dist_origin ha hT.le])
  rcases hthin o (α T) (β T) (α R) hz with ⟨w, hw, hd⟩ | ⟨w, hw, hd⟩
  · obtain ⟨t, rfl⟩ := hw
    let u : ℝ := (t : ℝ) * T
    have hu : 0 ≤ u := mul_nonneg t.2.1 hT.le
    have huT : u ≤ T := mul_le_of_le_one_left hT.le t.2.2
    have he := step_ray hc hb hu huT hT
    unfold step at he
    rw [ray_dist_origin hb hT.le] at he
    have htu : u / T = (t : ℝ) := mul_div_cancel_right₀ _ hT.ne'
    rw [htu] at he
    change dist (α R) (g.point o (β T) (t : ℝ)) ≤ δ at hd
    rw [he] at hd
    have hrad := dist_dist_dist_le_right o (β u) (α R)
    rw [ray_dist_origin hb hu, ray_dist_origin ha hR.le, Real.dist_eq, dist_comm (β u)] at hrad
    have htri := dist_triangle (α R) (β u) (β R)
    rw [hb.2 u R hu hR.le] at htri
    exact False.elim (by linarith only [hsep, hd, hrad, htri])
  · refine ⟨w, hw, mem_closedBall.mpr ?_⟩
    have htri := dist_triangle w (α R) o
    rw [dist_comm w (α R), dist_comm (α R) o, ray_dist_origin ha hR.le] at htri
    linarith only [htri, hd]

include hs hc in
theorem ray_in_closedConvex [CompleteSpace X] {C : Set X} (hclosed : IsClosed C)
    (hconv : SegmentClosed (segment g) C) {p o : X} (hp : p ∈ C)
    {α : ℝ → X} (hα : RayFrom o α) (hαC : ∀ t : ℝ, 0 ≤ t → α t ∈ C) :
    ∃ β, RayFrom p β ∧ SameEnd β α ∧ ∀ t : ℝ, 0 ≤ t → β t ∈ C := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨β, hb, hba, hβ⟩ := ray_limit hs hc (p := p) hα hT
  refine ⟨β, hb, hba, fun t ht => hclosed.mem_of_tendsto (hβ t ht) ?_⟩
  filter_upwards [(distance_from_ray_tendsto (p := p) hα hT).eventually (eventually_ge_atTop t)]
    with n hn
  exact hconv p hp _ (hαC _ (Nat.cast_nonneg n)) (step_mem ht hn)

include hs in
private theorem cross_dist {a b p : X} (hp : p ∈ segment g a b)
    {s t : ℝ} (hs₀ : 0 ≤ s) (ht₀ : 0 ≤ t) (hs₁ : s < dist p a) (ht₁ : t < dist p b) :
    dist (step g p a s) (step g p b t) = s + t := by
  obtain ⟨u, rfl⟩ := hp
  let p := g.interp a b u
  obtain ⟨ha, hb⟩ := endpointSpeed hs a b u
  have hsum : dist a b = dist p a + dist p b := by change _ = dist (g.interp a b u) a + _; rw [ha, hb]; ring
  have hleft := step_ends hs (hs₀.trans_lt hs₁) hs₀ hs₁.le
  have hright := step_ends hs (ht₀.trans_lt ht₁) ht₀ ht₁.le
  have hupper := dist_triangle (step g p a s) p (step g p b t)
  rw [hleft.1, dist_comm p (step g p b t), hright.1] at hupper
  have ha' := dist_triangle a (step g p a s) b
  have hb' := dist_triangle (step g p a s) (step g p b t) b
  rw [dist_comm a (step g p a s), hleft.2] at ha'
  rw [hright.2] at hb'
  change dist (step g p a s) (step g p b t) = s + t
  linarith only [hupper, ha', hb', hsum]

include hs hc in
/-- The limiting rays from a bounded sequence of chord points concatenate
to a line with the prescribed two ends. -/
theorem line_in_closedConvex [ProperSpace X] {C : Set X} (hclosed : IsClosed C)
    (hconv : SegmentClosed (segment g) C) {o : X} {α β : ℝ → X}
    (ha : RayFrom o α) (hb : RayFrom o β)
    (haC : ∀ t : ℝ, 0 ≤ t → α t ∈ C) (hbC : ∀ t : ℝ, 0 ≤ t → β t ∈ C)
    (hne : ∃ t : ℝ, 0 ≤ t ∧ α t ≠ β t) {δ : ℝ} (hthin : ThinTriangles g δ) :
    ∃ ℓ : ℝ → X, Isometry ℓ ∧ range ℓ ⊆ C ∧ SameEnd (fun t => ℓ (-t)) α ∧ SameEnd ℓ β := by
  obtain ⟨R, hR, hsep⟩ := ray_separation hs hc ha hb hne (2 * δ)
  let T (n : ℕ) := R + n
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_left atTop R tendsto_natCast_atTop_atTop
  have hex (n : ℕ) := chord_meets_ball hc ha hb hthin hR
    (show R ≤ T n from le_add_of_nonneg_right (Nat.cast_nonneg n)) hsep
  choose z hz hzb using hex
  obtain ⟨p, hp, φ, hφ, hlim⟩ :=
    (isCompact_closedBall o (R + δ)).isSeqCompact.subseq_of_frequently_in
      (Frequently.of_forall hzb)
  let U := T ∘ φ
  have hU : Tendsto U atTop atTop := hT.comp hφ.tendsto_atTop
  have hU₀ (n : ℕ) : 0 ≤ U n := add_nonneg hR.le (Nat.cast_nonneg _)
  obtain ⟨a, hpa, haa, haLim⟩ := ray_limit hs hc (p := p) ha hU
  obtain ⟨b, hpb, hbb, hbLim⟩ := ray_limit hs hc (p := p) hb hU
  have haLim' (t : ℝ) (ht : 0 ≤ t) := tendsto_step_of_base_tendsto hs hc ha hU hlim haLim t ht
  have hbLim' (t : ℝ) (ht : 0 ≤ t) := tendsto_step_of_base_tendsto hs hc hb hU hlim hbLim t ht
  have haL := distance_from_ray_tendsto (p := p) ha hU
  have hbL := distance_from_ray_tendsto (p := p) hb hU
  have hclose := hlim.dist (tendsto_const_nhds (x := p))
  have hlong (s t : ℝ) :
      ∀ᶠ n in atTop, s < dist (z (φ n)) (α (U n)) ∧ t < dist (z (φ n)) (β (U n)) := by
    filter_upwards [haL.eventually (eventually_gt_atTop (s + 1)),
      hbL.eventually (eventually_gt_atTop (t + 1)),
      hclose.eventually (Iio_mem_nhds (show dist p p < 1 by simp))] with n hn hn' hnear
    change dist (z (φ n)) p < 1 at hnear
    constructor
    · linarith [dist_triangle p (z (φ n)) (α (U n)), dist_comm p (z (φ n))]
    · linarith [dist_triangle p (z (φ n)) (β (U n)), dist_comm p (z (φ n))]
  have hmem (n : ℕ) : z (φ n) ∈ C :=
    hconv _ (haC _ (hU₀ n)) _ (hbC _ (hU₀ n)) (hz (φ n))
  have haMem (s : ℝ) (hs₀ : 0 ≤ s) : a s ∈ C := by
    apply hclosed.mem_of_tendsto (haLim' s hs₀)
    filter_upwards [hlong s 0] with n hn
    exact hconv _ (hmem n) _ (haC _ (hU₀ n)) (step_mem hs₀ hn.1.le)
  have hbMem (s : ℝ) (hs₀ : 0 ≤ s) : b s ∈ C := by
    apply hclosed.mem_of_tendsto (hbLim' s hs₀)
    filter_upwards [hlong 0 s] with n hn
    exact hconv _ (hmem n) _ (hbC _ (hU₀ n)) (step_mem hs₀ hn.2.le)
  have hcross (s t : ℝ) (hs₀ : 0 ≤ s) (ht₀ : 0 ≤ t) : dist (a s) (b t) = s + t := by
    have hconv := (haLim' s hs₀).dist (hbLim' t ht₀)
    have he : (fun n => dist (step g (z (φ n)) (α (U n)) s) (step g (z (φ n)) (β (U n)) t))
        =ᶠ[atTop] fun _ => s + t := by
      filter_upwards [hlong s t] with n hn
      exact cross_dist hs (hz (φ n)) hs₀ ht₀ hn.1 hn.2
    exact tendsto_nhds_unique (hconv.congr' he) tendsto_const_nhds
  let ℓ (t : ℝ) := if t < 0 then a (-t) else b t
  have hℓa (t : ℝ) (ht : 0 ≤ t) : ℓ (-t) = a t := by
    rcases ht.eq_or_lt with he | h
    · subst t
      simp [ℓ, hpa.1, hpb.1]
    · simp [ℓ, neg_lt_zero.mpr h]
  have hℓb (t : ℝ) (ht : 0 ≤ t) : ℓ t = b t := if_neg (not_lt_of_ge ht)
  refine ⟨ℓ, Isometry.of_dist_eq ?_, ?_, ?_, ?_⟩
  · intro s t
    rcases le_total 0 s with hs₀ | hs₀ <;> rcases le_total 0 t with ht₀ | ht₀
    · rw [hℓb s hs₀, hℓb t ht₀, hpb.2 s t hs₀ ht₀, Real.dist_eq]
    · rw [hℓb s hs₀, show ℓ t = a (-t) from by simpa using hℓa (-t) (neg_nonneg.mpr ht₀),
        dist_comm (b s), hcross (-t) s (neg_nonneg.mpr ht₀) hs₀, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (ht₀.trans hs₀))]
      ring
    · rw [show ℓ s = a (-s) from by simpa using hℓa (-s) (neg_nonneg.mpr hs₀),
        hℓb t ht₀, hcross (-s) t (neg_nonneg.mpr hs₀) ht₀, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hs₀.trans ht₀))]
      ring
    · rw [show ℓ s = a (-s) from by simpa using hℓa (-s) (neg_nonneg.mpr hs₀),
        show ℓ t = a (-t) from by simpa using hℓa (-t) (neg_nonneg.mpr ht₀),
        hpa.2 _ _ (neg_nonneg.mpr hs₀) (neg_nonneg.mpr ht₀), Real.dist_eq]
      rw [show -s - -t = -(s - t) by ring, abs_neg]
  · rintro _ ⟨t, rfl⟩
    rcases le_total 0 t with ht | ht
    · rw [hℓb _ ht]
      exact hbMem _ ht
    · rw [show ℓ t = a (-t) from by simpa using hℓa (-t) (neg_nonneg.mpr ht)]
      exact haMem _ (neg_nonneg.mpr ht)
  · obtain ⟨M, hM⟩ := haa
    exact ⟨M, fun t ht => by
      change dist (ℓ (-t)) (α t) ≤ M
      rw [hℓa t ht]
      exact hM t ht⟩
  · obtain ⟨M, hM⟩ := hbb
    exact ⟨M, fun t ht => by rw [hℓb t ht]; exact hM t ht⟩

abbrev BasedRay (o : X) := {α : ℝ → X // RayFrom o α}

/-- The elementary cone topology data. The only continuity field concerns
radial truncations at a fixed radius. -/
structure ConeBoundary (g : Interpolation X) (o : X) (Y : Type*) [TopologicalSpace Y] where
  incl : X → Y
  ideal : BasedRay o → Y
  embedding : Topology.IsEmbedding incl
  exhaustion : ∀ y : Y, y ∈ range incl ∨ y ∈ range ideal
  truncate : ℝ → Y → X
  continuous_truncate : ∀ t : ℝ, 0 ≤ t → Continuous (truncate t)
  truncate_finite : ∀ t : ℝ, 0 ≤ t → ∀ x, truncate t (incl x) ∈ segment g o x
  truncate_ideal : ∀ t : ℝ, 0 ≤ t → ∀ ξ, truncate t (ideal ξ) = ξ.val t
  ray_tendsto : ∀ ξ, Tendsto (fun n : ℕ => incl (ξ.val n)) atTop (𝓝 (ideal ξ))

section Cone

variable {Y : Type*} [TopologicalSpace Y] {o : X}
  (V : ConeBoundary g o Y)

/-- The geodesic interpretation of the segments in the visual compactification.
The last field uses uniqueness of the line joining two distinct ideal ends. -/
structure VisualSegments (seg : Y → Y → Set Y) : Prop where
  diagonal : ∀ y, seg y y ⊆ {y}
  symm : ∀ x y, seg x y = seg y x
  finite : ∀ x y, seg (V.incl x) (V.incl y) ⊆ V.incl '' segment g x y
  mixed : ∀ x (ξ : BasedRay o) (a : ℝ → X), RayFrom x a → SameEnd a ξ.val →
    seg (V.incl x) (V.ideal ξ) ⊆ (V.incl '' (a '' Ici 0)) ∪ {V.ideal ξ}
  ideal : ∀ (ξ ζ : BasedRay o) (ℓ : ℝ → X), V.ideal ξ ≠ V.ideal ζ →
    Isometry ℓ → SameEnd (fun t => ℓ (-t)) ξ.val → SameEnd ℓ ζ.val →
    seg (V.ideal ξ) (V.ideal ζ) ⊆ (V.incl '' range ℓ) ∪ {V.ideal ξ, V.ideal ζ}

theorem visualClosure_trace {C : Set X} (hC : IsClosed C) :
    V.incl ⁻¹' closure (V.incl '' C) = C := by
  rw [← V.embedding.closure_eq_preimage_closure_image, hC.closure_eq]

theorem ideal_mem_visualClosure_iff {C : Set X} (hconv : SegmentClosed (segment g) C)
    (ho : o ∈ C) (ξ : BasedRay o) :
    V.ideal ξ ∈ closure (V.incl '' C) ↔ ∀ t : ℝ, 0 ≤ t → ξ.val t ∈ closure C := by
  constructor
  · intro h t ht
    have hsub : V.incl '' C ⊆ V.truncate t ⁻¹' closure C := by
      rintro _ ⟨x, hx, rfl⟩
      exact subset_closure (hconv o ho x hx (V.truncate_finite t ht x))
    have hcl := closure_minimal hsub (isClosed_closure.preimage (V.continuous_truncate t ht)) h
    change V.truncate t (V.ideal ξ) ∈ closure C at hcl
    rwa [V.truncate_ideal t ht ξ] at hcl
  · intro h
    apply isClosed_closure.mem_of_tendsto (V.ray_tendsto ξ)
    exact Eventually.of_forall fun n => by
      change ξ.val n ∈ V.incl ⁻¹' closure (V.incl '' C)
      rw [← V.embedding.closure_eq_preimage_closure_image C]
      exact h n (Nat.cast_nonneg n)

theorem visualClosure_eq {C : Set X} (hC : IsClosed C)
    (hconv : SegmentClosed (segment g) C) (ho : o ∈ C) :
    closure (V.incl '' C) =
      (V.incl '' C) ∪ V.ideal '' {ξ | ∀ t : ℝ, 0 ≤ t → ξ.val t ∈ C} := by
  ext y
  constructor
  · intro hy
    rcases V.exhaustion y with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · exact Or.inl ⟨x, by have h := hy; rwa [← mem_preimage, visualClosure_trace V hC] at h, rfl⟩
    · refine Or.inr ⟨ξ, ?_, rfl⟩
      simpa only [hC.closure_eq] using (ideal_mem_visualClosure_iff V hconv ho ξ).mp hy
  · rintro (hy | ⟨ξ, hξ, rfl⟩)
    · exact subset_closure hy
    · exact (ideal_mem_visualClosure_iff V hconv ho ξ).mpr
        (fun t ht => subset_closure (hξ t ht))

include hs hc in
/-- Convexity of the visual closure follows by taking limits of individual
finite chords. No continuity of the visual segment map is assumed. -/
theorem visualClosure_segmentClosed [ProperSpace X] [T2Space Y]
    {seg : Y → Y → Set Y} (hseg : VisualSegments V seg) {C : Set X}
    (hC : IsClosed C) (hconv : SegmentClosed (segment g) C) (ho : o ∈ C)
    {δ : ℝ} (hthin : ThinTriangles g δ) :
    SegmentClosed seg (closure (V.incl '' C)) := by
  let D := closure (V.incl '' C)
  have hmem (ξ : BasedRay o) (hξ : V.ideal ξ ∈ D) : ∀ t : ℝ, 0 ≤ t → ξ.val t ∈ C := by
    simpa only [hC.closure_eq] using (ideal_mem_visualClosure_iff V hconv ho ξ).mp hξ
  have mixed (x : X) (hx : x ∈ C) (ξ : BasedRay o) (hξ : V.ideal ξ ∈ D) :
      seg (V.incl x) (V.ideal ξ) ⊆ D := by
    obtain ⟨a, ha, he, haC⟩ := ray_in_closedConvex hs hc hC hconv hx ξ.property (hmem ξ hξ)
    apply (hseg.mixed x ξ a ha he).trans
    rintro _ (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | hz)
    · exact subset_closure ⟨_, haC t ht, rfl⟩
    · rwa [mem_singleton_iff.mp hz]
  intro x hx y hy
  rcases V.exhaustion x with ⟨x, rfl⟩ | ⟨ξ, rfl⟩ <;>
    rcases V.exhaustion y with ⟨y, rfl⟩ | ⟨ζ, rfl⟩
  · have hx' : x ∈ C := by rwa [← mem_preimage, visualClosure_trace V hC] at hx
    have hy' : y ∈ C := by rwa [← mem_preimage, visualClosure_trace V hC] at hy
    exact (hseg.finite x y).trans ((image_mono (hconv x hx' y hy')).trans subset_closure)
  · exact mixed x (by rwa [← mem_preimage, visualClosure_trace V hC] at hx) ζ hy
  · rw [hseg.symm]
    exact mixed y (by rwa [← mem_preimage, visualClosure_trace V hC] at hy) ξ hx
  · by_cases heq : V.ideal ξ = V.ideal ζ
    · rw [← heq]
      exact (hseg.diagonal _).trans (singleton_subset_iff.mpr hx)
    have hne : ∃ t : ℝ, 0 ≤ t ∧ ξ.val t ≠ ζ.val t := by
      by_contra! h
      have he : (fun n : ℕ => V.incl (ξ.val n)) = fun n : ℕ => V.incl (ζ.val n) :=
        funext fun n => congrArg V.incl (h n (Nat.cast_nonneg n))
      exact heq (tendsto_nhds_unique (he ▸ V.ray_tendsto ξ) (V.ray_tendsto ζ))
    obtain ⟨ℓ, hℓ, hℓC, ha, hb⟩ :=
      line_in_closedConvex hs hc hC hconv ξ.property ζ.property (hmem ξ hx) (hmem ζ hy) hne hthin
    apply (hseg.ideal ξ ζ ℓ heq hℓ ha hb).trans
    rintro _ (⟨w, hw, rfl⟩ | hw)
    · exact subset_closure ⟨w, hℓC hw, rfl⟩
    · rcases (mem_insert_iff.mp hw) with he | he
      · rwa [he]
      · rwa [mem_singleton_iff.mp he]

include hs hc in
/-- A closed convex metric set containing the generators and all sampled
ideal rays bounds the volume of their visual hull. -/
theorem volume_le_of_visualClosure [ProperSpace X] [T2Space Y] [MeasurableSpace X]
    {seg : Y → Y → Set Y} (hseg : VisualSegments V seg) {C : Set X}
    (hC : IsClosed C) (hconv : SegmentClosed (segment g) C) (ho : o ∈ C)
    {δ : ℝ} (hthin : ThinTriangles g δ) (μ : MeasureTheory.Measure X) {K : ℝ≥0∞} (hμ : μ C ≤ K)
    {G : Set Y} (hG : G ⊆ closure (V.incl '' C)) :
    μ (V.incl ⁻¹' closedHull seg G) ≤ K := by
  have hsub := closedHull_minimal isClosed_closure
    (visualClosure_segmentClosed hs hc V hseg hC hconv ho hthin) hG
  apply le_trans (MeasureTheory.measure_mono (preimage_mono hsub))
  rwa [visualClosure_trace V hC]

include hs hc in
private theorem closure_segmentClosed {C : Set X} (hC : SegmentClosed (segment g) C) :
    SegmentClosed (segment g) (closure C) := by
  intro a ha b hb x hx
  obtain ⟨t, rfl⟩ := hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨a', ha', hda⟩ := Metric.mem_closure_iff.mp ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', hdb⟩ := Metric.mem_closure_iff.mp hb (ε / 2) (half_pos hε)
  refine ⟨g.interp a' b' t, hC a' ha' b' hb' (mem_range_self _), ?_⟩
  have hh := paired_dist_le_of_lower hc (endpointSpeed hs) a b a' b' t
  have hA := mul_le_mul_of_nonneg_left hda.le (sub_nonneg.mpr t.2.2)
  have hB := mul_le_mul_of_nonneg_left hdb.le t.2.1
  nlinarith only [hh, hA, hB, hε]

def sampledPoint (n : ℕ) : X ⊕ BasedRay o → X :=
  Sum.elim id (fun ξ => ξ.val ((n : ℝ) + 1))

def approximationHull (g : Interpolation X) {j : Type*} (o : X) (J : Finset j) (F : j → X ⊕ BasedRay o)
    (n : ℕ) : Set X :=
  closedHull (segment g) (insert o ((sampledPoint n ∘ F) '' (J : Set j)))

include hc in
private theorem approximationHull_mono {j : Type*} (o : X) (J : Finset j)
    (F : j → X ⊕ BasedRay o) : Monotone (approximationHull (g := g) o J F) := by
  intro n m hnm
  apply closedHull_minimal (isClosed_closedHull _ _) (segmentClosed_closedHull _ _)
  rintro x (hx | ⟨i, hi, rfl⟩)
  · exact subset_closedHull _ _ (mem_insert_iff.mpr (Or.inl hx))
  · have hm : sampledPoint m (F i) ∈ approximationHull (g := g) o J F m :=
      subset_closedHull _ _ (mem_insert_of_mem _ ⟨i, hi, rfl⟩)
    have ho : o ∈ approximationHull (g := g) o J F m :=
      subset_closedHull _ _ (mem_insert _ _)
    rcases hFi : F i with x | ξ
    · simpa only [Function.comp_apply, hFi, sampledPoint, Sum.elim_inl, id_eq] using hm
    · have hs₀ : 0 ≤ (n : ℝ) + 1 := by positivity
      have ht : 0 < (m : ℝ) + 1 := by positivity
      have hst : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := add_le_add_right (by exact_mod_cast hnm) _
      have he : ξ.val ((n : ℝ) + 1) ∈ segment g o (ξ.val ((m : ℝ) + 1)) := by
        rw [← step_ray hc ξ.property hs₀ hst ht]
        exact step_mem hs₀ (by rwa [ray_dist_origin ξ.property ht.le])
      have hm' : ξ.val ((m : ℝ) + 1) ∈ approximationHull (g := g) o J F m := by
        simpa only [hFi, sampledPoint, Sum.elim_inr] using hm
      exact segmentClosed_closedHull _ _ _ ho _ hm' (by
        simpa only [Function.comp_apply, hFi, sampledPoint, Sum.elim_inr] using he)

include hs hc in
/-- The arbitrary-center reduction. The volume of the metric closure of the
sample hulls can be supplied by the finite-radius bound and metric porosity. -/
theorem volume_le_of_sampled_hulls [ProperSpace X] [T2Space Y] [MeasurableSpace X]
    {seg : Y → Y → Set Y} (hseg : VisualSegments V seg) {δ : ℝ} (hthin : ThinTriangles g δ)
    (μ : Measure X) {j : Type*} (J : Finset j) (F : j → X ⊕ BasedRay o) {K : ℝ≥0∞}
    (hμ : μ (closure (⋃ n, approximationHull (g := g) o J F n)) ≤ K) :
    μ (V.incl ⁻¹' closedHull seg ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set j))) ≤ K := by
  let H := approximationHull (g := g) o J F
  let U := ⋃ n, H n
  let C := closure U
  have hmono : Monotone H := approximationHull_mono hc o J F
  have hconv : SegmentClosed (segment g) U := by
    intro a ha b hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp ha
    obtain ⟨m, hm⟩ := mem_iUnion.mp hb
    exact (segmentClosed_closedHull _ _ a (hmono (le_max_left _ _) hn)
      b (hmono (le_max_right _ _) hm)).trans (subset_iUnion H (max n m))
  have hconvC : SegmentClosed (segment g) C := closure_segmentClosed hs hc hconv
  have ho : o ∈ U := mem_iUnion.mpr ⟨0, subset_closedHull _ _ (mem_insert _ _)⟩
  apply volume_le_of_visualClosure hs hc V hseg isClosed_closure hconvC (subset_closure ho) hthin μ hμ
  rintro _ ⟨i, hi, rfl⟩
  have hi' (n : ℕ) : sampledPoint n (F i) ∈ H n :=
    subset_closedHull _ _ (mem_insert_of_mem _ ⟨i, hi, rfl⟩)
  rcases hFi : F i with x | ξ
  · apply subset_closure
    exact ⟨x, subset_closure (mem_iUnion.mpr ⟨0, by
      simpa only [sampledPoint, hFi, Sum.elim_inl, id_eq] using hi' 0⟩),
      by simp [hFi]⟩
  · change (Sum.elim V.incl V.ideal) (F i) ∈ closure (V.incl '' C)
    rw [hFi]
    apply (ideal_mem_visualClosure_iff V hconvC (subset_closure ho) ξ).mpr
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hnt : t ≤ (n : ℝ) + 1 := hn.le.trans (le_add_of_nonneg_right zero_le_one)
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    have hp : ξ.val ((n : ℝ) + 1) ∈ U :=
      mem_iUnion.mpr ⟨n, by simpa only [sampledPoint, hFi, Sum.elim_inr] using hi' n⟩
    apply subset_closure
    apply subset_closure
    apply hconv o ho _ hp
    rw [← step_ray hc ξ.property ht hnt hnpos]
    exact step_mem ht (by rwa [ray_dist_origin ξ.property hnpos.le])

include hs hc in
private theorem segment_eq_metricSegment (a b : X) :
    segment g a b = BowditchPorosity.metricSegment a b := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have hh := endpointSpeed hs a b t
    change dist a b = dist a (g.interp a b t) + dist (g.interp a b t) b
    rw [dist_comm a (g.interp a b t), hh.1, hh.2]
    ring
  · intro hx
    have he : dist a b = dist a x + dist x b := hx
    by_cases hab : a = b
    · subst b
      have hax : dist a x = 0 := by
        rw [dist_self, dist_comm x a] at he
        linarith
      exact ⟨0, (g.left a a).trans (dist_eq_zero.mp hax)⟩
    have hd := dist_pos.mpr hab
    have hle : dist a x ≤ dist a b := by linarith [dist_nonneg (x := x) (y := b)]
    let t : I := ⟨_, fraction_mem dist_nonneg hle⟩
    have ha : (t : ℝ) * dist a b = dist a x := div_mul_cancel₀ _ hd.ne'
    exact ⟨t, interp_eq_of_distances hc (by rw [dist_comm x a, ha]) (by
      rw [sub_mul, one_mul, ha]
      linarith only [he])⟩

include hs hc in
/-- Supply the bound on the closure of the sample hulls using the finite
estimate with the added center and metric porosity. -/
theorem volume_le_of_finite_bound [ProperSpace X] [T2Space Y] [MeasurableSpace X] [BorelSpace X]
    {seg : Y → Y → Set Y} (hseg : VisualSegments V seg) {δ : ℝ} (hthin : ThinTriangles g δ)
    (hext : BowditchPorosity.ExtendsSegments X)
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    {j : Type*} (J : Finset j) (F : j → X ⊕ BasedRay o) (K : ℝ≥0∞)
    (hfinite : ∀ P : Finset X, μ (closedHull (segment g) (insert o (P : Set X))) ≤
      K * (P.card : ℝ≥0∞)) :
    μ (V.incl ⁻¹' closedHull seg ((Sum.elim V.incl V.ideal ∘ F) '' (J : Set j))) ≤
      K * (J.card : ℝ≥0∞) := by
  classical
  let H := approximationHull (g := g) o J F
  have hmono : Monotone H := approximationHull_mono hc o J F
  have hnonempty (n : ℕ) : (H n).Nonempty := ⟨o, subset_closedHull _ _ (mem_insert _ _)⟩
  have hcomp (n : ℕ) : IsCompact (H n) := by
    let R : ℝ := (J.sup (fun i => ⌈dist (sampledPoint n (F i)) o⌉₊) : ℕ) + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    apply (isCompact_closedBall o R).of_isClosed_subset (isClosed_closedHull _ _)
    apply closedHull_minimal isClosed_closedBall
    · rintro a ha b hb _ ⟨t, rfl⟩
      exact g.mem_closedBall ha hb t
    · rintro x (hx | ⟨i, hi, rfl⟩)
      · exact hx.symm ▸ mem_closedBall_self hR
      · apply mem_closedBall.mpr
        have hb : ⌈dist (sampledPoint n (F i)) o⌉₊ ≤
            J.sup (fun j => ⌈dist (sampledPoint n (F j)) o⌉₊) :=
          Finset.le_sup (f := fun i => ⌈dist (sampledPoint n (F i)) o⌉₊) hi
        have hbc : (⌈dist (sampledPoint n (F i)) o⌉₊ : ℝ) ≤
            (J.sup (fun j => ⌈dist (sampledPoint n (F j)) o⌉₊) : ℕ) := by exact_mod_cast hb
        dsimp [R]
        linarith [Nat.le_ceil (dist (sampledPoint n (F i)) o)]
  have hsegExists : BowditchPorosity.HasSegments X := by
    intro a b t ht
    refine ⟨g.interp a b ⟨t, ht⟩, ?_, ?_⟩
    · rw [← segment_eq_metricSegment hs hc]
      exact mem_range_self _
    · exact (dist_comm _ _).trans (endpointSpeed hs a b ⟨t, ht⟩).1
  have hCN : BowditchPorosity.SquaredDistanceComparison X := by
    intro a b x hx t ht hax p
    have he : dist a b = dist a x + dist x b := hx
    have h : g.interp a b ⟨t, ht⟩ = x := interp_eq_of_distances hc
      ((dist_comm x a).trans hax) (by change dist x b = (1 - t) * dist a b; linarith only [hax, he])
    have hh := hc p a b ⟨t, ht⟩
    simp only [splitCost, h] at hh
    linarith only [hh]
  have hstage (n : ℕ) : SegmentClosed BowditchPorosity.metricSegment (H n) := by
    rw [← show segment g = BowditchPorosity.metricSegment from
      funext (fun a => funext (segment_eq_metricSegment hs hc a))]
    exact segmentClosed_closedHull _ _
  have hnull := BowditchPorosity.measure_closure_diff_of_nested μ hsegExists hext hCN H hmono
    hcomp hnonempty hstage
  apply volume_le_of_sampled_hulls hs hc V hseg hthin μ J F
  apply measure_le_of_nested_closure μ H hmono _ _ hnull
  intro n
  let P := J.image (sampledPoint n ∘ F)
  have hP : (P : Set X) = (sampledPoint n ∘ F) '' (J : Set j) := Finset.coe_image
  have hcard : P.card ≤ J.card := Finset.card_image_le
  have hn := hfinite P
  rw [hP] at hn
  exact hn.trans (mul_le_mul_left' (by exact_mod_cast hcard) K)

end Cone

section CompleteAtlas

open ManifoldLength CartanHadamardNormalAtlas
open KKM.InterpolationRauch
open scoped ContDiff

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace X] [SimplyConnectedSpace X]

/-- The finite chord laws used in the visual proof come from the constructed
normal atlas. The CAT(-1) thinness and uniqueness inputs are separate. -/
theorem constructed_visual_geometry (A : MetricAtlas ι E X) (hsm : SmoothTransitions A)
    (hg : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ 2 (A.metric i).g x)
    (hΓ : ∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (A.metric i).Γ x)
    (hn : OriginalNonpositive A) (hd : ∀ x y, dist x y = A.pathLengthDistance x y) :
    let g := constructedInterpolation A hsm hg hΓ hn hd
    ConstantSpeed g ∧ LowerSquareComparison g := by
  let G := constructedExponentialChart A hsm hΓ hn hd
  let B := extend hsm (fun p => (G p).chart)
  let hΓ₂ (i x) (hx : x ∈ (A.chart i).target) : ContDiffAt ℝ 2 (A.metric i).Γ x :=
    (hΓ i x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  let hi := normalAtlasData hsm G hg hΓ₂ hd
  let hcenter := fun p => (G p).center
  let hN := normalAtlas_nonpositive hsm G hg hΓ₂ hn
  refine ⟨?_, (global_normal_atlas_cat_zero B Sum.inr hi hcenter hN).lowerSquareComparison⟩
  intro x y s t
  let c := B.chart (Sum.inr x)
  change dist (c.symm ((s : ℝ) • c y)) (c.symm ((t : ℝ) • c y)) =
    |(s : ℝ) - (t : ℝ)| * dist x y
  have hcx : (B.chart (Sum.inr x)).symm 0 = x := hcenter x
  rw [normal_ray_dist B (hi x) (c y) s.property.1 t.property.1, (hi x).radialDistance, hcx]

end CompleteAtlas

end KKM.BowditchVisual
