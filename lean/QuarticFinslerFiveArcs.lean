import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! The exact rescaled quartic Finsler join model, in axes rotated by π/8. -/

namespace QuarticFinslerFiveArcs

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Point := Plane × ℝ

def sq (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

def form (s : ℝ) (v : Plane) : ℝ := v.1 ^ 2 - v.2 ^ 2 + 2 * s * v.1 * v.2

def profile (v : Plane) : ℝ := -4 * v.1 * v.2 * (v.1 ^ 2 - v.2 ^ 2) / sq v

def partner (s : ℝ) (v : Plane) : Plane := (v.1 + s * v.2, s * v.1 - v.2)

def det (v w : Plane) : ℝ := v.1 * w.2 - v.2 * w.1

def quad (A B C : ℝ) (v : Plane) : ℝ := A * v.1 ^ 2 + B * v.1 * v.2 + C * v.2 ^ 2

def mixed (A B C : ℝ) (v w : Plane) : ℝ :=
  2 * A * v.1 * w.1 + B * (v.1 * w.2 + v.2 * w.1) + 2 * C * v.2 * w.2

private theorem sq_pos {v : Plane} (hv : v ≠ 0) : 0 < sq v := by
  obtain ⟨x,y⟩ := v
  simp only [ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hv
  simp only [sq]
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun h => hv ⟨hx,h⟩
    have := sq_pos_of_ne_zero hy
    positivity
  · have := sq_pos_of_ne_zero hx
    positivity

theorem signed_profile_eq {s : ℝ} (hs : s = 1 ∨ s = -1) {v : Plane} (hv : v ≠ 0) :
    s * profile v = sq v - form s v ^ 2 / sq v := by
  rcases hs with rfl | rfl <;>
    simp only [profile, form] <;> field_simp [(sq_pos hv).ne'] <;> unfold sq <;> ring

/-- The signed supporting quadratic tangent at a direction with ratio k. -/
def touching (s k : ℝ) (w : Plane) : ℝ := (1 + k^2) * sq w - 2 * k * form s w

theorem signed_gap {s k : ℝ} (hs : s = 1 ∨ s = -1) {w : Plane} (hw : w ≠ 0) :
    touching s k w - s * profile w = (form s w - k * sq w)^2 / sq w := by
  rw [signed_profile_eq hs hw]
  unfold touching
  field_simp [(sq_pos hw).ne']
  ring

theorem touching_majorant {s k : ℝ} (hs : s = 1 ∨ s = -1) (w : Plane) :
    s * profile w ≤ touching s k w := by
  by_cases h : w = 0
  · subst w
    simp [profile, sq, touching, form]
  · have := signed_gap (k := k) hs h
    have hnon : 0 ≤ (form s w - k * sq w)^2 / sq w := by
      exact div_nonneg (sq_nonneg _) (sq_pos h).le
    linarith

theorem ratio_factor {s : ℝ} (hs : s = 1 ∨ s = -1) (v w : Plane) :
    form s w * sq v - form s v * sq w = -2 * det v w * det (partner s v) w := by
  rcases hs with rfl | rfl <;> unfold form sq det partner <;> ring

private theorem determinant_nonzero {v w : Plane} (h : det v w ≠ 0) :
    v ≠ 0 ∧ w ≠ 0 := by
  constructor
  · rintro rfl
    exact h (by simp [det])
  · rintro rfl
    exact h (by simp [det])

private theorem quad_affine (A B C : ℝ) (v w : Plane) (a b : ℝ) :
    quad A B C (a • v + b • w) =
      a^2 * quad A B C v + a*b*mixed A B C v w + b^2 * quad A B C w := by
  simp only [quad, mixed, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

private theorem quadratic_gap {s k A B C : ℝ} (w : Plane) :
    quad A B C w - touching s k w =
      quad (A - (1+k^2-2*k)) (B+4*k*s) (C - (1+k^2+2*k)) w := by
  unfold quad touching sq form
  ring

private theorem derivative_quad (A B C : ℝ) (v w : Plane) :
    HasDerivAt (fun t : ℝ => quad A B C (v + t • w)) (mixed A B C v w) 0 := by
  have h (t : ℝ) := quad_affine A B C v w 1 t
  simp only [one_smul, one_pow, one_mul] at h
  simp_rw [h]
  convert ((hasDerivAt_const (0 : ℝ) (quad A B C v)).add
    ((hasDerivAt_id 0).mul_const (mixed A B C v w))).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (quad A B C w)) using 1
  · simp

private theorem mixed_zero {s A B C : ℝ} (hs : s = 1 ∨ s = -1)
    (v w : Plane) (hv : v ≠ 0)
    (hbound : ∀ x, s * profile x ≤ quad A B C x)
    (hcontact : quad A B C v = s * profile v) :
    let k := form s v / sq v
    mixed (A-(1+k^2-2*k)) (B+4*k*s) (C-(1+k^2+2*k)) v w = 0 := by
  let k := form s v / sq v
  change mixed (A-(1+k^2-2*k)) (B+4*k*s) (C-(1+k^2+2*k)) v w = 0
  let l (t : ℝ) := v + t • w
  have hcont : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have hn : ∀ᶠ t : ℝ in nhds 0, l t ≠ 0 := by
    apply hcont.continuousAt.eventually_ne
    simpa [l] using hv
  have hf : HasDerivAt (fun t => form s (l t) - k * sq (l t))
      (mixed 1 (2*s) (-1) v w - k * mixed 1 0 1 v w) 0 := by
    have hh := (derivative_quad 1 (2*s) (-1) v w).sub
      ((derivative_quad 1 0 1 v w).const_mul k)
    convert hh using 1
    funext t
    simp [l, form, sq, quad]
    ring
  have hz : form s (l 0) - k * sq (l 0) = 0 := by
    simp [l, k, div_mul_cancel₀ _ (sq_pos hv).ne']
  have hg : HasDerivAt (fun t => (form s (l t) - k * sq (l t))^2 / sq (l t)) 0 0 := by
    have hh : HasDerivAt (fun t => sq (l t)) (mixed 1 0 1 v w) 0 := by
      convert derivative_quad 1 0 1 v w using 1
      funext t
      simp [l, quad, sq]
    simpa [hz] using (hf.pow 2).div hh (by simpa [l] using (sq_pos hv).ne')
  have hd := (derivative_quad (A-(1+k^2-2*k)) (B+4*k*s) (C-(1+k^2+2*k)) v w).add hg
  simp only [add_zero] at hd
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  have heq : touching s k v = s * profile v := by
    have hgap := signed_gap (k := k) hs hv
    have hz' : form s v - k * sq v = 0 := by simpa [l] using hz
    rw [hz', zero_pow (by decide : 2 ≠ 0), zero_div, sub_eq_zero] at hgap
    exact hgap
  filter_upwards [hn] with t ht
  change quad (A - (1 + k^2 - 2*k)) (B+4*k*s) (C-(1+k^2+2*k)) (l 0) + _ ≤
    quad (A - (1 + k^2 - 2*k)) (B+4*k*s) (C-(1+k^2+2*k)) (l t) + _
  rw [← quadratic_gap, ← quadratic_gap, ← signed_gap hs ht, hz]
  simpa [l, hcontact, heq] using sub_nonneg.mpr (hbound (l t))

/-- Both contacts of any signed quadratic majorant form the prescribed pair. -/
theorem two_contact_partner {s A B C : ℝ} (hs : s = 1 ∨ s = -1) {v w : Plane}
    (hind : det v w ≠ 0) (hsep : det v (partner s v) ≠ 0)
    (hbound : ∀ x, s * profile x ≤ quad A B C x)
    (hv : quad A B C v = s * profile v) (hw : quad A B C w = s * profile w) :
    det (partner s v) w = 0 := by
  obtain ⟨hv0,hw0⟩ := determinant_nonzero hind
  let k := form s v / sq v
  let p := partner s v
  have hp0 : p ≠ 0 := (determinant_nonzero hsep).2
  obtain ⟨a,b,hb,hp⟩ : ∃ a b : ℝ, b ≠ 0 ∧ p = a • v + b • w := by
    refine ⟨det p w / det v w, det v p / det v w, div_ne_zero hsep hind, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp [hind] <;> unfold det <;> ring
  let A' := A - (1+k^2-2*k)
  let B' := B + 4*k*s
  let C' := C - (1+k^2+2*k)
  have hgap (x : Plane) (hx : x ≠ 0) :
      quad A' B' C' x = quad A B C x - s * profile x -
        (form s x - k * sq x)^2 / sq x := by
    have hg := signed_gap (k := k) hs hx
    have hq := quadratic_gap (s := s) (k := k) (A := A) (B := B) (C := C) x
    change quad A B C x - touching s k x = quad A' B' C' x at hq
    linarith
  have hvk : form s v - k * sq v = 0 := by
    simp [k, div_mul_cancel₀ _ (sq_pos hv0).ne']
  have hpk : form s p - k * sq p = 0 := by
    have hr := ratio_factor hs v p
    change form s p * sq v - form s v * sq p = -2 * det v p * det p p at hr
    simp only [det, sub_self, mul_zero] at hr
    unfold k
    field_simp [(sq_pos hv0).ne']
    linarith
  have hqv : quad A' B' C' v = 0 := by simp [hgap v hv0, hv, hvk]
  have hqp : 0 ≤ quad A' B' C' p := by simpa [hgap p hp0, hpk] using hbound p
  have hm : mixed A' B' C' v w = 0 := mixed_zero hs v w hv0 hbound hv
  rw [hp, quad_affine, hqv, hm] at hqp
  simp only [mul_zero, zero_add] at hqp
  have hqw : 0 ≤ quad A' B' C' w := nonneg_of_mul_nonneg_right hqp (sq_pos_of_ne_zero hb)
  have hnon := div_nonneg (sq_nonneg (form s w - k * sq w)) (sq_pos hw0).le
  rw [hgap w hw0, hw, sub_self, zero_sub] at hqw
  have hz : form s w - k * sq w = 0 := by
    have heq : (form s w - k * sq w)^2 / sq w = 0 := le_antisymm (by linarith) hnon
    have hpw := (div_eq_zero_iff.mp heq).resolve_right (sq_pos hw0).ne'
    exact (pow_eq_zero hpw)
  have hr := ratio_factor hs v w
  have hzero : form s w * sq v - form s v * sq w = 0 := by
    unfold k at hz
    field_simp [(sq_pos hv0).ne'] at hz
    linarith
  rw [hzero] at hr
  exact (mul_eq_zero.mp hr.symm).resolve_left (mul_ne_zero (by norm_num) hind)

theorem profile_smul (a : ℝ) (v : Plane) : profile (a • v) = a^2 * profile v := by
  by_cases ha : a = 0
  · simp [ha, profile]
  by_cases hv : v = 0
  · simp [hv, profile]
  have he : sq (a • v) = a^2 * sq v := by
    simp [sq, smul_eq_mul]
    ring
  unfold profile
  rw [he]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [ha, (sq_pos hv).ne']
  ring

/-- The exact two-sided chord test in the basis formed by the two tangents. -/
theorem partner_of_chord_test {s d : ℝ} (hs : s = 1 ∨ s = -1) {u v : Plane}
    (hind : det u v ≠ 0) (hsep : det v (partner s v) ≠ 0)
    (htest : ∀ l : ℝ, s * profile (u - l • v) ≤
      s * (profile u - l*d + l^2*profile v)) :
    det (partner s v) u = 0 := by
  have hswap : det v u ≠ 0 := by
    intro h
    apply hind
    simp [det] at *
    linarith
  let q (a b : ℝ) := s * (a^2*profile u + a*b*d + b^2*profile v)
  have hbound (a b : ℝ) : s * profile (a • u + b • v) ≤ q a b := by
    by_cases ha : a = 0
    · simp [ha, q, profile_smul]
    have he : a • u + b • v = a • (u - (-b/a) • v) := by
      ext <;> simp [smul_eq_mul] <;> field_simp [ha] <;> ring
    rw [he, profile_smul]
    have hh := mul_le_mul_of_nonneg_right (htest (-b/a)) (sq_nonneg a)
    convert hh using 1
    · ring
    · unfold q
      field_simp [ha]
      ring
  let D := det u v
  let A := q (v.2/D) (-u.2/D)
  let B := s * (2*(v.2/D)*(-v.1/D)*profile u +
    ((v.2/D)*(u.1/D)+(-v.1/D)*(-u.2/D))*d + 2*(-u.2/D)*(u.1/D)*profile v)
  let C := q (-v.1/D) (u.1/D)
  have hq (x : Plane) : quad A B C x = q (det x v / D) (det u x / D) := by
    dsimp [A,B,C,q,quad,det,D]
    ring
  have basis (x : Plane) : (det x v / D) • u + (det u x / D) • v = x := by
    ext <;> simp [smul_eq_mul] <;> field_simp [show D ≠ 0 from hind] <;>
      unfold D det <;> ring
  apply two_contact_partner hs hswap hsep
  · intro x
    rw [hq]
    simpa only [basis x] using hbound (det x v / D) (det u x / D)
  · rw [hq]
    have hd : det v v = 0 := by simp [det, mul_comm]
    change q (det v v / det u v) (det u v / det u v) = _
    simp [q, hd, div_self hind]
  · rw [hq]
    have hd : det u u = 0 := by simp [det, mul_comm]
    change q (det u v / det u v) (det u u / det u v) = _
    simp [q, hd, div_self hind]

def join (p q : Point) (t : ℝ) : Point :=
  ((1-t) • p.1 + t • q.1, (1-t)*p.2 + t*q.2 + t*(1-t)*profile (q.1-p.1))

def potential (s k : ℝ) (p : Point) : ℝ := s*p.2 + touching s k p.1

/-- The supporting functions are exactly affine on chords in their contact directions. -/
theorem potential_join (s k t : ℝ) (p q : Point) :
    potential s k (join p q t) =
      (1-t)*potential s k p + t*potential s k q -
        t*(1-t)*(touching s k (q.1-p.1) - s*profile (q.1-p.1)) := by
  simp [potential, join, touching, sq, form, smul_eq_mul]
  ring

theorem potential_join_le {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℝ) (p q : Point)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    potential s k (join p q t) ≤ (1-t)*potential s k p + t*potential s k q := by
  rw [potential_join]
  exact sub_le_self _ (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (sub_nonneg.mpr (touching_majorant hs _)))

theorem partner_involution {s : ℝ} (hs : s = 1 ∨ s = -1) (v : Plane) :
    partner s (partner s v) = (2 : ℝ) • v := by
  rcases hs with rfl | rfl <;> ext <;> simp [partner, smul_eq_mul] <;> ring

theorem narrow_direction_separated {s : ℝ} (hs : s = 1 ∨ s = -1) {v : Plane}
    (hx : v.1 ≠ 0) (hy : |v.2| ≤ |v.1|/4) :
    det v (partner s v) ≠ 0 := by
  have h1 : 0 < |v.1| := abs_pos.mpr hx
  have h2 : v.2^2 ≤ v.1^2/16 := by
    have hh := mul_le_mul hy hy (abs_nonneg _) (by positivity : 0 ≤ |v.1|/4)
    rw [← sq_abs v.2, ← sq_abs v.1]
    nlinarith
  have h3 : |v.1*v.2| ≤ v.1^2/4 := by
    rw [abs_mul, ← sq_abs v.1]
    nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg v.1)]
  have h4 := abs_le.mp h3
  have hp := sq_pos_of_ne_zero hx
  rcases hs with rfl | rfl <;> intro he <;> simp [det, partner] at he <;> nlinarith

theorem base_feet :
    det (partner 1 (1,0)) ((-1/4,0) - (0,1/4)) = 0 ∧
    det (partner (-1) (1,0)) ((1/4,0) - (0,1/4)) = 0 := by
  norm_num [partner, det]

theorem apex_foot_unique {s x : ℝ} (hs : s = 1 ∨ s = -1)
    (h : det (partner s (1,0)) ((x,0) - (0,1/4)) = 0) :
    x = -s/4 := by
  rcases hs with rfl | rfl <;> norm_num [partner, det] at h ⊢ <;> linarith

/-- The projected centroid lies on none of the five projected arcs. -/
theorem centroid_off_five_segments (t : ℝ) :
    (0, (1/12 : ℝ)) ≠ (1-t) • ((-1,0) : Plane) + t • (1,0) ∧
    (0, (1/12 : ℝ)) ≠ (1-t) • ((-1,0) : Plane) + t • (0,1/4) ∧
    (0, (1/12 : ℝ)) ≠ (1-t) • ((1,0) : Plane) + t • (0,1/4) ∧
    (0, (1/12 : ℝ)) ≠ (1-t) • ((-1/4,0) : Plane) + t • (0,1/4) ∧
    (0, (1/12 : ℝ)) ≠ (1-t) • ((1/4,0) : Plane) + t • (0,1/4) := by
  repeat' constructor
  all_goals
    intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    norm_num [smul_eq_mul] at hx hy <;> linarith

def pair (l v : Plane) : ℝ := l.1*v.1 + l.2*v.2

def chordJet (u : Plane) (z h : ℝ) : Point := (h • u, h*z - h^2*profile u)

def logVector (p q : Point) : Point := (q.1 - p.1, q.2 - p.2 + profile (q.1 - p.1))

/-- The algebra after pulling a support to the point at time h on the outgoing chord. -/
theorem chord_test_of_log_comparison
    {u v l g : Plane} {s α β h r : ℝ} (hh : 0 < h)
    (hu : pair l u + s*α = 0) (hv : pair l v + s*β = 0)
    (hg : pair g u = 2*profile u)
    (hlog : let w := logVector (chordJet u α h) (chordJet v β (r*h))
      pair (l + (s*h) • g) w.1 + s*w.2 ≤ 0) :
    s * profile (u - r • v) ≤ s * (profile u - r*pair g v + r^2*profile v) := by
  have he : (r*h) • v - h • u = (-h) • (u - r • v) := by
    ext <;> simp [smul_eq_mul] <;> ring
  have hp : profile ((r*h) • v - h • u) = h^2 * profile (u - r • v) := by
    rw [he, profile_smul]
    ring
  change pair (l + (s*h) • g) ((r*h) • v - h • u) +
    s*((r*h)*β - (r*h)^2*profile v - (h*α - h^2*profile u) +
      profile ((r*h) • v - h • u)) ≤ 0 at hlog
  rw [hp] at hlog
  have hl : pair (l + (s*h) • g) ((r*h) • v - h • u) =
      r*h*(pair l v + s*h*pair g v) - h*(pair l u + s*h*pair g u) := by
    simp [pair, smul_eq_mul]
    ring
  rw [hl, hg, show pair l u = -s*α by linarith, show pair l v = -s*β by linarith] at hlog
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
  linarith

/-- A signed pullback test at an actual transverse join forces the partner line. -/
theorem partner_of_log_comparisons
    {u v l g : Plane} {s α β : ℝ} (hs : s = 1 ∨ s = -1)
    (hind : det u v ≠ 0) (hsep : det v (partner s v) ≠ 0)
    (hu : pair l u + s*α = 0) (hv : pair l v + s*β = 0)
    (hg : pair g u = 2*profile u)
    (hlog : ∀ r : ℝ, ∃ h > 0,
      let w := logVector (chordJet u α h) (chordJet v β (r*h))
      pair (l + (s*h) • g) w.1 + s*w.2 ≤ 0) :
    det (partner s v) u = 0 := by
  apply partner_of_chord_test (d := pair g v) hs hind hsep
  intro r
  obtain ⟨h, hh, hc⟩ := hlog r
  exact chord_test_of_log_comparison hh hu hv hg hc

theorem base_and_apex_contacts {s : ℝ} (hs : s = 1 ∨ s = -1) :
    touching s 1 (2,0) = s * profile (2,0) ∧
    touching s 1 (-s/4,-1/4) = s * profile (-s/4,-1/4) := by
  rcases hs with rfl | rfl <;> norm_num [touching, sq, form, profile]

theorem centroid_in_second_stage_projection :
    (join (join ((-1,0),0) ((1,0),0) (1/2)) ((0,1/4),0) (1/3)).1 = (0,1/12) := by
  ext <;> norm_num [join, smul_eq_mul]

end

end QuarticFinslerFiveArcs
