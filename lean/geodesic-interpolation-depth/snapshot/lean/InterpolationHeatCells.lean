import InterpolationHeatDeriv
/-! Mesh cells, including the last one. The corner may be either endpoint. Only interior time derivatives are required. -/

open scoped Classical Topology
open Real Set
noncomputable section
namespace InterpolationHeat
variable {r start t s dt b jump : ℝ}

theorem ray_zero (x d : Pt) : ray x d 0 = x := by ext; simp [ray]
theorem ray_one (x d : Pt) : ray x d 1 = x+d := by ext; simp [ray]

lemma sq_entry (d : Pt) (i : Bool × Bool) : |outer d i| ≤ sqr d := composition d i

lemma diff_half (v : Cell r start t) (x d : Pt) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hs : t ≤ s) (h₂ : s ≤ 2) (hc : s-t ≤ 1) :
    ∀ i, |(half r start s (ray x d u)-half r start t x) i| ≤
      20/r^3*√(sqr d)+10/r^4*(s-t) := by
  intro i
  rw [Pi.sub_apply]
  exact (abs_sub_le _ (half r start s x i) _).trans
    (add_le_add (half_space ⟨v.pos,v.start_le,h₂⟩ x d hu i) (half_time v x hs h₂ hc i))

/-- Spatial cost on the full corrected segment, using the realized displacement. -/
lemma spatial_upper (v : Cell r start t) {x D : Pt} {B : Tensor} (he : entry B ≤ b)
    (hj : √(sqr D) ≤ jump) (hs : t ≤ s) (h₂ : s ≤ 2) (hc : s-t ≤ 1)
    (dt' : s-t = dt) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    second r start s (ray x D u) D B ≤ 2*(half r start t x ⬝ᵥ outer D) +
      2*(10^5*(jump/r^3+(b+dt)/r^4)*sqr D) := by
  have hr := v.pos
  have hd := sqr_nonneg D
  have hb := (abs_nonneg _).trans (entry_bounded he (false,false))
  have hj' := (sqrt_nonneg _).trans hj
  have ht : 0 ≤ dt := dt' ▸ sub_nonneg.mpr hs
  have h := (le_abs_self _).trans (cauchy_box _ _ (diff_half v x D hu hs h₂ hc) (sq_entry D))
  have g := (neg_le_abs _).trans (cauchy_box _ _ (fourth_bound ⟨hr,v.start_le,h₂⟩
    (ray x D u) D) (entry_bounded he))
  rw [sub_dotProduct,dt'] at h
  have hm := mul_le_mul_of_nonneg_right hj hd
  have h₁ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (r^3)⁻¹)
  unfold second
  simp only [div_eq_mul_inv] at *
  linarith only [h,g,h₁,show 0 ≤ jump*(r^3)⁻¹*sqr D by positivity,
    show 0 ≤ dt*(r^4)⁻¹*sqr D by positivity,show 0 ≤ b*(r^4)⁻¹*sqr D by positivity]

def speed (t start : ℝ) := if t < start then (1:ℝ) else 0
def travel (t dt u : ℝ) := t+u*dt

lemma time_slope (v : Cell r start t) (x : Pt) {B : Tensor} (he : entry B ≤ b)
    (hd : 0 < dt) (hd' : dt ≤ 1) (h₂ : t+dt ≤ 2) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    {w : ℝ} (hw : w=0 ∨ w=1) :
    (endV r start (travel t dt u) x w-endH r start (travel t dt u) x w ⬝ᵥ B)*dt ≤
      10^5*((b+dt)/r^4)*dt - dt*(half r start t x ⬝ᵥ diag) := by
  let z := travel t dt u
  have h₁ : 0 ≤ z-t := by unfold z travel; linarith [mul_nonneg hu.1 hd.le]
  have h₃ : z-t ≤ dt := by unfold z travel; linarith [mul_le_of_le_one_left hd.le hu.2]
  have vz : Cell r start z := ⟨v.pos,v.start_le,by linarith⟩
  have ep := (abs_nonneg _).trans (entry_bounded he (false,false))
  have hh := (neg_le_abs _).trans (cauchy_box _ _ (endH_bound vz x hw) (entry_bounded he))
  have hg := (neg_le_abs _).trans (cauchy_box _ _
    (half_time v x (by linarith : t ≤ z) vz.time_le (by linarith)) diag_le)
  change -((half r start z x - half r start t x) ⬝ᵥ diag) ≤ _ at hg
  rw [sub_dotProduct] at hg
  have hdisk := endV_le vz x hw
  have hr := v.pos
  have aux : endV r start z x w - endH r start z x w ⬝ᵥ B ≤
      10^5*((b+dt)/r^4) - half r start t x ⬝ᵥ diag := by
    simp only [div_eq_mul_inv] at *
    linarith only [hdisk,hh,hg,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (r^4)⁻¹),
      show 0 ≤ b*(r^4)⁻¹ by positivity,show 0 ≤ dt*(r^4)⁻¹ by positivity]
  exact (mul_le_mul_of_nonneg_right aux hd.le).trans (by ring_nf; exact le_rfl)

lemma time_path (v : Cell r start t) (x : Pt) (B : Tensor)
    (hd : 0 < dt) (h₂ : t+dt ≤ 2) :
    ContinuousOn (fun u => shade r start (travel t dt u) x B) (Icc 0 1) := by
  have cont (m : ℕ) : ContinuousOn (fun u => U m r start (travel t dt u) x) (Icc 0 1) := by
    intro u hu
    have vz : Cell r start (travel t dt u) :=
      ⟨v.pos,v.start_le,by unfold travel; linarith [mul_le_of_le_one_left hd.le hu.2]⟩
    let L := fun q => lo r start (travel t dt q)
    let R := fun q => hi r (travel t dt q)
    have hL : ContinuousAt L u := by unfold L lo travel; fun_prop
    have hR : ContinuousAt R u := by unfold R hi travel; fun_prop
    have dl := intervalIntegral.integral_hasDerivAt_left (ki m (sqr x) vz.pl vz.pu)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun _ ha => kc m _ ha) _ vz.pl)
      (kc _ _ vz.pl)
    have dr := intervalIntegral.integral_hasDerivAt_right (ki m (sqr x) vz.pl vz.pu)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun _ ha => kc m _ ha) _ vz.pu)
      (kc _ _ vz.pu)
    have l' : HasDerivAt (fun q => ∫ a in q..R u, K m (sqr x) a)
        (-K m (sqr x) (L u)) (L u) := dl
    have r' : HasDerivAt (fun q => ∫ a in L u..q, K m (sqr x) a)
        (K m (sqr x) (R u)) (R u) := dr
    have h := ((l'.continuousAt.comp hL).add (r'.continuousAt.comp hR)).sub
      (continuousAt_const (y:=M m (sqr x) (L u) (R u)))
    apply ContinuousAt.continuousWithinAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hL.eventually (lt_mem_nhds vz.pl),hR.eventually (lt_mem_nhds vz.pu)] with a ha hb
    dsimp only [Function.comp_def,U,M]
    rw [← intervalIntegral.integral_add_adjacent_intervals (ki m (sqr x) ha vz.pl) (ki m _ vz.pl vz.pu),
      add_right_comm,add_sub_cancel_right, intervalIntegral.integral_add_adjacent_intervals
        (ki m _ ha vz.pl) (ki m _ vz.pl hb)]
  simp only [shade,pot_eq,half,dotProduct]
  exact (cont 0).sub (continuousOn_finset_sum _ fun i _ =>
    (((continuousOn_const.mul (cont 2)).sub (continuousOn_const.mul (cont 1))).mul continuousOn_const))

lemma cell_side {k j : ℕ} (hj : 0 < dt) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hs : start = k*dt) (ht : t = j*dt) :
    (travel t dt u < start ∧ speed (travel t dt u) start=1) ∨
    (start < travel t dt u ∧ speed (travel t dt u) start=0) := by
  rcases lt_or_le j k with h | h
  · have hjk : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    have hh : travel t dt u < start := by
      unfold travel; rw [hs,ht]
      linarith [mul_le_mul_of_nonneg_right hjk hj.le,mul_lt_mul_of_pos_right hu.2 hj]
    exact Or.inl ⟨hh,if_pos hh⟩
  · have hjk : (k:ℝ) ≤ j := by exact_mod_cast h
    have hh : start < travel t dt u := by
      unfold travel; rw [hs,ht]
      linarith [mul_le_mul_of_nonneg_right hjk hj.le,mul_pos hu.1 hj]
    exact Or.inr ⟨hh,if_neg (not_lt.mpr hh.le)⟩

/-- The time corner is a mesh point. Intermediate times use its appropriate face. -/
lemma cell_chain (v : Cell r start t) (x : Pt) (B : Tensor)
    (hd : 0 < dt) (h₂ : t+dt ≤ 2) {k j : ℕ}
    (hs : start = k*dt) (ht : t = j*dt) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => shade r start (travel t dt z) x B)
      ((endV r start (travel t dt u) x (speed (travel t dt u) start)-
      endH r start (travel t dt u) x (speed (travel t dt u) start) ⬝ᵥ B)*dt) u := by
  have hz : Cell r start (travel t dt u) :=
    ⟨v.pos,v.start_le,by unfold travel; linarith [mul_le_of_le_one_left hd.le hu.2.le]⟩
  have hside := cell_side hd hu hs ht
  have hw : speed (travel t dt u) start=0 ∨ speed (travel t dt u) start=1 := by
    rcases hside with hh|hh
    · exact Or.inr hh.2
    · exact Or.inl hh.2
  have du : HasDerivAt (travel t dt) dt u := by
    convert ((hasDerivAt_id' u).mul_const dt).const_add t using 1
    simp
  exact (cell_deriv hz x B hw hside).comp u du

lemma spatial_cost (v : Cell r start t) (d : Pt) {B : Tensor} (he : entry B ≤ b)
    (hj : √(sqr d) ≤ jump) (h₂ : t+dt ≤ 2) (hd : 0 < dt) (hc : dt ≤ 1)
    (x : Pt) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    second r start (t+dt) (ray x d u) d B ≤ 2*(half r start t x ⬝ᵥ outer d) +
      2*(10^5*(jump/r^3+(b+dt)/r^4)*sqr d) :=
  spatial_upper v he hj (by linarith) h₂ (by linarith) (by ring) (Ioo_subset_Icc_self hu)

lemma bracket_shift (H Q : Tensor) (dt : ℝ) :
    H ⬝ᵥ (Q-dt • diag) = H ⬝ᵥ Q - dt*(H ⬝ᵥ diag) := by
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]

end InterpolationHeat
