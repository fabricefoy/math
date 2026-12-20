import QuarticFinslerChords
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Action gap and length comparison for continuous quadratic energies. -/

noncomputable section
set_option maxHeartbeats 1200000
open Filter Set Metric MeasureTheory
open scoped Topology Interval

namespace KKM.FinslerAction
open KKM.QuarticFinslerThickness (Time t₀ t₁ time time_eq)
open intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
abbrev Path (E : Type*) [TopologicalSpace E] := C(Time,E)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_extend (v : Path E) : Continuous (v ∘ time) :=
  v.continuous.comp (continuous_projIcc (h := zero_le_one))

theorem primitive_eq_sub {X V : Path E}
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (X ∘ time) (V (time t)) (Icc 0 1) t)
    (t : Time) : (∫ s in (0 : ℝ)..(t : ℝ), V (time s)) = X t-X t₀ := by
  change (∫ s in (0 : ℝ)..(t : ℝ), (V ∘ time) s) = _
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0 : ℝ)) (b := (t : ℝ))
    ((continuous_extend X).continuousOn)
    (fun s hs => by
      rw [min_eq_left t.2.1,max_eq_right t.2.1] at hs
      have hh := hX s ⟨hs.1.le,hs.2.le.trans t.2.2⟩
      exact hh.mono_of_mem_nhdsWithin (by
        have hI : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le t.2.2)
        exact mem_nhdsWithin_of_mem_nhds hI))
    ((continuous_extend V).intervalIntegrable _ _)
  simp only [Function.comp_apply] at h
  rw [show time (t : ℝ) = t from time_eq t.2, show time 0 = t₀ from time_eq t₀.2] at h
  exact h

structure Curve (u v : E) where
  position : Path E
  velocity : Path E
  start : position t₀ = u
  finish : position t₁ = v
  deriv : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (position ∘ time) (velocity (time t)) (Icc 0 1) t

def Curve.speed {u v : E} (c : Curve u v) (L : E → E → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (2*L (c.position (time t)) (c.velocity (time t)))

def Curve.length {u v : E} (c : Curve u v) (L : E → E → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, c.speed L t

def Curve.action {u v : E} (c : Curve u v) (L : E → E → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, L (c.position (time t)) (c.velocity (time t))

theorem square_mean_le (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t)^2 ≤ ∫ t in (0 : ℝ)..1, (f t)^2 := by
  let M := ∫ t in (0 : ℝ)..1, f t
  have h := integral_nonneg_of_forall (μ := volume) (a := (0 : ℝ)) (b := 1)
    zero_le_one (fun t => sq_nonneg (f t-M))
  rw [show (fun t => (f t-M)^2) = fun t => f t^2-2*M*f t+M^2 by ext t; ring,
    integral_add ((hf.pow 2 |>.sub (continuous_const.mul hf)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    integral_sub ((hf.pow 2).intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at h
  change _ ≤ _
  simp only [sub_zero,one_smul] at h
  nlinarith only [h,show (∫ t in (0 : ℝ)..1, f t) = M from rfl]

omit [CompleteSpace E] in
private theorem continuous_speed {u v : E} (c : Curve u v) {L : E → E → ℝ}
    (hL : Continuous (fun p : E × E => L p.1 p.2)) :
    Continuous (c.speed L) :=
  (continuous_const.mul (hL.comp ((continuous_extend c.position).prodMk
    (continuous_extend c.velocity)))).sqrt

omit [CompleteSpace E] in
/-- Adding a positive constant to the speed gives a differentiable change
of time, even at a stationary point of the competing path. -/
theorem regularize_speed {u v : E} {L : E → E → ℝ}
    (hLcont : Continuous (fun p : E × E => L p.1 p.2))
    (hHom : ∀ x v (s : ℝ), L x (s • v) = s^2*L x v)
    (c : Curve u v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : Curve u v, range c'.position = range c.position ∧
      ∀ t, c'.speed L t ≤ c.length L+ε := by
  let f (s : ℝ) := c.speed L s+ε
  have hf : Continuous f := (continuous_speed c hLcont).add continuous_const
  have hf₀ (s : ℝ) : ε ≤ f s := by unfold f Curve.speed; linarith [Real.sqrt_nonneg (2*L (c.position (time s)) (c.velocity (time s)))]
  let A (t : ℝ) := ∫ s in (0 : ℝ)..t, f s
  have hA (t : ℝ) : HasDerivAt A (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hStrict : StrictMono A := strictMono_of_deriv_pos fun t => by
    rw [(hA t).deriv]; exact hε.trans_le (hf₀ t)
  have hcA : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have hSurj : Function.Surjective A := by
    intro y
    let T := (|y|+1)/ε
    have hT : 0 < T := by positivity
    have hright : ε*T ≤ A T := by
      have H := intervalIntegral.integral_mono (μ := volume) hT.le ((continuous_const : Continuous fun _ : ℝ => ε).intervalIntegrable _ _)
        (hf.intervalIntegrable _ _) hf₀
      simpa [A,intervalIntegral.integral_const,smul_eq_mul,mul_comm] using H
    have hleft : A (-T) ≤ -(ε*T) := by
      have H := intervalIntegral.integral_mono (μ := volume) (neg_nonpos.mpr hT.le) ((continuous_const : Continuous fun _ : ℝ => ε).intervalIntegrable _ _)
        (hf.intervalIntegrable _ _) hf₀
      have HH : A (-T) = -(∫ s in -T..(0 : ℝ), f s) := intervalIntegral.integral_symm _ _
      rw [HH]
      simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using neg_le_neg H
    have hTeq : ε*T = |y|+1 := by dsimp [T]; field_simp
    have hy : y ∈ Icc (A (-T)) (A T) :=
      ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show -T ≤ T by linarith) hcA.continuousOn hy
    exact ⟨s,hs⟩
  let e := hStrict.orderIsoOfSurjective A hSurj
  let len := A 1
  have hL : len = c.length L+ε := by
    unfold len A f Curve.length
    rw [intervalIntegral.integral_add ((continuous_speed c hLcont).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const]
    simp
  have ha₀ : A 0 = 0 := by simp [A]
  have hLpos : 0 < len := by
    rw [← ha₀]
    exact hStrict zero_lt_one
  let g (t : ℝ) := e.symm (len*t)
  have hg (t : ℝ) : HasDerivAt g (len/f (g t)) t := by
    have hi : HasDerivAt e.symm (f (g t))⁻¹ (len*t) := by
      apply HasDerivAt.of_local_left_inverse (f := A) e.symm.continuous.continuousAt (hA _)
        (hε.trans_le (hf₀ _)).ne'
      exact Eventually.of_forall e.apply_symm_apply
    simpa [g,div_eq_mul_inv,mul_comm,Function.comp_def] using hi.comp t ((hasDerivAt_id t).const_mul len)
  have hg0 : g 0 = 0 := by
    change e.symm (len*0) = 0
    rw [mul_zero,← ha₀]
    exact (e.symm_apply_apply 0).trans ha₀.symm
  have hg1 : g 1 = 1 := by
    change e.symm (len*1) = 1
    rw [mul_one]
    exact e.symm_apply_apply 1
  have hgmono : StrictMono g := e.symm.strictMono.comp (fun x y h => mul_lt_mul_of_pos_left h hLpos)
  have hmaps : MapsTo g (Icc (0 : ℝ) 1) (Icc 0 1) := by
    intro t ht
    exact ⟨hg0 ▸ hgmono.monotone ht.1,hg1 ▸ hgmono.monotone ht.2⟩
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let X : Path E := ⟨fun t : Time => c.position (time (g t)), (continuous_extend c.position).comp
    (hcg.comp continuous_subtype_val)⟩
  let V : Path E := ⟨fun t : Time => (len/f (g t)) • c.velocity (time (g t)),
    (continuous_const.div (hf.comp (hcg.comp continuous_subtype_val))
      (fun t => (hε.trans_le (hf₀ _)).ne')).smul
      ((continuous_extend c.velocity).comp (hcg.comp continuous_subtype_val))⟩
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (X ∘ time) (V (time t)) (Icc 0 1) t := by
    have H := ((c.deriv (g t) (hmaps ht)).hasFDerivWithinAt).comp t
      (hg t).hasDerivWithinAt.hasFDerivWithinAt hmaps
    have H' := H.hasDerivWithinAt
    have H'' : HasDerivWithinAt ((c.position ∘ time) ∘ g)
        ((len/f (g t)) • c.velocity (time (g t))) (Icc 0 1) t := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply] using H'
    have Hvel : V (time t) = (len/f (g t)) • c.velocity (time (g t)) := by
      change (len/f (g (time t))) • c.velocity (time (g (time t))) = _
      rw [show (time t : ℝ) = t from congrArg Subtype.val (time_eq ht)]
    rw [Hvel]
    refine H''.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    change c.position (time (g (time s))) = c.position (time (g s))
    rw [show (time s : ℝ) = s from congrArg Subtype.val (time_eq hs)]
  have hstart : X t₀ = u := by
    change c.position (time (g 0)) = _
    rw [hg0,show time 0 = t₀ from time_eq t₀.2,c.start]
  have hfinish : X t₁ = v := by
    change c.position (time (g 1)) = _
    rw [hg1,show time 1 = t₁ from time_eq t₁.2,c.finish]
  let c' : Curve u v := ⟨X,V,hstart,hfinish,hX⟩
  refine ⟨c',?_ ,?_⟩
  · apply Subset.antisymm
    · rintro p ⟨t,rfl⟩
      exact ⟨time (g t),rfl⟩
    · rintro p ⟨t,rfl⟩
      have H := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hcg.continuousOn
      rw [hg0,hg1] at H
      obtain ⟨s,hs,hsg⟩ := H t.2
      refine ⟨⟨s,hs⟩,?_⟩
      change c.position (time (g s)) = c.position t
      rw [hsg,show time (t : ℝ) = t from time_eq t.2]
  · intro t
    let s := g (time t)
    have hfs := hε.trans_le (hf₀ s)
    have hpos : 0 ≤ len/f s := (div_pos hLpos hfs).le
    change Real.sqrt (2*L (c.position (time s)) ((len/f s) • c.velocity (time s))) ≤ _
    rw [hHom,show ∀ x y : ℝ, 2*(x*y) = x*(2*y) by intros; ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg hpos,← hL]
    change len/f s * c.speed L s ≤ len
    rw [div_mul_eq_mul_div,div_le_iff₀ hfs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) hLpos.le

/-- A bound on the squared uniform distance after regularizing the time
parameter of a competitor without changing its image. -/
def ImageEstimate {u v : E} (L : E → E → ℝ) (c c' : Curve u v) : Prop :=
  ∀ ε > (0 : ℝ), ∃ d : Curve u v, range d.position = range c'.position ∧
    ∀ t : Time, dist (c.position t) (d.position t)^2 ≤
      4*((c'.length L+ε)^2-(c.length L)^2)

/-- A constant-energy curve with a quadratic action gap minimizes length,
with uniqueness of its image even among paths that come to rest. -/
theorem length_minimizer_with_image_estimate {u v : E} (c : Curve u v)
    {L : E → E → ℝ} {U : Set E}
    (hLcont : Continuous (fun p : E × E => L p.1 p.2))
    (hHom : ∀ x v (s : ℝ), L x (s • v) = s^2*L x v)
    (hnn : ∀ x ∈ U, ∀ v, 0 ≤ L x v)
    (hcU : range c.position ⊆ U)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, L (c.position (time t)) (c.velocity (time t)) =
      L u (c.velocity t₀))
    (hgap : ∀ d : Curve u v, range d.position ⊆ U →
      (∫ t in (0 : ℝ)..1, ‖(d.velocity-c.velocity) (time t)‖^2)/8 ≤ d.action L-c.action L)
    (c' : Curve u v) (hc'U : range c'.position ⊆ U) :
    c.length L ≤ c'.length L ∧
      ((c.length L = c'.length L → range c.position = range c'.position) ∧
      ImageEstimate L c c') := by
  classical
  let k := L u (c.velocity t₀)
  have hk : 0 ≤ k := by
    have hu := hcU (mem_range_self t₀)
    rw [c.start] at hu
    exact hnn _ hu _
  have path_energy_continuous (d : Curve u v) :
      Continuous (fun t => L (d.position (time t)) (d.velocity (time t))) :=
    hLcont.comp ((continuous_extend d.position).prodMk (continuous_extend d.velocity))
  have hLength : c.length L = Real.sqrt (2*k) := by
    unfold Curve.length
    have H : Set.EqOn (c.speed L) (fun _ => Real.sqrt (2*k)) (uIcc (0 : ℝ) 1) := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simp only [Curve.speed,hc t ht,k]
    rw [integral_congr H,intervalIntegral.integral_const,sub_zero,one_smul]
  have hA : c.action L = k := by
    unfold Curve.action
    have H : Set.EqOn (fun t => L (c.position (time t)) (c.velocity (time t)))
      (fun _ => k) (uIcc (0 : ℝ) 1) := fun t ht => hc t (by rwa [uIcc_of_le zero_le_one] at ht)
    rw [integral_congr H,intervalIntegral.integral_const,sub_zero,one_smul]
  have hA' : c.action L = (c.length L)^2/2 := by rw [hA,hLength,Real.sq_sqrt (by positivity)]; ring
  have hnon (d : Curve u v) : 0 ≤ d.length L := integral_nonneg_of_forall zero_le_one
    fun t => Real.sqrt_nonneg _
  have hreg (ε : ℝ) (hε : 0 < ε) : ∃ d : Curve u v, range d.position = range c'.position ∧
      (∫ t in (0 : ℝ)..1, ‖(d.velocity-c.velocity) (time t)‖^2)/8 ≤
        (c'.length L+ε)^2/2 - (c.length L)^2/2 := by
    obtain ⟨d,hdr,hds⟩ := regularize_speed hLcont hHom c' hε
    have hdU : range d.position ⊆ U := by rw [hdr]; exact hc'U
    have ha : d.action L ≤ (c'.length L+ε)^2/2 := by
      unfold Curve.action
      refine (intervalIntegral.integral_mono zero_le_one ((path_energy_continuous d).intervalIntegrable _ _)
        ((continuous_const : Continuous fun _ : ℝ => (c'.length L+ε)^2/2).intervalIntegrable _ _) ?_).trans_eq ?_
      · intro t
        have hnn' : 0 ≤ 2*L (d.position (time t)) (d.velocity (time t)) :=
          mul_nonneg (by norm_num) (hnn _ (hdU (mem_range_self _)) _)
        have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hds t) 2
        simp only [Curve.speed] at H
        rw [Real.sq_sqrt hnn'] at H
        linarith
      · simp
    exact ⟨d,hdr,(hgap d hdU).trans (sub_le_sub ha hA'.ge)⟩
  have hmin : c.length L ≤ c'.length L := by
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    let ε := (c.length L-c'.length L)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨d,_,hd⟩ := hreg ε hε
    have hd₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume)
      (a := (0 : ℝ)) (b := 1) zero_le_one (fun t => sq_nonneg (‖(d.velocity-c.velocity) (time t)‖))
    have HH : (c'.length L+ε)^2 < (c.length L)^2 :=
      pow_lt_pow_left₀ (by dsimp [ε]; linarith only [hlt]) (add_nonneg (hnon c') hε.le) (by decide : 2 ≠ 0)
    linarith
  have himage : ImageEstimate L c c' := by
    intro ε hε
    obtain ⟨d,hr,hd⟩ := hreg ε hε
    let f (t : ℝ) := ‖(d.velocity-c.velocity) (time t)‖
    have hf : Continuous f := (continuous_extend _).norm
    have hmean := square_mean_le f hf
    let M := ∫ t in (0 : ℝ)..1, f t
    have hM : 0 ≤ M := intervalIntegral.integral_nonneg_of_forall zero_le_one fun t => norm_nonneg _
    have hMsq : M^2 ≤ 4*((c'.length L+ε)^2-(c.length L)^2) := by
      change M^2 ≤ _ at hmean
      change (∫ t in (0 : ℝ)..1, f t^2)/8 ≤ _ at hd
      linarith only [hmean,hd]
    refine ⟨d,hr,fun t => ?_⟩
    have H := primitive_eq_sub (X := d.position-c.position) (V := d.velocity-c.velocity)
      (fun t ht => (d.deriv t ht).sub (c.deriv t ht)) t
    simp only [ContinuousMap.sub_apply,d.start,c.start,sub_self,sub_zero] at H
    rw [dist_comm,dist_eq_norm,← H]
    change ‖∫ s in (0 : ℝ)..(t : ℝ), (d.velocity-c.velocity) (time s)‖^2 ≤ _
    have H' := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) t.2.1).trans
      (integral_mono_interval le_rfl t.2.1 t.2.2
        (Eventually.of_forall fun s => norm_nonneg ((d.velocity-c.velocity) (time s)))
        (hf.intervalIntegrable _ _))
    exact (pow_le_pow_left₀ (norm_nonneg _) H' 2).trans hMsq
  refine ⟨hmin,?_,himage⟩
  intro he
  have hClose (η : ℝ) (hη : 0 < η) : ∃ d : Curve u v, range d.position = range c'.position ∧
      ∀ t : Time, dist (c.position t) (d.position t) < η := by
    let ε := min 1 (η^2/(8*(c.length L+1)))
    have hε : 0 < ε := lt_min zero_lt_one (div_pos (sq_pos_of_pos hη) (by linarith [hnon c]))
    have hε₁ : ε ≤ 1 := min_le_left _ _
    have hε₂ : ε ≤ η^2/(8*(c.length L+1)) := min_le_right _ _
    have hbound := (le_div_iff₀ (show 0 < 8*(c.length L+1) by linarith [hnon c])).1 hε₂
    obtain ⟨d,hr,hd⟩ := himage ε hε
    refine ⟨d,hr,fun t => ?_⟩
    have ht := hd t
    rw [← he] at ht
    have H : dist (c.position t) (d.position t)^2 < η^2 := by
      nlinarith only [ht,hbound,mul_le_mul_of_nonneg_left hε₁ hε.le,sq_pos_of_pos hη]
    exact lt_of_not_ge (fun hle => (not_le_of_gt H) (pow_le_pow_left₀ hη.le hle 2))
  have hleft : IsClosed (range c.position) := (isCompact_range c.position.continuous).isClosed
  have hright : IsClosed (range c'.position) := (isCompact_range c'.position.continuous).isClosed
  apply Subset.antisymm
  · rintro p ⟨t,rfl⟩
    rw [← hright.closure_eq,Metric.mem_closure_iff]
    intro η hη
    obtain ⟨d,hr,hclose⟩ := hClose η hη
    exact ⟨d.position t,by rw [← hr]; exact mem_range_self t,hclose t⟩
  · intro p hp
    rw [← hleft.closure_eq,Metric.mem_closure_iff]
    intro η hη
    obtain ⟨d,hr,hclose⟩ := hClose η hη
    rw [← hr] at hp
    obtain ⟨t,rfl⟩ := hp
    exact ⟨c.position t,mem_range_self t,by rw [dist_comm]; exact hclose t⟩

/-- A constant-energy curve with a quadratic action gap minimizes length,
with uniqueness of its image even among paths that come to rest. -/
theorem length_minimizer_of_action_gap {u v : E} (c : Curve u v)
    {L : E → E → ℝ} {U : Set E}
    (hLcont : Continuous (fun p : E × E => L p.1 p.2))
    (hHom : ∀ x v (s : ℝ), L x (s • v) = s^2*L x v)
    (hnn : ∀ x ∈ U, ∀ v, 0 ≤ L x v)
    (hcU : range c.position ⊆ U)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, L (c.position (time t)) (c.velocity (time t)) =
      L u (c.velocity t₀))
    (hgap : ∀ d : Curve u v, range d.position ⊆ U →
      (∫ t in (0 : ℝ)..1, ‖(d.velocity-c.velocity) (time t)‖^2)/8 ≤ d.action L-c.action L)
    (c' : Curve u v) (hc'U : range c'.position ⊆ U) :
    c.length L ≤ c'.length L ∧
      (c.length L = c'.length L → range c.position = range c'.position) := by
  obtain ⟨hmin,heq,_⟩ := length_minimizer_with_image_estimate c hLcont hHom hnn hcU hc hgap c' hc'U
  exact ⟨hmin,heq⟩

end KKM.FinslerAction
