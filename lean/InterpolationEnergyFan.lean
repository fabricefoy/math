import InterpolationTriangleComparison
import ManifoldLength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! CAT(0) energy excess, two-stage fan approximation, and replay of a finite tree. -/

open Set MeasureTheory
open scoped unitInterval

namespace KKM.InterpolationTreeClipping

open HullStageDescent

noncomputable section

/-- Cauchy–Schwarz on an interval, including the interval of length zero. -/
theorem integral_speed_sq_le_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hsq : IntervalIntegrable (fun s => f s^2) volume a b) :
    (∫ s in a..b, f s)^2 ≤ (b-a) * ∫ s in a..b, f s^2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let L := b-a
  let A := ∫ s in a..b, f s
  have he : (∫ s in a..b, (L*f s-A)^2) =
      L^2 * (∫ s in a..b, f s^2) - 2*L*A*A + A^2*L := by
    simp_rw [show ∀ s, (L*f s-A)^2 = (L^2*f s^2-2*L*A*f s)+A^2 from
      fun _ => by ring]
    rw [intervalIntegral.integral_add ((hsq.const_mul _).sub (hf.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (hsq.const_mul _) (hf.const_mul _)]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm (b-a)]
    rfl
  have hn := intervalIntegral.integral_nonneg (μ := volume) hab.le (fun s _ => sq_nonneg (L*f s-A))
  rw [he] at hn
  change A^2 ≤ L * _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  change L*A^2 ≤ L * (L * _)
  linarith only [hn]

theorem integral_speed_sq_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ s in a..b, f s)^2 ≤ (b-a) * ∫ s in a..b, f s^2 :=
  integral_speed_sq_le_of_intervalIntegrable hab
    (hf.intervalIntegrable_of_Icc hab) ((hf.pow 2).intervalIntegrable_of_Icc hab)

variable {X : Type*} [MetricSpace X] {g : Interpolation X}

/-- Prefix and suffix integrals of a square-integrable speed bound
control the distance to the corresponding fraction of the chord. -/
theorem chord_energy_excess_of_intervalIntegrable (hcat : CatZeroVertexComparison g)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hsq : IntervalIntegrable (fun s => f s^2) volume 0 1)
    {x y z : X} (t : I)
    (hx : dist z x ≤ intervalIntegral f 0 t.val volume)
    (hy : dist z y ≤ intervalIntegral f t.val 1 volume) :
    dist z (g.interp x y t)^2 ≤
      (t : ℝ)*(1-(t : ℝ))*((intervalIntegral (fun s => f s^2) 0 1 volume)-dist x y^2) := by
  let u : ℝ := t
  have hu : 0 ≤ u := t.prop.1
  have hu' : u ≤ 1 := t.prop.2
  have hleft : uIcc 0 u ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hu, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hu'
  have hright : uIcc u 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hu', uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left hu
  have hxs := (pow_le_pow_left₀ dist_nonneg hx 2).trans
    (integral_speed_sq_le_of_intervalIntegrable hu (hf.mono_set hleft) (hsq.mono_set hleft))
  have hys := (pow_le_pow_left₀ dist_nonneg hy 2).trans
    (integral_speed_sq_le_of_intervalIntegrable hu' (hf.mono_set hright) (hsq.mono_set hright))
  have hsplit : (intervalIntegral (fun s => f s^2) 0 u volume) + (intervalIntegral (fun s => f s^2) u 1 volume) = intervalIntegral (fun s => f s^2) 0 1 volume :=
    intervalIntegral.integral_add_adjacent_intervals (hsq.mono_set hleft) (hsq.mono_set hright)
  have h1 := mul_le_mul_of_nonneg_left hxs (sub_nonneg.mpr hu')
  have h2 := mul_le_mul_of_nonneg_left hys hu
  have hc := hcat z x y t
  rw [dist_comm (g.interp x y t) z, dist_comm x z, dist_comm y z] at hc
  simp only [euclideanModelSq] at hc
  change dist z (g.interp x y t)^2 ≤ u*(1-u)*_
  change _ ≤ (1-u)*dist z x^2+u*dist z y^2-(1-u)*u*dist x y^2 at hc
  rw [← hsplit]
  linarith only [h1,h2,hc]

theorem chord_energy_excess (hcat : CatZeroVertexComparison g)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {x y z : X} (t : I)
    (hx : dist z x ≤ intervalIntegral f 0 t.val volume)
    (hy : dist z y ≤ intervalIntegral f t.val 1 volume) :
    dist z (g.interp x y t)^2 ≤
      (t : ℝ)*(1-(t : ℝ))*((intervalIntegral (fun s => f s^2) 0 1 volume)-dist x y^2) :=
  chord_energy_excess_of_intervalIntegrable hcat
    (hf.intervalIntegrable_of_Icc zero_le_one) ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one)
    t hx hy

section RiemannianPiece

open KKM.ManifoldLength KKM.NormalChartLength

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M] {A : MetricAtlas ι E M} {x y : M}

private def pieceWindow (P : Piece A x y) (r s : I) (hrs : r ≤ s) :
    Piece A (P.pos r) (P.pos s) := by
  let d : ℝ := (s : ℝ)-r
  let reparam (t : ℝ) := d*t+r
  have hd : 0 ≤ d := sub_nonneg.mpr hrs
  have hm : MapsTo reparam (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have hl := mul_nonneg hd ht.1
    have hu := mul_le_mul_of_nonneg_left ht.2 hd
    change 0 ≤ d*t+r ∧ d*t+r ≤ 1
    constructor
    · linarith only [hl,r.prop.1]
    · dsimp [d] at hu ⊢
      linarith only [hu,s.prop.2]
  have hr := P.curve.mem r.prop
  have hs := P.curve.mem s.prop
  refine ⟨P.index,(A.chart P.index).map_target hr,(A.chart P.index).map_target hs,
    ⟨fun t => P.curve.pos (reparam t), fun t => d • P.curve.vel (reparam t),?_,?_,?_,?_,?_⟩⟩
  · simpa only [reparam,mul_zero,zero_add,Piece.pos] using ((A.chart P.index).right_inv hr).symm
  · have hreparam : reparam 1 = (s : ℝ) := by dsimp [reparam,d]; ring
    simpa only [hreparam,Piece.pos] using ((A.chart P.index).right_inv hs).symm
  · exact P.curve.mem.comp hm
  · intro t ht
    have hreparam : HasDerivWithinAt reparam d (Icc 0 1) t := by
      simpa only [reparam,id_eq,mul_one] using (((hasDerivAt_id t).const_mul d).add_const (r : ℝ)).hasDerivWithinAt
    exact (P.curve.deriv _ (hm ht)).scomp t hreparam hm
  · exact continuousOn_const.smul (P.curve.vel_cont.comp
      (((continuous_const.mul continuous_id).add continuous_const).continuousOn) hm)

def pieceSpeed (P : Piece A x y) (t : ℝ) : ℝ :=
  Real.sqrt ((A.metric P.index).g (P.curve.pos t) (P.curve.vel t) (P.curve.vel t))

/-- Every subpath dominates the distance of its own endpoints for the
atlas path-length distance. Zero duration is allowed. -/
theorem dist_le_piece_window
    (hdist : ∀ u v, dist u v = A.pathLengthDistance u v)
    (P : Piece A x y) (r s : I) (hrs : r ≤ s) :
    dist (P.pos r) (P.pos s) ≤ intervalIntegral (pieceSpeed P) r.val s.val volume := by
  let d : ℝ := (s : ℝ)-r
  have hd : 0 ≤ d := sub_nonneg.mpr hrs
  have hlen : (pieceWindow P r s hrs).length =
      intervalIntegral (pieceSpeed P) r.val s.val volume := by
    change (∫ t in (0 : ℝ)..1, Real.sqrt ((A.metric P.index).g (P.curve.pos (d*t+r))
      (d • P.curve.vel (d*t+r)) (d • P.curve.vel (d*t+r)))) = _
    calc
      _ = ∫ t in (0 : ℝ)..1, d * pieceSpeed P (d*t+r) := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [pieceSpeed, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
        rw [Real.sqrt_mul (mul_nonneg hd hd), ← pow_two, Real.sqrt_sq hd]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, d, sub_add_cancel] using
          (intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (pieceSpeed P)
            d (r : ℝ))
  rw [hdist, ← hlen]
  exact A.pathLengthDistance_le_piece (pieceWindow P r s hrs)

end RiemannianPiece

/-- Control of one lifted base chord. The last two inequalities express
that the subpath lengths dominate the corresponding ambient distances. -/
structure LiftChordSpeed {B : Type*} [MetricSpace B] (base : Interpolation B)
    (lift : B → X) (ε : ℝ) (x y : B) (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f (Icc 0 1)
  square_bound : ∀ s ∈ Icc (0 : ℝ) 1, f s^2 ≤ (1+ε^2)*dist x y^2
  left_length : ∀ t : I, dist (lift (base.interp x y t)) (lift x) ≤ intervalIntegral f 0 t.val volume
  right_length : ∀ t : I, dist (lift (base.interp x y t)) (lift y) ≤ intervalIntegral f t.val 1 volume

/-- The prefix and suffix conditions follow from the atlas distance
whenever the lifted curve is given as one chart piece. -/
theorem LiftChordSpeed.of_piece {B E ι : Type*} [MetricSpace B] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : ManifoldLength.MetricAtlas ι E X}
    {base : Interpolation B} {lift : B → X} {ε : ℝ} {x y : B}
    (hdist : ∀ u v, dist u v = A.pathLengthDistance u v)
    (P : ManifoldLength.Piece A (lift x) (lift y))
    (hpos : ∀ t : I, P.pos t = lift (base.interp x y t))
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, pieceSpeed P s ^ 2 ≤ (1+ε^2)*dist x y^2) :
    LiftChordSpeed base lift ε x y (pieceSpeed P) := by
  refine ⟨?_,hbound,?_,?_⟩
  · exact Real.continuous_sqrt.comp_continuousOn
      (((ManifoldLength.metric_continuousOn A P.index).comp
        (fun t ht => (P.curve.deriv t ht).continuousWithinAt) P.curve.mem).clm_apply
        P.curve.vel_cont |>.clm_apply P.curve.vel_cont)
  · intro t
    rw [← hpos t, dist_comm]
    have h := dist_le_piece_window hdist P (0 : I) t t.prop.1
    change dist (P.pos 0) (P.pos t) ≤ _ at h
    simpa only [P.start] using h
  · intro t
    rw [← hpos t]
    have h := dist_le_piece_window hdist P t (1 : I) t.prop.2
    change dist (P.pos t) (P.pos 1) ≤ _ at h
    simpa only [P.finish] using h

/-- A lifted base chord with relative speed-squared excess at most ε²
is within ε times half the base chord length of the ambient chord. -/
theorem lifted_chord_dist_le {B : Type*} [MetricSpace B] {base : Interpolation B}
    {lift : B → X} (hcat : CatZeroVertexComparison g) {ε : ℝ} (hε : 0 ≤ ε)
    {x y : B} (hproj : dist x y ≤ dist (lift x) (lift y))
    {f : ℝ → ℝ} (hf : LiftChordSpeed base lift ε x y f) (t : I) :
    dist (lift (base.interp x y t)) (g.interp (lift x) (lift y) t) ≤ ε * dist x y / 2 := by
  have hcmp := chord_energy_excess hcat hf.continuous t (hf.left_length t) (hf.right_length t)
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((hf.continuous.pow 2).intervalIntegrable_of_Icc zero_le_one)
    (intervalIntegrable_const (c := (1+ε^2)*dist x y^2)) hf.square_bound
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at he
  have hd := pow_le_pow_left₀ dist_nonneg hproj 2
  have hgap : (intervalIntegral (fun s => f s^2) 0 1 volume)-dist (lift x) (lift y)^2 ≤ ε^2*dist x y^2 := by
    linarith only [he,hd]
  let u : ℝ := t
  have hu : 0 ≤ u := t.prop.1
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr t.prop.2
  apply le_of_sq_le_sq _ (by positivity)
  refine hcmp.trans ((mul_le_mul_of_nonneg_left hgap (mul_nonneg hu hu')).trans ?_)
  have hfactor : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
  calc
    _ ≤ (1/4)*(ε^2*dist x y^2) := mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = _ := by ring

/-- Integrating the squared speed of the lifted chord only needs the
pointwise excursion in the added metric component. -/
theorem zero_height_speed_square {d ε twist : ℝ}
    (ht : |twist| ≤ ε*d) :
    (Real.sqrt (d^2+twist^2))^2 ≤ (1+ε^2)*d^2 := by
  rw [Real.sq_sqrt (by positivity)]
  have hs := pow_le_pow_left₀ (abs_nonneg twist) ht 2
  rw [sq_abs] at hs
  linarith only [hs, show (ε*d)^2 = ε^2*d^2 by ring]

/-- Coefficient bound for the cutoff one-form on a base velocity normalized
by the upper half-space height. -/
theorem oscillatory_twist_le {a δ cutoff θ v w d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hχ : |cutoff| ≤ 1) (hv : v^2+w^2 = d^2) :
    |a*δ^2*cutoff*(-(Real.sin (2*θ)/2)*v + Real.sin θ*w)| ≤ (3/2)*a*δ^2*d := by
  have h₁ : |v| ≤ d := by
    apply le_of_sq_le_sq _ hd
    rw [sq_abs]
    linarith only [hv,sq_nonneg w]
  have h₂ : |w| ≤ d := by
    apply le_of_sq_le_sq _ hd
    rw [sq_abs]
    linarith only [hv,sq_nonneg v]
  have haδ : 0 ≤ a*δ^2 := mul_nonneg ha (sq_nonneg _)
  have h : |-(Real.sin (2*θ)/2)*v + Real.sin θ*w| ≤ d/2+d := by
    calc
      _ ≤ |-(Real.sin (2*θ)/2)*v|+|Real.sin θ*w| := abs_add_le _ _
      _ = (|Real.sin (2*θ)|/2)* |v|+|Real.sin θ| * |w| := by
        simp [abs_mul,abs_div]
      _ ≤ (1/2)*d+1*d := by
        gcongr <;> exact Real.abs_sin_le_one _
      _ = _ := by ring
  calc
    _ = (a*δ^2)* |cutoff| * |-(Real.sin (2*θ)/2)*v + Real.sin θ*w| := by
      simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg (sq_nonneg δ)]
    _ ≤ (a*δ^2)*1*(d/2+d) := by gcongr
    _ = _ := by ring

/-- Apply the cutoff one-form bound to a lifted chart path. The speed
identity is the zero-height restriction of the oscillatory metric. -/
theorem LiftChordSpeed.of_oscillatory_piece {B E ι : Type*} [MetricSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : ManifoldLength.MetricAtlas ι E X}
    {base : Interpolation B} {lift : B → X} {x y : B} {a δ : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ u v, dist u v = A.pathLengthDistance u v)
    (P : ManifoldLength.Piece A (lift x) (lift y))
    (hpos : ∀ t : I, P.pos t = lift (base.interp x y t))
    {cutoff phase v w : ℝ → ℝ}
    (hχ : ∀ s ∈ Icc (0 : ℝ) 1, |cutoff s| ≤ 1)
    (hbase : ∀ s ∈ Icc (0 : ℝ) 1, v s^2+w s^2 = dist x y^2)
    (hspeed : ∀ s ∈ Icc (0 : ℝ) 1, pieceSpeed P s = Real.sqrt
      (dist x y^2+(a*δ^2*cutoff s*(-(Real.sin (2*phase s)/2)*v s + Real.sin (phase s)*w s))^2)) :
    LiftChordSpeed base lift ((3/2)*a*δ^2) x y (pieceSpeed P) := by
  apply of_piece hdist P hpos
  intro s hs
  rw [hspeed s hs]
  exact zero_height_speed_square (oscillatory_twist_le ha dist_nonneg (hχ s hs) (hbase s hs))

/-- Follow the same two interpolation fractions as the base fan. Both
endpoints of its second segment are in the first interpolation stage. -/
theorem lift_fan_mem_stage_two {B : Type*} [MetricSpace B] {base : Interpolation B}
    {lift : B → X} {K ε D : ℝ} (hc : SquareComparison g K) (hs : EndpointSpeed g)
    (hcat : CatZeroVertexComparison g) (hε : 0 ≤ ε) {C : Set B}
    (hproj : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (lift x) (lift y))
    (hsmall : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D)
    (hpath : ∀ x ∈ C, ∀ y ∈ C, ∃ f, LiftChordSpeed base lift ε x y f)
    {a b c : B} (ha : a ∈ C) (hb : b ∈ C) (hcc : c ∈ C) (s t : I)
    (hside : base.interp b c s ∈ C) :
    ∃ z ∈ stage g.interp ({lift a, lift b, lift c} : Set X) 2,
      dist (lift (base.interp a (base.interp b c s) t)) z ≤ ε*D := by
  let v := base.interp b c s
  let w := g.interp (lift b) (lift c) s
  let S : Set X := {lift a, lift b, lift c}
  have hside' : v ∈ C := hside
  obtain ⟨f,hf⟩ := hpath b hb c hcc
  obtain ⟨j,hj⟩ := hpath a ha v hside'
  have hbd (x : B) (hx : x ∈ C) (y : B) (hy : y ∈ C) :
      ε*dist x y/2 ≤ ε*D/2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsmall x hx y hy) hε) (by norm_num)
  have hw : dist (lift v) w ≤ ε*D/2 :=
    (lifted_chord_dist_le hcat hε (hproj b hb c hcc) hf s).trans (hbd b hb c hcc)
  have hv : dist (lift (base.interp a v t)) (g.interp (lift a) (lift v) t) ≤ ε*D/2 :=
    (lifted_chord_dist_le hcat hε (hproj a ha v hside') hj t).trans (hbd a ha v hside')
  have hp := paired_dist_le hc hs (lift a) (lift v) (lift a) w t
  rw [dist_self, mul_zero, zero_add] at hp
  have hD : 0 ≤ D := by simpa using hsmall a ha a ha
  have hhalf : 0 ≤ ε*D/2 := by positivity
  have hcharge : dist (g.interp (lift a) (lift v) t) (g.interp (lift a) w t) ≤ ε*D/2 :=
    hp.trans ((mul_le_mul_of_nonneg_left hw t.prop.1).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right t.prop.2 hhalf))
  refine ⟨g.interp (lift a) w t, ?_, ?_⟩
  · have hA : lift a ∈ stage g.interp S 1 := Or.inl (by simp [S,stage])
    have hW : w ∈ stage g.interp S 1 :=
      Or.inr ⟨lift b, by simp [S,stage], lift c, by simp [S,stage], s, rfl⟩
    exact Or.inr ⟨lift a,hA,w,hW,t,rfl⟩
  · exact (dist_triangle _ (g.interp (lift a) (lift v) t) _).trans
      ((add_le_add hv hcharge).trans_eq (by ring))

namespace Tree

/-- Maximum number of binary joins on a branch. -/
def interpolationDepth : Tree X → ℕ
  | .leaf _ => 0
  | .join _ l r => max l.interpolationDepth r.interpolationDepth + 1

/-- Replay the same fractions with all replacements in a fixed stage.
The root error is at most the maximal permitted leaf error. -/
theorem exists_stage_replay {K : ℝ} (hc : SquareComparison g K) (hs : EndpointSpeed g)
    {T : Tree X} {L S : Set X} {k : ℕ} {err : ℝ} (hT : T.LeavesIn L)
    (hleaf : ∀ p ∈ L, ∃ q ∈ stage g.interp S k, dist p q ≤ err) :
    ∃ z ∈ stage g.interp S (T.interpolationDepth+k), dist (T.value g) z ≤ err := by
  classical
  let f (x : X) := if h : x ∈ L then (hleaf x h).choose else x
  have hf (x) (hx : x ∈ L) : f x ∈ stage g.interp S k ∧ dist x (f x) ≤ err := by
    simpa only [f,dif_pos hx] using (hleaf x hx).choose_spec
  have hm : (T.replace f).value g ∈ stage g.interp S (T.interpolationDepth+k) := by
    induction T with
    | leaf x => simpa only [replace,value,interpolationDepth,zero_add] using (hf x hT).1
    | join t l r il ir =>
      have hl := stage_mono g.interp S (Nat.add_le_add_right (le_max_left
        l.interpolationDepth r.interpolationDepth) k) (il hT.1)
      have hr := stage_mono g.interp S (Nat.add_le_add_right (le_max_right
        l.interpolationDepth r.interpolationDepth) k) (ir hT.2)
      rw [interpolationDepth, Nat.add_right_comm]
      exact Or.inr ⟨_,hl,_,hr,t,rfl⟩
  refine ⟨_,hm,(replacement_distance_le hc hs T f).trans ?_⟩
  rw [← average_const T err]
  exact average_mono_on_leaves hT fun p hp => (hf p hp).2

end Tree

/-- Replace every stopped leaf by a point of the second stage of the same
three generators and replay the tree. `vertical` bounds the cost of moving
a leaf to height zero above the same base point. -/
theorem stopped_tree_root {B : Type*} [MetricSpace B] {base : Interpolation B}
    {lift : B → X} {K ε D vertical : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    (hε : 0 ≤ ε) {C : Set B}
    (hproj : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (lift x) (lift y))
    (hsmall : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D)
    (hpath : ∀ x ∈ C, ∀ y ∈ C, ∃ f, LiftChordSpeed base lift ε x y f)
    {a b c : B} (ha : a ∈ C) (hb : b ∈ C) (hcc : c ∈ C)
    (hside : ∀ s : I, base.interp b c s ∈ C)
    {L : Set X} {T : Tree X} (hT : T.LeavesIn L)
    (hvertical : ∀ p ∈ L, ∃ s t : I,
      dist p (lift (base.interp a (base.interp b c s) t)) ≤ vertical) :
    ∃ z ∈ stage g.interp ({lift a, lift b, lift c} : Set X) (T.interpolationDepth+2),
      dist (T.value g) z ≤ vertical+ε*D := by
  apply Tree.exists_stage_replay hc hs hT
  intro p hp
  obtain ⟨s,t,hp'⟩ := hvertical p hp
  obtain ⟨z,hz,hz'⟩ := lift_fan_mem_stage_two hc hs hcat hε hproj hsmall hpath
    ha hb hcc s t (hside s)
  exact ⟨z,hz,(dist_triangle _ _ _).trans (add_le_add hp' hz')⟩

/-- The scale for the oscillatory metric. For a tree stopped by depth `N`,
the replacement is in stage `N+2` and the error is a constant times
`a*δ^2*R`. -/
theorem oscillatory_stopped_tree_root {B : Type*} [MetricSpace B]
    {base : Interpolation B} {lift : B → X} {K a δ R D₀ V₀ : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    (ha : 0 ≤ a) {C : Set B}
    (hproj : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (lift x) (lift y))
    (hsmall : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D₀*R)
    (hpath : ∀ x ∈ C, ∀ y ∈ C, ∃ f, LiftChordSpeed base lift ((3/2)*a*δ^2) x y f)
    {a₀ b₀ c₀ : B} (hA : a₀ ∈ C) (hB : b₀ ∈ C) (hC : c₀ ∈ C)
    (hside : ∀ s : I, base.interp b₀ c₀ s ∈ C) {L : Set X} {T : Tree X}
    {N : ℕ} (hdepth : T.interpolationDepth ≤ N) (hT : T.LeavesIn L)
    (hvertical : ∀ p ∈ L, ∃ s t : I,
      dist p (lift (base.interp a₀ (base.interp b₀ c₀ s) t)) ≤ V₀*a*δ^2*R) :
    ∃ z ∈ stage g.interp ({lift a₀, lift b₀, lift c₀} : Set X) (N+2),
      dist (T.value g) z ≤ (V₀+(3/2)*D₀)*a*δ^2*R := by
  obtain ⟨z,hz,herr⟩ := stopped_tree_root hc hs hcat (by positivity) hproj hsmall hpath
    hA hB hC hside hT hvertical
  refine ⟨z,stage_mono g.interp _ (Nat.add_le_add_right hdepth 2) hz,?_⟩
  exact herr.trans_eq (by ring)

end

end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.chord_energy_excess_of_intervalIntegrable
