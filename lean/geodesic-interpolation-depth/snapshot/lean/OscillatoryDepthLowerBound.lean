import OscillatoryChordHeight
import InterpolationGateBudget

/-! The finite-stage depth witness for the oscillatory half-space metric. -/

open Metric
open Set hiding center
open scoped unitInterval

namespace KKM.OscillatoryDepthLowerBound

open OscillatoryMetric OscillatoryCollarSplit OscillatoryNormalChart
open NormalChartLength AmbientChartDistance GaussLemma
open InterpolationTreeClipping HullStageDescent OscillatoryChordHeight
open OscillatoryKleinFan (Domain)
open KKM.InterpolationTreeClipping.Oracle (JoinInstruction)
open KKM.InterpolationTreeClipping.Oracle.ReplayFlow (values mixingGateCount gate_height_le values_mem_ball)
open private vertical_distance hor lift from OscillatoryKleinFan
open private center_y flatLift_height from OscillatoryChordHeight

noncomputable section

variable {M : Type*} [MetricSpace M]

/-- The path-length identification used by the oscillatory construction. -/
def HasLengthDistance (a δ : ℝ) (e : Domain ≃ M) : Prop :=
  ∀ p q : Domain, dist (e p) (e q) = piecewiseLengthDistance
    (lengthConnection a δ).g (lengthConnection a δ).domain p q

private theorem coord_abs_sub (x y : XE) (i : Fin 3) :
    |toCoordinates x i-toCoordinates y i| ≤ dist x y := by
  have H := PiLp.norm_apply_le (x-y) i
  rw [Real.norm_eq_abs] at H
  change |toCoordinates (x-y) i| ≤ ‖x-y‖ at H
  simpa only [map_sub,Pi.sub_apply,dist_eq_norm] using H

private theorem center_height : toCoordinates (center : XE) 2 = 0 := by
  simp [center]

/-- On the metric trapping ball the clipped normalized height is uniformly
Lipschitz, using the lower bound on lengths of all coordinate competitors. -/
theorem height_lipschitz {a δ D : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (hD : D < 1/64) (e : Domain ≃ M) (g : Interpolation M)
    (hdist : HasLengthDistance a δ e) (hchord : HasMinimizingChartChords a δ e g)
    {u v : M} (hu : u ∈ closedBall (e center) D) (hv : v ∈ closedBall (e center) D) :
    |height (e.symm u)-height (e.symm v)| ≤ 24*dist u v := by
  let x := e.symm u
  let y := e.symm v
  have hx : e x = u := e.apply_symm_apply u
  have hy : e y = v := e.apply_symm_apply v
  have hpaths (p q : Domain) :
      Nonempty (PiecewiseCurve (lengthConnection a δ).domain p q) := by
    obtain ⟨P,_,_,_⟩ := hchord p q
    obtain ⟨W,_⟩ := PiecewiseCurve.exists_one_piece P (lengthConnection a δ).g
    exact ⟨W⟩
  have htrap (w : Domain) (hw : e w ∈ closedBall (e center) D) :
      dist (w : XE) center < 1/8 := by
    refine (metric_ball_coordinates ha ha₁ hδ hδ₁ w (hpaths center w) ?_).1
    rw [← hdist,dist_comm]
    exact (mem_closedBall.mp hw).trans_lt hD
  have hxc := htrap x (hx.symm ▸ hu)
  have hyc := htrap y (hy.symm ▸ hv)
  have hscale (w : Domain) (hw : dist (w : XE) center < 1/8) :
      1/2 ≤ toCoordinates w 1 ∧ toCoordinates w 1+1/2 ≤ 2 := by
    have H := abs_le.mp (coord_abs_sub w center 1)
    rw [center_y] at H
    constructor <;> linarith only [H.1,H.2,hw]
  have hxy : dist (y : XE) x ≤ 1/2 := by
    have H := dist_triangle (y : XE) center x
    rw [dist_comm (↑center : XE) x] at H
    linarith only [H,hxc,hyc]
  have hd := coordinate_distance_lower ha ha₁ hδ hδ₁ x y
    (r := 1/2) (by norm_num) (hscale x hxc).2 (hpaths x y)
  rw [min_eq_right hxy,← hdist,hx,hy,dist_comm (↑y : XE) x] at hd
  let A := toCoordinates x 2
  let B := toCoordinates y 2
  let r := toCoordinates x 1
  let s := toCoordinates y 1
  let d := dist (x : XE) y
  have hr : 1/2 ≤ r := (hscale x hxc).1
  have hs : 1/2 ≤ s := (hscale y hyc).1
  have hr₀ : 0 < r := by linarith
  have hs₀ : 0 < s := by linarith
  have hB : |B| ≤ 1/8 := by
    have H := coord_abs_sub y center 2
    simpa only [center_height,sub_zero] using H.trans hyc.le
  have hA : |A-B| ≤ d := coord_abs_sub x y 2
  have hrs : |s-r| ≤ d := by rw [abs_sub_comm]; exact coord_abs_sub x y 1
  have h₁ : |A-B|/r ≤ 2*d := by
    apply (div_le_iff₀ hr₀).2
    exact hA.trans (by nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ d by positivity)])
  have h₂ : |B*(s-r)/(r*s)| ≤ d := by
    rw [abs_div,abs_of_pos (mul_pos hr₀ hs₀),abs_mul]
    apply (div_le_iff₀ (mul_pos hr₀ hs₀)).2
    have H := mul_le_mul hB hrs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/8)
    have hprod := mul_le_mul hr hs (by norm_num : (0 : ℝ) ≤ 1/2) hr₀.le
    have hd₀ : 0 ≤ d := dist_nonneg
    exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_right hprod hd₀,hd₀])
  change |max (A/r) 0-max (B/s) 0| ≤ _
  apply (abs_max_sub_max_le_max ..).trans
  apply max_le _ (by rw [sub_self,abs_zero]; positivity)
  rw [show A/r-B/s = (A-B)/r+B*(s-r)/(r*s) by field_simp [hr₀.ne',hs₀.ne']; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_of_pos hr₀]
  have H := add_le_add h₁ h₂
  change (1/8:ℝ)*d ≤ dist u v at hd
  linarith only [H,hd]

/-- The conclusions of the minimizing split that the stopped tree uses. -/
private def HasBarrierSplit (lam b R₀ : ℝ) : Prop :=
  ∀ a δ R : ℝ, 0 < a → a ≤ 1 → 0 < δ → δ ≤ R → R ≤ R₀ →
    ∀ p : X, radiusSq p < R^2 →
      ∃ (q : ℝ → X),
        (∀ t, t = -(lam*δ) ∨ t = lam*δ →
          q t 2-barrier b a δ R (q t) ≤ p 2-barrier b a δ R p-a*lam^2*δ^3/4) ∧
        (∀ t, t = -(lam*δ) ∨ t = lam*δ → 0 ≤ p 2 → q t 2 ≤ 0 →
          radiusSq (q t) ≤ (2*R)^2 ∧ -(110*a*δ^2*R) ≤ q t 2 ∧ q t 2 ≤ 0) ∧
        let T := lam*δ
        let m := lengthConnection a δ
        ∃ γ : ChartCurve m.domain (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)),
          toCoordinates (γ.pos (1/2)) = p ∧
          γ.length m.g = piecewiseLengthDistance m.g m.domain
            (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)) ∧
          ∀ W : ChartCurve m.domain (toCoordinates.symm (q (-T))) (toCoordinates.symm (q T)),
            (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W.vel
              (-m.Γ (W.pos t) (W.vel t) (W.vel t)) (Icc 0 1) t) →
            W.length m.g = γ.length m.g → EqOn W.pos γ.pos (Icc 0 1)

private theorem exists_barrier_split :
    ∃ lam b R₀ : ℝ, 0 < lam ∧ 0 < b ∧ 0 < R₀ ∧ HasBarrierSplit lam b R₀ := by
  obtain ⟨lam,b,R₀,hlam,hb,hR₀,H⟩ := exists_minimizing_split
  refine ⟨lam,b,R₀,hlam,hb,hR₀,fun a δ R ha ha₁ hδ hδR hR p hp => ?_⟩
  obtain ⟨q,v,_,_,hd,ht,γ,_,hm,_,hl,hu⟩ := H a δ R ha ha₁ hδ hδR hR p hp
  exact ⟨q,hd,ht,γ,hm,hl,hu⟩

private def apex (h : ℝ) : Domain :=
  ⟨toCoordinates.symm ![0,1,h],by rw [toCoordinates.apply_symm_apply]; norm_num⟩

private theorem apex_coordinates (h : ℝ) : toCoordinates (apex h : XE) = ![0,1,h] :=
  toCoordinates.apply_symm_apply _

private theorem apex_distance_le {a δ : ℝ} (e : Domain ≃ M) (hdist : HasLengthDistance a δ e)
    (h : ℝ) : dist (e (apex h)) (e center) ≤ |h| := by
  have H := vertical_distance hdist (apex h)
  have hflat : OscillatoryKleinFan.flatLift (hor (apex h) (apex h).2) = center := by
    apply Subtype.ext
    apply toCoordinates.injective
    simp [OscillatoryKleinFan.flatLift,center,hor,lift,apex_coordinates]
    rfl
  rw [hflat,apex_coordinates] at H
  simpa using H

private theorem replay_from_apex {a δ R lam b R₀ : ℝ}
    (hSplit : HasBarrierSplit lam b R₀) (hlam : 0 < lam) (hb : 0 < b)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : 0 < δ) (hδR : δ ≤ R) (hR : R ≤ R₀)
    (e : Domain ≃ M) (g : Interpolation M) {K₀ : ℝ} (hc : SquareComparison g K₀)
    (hs : EndpointSpeed g) (hdist : HasLengthDistance a δ e)
    (hchord : HasMinimizingChartChords a δ e g) {S : Set M}
    (hleaf : ∀ p : Domain, radiusSq (toCoordinates p) ≤ (2*R)^2 →
      -(110*a*δ^2*R) ≤ toCoordinates p 2 → toCoordinates p 2 ≤ 0 →
      ∃ w ∈ stage g.interp S 2, dist (e p) w ≤ 670*a*δ^2*R) :
    ∃ N : ℕ, ∃ z ∈ stage g.interp S N,
      dist (e (apex (b*a*δ*R^2))) z ≤ 670*a*δ^2*R := by
  let q (x : M) := toCoordinates (e.symm x : XE)
  let H (x : M) := q x 2-barrier b a δ R (q x)
  let A : Set M := {x | radiusSq (q x) ≤ (2*R)^2 ∧ -(110*a*δ^2*R) ≤ q x 2 ∧ q x 2 ≤ 0}
  let U : Set M := {x | (0 < q x 2 ∧ H x ≤ 0) ∨ x ∈ A}
  let p := e (apex (b*a*δ*R^2))
  have hR₀ : 0 < R := hδ.trans_le hδR
  have hpq : q p = ![0,1,b*a*δ*R^2] := by simp [q,p,apex_coordinates]
  have hpH : H p = 0 := by
    rw [show H p = q p 2-barrier b a δ R (q p) from rfl,hpq]
    simp [barrier,radiusSq,Matrix.cons_val_succ]
  have hp : p ∈ U := by
    apply Or.inl
    rw [hpq,hpH]
    exact ⟨by change 0 < b*a*δ*R^2; positivity,le_rfl⟩
  have hbudget (x : M) (hx : x ∈ U) (hna : x ∉ A) : -(b*a*δ*R^2) < H x := by
    have hx' := hx.resolve_right hna
    dsimp only [H,barrier]
    have hn : 0 ≤ radiusSq (q x) := by unfold radiusSq; positivity
    nlinarith only [hx'.1,mul_nonneg (show 0 ≤ b*a*δ by positivity) hn]
  have hstep (x : M) (hx : x ∈ U) (hna : x ∉ A) :
      ∃ u ∈ U, ∃ w ∈ U, ∃ t : I, g.interp u w t = x ∧
        H u ≤ H x-a*lam^2*δ^3/4 ∧ H w ≤ H x-a*lam^2*δ^3/4 := by
    have hx' := hx.resolve_right hna
    have hrad : radiusSq (q x) < R^2 := by
      have hh := hx'.2
      dsimp only [H,barrier] at hh
      have hh' : 0 < (b*a*δ)*(R^2-radiusSq (q x)) := by linarith only [hh,hx'.1]
      exact sub_pos.mp (pos_of_mul_pos_right hh' (by positivity))
    obtain ⟨c,hdrop,hstop,γ,hmid,hlen,huniq⟩ := hSplit a δ R ha ha₁ hδ hδR hR (q x) hrad
    let T := lam*δ
    let u : Domain := ⟨toCoordinates.symm (c (-T)),
      γ.start ▸ γ.mem (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)⟩
    let w : Domain := ⟨toCoordinates.symm (c T),
      γ.finish ▸ γ.mem (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)⟩
    have hu : q (e u) = c (-T) := by simp [q,u]
    have hw : q (e w) = c T := by simp [q,w]
    have hd (t) (ht : t = -T ∨ t = T) (y : Domain) (hy : q (e y) = c t) :
        H (e y) ≤ H x-a*lam^2*δ^3/4 := by simpa only [H,hy] using hdrop t ht
    have hmem (t) (ht : t = -T ∨ t = T) (y : Domain) (hy : q (e y) = c t) : e y ∈ U := by
      by_cases hp : 0 < c t 2
      · exact Or.inl ⟨by rwa [hy], (hd t ht y hy).trans (sub_le_self _ (by positivity)) |>.trans hx'.2⟩
      · apply Or.inr
        change radiusSq (q (e y)) ≤ _ ∧ _ ≤ q (e y) 2 ∧ q (e y) 2 ≤ _
        rw [hy]
        exact hstop t ht hx'.1.le (le_of_not_gt hp)
    obtain ⟨W,hW,hWlen,hWe⟩ := hchord u w
    have hm : W.pos (1/2) = γ.pos (1/2) :=
      huniq W hW (hWlen.trans ((hdist u w).trans hlen.symm)) (by norm_num)
    let half : I := ⟨1/2,by norm_num⟩
    have he : g.interp (e u) (e w) half = x := by
      rw [← hWe half]
      have hpos : (⟨W.pos half,W.mem half.2⟩ : Domain) = e.symm x := by
        apply Subtype.ext
        apply toCoordinates.injective
        change toCoordinates (W.pos (1/2)) = q x
        rw [hm,hmid]
      rw [hpos,e.apply_symm_apply]
    exact ⟨e u,hmem _ (Or.inl rfl) u hu,e w,hmem _ (Or.inr rfl) w hw,half,he,
      hd _ (Or.inl rfl) u hu,hd _ (Or.inr rfl) w hw⟩
  exact deep_stage_of_stopping hc hs ha hδ hlam hbudget hstep hp hpH.le (by
    intro x hx
    have hy : e (e.symm x) = x := e.apply_symm_apply x
    simpa only [hy] using hleaf (e.symm x) hx.1 hx.2.1 hx.2.2)

private theorem finite_witness {a b θ R R₀ lam δ : ℝ} (hSplit : HasBarrierSplit lam b R₀)
    (hlam : 0 < lam) (hb : 0 < b) (ha : 0 < a) (ha₁ : a ≤ 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hθsmall : θ*(24*670+(15/8)*600) ≤ b/2)
    (hR : 0 < R) (hR₀ : R ≤ R₀) (hR₁ : R ≤ 1/100000) (hbR : b*R ≤ 1)
    {m : ℕ} (hδ : δ = θ*R/Real.sqrt ((m : ℝ)+1))
    (e : Domain ≃ M) (g : Interpolation M) {K₀ : ℝ} (hc : SquareComparison g K₀)
    (hs : EndpointSpeed g) (hcat : CatZeroVertexComparison g)
    (hdist : HasLengthDistance a δ e) (hchord : HasMinimizingChartChords a δ e g) :
    ∃ S : Set M, S.ncard = 3 ∧ S ⊆ closedBall (e center) (600*R) ∧
      ∃ N : ℕ, ∃ z ∈ stage g.interp S N,
        (∀ w ∈ stage g.interp S m, (b*a*θ/(2*24))*R^3/Real.sqrt ((m : ℝ)+1) ≤ dist z w) ∧
        (∀ T : InterpolationTreeClipping.Tree M, 0 < m → T.LeavesIn S → T.splitVariance ≤ (m : ℝ)/4 →
          (b*a*θ/(2*24))*R^3/Real.sqrt ((m : ℝ)+1) ≤ dist z (T.value g)) ∧
        (∀ {J : Type} [Fintype J] [DecidableEq J] (input : J → M)
          (step : ℕ → J → JoinInstruction J) (n : ℕ) (out : J), 0 < m →
          (∀ i, input i ∈ S) → 4 * (mixingGateCount step n : ℝ)^2 ≤ (m : ℝ)^3 →
          (b*a*θ/(2*24))*R^3/Real.sqrt ((m : ℝ)+1) ≤ dist z (values g input id step n out)) := by
  have hr : 1 ≤ Real.sqrt ((m : ℝ)+1) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg m))
  have hδ₀ : 0 < δ := by rw [hδ]; positivity
  have hδR : δ ≤ R := by
    rw [hδ]
    exact (div_le_iff₀ (by positivity)).2
      ((mul_le_of_le_one_left hR.le hθ₁).trans (le_mul_of_one_le_right hR.le hr))
  have hδ₁ : δ ≤ 1/2 := by linarith only [hδR,hR₁]
  obtain ⟨x,y,z,hcard,hball,hleaf,hstage⟩ :=
    exists_bounded_triple_with_leaf_and_stage_bounds ha.le ha₁ hδ₀ hδ₁ hR hR₁
      e g hc hs hcat hdist hchord
  let S : Set M := {e (OscillatoryKleinFan.flatLift x),e (OscillatoryKleinFan.flatLift y),
    e (OscillatoryKleinFan.flatLift z)}
  obtain ⟨N,v,hv,hd⟩ := replay_from_apex hSplit hlam hb ha ha₁ hδ₀ hδR hR₀
    e g hc hs hdist hchord (S := S) hleaf
  let p := e (apex (b*a*δ*R^2))
  let U := closedBall (e center) (600*R)
  have hpheight : b*a*δ*R^2 = height (e.symm p) := by
    rw [show e.symm p = apex (b*a*δ*R^2) from e.symm_apply_apply _]
    rw [height,apex_coordinates]
    change b*a*δ*R^2 = max (b*a*δ*R^2/1) 0
    rw [div_one,max_eq_left (by positivity)]
  have hpU : p ∈ U := by
    apply mem_closedBall.mpr
    apply (apex_distance_le e hdist _).trans
    rw [abs_of_nonneg (by positivity)]
    have H' := mul_le_mul_of_nonneg_left hbR (show 0 ≤ a*δ*R by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hδ₀.le ha₁) hR.le
    have h₂ := mul_le_mul_of_nonneg_right hδR hR.le
    have h₃ := mul_le_mul_of_nonneg_right (show R ≤ 1 by linarith only [hR₁]) hR.le
    linarith only [H',h₁,h₂,h₃,hR.le]
  have hU : hull g.interp S ⊆ U :=
    hull_minimal _ _ hball (fun _ hx _ hy t => g.mem_closedBall hx hy t)
  have hvU := hU (mem_iUnion.mpr ⟨N,hv⟩)
  have hLip {a' b' : M} (h₁ : a' ∈ U) (h₂ : b' ∈ U) :=
    height_lipschitz ha.le ha₁ hδ₀.le (by linarith only [hδ₁])
      (by linarith only [hR₁] : 600*R < 1/64) e g hdist hchord h₁ h₂
  have hsep {w : M} (hwU : w ∈ U)
      (hshallow : height (e.symm w) ≤ (15/8)*600*a*δ^2*R*Real.sqrt m) :
      (b*a*θ/(2*24))*R^3/Real.sqrt ((m : ℝ)+1) ≤ dist v w :=
    height_gap_distance ha hθ hR (by norm_num : (0:ℝ) ≤ 600)
      (by norm_num : (0:ℝ) ≤ 670) (by norm_num : (0:ℝ) < 24)
      hθsmall (f := height ∘ e.symm) hδ hpheight.le hd hshallow (hLip hpU hvU) (hLip hvU hwU)
  have hstageSep (w : M) (hw : w ∈ stage g.interp S m) :=
    hsep (hU (mem_iUnion.mpr ⟨m,hw⟩)) ((hstage m w hw).trans_eq (by ring))
  refine ⟨S,hcard,hball,N,v,hv,hstageSep,?_⟩
  have hzero (w : M) (hw : w ∈ S) : height (e.symm w) ≤ 0 := by
    simp only [S,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;>
      simp [height,flatLift_height]
  have hf := linear_chord_defect ha.le ha₁ hδ₀ hδ₁ (by linarith only [hR₁] : 600*R < 1/64)
    e g hdist hchord
  constructor
  · intro T hm hT hbudget
    have hwU := hU (T.value_mem_hull g hT)
    have hnodes : T.NodesIn g U := by
      clear hbudget hwU
      induction T with
      | leaf w => exact hball hT
      | join t l r il ir =>
        exact ⟨g.mem_closedBall (Tree.value_mem_of_nodesIn (il hT.1))
          (Tree.value_mem_of_nodesIn (ir hT.2)) t,il hT.1,ir hT.2⟩
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
    have hheight := Tree.height_le_of_splitVariance hc (by positivity : 0 ≤ (15/4)*a*δ^2)
      (by positivity : 0 ≤ 600*R) hf hnodes hT hmpos hbudget
      (fun w hw => mem_closedBall.mp (hball hw)) hzero
    exact hsep hwU (hheight.trans_eq (by ring))
  · intro J _ _ input step n out hm hinput hcount
    have hinit : ∀ i, input (id i) ∈ U := fun i => hball (hinput i)
    have hheight := gate_height_le hc.lower hs input id step n out
      (by positivity : 0 < 600*R) (by positivity : 0 ≤ (15/4)*a*δ^2)
      (by exact_mod_cast hm : 0 < (m : ℝ)) (height ∘ e.symm) hf hinit
      (fun i => hzero _ (hinput i)) hcount
    refine hsep (values_mem_ball (g := g) input id step hinit n out) ?_
    exact hheight.trans_eq (by ring)


open CoordinateCurvature (riemann)

/-- Sectional pinching of the actual scaled coordinate metric. -/
def SectionalPinching (s a δ K : ℝ) (hs : 0 < s) : Prop :=
  let m := connection s a δ hs.ne'
  ∀ p u v : X, 0 < p 1 → m.g p u u = 1 → m.g p v v = 1 → m.g p u v = 0 →
    -K ≤ m.g p u (riemann m.Γ p u v v) ∧ m.g p u (riemann m.Γ p u v v) ≤ -K/4

/-- The pairing induced by the oscillatory metric with length scale (s). -/
def scaledPairing (s a δ : ℝ) : MetricPairing XE := fun p =>
  s^2 • (lengthConnection a δ).g p

theorem scaledPairing_eq (s a δ : ℝ) (p u v : XE) :
    scaledPairing s a δ p u v = ShortGeodesicChart.metricPairing
      (metric s a δ) (toCoordinates p) (toCoordinates u) (toCoordinates v) := by
  change s^2*ShortGeodesicChart.metricPairing (metric 1 a δ)
    (toCoordinates p) (toCoordinates u) (toCoordinates v) = _
  rw [metric_bilinear,metric_bilinear]
  ring

open scoped BigOperators

/-- Rescaling the ambient distance agrees with taking the path-length
distance of the rescaled oscillatory metric. -/
theorem rescaled_length_distance {s a δ : ℝ} (hs : 0 < s) (e : Domain ≃ M)
    (g : Interpolation M) (hdist : HasLengthDistance a δ e)
    (hchord : HasMinimizingChartChords a δ e g) (p q : Domain) :
    @dist M (depthRescaledMetric s hs).toDist (e p) (e q) =
      piecewiseLengthDistance (scaledPairing s a δ) (lengthConnection a δ).domain p q := by
  let m := lengthConnection a δ
  have hcurve {x y : XE} (P : ChartCurve m.domain x y) :
      P.length (scaledPairing s a δ) = s*P.length m.g := by
    unfold ChartCurve.length
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change √(s^2*m.g (P.pos t) (P.vel t) (P.vel t)) =
      s*√(m.g (P.pos t) (P.vel t) (P.vel t))
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
  have hpiece (P : PiecewiseCurve m.domain p q) :
      P.length (scaledPairing s a δ) = s*P.length m.g := by
    unfold PiecewiseCurve.length
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hcurve (P.piece i)
  let A : Set ℝ := {l | ∃ P : PiecewiseCurve m.domain p q, P.length m.g = l}
  let B : Set ℝ := {l | ∃ P : PiecewiseCurve m.domain p q, P.length (scaledPairing s a δ) = l}
  let E := OrderIso.mulLeft₀ s hs
  have hAB : E '' A = B := by
    ext x
    constructor
    · rintro ⟨_,⟨P,rfl⟩,rfl⟩
      exact ⟨P,hpiece P⟩
    · rintro ⟨P,rfl⟩
      exact ⟨P.length m.g,⟨P,rfl⟩,(hpiece P).symm⟩
  have hne : A.Nonempty := by
    obtain ⟨γ,_,_,_⟩ := hchord p q
    obtain ⟨P,_⟩ := PiecewiseCurve.exists_one_piece γ m.g
    exact ⟨_,P,rfl⟩
  have hbdd : BddBelow A := by
    use 0
    rintro _ ⟨P,rfl⟩
    exact Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => Real.sqrt_nonneg _)
  change s*dist (e p) (e q) = sInf B
  rw [hdist]
  change E (sInf A) = sInf B
  rw [E.map_csInf' hne hbdd,hAB]

/-- The sharp depth witness can use any prescribed positive upper bound
on the amplitude. The same point separates both trees and reusable gate programs. -/
theorem sharp_depth_lower_bound_below_with_gate_bounds (A : ℝ) (hA : 0 < A) :
    ∃ a ρ θ c : ℝ, 0 < a ∧ a ≤ min A 1 ∧ 0 < ρ ∧ 0 < θ ∧ 0 < c ∧
      ∀ (K D : ℝ) (hK : 0 < K), 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ,
        let s := Real.sqrt (2/K)
        let hscale : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
        let R := ρ*D/s
        let δ := θ*R/Real.sqrt ((m : ℝ)+1)
        δ ∈ Ioc 0 1 ∧ SectionalPinching s a δ K hscale ∧
        ∀ {M : Type*} [orig : MetricSpace M] (e : Domain ≃ M) (g : Interpolation M) {K₀ : ℝ},
          SquareComparison g K₀ → EndpointSpeed g → CatZeroVertexComparison g →
          HasLengthDistance a δ e → HasMinimizingChartChords a δ e g →
          letI : MetricSpace M := depthRescaledMetric s hscale
          let g' := @depthRescaledInterpolation M orig g s hscale
          (∀ p q : Domain, dist (e p) (e q) =
            piecewiseLengthDistance (scaledPairing s a δ) (lengthConnection a δ).domain p q) ∧
          ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ N : ℕ, ∃ z ∈ stage g'.interp S N,
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ infDist z (stage g'.interp S m) ∧
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤
                hausdorffDist (stage g'.interp S m) (closure (hull g'.interp S)) ∧
              (∀ T : InterpolationTreeClipping.Tree M, 0 < m → T.LeavesIn S → T.splitVariance ≤ (m : ℝ)/4 →
                c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ dist z (T.value g')) ∧
              (∀ {J : Type} [Fintype J] [DecidableEq J] (input : J → M)
                (step : ℕ → J → JoinInstruction J) (n : ℕ) (out : J), 0 < m →
                (∀ i, input i ∈ S) → 4 * (mixingGateCount step n : ℝ)^2 ≤ (m : ℝ)^3 →
                c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ dist z (values g' input id step n out)) := by
  obtain ⟨lam,b,R₀,hlam,hb,hR₀,hSplit⟩ := exists_barrier_split
  obtain ⟨a₀,ha₀,hpin⟩ := sectional_pinching
  let a := min a₀ (min A 1)
  have ha : 0 < a := lt_min ha₀ (lt_min hA zero_lt_one)
  have hab : a ≤ min A 1 := min_le_right _ _
  have ha₁ : a ≤ 1 := hab.trans (min_le_right _ _)
  let ρ := min R₀ (min (1/100000) (1/b))
  have hρ : 0 < ρ := lt_min hR₀ (lt_min (by norm_num) (by positivity))
  have hρR : ρ ≤ R₀ := min_le_left _ _
  have hρsmall : ρ ≤ 1/100000 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρb : ρ ≤ 1/b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨θ,hθ,hθ₁,hθsmall⟩ := exists_oscillation_factor hb
    (by norm_num : (0 : ℝ) ≤ 24*670+(15/8)*600)
  let c := b*a*θ*ρ^3/(4*24)
  refine ⟨a,ρ,θ,c,ha,hab,hρ,hθ,by dsimp only [c]; positivity,?_⟩
  intro K D hK hD hKD m
  dsimp only
  let s := Real.sqrt (2/K)
  let R := ρ*D/s
  let δ := θ*R/Real.sqrt ((m : ℝ)+1)
  have ⟨hs,hsq,hR,hRρ⟩ := depth_scale_parameters hK hD hρ (le_rfl : ρ ≤ ρ) hKD
  change 0 < s at hs
  change s^2 = 2/K at hsq
  change 0 < R at hR
  change R ≤ ρ at hRρ
  have hR₁ := hRρ.trans hρsmall
  have hbR : b*R ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp (hRρ.trans hρb)
  have hδ₀ : 0 < δ := by dsimp only [δ]; positivity
  have hδR : δ ≤ R := by
    have hr : 1 ≤ Real.sqrt ((m : ℝ)+1) := by
      calc
        1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg m))
    exact (div_le_iff₀ (by positivity)).2
      ((mul_le_of_le_one_left hR.le hθ₁).trans (le_mul_of_one_le_right hR.le hr))
  have hδ₁ : δ ≤ 1 := by linarith only [hδR,hR₁]
  refine ⟨⟨hδ₀,hδ₁⟩,hpin a δ K ha.le (min_le_left _ _) hδ₀ hδ₁ hK,?_⟩
  intro M orig e g K₀ hc hend hcat hdist hchord
  obtain ⟨S,hcard,hball,N,z,hz,hgap,htree,hgate⟩ := finite_witness hSplit hlam hb ha ha₁ hθ hθ₁ hθsmall
    hR (hRρ.trans hρR) hR₁ hbR (m := m) (δ := δ) rfl e g hc hend hcat hdist hchord
  have hS : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,ncard_empty] at hcard
    norm_num at hcard
  have ⟨hdiam,hstage,hi,hHaus⟩ := rescaled_depth_lower_bound hs hD
    (by linarith only [hρsmall] : 2*600*ρ ≤ 1) hsq (R := R) rfl hS
    (fun x hx => mem_closedBall.mp (hball hx)) hz hgap
  refine ⟨rescaled_length_distance hs e g hdist hchord,S,hcard,hdiam,N,z,hstage,hi,hHaus,?_⟩
  constructor
  · intro T hm hT hbudget
    let d := @depthRescaledMetric M orig s hs
    let G := @depthRescaledInterpolation M orig g s hs
    let val := @InterpolationTreeClipping.Tree.value M d G
    let originalValue := @InterpolationTreeClipping.Tree.value M orig g
    have hvalue (W : InterpolationTreeClipping.Tree M) : val W = originalValue W := by
      induction W with
      | leaf x => rfl
      | join t l r il ir =>
        change @Interpolation.interp M orig g (val l) (val r) t =
          @Interpolation.interp M orig g (originalValue l) (originalValue r) t
        rw [il,ir]
    change _ ≤ @dist M d.toDist z (val T)
    rw [hvalue T]
    change c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ s*(@dist M orig.toDist z (originalValue T))
    calc
      _ = s*((b*a*θ/(2*24))*R^3/Real.sqrt ((m : ℝ)+1)) := by
        dsimp only [c]
        rw [show s*((b*a*θ/(2*24))*R^3/Real.sqrt ((m : ℝ)+1)) =
          (b*a*θ/(2*24))*(s*R^3)/Real.sqrt ((m : ℝ)+1) by ring,
          scale_cubic_gap hs hsq (R := R) rfl]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (htree T hm hT hbudget) hs.le
  · intro J _ _ input step n out hm hinput hcount
    let d := @depthRescaledMetric M orig s hs
    let G := @depthRescaledInterpolation M orig g s hs
    have hvalue (j : ℕ) (i : J) :
        @values J J M d G input id step j i = @values J J M orig g input id step j i := by
      induction j generalizing i with
      | zero => rfl
      | succ j ih =>
        change @Interpolation.interp M orig g (@values J J M d G input id step j (step j i).left)
          (@values J J M d G input id step j (step j i).right) (step j i).fraction = _
        change _ = @Interpolation.interp M orig g (@values J J M orig g input id step j (step j i).left)
          (@values J J M orig g input id step j (step j i).right) (step j i).fraction
        rw [ih, ih]
    change _ ≤ @dist M d.toDist z (@values J J M d G input id step n out)
    rw [hvalue]
    change c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ s * @dist M orig.toDist z
      (@values J J M orig g input id step n out)
    calc
      _ = s*((b*a*θ/(2*24))*R^3/Real.sqrt ((m : ℝ)+1)) := by
        dsimp only [c]
        rw [show s*((b*a*θ/(2*24))*R^3/Real.sqrt ((m : ℝ)+1)) =
          (b*a*θ/(2*24))*(s*R^3)/Real.sqrt ((m : ℝ)+1) by ring,
          scale_cubic_gap hs hsq (R := R) rfl]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgate input step n out hm hinput hcount) hs.le

/-- The sharp depth witness can use any prescribed positive upper bound
on the amplitude. The same point also separates trees with bounded split variance. -/
theorem sharp_depth_lower_bound_below_with_tree_bounds (A : ℝ) (hA : 0 < A) :
    ∃ a ρ θ c : ℝ, 0 < a ∧ a ≤ min A 1 ∧ 0 < ρ ∧ 0 < θ ∧ 0 < c ∧
      ∀ (K D : ℝ) (hK : 0 < K), 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ,
        let s := Real.sqrt (2/K)
        let hscale : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
        let R := ρ*D/s
        let δ := θ*R/Real.sqrt ((m : ℝ)+1)
        δ ∈ Ioc 0 1 ∧ SectionalPinching s a δ K hscale ∧
        ∀ {M : Type*} [orig : MetricSpace M] (e : Domain ≃ M) (g : Interpolation M) {K₀ : ℝ},
          SquareComparison g K₀ → EndpointSpeed g → CatZeroVertexComparison g →
          HasLengthDistance a δ e → HasMinimizingChartChords a δ e g →
          letI : MetricSpace M := depthRescaledMetric s hscale
          let g' := @depthRescaledInterpolation M orig g s hscale
          (∀ p q : Domain, dist (e p) (e q) =
            piecewiseLengthDistance (scaledPairing s a δ) (lengthConnection a δ).domain p q) ∧
          ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ N : ℕ, ∃ z ∈ stage g'.interp S N,
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ infDist z (stage g'.interp S m) ∧
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤
                hausdorffDist (stage g'.interp S m) (closure (hull g'.interp S)) ∧
              ∀ T : InterpolationTreeClipping.Tree M, 0 < m → T.LeavesIn S → T.splitVariance ≤ (m : ℝ)/4 →
                c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ dist z (T.value g') := by
  obtain ⟨a,ρ,θ,c,ha,hab,hρ,hθ,hc,H⟩ := sharp_depth_lower_bound_below_with_gate_bounds A hA
  refine ⟨a,ρ,θ,c,ha,hab,hρ,hθ,hc,?_⟩
  intro K D hK hD hKD m
  obtain ⟨hδ,hpin,hresult⟩ := H K D hK hD hKD m
  refine ⟨hδ,hpin,?_⟩
  intro M orig e g K₀ hcmp hend hcat hdist hchord
  obtain ⟨hlen,S,hcard,hdiam,N,z,hz,hgap,hHaus,htree,_⟩ :=
    hresult e g hcmp hend hcat hdist hchord
  exact ⟨hlen,S,hcard,hdiam,N,z,hz,hgap,hHaus,htree⟩


/-- The sharp depth witness can use any prescribed positive upper bound
on the amplitude. The same choices also keep the wavelength in `(0,1]`. -/
theorem sharp_depth_lower_bound_below (A : ℝ) (hA : 0 < A) :
    ∃ a ρ θ c : ℝ, 0 < a ∧ a ≤ min A 1 ∧ 0 < ρ ∧ 0 < θ ∧ 0 < c ∧
      ∀ (K D : ℝ) (hK : 0 < K), 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ,
        let s := Real.sqrt (2/K)
        let hscale : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
        let R := ρ*D/s
        let δ := θ*R/Real.sqrt ((m : ℝ)+1)
        δ ∈ Ioc 0 1 ∧ SectionalPinching s a δ K hscale ∧
        ∀ {M : Type*} [orig : MetricSpace M] (e : Domain ≃ M) (g : Interpolation M) {K₀ : ℝ},
          SquareComparison g K₀ → EndpointSpeed g → CatZeroVertexComparison g →
          HasLengthDistance a δ e → HasMinimizingChartChords a δ e g →
          letI : MetricSpace M := depthRescaledMetric s hscale
          let g' := @depthRescaledInterpolation M orig g s hscale
          (∀ p q : Domain, dist (e p) (e q) =
            piecewiseLengthDistance (scaledPairing s a δ) (lengthConnection a δ).domain p q) ∧
          ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ N : ℕ, ∃ z ∈ stage g'.interp S N,
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ infDist z (stage g'.interp S m) ∧
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤
                hausdorffDist (stage g'.interp S m) (closure (hull g'.interp S)) := by
  obtain ⟨a,ρ,θ,c,ha,hab,hρ,hθ,hc,H⟩ := sharp_depth_lower_bound_below_with_tree_bounds A hA
  refine ⟨a,ρ,θ,c,ha,hab,hρ,hθ,hc,?_⟩
  intro K D hK hD hKD m
  obtain ⟨hδ,hpin,hresult⟩ := H K D hK hD hKD m
  refine ⟨hδ,hpin,?_⟩
  intro M orig e g K₀ hc hend hcat hdist hchord
  obtain ⟨hlen,S,hcard,hdiam,N,z,hz,hgap,hHaus,_⟩ := hresult e g hc hend hcat hdist hchord
  exact ⟨hlen,S,hcard,hdiam,N,z,hz,hgap,hHaus⟩

/-- A single choice of amplitude, radius factor, and wavelength factor gives
the sharp lower bound at every depth for the oscillatory metric. The ambient
realization supplies path-length distance and the minimizing CAT(0) chords. -/
theorem sharp_depth_lower_bound :
    ∃ a ρ θ c : ℝ, 0 < a ∧ 0 < ρ ∧ 0 < θ ∧ 0 < c ∧
      ∀ (K D : ℝ) (hK : 0 < K), 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ,
        let s := Real.sqrt (2/K)
        let hscale : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
        let R := ρ*D/s
        let δ := θ*R/Real.sqrt ((m : ℝ)+1)
        SectionalPinching s a δ K hscale ∧
        ∀ {M : Type*} [orig : MetricSpace M] (e : Domain ≃ M) (g : Interpolation M) {K₀ : ℝ},
          SquareComparison g K₀ → EndpointSpeed g → CatZeroVertexComparison g →
          HasLengthDistance a δ e → HasMinimizingChartChords a δ e g →
          letI : MetricSpace M := depthRescaledMetric s hscale
          let g' := @depthRescaledInterpolation M orig g s hscale
          (∀ p q : Domain, dist (e p) (e q) =
            piecewiseLengthDistance (scaledPairing s a δ) (lengthConnection a δ).domain p q) ∧
          ∃ S : Set M, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ N : ℕ, ∃ z ∈ stage g'.interp S N,
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ infDist z (stage g'.interp S m) ∧
              c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤
                hausdorffDist (stage g'.interp S m) (closure (hull g'.interp S)) := by
  obtain ⟨a,ρ,θ,c,ha,_,hρ,hθ,hc,H⟩ := sharp_depth_lower_bound_below 1 zero_lt_one
  exact ⟨a,ρ,θ,c,ha,hρ,hθ,hc,fun K D hK hD hKD m => (H K D hK hD hKD m).2⟩

end
end KKM.OscillatoryDepthLowerBound
