import InterpolationDepthSharp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Penalized height sublevels and the vertical correction in the oscillatory model. -/

open Set MeasureTheory
open scoped unitInterval InnerProductSpace

namespace KKM.InterpolationSetStability

open KKM.HullStageDescent KKM.InterpolationTreeClipping

noncomputable section

def penalizedHeight (μ height radiusSq : ℝ) : ℝ := height+μ*radiusSq

def sublevel {X : Type*} (U : Set X) (F : X → ℝ) (T : ℝ) : Set X :=
  {p ∈ U | F p ≤ T}

/-- Lowering by the positive excess changes the clipped height by exactly
that excess, and the entire vertical segment stays within the radius cap. -/
theorem downward_correction {μ k y h cap T : ℝ}
    (hμ : 0 ≤ μ) (hy : 0 < y) (hcap : k+h^2 ≤ cap) (hT : μ*cap ≤ T) :
    let e := max (penalizedHeight μ (max (h/y) 0) (k+h^2)-T) 0
    let h' := h-y*e
    (∀ u ∈ Icc h' h, k+u^2 ≤ cap) ∧
      max (h'/y) 0 = max (h/y) 0-e ∧
      penalizedHeight μ (max (h'/y) 0) (k+h'^2) ≤ T := by
  dsimp only
  let F := penalizedHeight μ (max (h/y) 0) (k+h^2)
  have hμcap := (mul_le_mul_of_nonneg_left hcap hμ).trans hT
  by_cases hFT : F ≤ T
  · have hz : max (penalizedHeight μ (max (h/y) 0) (k+h^2)-T) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hFT)
    simp only [hz,mul_zero,sub_zero]
    exact ⟨fun u hu => (le_antisymm hu.2 hu.1).symm ▸ hcap,True.intro,hFT⟩
  have he : 0 < F-T := sub_pos.mpr (lt_of_not_ge hFT)
  have hele : F-T ≤ max (h/y) 0 := by
    dsimp only [F,penalizedHeight]
    linarith only [hμcap]
  have hh : 0 < h/y := by
    apply lt_of_not_ge
    intro hn
    rw [max_eq_right hn] at hele
    exact (not_le_of_gt he) hele
  rw [max_eq_left hh.le] at hele
  have hh' : 0 ≤ h-y*(F-T) := by
    have ht := (le_div_iff₀ hy).mp hele
    linarith only [ht]
  have hem : max (penalizedHeight μ (max (h/y) 0) (k+h^2)-T) 0 = F-T := max_eq_left he.le
  rw [hem,max_eq_left hh.le]
  have hclip : max ((h-y*(F-T))/y) 0 = h/y-(F-T) := by
    rw [max_eq_left (div_nonneg hh' hy.le),sub_div,mul_div_cancel_left₀ _ hy.ne']
  have hmove : h-y*(F-T) ≤ h := sub_le_self _ (mul_nonneg hy.le he.le)
  have hpen (u) (hu : u ∈ Icc (h-y*(F-T)) h) : k+u^2 ≤ k+h^2 :=
    add_le_add_left (pow_le_pow_left₀ (hh'.trans hu.1) hu.2 2) _
  refine ⟨fun u hu => (hpen u hu).trans hcap,hclip,?_⟩
  rw [hclip]
  have hle := mul_le_mul_of_nonneg_left (hpen _ ⟨le_rfl,hmove⟩) hμ
  dsimp only [F,penalizedHeight] at hle ⊢
  simp only [max_eq_left hh.le] at hle ⊢
  linarith only [hle]

/-- For an excess point one can also stop exactly on the target level,
using no more vertical length than the explicit correction. -/
theorem downward_level_hit {μ k y h cap T : ℝ}
    (hμ : 0 ≤ μ) (hy : 0 < y) (hcap : k+h^2 ≤ cap) (hT : μ*cap ≤ T)
    (hexcess : T < penalizedHeight μ (max (h/y) 0) (k+h^2)) :
    let e := penalizedHeight μ (max (h/y) 0) (k+h^2)-T
    ∃ h' ∈ Icc (h-y*e) h,
      (∀ u ∈ Icc h' h, k+u^2 ≤ cap) ∧
      penalizedHeight μ (max (h'/y) 0) (k+h'^2) = T ∧ (h-h')/y ≤ e := by
  let G (u : ℝ) := penalizedHeight μ (max (u/y) 0) (k+u^2)
  let e := G h-T
  have he : 0 ≤ e := sub_nonneg.mpr hexcess.le
  have hL : h-y*e ≤ h := sub_le_self _ (mul_nonneg hy.le he)
  have hcorrect := downward_correction hμ hy hcap hT
  simp only [max_eq_left (show 0 ≤ penalizedHeight μ (max (h/y) 0) (k+h^2)-T from he)] at hcorrect
  have hG : Continuous G := by unfold G penalizedHeight; fun_prop
  have hTmem : T ∈ Icc (G (h-y*e)) (G h) := ⟨hcorrect.2.2,hexcess.le⟩
  obtain ⟨h',hh',hv⟩ := intermediate_value_Icc hL hG.continuousOn hTmem
  refine ⟨h',hh',fun u hu => hcorrect.1 u ⟨hh'.1.trans hu.1,hu.2⟩,hv,?_⟩
  change (h-h')/y ≤ e
  apply (div_le_iff₀ hy).2
  linarith only [hh'.1]

section VerticalLength

open KKM.ManifoldLength KKM.NormalChartLength

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace X]

/-- A vertical line whose metric coefficient is (1/y^2) has exactly the
prescribed length. The ambient distance is bounded by the length of this piece. -/
theorem vertical_line_length (A : MetricAtlas ι E X) (i : ι) {u v : E} {y e : ℝ}
    (hy : 0 < y) (he : 0 ≤ e)
    (hchart : ∀ t ∈ Icc (0 : ℝ) 1, u+t • (-(y*e) • v) ∈ (A.chart i).target)
    (hmetric : ∀ t ∈ Icc (0 : ℝ) 1,
      (A.metric i).g (u+t • (-(y*e) • v)) v v = 1/y^2) :
    ∃ P : Piece A ((A.chart i).symm u) ((A.chart i).symm (u+(-(y*e) • v))),
      P.length = e := by
  let w := -(y*e) • v
  have hu : u ∈ (A.chart i).target := by
    simpa only [zero_smul,add_zero] using hchart 0 ⟨le_rfl,zero_le_one⟩
  have hw : u+w ∈ (A.chart i).target := by
    simpa only [w,one_smul] using hchart 1 ⟨zero_le_one,le_rfl⟩
  let P : Piece A ((A.chart i).symm u) ((A.chart i).symm (u+w)) :=
    { index := i
      start_mem := (A.chart i).map_target hu
      finish_mem := (A.chart i).map_target hw
      curve :=
        { pos := fun t => u+t • w
          vel := fun _ => w
          start := by rw [(A.chart i).right_inv hu,zero_smul,add_zero]
          finish := by rw [(A.chart i).right_inv hw,one_smul]
          mem := hchart
          deriv := fun t _ => by
            simpa only [id_eq,one_smul] using
              (((hasDerivAt_id t).smul_const w).const_add u).hasDerivWithinAt
          vel_cont := continuousOn_const } }
  refine ⟨P,?_⟩
  change (∫ t in (0 : ℝ)..1, Real.sqrt ((A.metric i).g (u+t • w) w w)) = e
  calc
    _ = ∫ _ in (0 : ℝ)..1, e := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      have hg : (A.metric i).g (u+t • w) w w = e^2 := by
        simp only [w,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hmetric t ht']
        field_simp [hy.ne']
        ring
      change Real.sqrt ((A.metric i).g (u+t • w) w w) = e
      rw [hg,Real.sqrt_sq he]
    _ = e := by simp

theorem vertical_distance_le (A : MetricAtlas ι E X) (i : ι) {u v : E} {y e : ℝ}
    (hdist : ∀ p q, dist p q = A.pathLengthDistance p q) (hy : 0 < y) (he : 0 ≤ e)
    (hchart : ∀ t ∈ Icc (0 : ℝ) 1, u+t • (-(y*e) • v) ∈ (A.chart i).target)
    (hmetric : ∀ t ∈ Icc (0 : ℝ) 1,
      (A.metric i).g (u+t • (-(y*e) • v)) v v = 1/y^2) :
    dist ((A.chart i).symm u) ((A.chart i).symm (u+(-(y*e) • v))) ≤ e := by
  obtain ⟨P,hP⟩ := vertical_line_length A i hy he hchart hmetric
  rw [hdist]
  exact (A.pathLengthDistance_le_piece P).trans_eq hP

end VerticalLength

/-- A uniform second derivative bound (V''\ge 2c) gives the
quadratic drop (c t(1-t)) after subtracting the endpoint interpolant. -/
theorem quadratic_penalty_of_second_derivative {V dV ddV : ℝ → ℝ} {c : ℝ}
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V (dV t) t)
    (hdV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt dV (ddV t) t)
    (hddV : ∀ t ∈ Icc (0 : ℝ) 1, 2*c ≤ ddV t) (t : I) :
    V t ≤ (1-(t : ℝ))*V 0+(t : ℝ)*V 1-c*(t : ℝ)*(1-(t : ℝ)) := by
  let F (s : ℝ) := V s-c*s^2
  let dF (s : ℝ) := dV s-2*c*s
  have hF (s) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt F (dF s) s := by
    have h := (hV s hs).sub (((hasDerivAt_id s).pow 2).const_mul c)
    convert h using 1
    dsimp [dF]
    ring
  have hD (s) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt dF (ddV s-2*c) s := by
    simpa [dF] using (hdV s hs).sub ((hasDerivAt_id s).const_mul (2*c))
  have hconv := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1)
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hF s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => (hD s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => sub_nonneg.mpr (hddV s (interior_subset hs)))
  have hb := hconv.2 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel 1 (t : ℝ))
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one] at hb
  dsimp only [F] at hb
  linarith only [hb]

/-- The Euclidean squared coordinate radius is strongly convex along a
chord when the acceleration term is small. -/
theorem coordinate_radius_penalty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q v acc : ℝ → E} {center : E} {c ell : ℝ}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (acc t) t)
    (hsmall : ∀ t ∈ Icc (0 : ℝ) 1, 2*(‖q t-center‖*‖acc t‖) ≤ ‖v t‖^2)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, 2*c*ell^2 ≤ ‖v t‖^2) (t : I) :
    ‖q t-center‖^2 ≤ (1-(t : ℝ))*‖q 0-center‖^2+(t : ℝ)*‖q 1-center‖^2-
      (c*ell^2)*(t : ℝ)*(1-(t : ℝ)) := by
  let dV (s : ℝ) := 2*⟪q s-center,v s⟫_ℝ
  let ddV (s : ℝ) := 2*(⟪q s-center,acc s⟫_ℝ+‖v s‖^2)
  have h₁ (s) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun x => ‖q x-center‖^2) (dV s) s := by
    have hd := (hq s hs).sub_const center
    have h := hd.inner ℝ hd
    simpa only [real_inner_self_eq_norm_sq,real_inner_comm (v s) (q s-center),dV,two_mul] using h
  have h₂ (s) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt dV (ddV s) s := by
    simpa only [dV,ddV,real_inner_self_eq_norm_sq] using
      (((hq s hs).sub_const center).inner ℝ (hv s hs)).const_mul 2
  have h₃ (s) (hs : s ∈ Icc (0 : ℝ) 1) : 2*(c*ell^2) ≤ ddV s := by
    have hin := (abs_le.mp (abs_real_inner_le_norm (q s-center) (acc s))).1
    dsimp only [ddV]
    linarith only [hin,hsmall s hs,hspeed s hs]
  exact quadratic_penalty_of_second_derivative h₁ h₂ h₃ t

section Sublevels

variable {X : Type*} [MetricSpace X] {g : Interpolation X} {U : Set X}

/-- A continuous penalized height has a compact sublevel inside a compact trap. -/
theorem compact_sublevel {F : X → ℝ} {T : ℝ} (hU : IsCompact U) (hF : ContinuousOn F U) :
    IsCompact (sublevel U F T) :=
  hU.of_isClosed_subset (hU.isClosed.isClosed_le hF continuousOn_const) (fun _ hx => hx.1)

/-- Coordinate data required by the downward correction. The vertical distance
hypothesis follows from the length calculation for any chart of this form. -/
theorem correction_to_sublevel {B : Type*} {height radiusSq : X → ℝ} {μ cap T : ℝ}
    (hμ : 0 ≤ μ) (hT : μ*cap ≤ T)
    (point : B → ℝ → X) (y baseSq : B → ℝ)
    (hcoords : ∀ p ∈ U, ∃ b h, p = point b h ∧ baseSq b+h^2 ≤ cap)
    (hback : ∀ b h, baseSq b+h^2 ≤ cap → point b h ∈ U)
    (hy : ∀ b, 0 < y b)
    (hheight : ∀ b h, baseSq b+h^2 ≤ cap → height (point b h) = max (h/y b) 0)
    (hrad : ∀ b h, baseSq b+h^2 ≤ cap → radiusSq (point b h) = baseSq b+h^2)
    (hvertical : ∀ b h e, 0 ≤ e → (∀ u ∈ Icc (h-y b*e) h, baseSq b+u^2 ≤ cap) →
      dist (point b h) (point b (h-y b*e)) ≤ e) :
    ∀ p ∈ U, ∃ q ∈ sublevel U (fun p => penalizedHeight μ (height p) (radiusSq p)) T,
      dist p q ≤ max (penalizedHeight μ (height p) (radiusSq p)-T) 0 := by
  intro p hp
  obtain ⟨b,h,rfl,hcap⟩ := hcoords p hp
  rw [hheight b h hcap,hrad b h hcap]
  let e := max (penalizedHeight μ (max (h/y b) 0) (baseSq b+h^2)-T) 0
  have he : 0 ≤ e := le_max_right _ _
  have hcorrect := downward_correction hμ (hy b) hcap hT
  change (∀ u ∈ Icc (h-y b*e) h, baseSq b+u^2 ≤ cap) ∧ _ ∧ _ at hcorrect
  have hcap' := hcorrect.1 _ ⟨le_rfl,sub_le_self _ (mul_nonneg (hy b).le he)⟩
  refine ⟨point b (h-y b*e), ⟨hback _ _ hcap',?_⟩,hvertical _ _ _ he hcorrect.1⟩
  change penalizedHeight μ (height (point b (h-y b*e))) (radiusSq (point b (h-y b*e))) ≤ T
  rw [hheight _ _ hcap',hrad _ _ hcap']
  exact hcorrect.2.2

def ChordPenalty (g : Interpolation X) (U : Set X) (V : X → ℝ) (c : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ t : I,
    V (g.interp x y t) ≤ (1-(t : ℝ))*V x+(t : ℝ)*V y-
      c*((t : ℝ)*(1-(t : ℝ))*dist x y^2)

/-- Adding the chord penalty converts the error that is linear in the
length into a uniform bound. -/
theorem penalized_chord_defect {f V : X → ℝ} {β μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hf : LinearChordDefect g U f β) (hV : ChordPenalty g U V c)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (t : I) :
    penalizedHeight μ (f (g.interp x y t)) (V (g.interp x y t)) ≤
      (1-(t : ℝ))*penalizedHeight μ (f x) (V x)+(t : ℝ)*penalizedHeight μ (f y) (V y)
        +β^2/(16*μ*c) := by
  let d := dist x y
  let w := (t : ℝ)*(1-(t : ℝ))
  let k := μ*c
  have hk : 0 < k := mul_pos hμ hc
  have hw : 0 ≤ w := mul_nonneg t.prop.1 (sub_nonneg.mpr t.prop.2)
  have hcap : w ≤ 1/4 := by
    dsimp [w]
    nlinarith only [sq_nonneg ((t : ℝ)-1/2)]
  have hs : β*d-k*d^2 ≤ β^2/(4*k) := by
    apply (le_div_iff₀ (show 0 < 4*k by positivity)).2
    nlinarith only [sq_nonneg (2*k*d-β)]
  have hsmall := mul_le_mul_of_nonneg_left hs hw
  have hunif := mul_le_mul_of_nonneg_right hcap (show 0 ≤ β^2/(4*k) by positivity)
  have hterm : w*(β*d-k*d^2) ≤ β^2/(16*μ*c) :=
    hsmall.trans (hunif.trans_eq (by dsimp [k]; ring))
  have h₁ := hf x hx y hy t
  have h₂ := mul_le_mul_of_nonneg_left (hV x hx y hy t) hμ.le
  dsimp only [penalizedHeight]
  dsimp only [w,d,k] at hterm
  linarith only [h₁,h₂,hterm]

/-- The pointwise correction makes every interpolation of two sublevel
points uniformly close to that sublevel. -/
theorem approximate_convexity_of_correction {F : X → ℝ} {T ε : ℝ}
    (hε : 0 ≤ ε) (hU : SegmentClosed g.interp U)
    (hcorrection : ∀ p ∈ U, ∃ q ∈ sublevel U F T, dist p q ≤ max (F p-T) 0)
    (hdef : ∀ x ∈ U, ∀ y ∈ U, ∀ t : I,
      F (g.interp x y t) ≤ (1-(t : ℝ))*F x+(t : ℝ)*F y+ε) :
    ∀ x ∈ sublevel U F T, ∀ y ∈ sublevel U F T, ∀ t : I,
      Metric.infDist (g.interp x y t) (sublevel U F T) ≤ ε := by
  intro x hx y hy t
  obtain ⟨q,hq,he⟩ := hcorrection _ (hU x hx.1 y hy.1 t)
  have hmx := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr t.prop.2)
  have hmy := mul_le_mul_of_nonneg_left hy.2 t.prop.1
  have hFT : F (g.interp x y t)-T ≤ ε := by linarith only [hdef x hx.1 y hy.1 t,hmx,hmy]
  exact (Metric.infDist_le_dist_of_mem hq).trans (he.trans (max_le hFT hε))

/-- The replayed deep witness remains outside the penalized sublevel
when the replay error and the sublevel threshold each use at most one
quarter of the original height. -/
theorem deep_witness_gap {f V : X → ℝ} {a δ R b C Lf LG κ cap : ℝ}
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hLf : 0 ≤ Lf)
    (hLG : 0 < LG) (hκ : 0 ≤ κ)
    {S : Set X} (hS : S.Nonempty) (hSU : S ⊆ U) (hU : SegmentClosed g.interp U)
    (hzero : ∀ x ∈ S, f x ≤ 0) (hV : ∀ x ∈ U, 0 ≤ V x ∧ V x ≤ cap)
    (hsmall : Lf*C*δ ≤ b*R/4) (hthreshold : κ*cap ≤ b*R^2/4)
    (hLipf : ∀ x ∈ U, ∀ y ∈ U, |f x-f y| ≤ Lf*dist x y)
    (hLipG : ∀ x ∈ U, ∀ y ∈ U,
      |penalizedHeight (κ*a*δ) (f x) (V x)-penalizedHeight (κ*a*δ) (f y) (V y)| ≤ LG*dist x y)
    {p : X} (hp : p ∈ U) (hheight : b*a*δ*R^2 ≤ f p)
    {N : ℕ} {z : X} (hz : z ∈ stage g.interp S N) (hreplay : dist p z ≤ C*a*δ^2*R) :
    let A := sublevel U (fun x => penalizedHeight (κ*a*δ) (f x) (V x)) (κ*a*δ*cap)
    S ⊆ A ∧ z ∈ hull g.interp A ∧ b*a*δ*R^2/(2*LG) ≤ Metric.infDist z A := by
  let μ := κ*a*δ
  let F (x : X) := penalizedHeight μ (f x) (V x)
  let A := sublevel U F (μ*cap)
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hSA : S ⊆ A := by
    intro x hx
    have hVm := mul_le_mul_of_nonneg_left (hV x (hSU hx)).2 hμ
    refine ⟨hSU hx,?_⟩
    change F x ≤ μ*cap
    dsimp only [F,penalizedHeight]
    linarith only [hVm,hzero x hx]
  have hzS : z ∈ hull g.interp S := mem_iUnion.mpr ⟨N,hz⟩
  have hzU : z ∈ U := hull_minimal _ _ hSU hU hzS
  have hzA : z ∈ hull g.interp A :=
    hull_minimal _ _ (fun x hx => mem_iUnion.mpr ⟨0,hSA hx⟩)
      (hull_segmentClosed g.interp A) hzS
  have hgap : b*a*δ*R^2/2 ≤ F z-μ*cap := by
    have hfz := (le_abs_self (f p-f z)).trans
      ((hLipf p hp z hzU).trans (mul_le_mul_of_nonneg_left hreplay hLf))
    have h₁ := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ a*δ*R by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hthreshold (show 0 ≤ a*δ by positivity)
    have h₃ := mul_nonneg hμ (hV z hzU).1
    dsimp only [F,penalizedHeight,μ] at h₃ ⊢
    linarith only [hfz,hheight,h₁,h₂,h₃]
  refine ⟨hSA,hzA,(Metric.le_infDist (hS.mono hSA)).2 ?_⟩
  intro w hw
  have hFw : F w ≤ μ*cap := hw.2
  have hLw := (le_abs_self (F z-F w)).trans (hLipG z hzU w hw.1)
  apply (div_le_iff₀ (show 0 < 2*LG by positivity)).2
  linarith only [hgap,hFw,hLw]

/-- The same compact set has a uniform chord error and a point of its
ordinary hull separated from the set. -/
theorem oscillatory_stability_sublevel {f V : X → ℝ} {a δ R b C Lf LG κ cap c : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R) (hLf : 0 ≤ Lf)
    (hLG : 0 < LG) (hκ : 0 < κ) (hc : 0 < c)
    {S : Set X} (hS : S.Nonempty) (hSU : S ⊆ U) (hU : SegmentClosed g.interp U)
    (hcompact : IsCompact U)
    (hG : ContinuousOn (fun x => penalizedHeight (κ*a*δ) (f x) (V x)) U)
    (hf : LinearChordDefect g U f ((15/4)*a*δ^2)) (hpen : ChordPenalty g U V c)
    (hzero : ∀ x ∈ S, f x ≤ 0) (hV : ∀ x ∈ U, 0 ≤ V x ∧ V x ≤ cap)
    (hsmall : Lf*C*δ ≤ b*R/4) (hthreshold : κ*cap ≤ b*R^2/4)
    (hLipf : ∀ x ∈ U, ∀ y ∈ U, |f x-f y| ≤ Lf*dist x y)
    (hLipG : ∀ x ∈ U, ∀ y ∈ U,
      |penalizedHeight (κ*a*δ) (f x) (V x)-penalizedHeight (κ*a*δ) (f y) (V y)| ≤ LG*dist x y)
    {p : X} (hp : p ∈ U) (hheight : b*a*δ*R^2 ≤ f p)
    {N : ℕ} {z : X} (hz : z ∈ stage g.interp S N) (hreplay : dist p z ≤ C*a*δ^2*R)
    (hcorrect : ∀ x ∈ U, ∃ y ∈ sublevel U (fun w => penalizedHeight (κ*a*δ) (f w) (V w))
      (κ*a*δ*cap), dist x y ≤ max (penalizedHeight (κ*a*δ) (f x) (V x)-κ*a*δ*cap) 0) :
    let A := sublevel U (fun x => penalizedHeight (κ*a*δ) (f x) (V x)) (κ*a*δ*cap)
    IsCompact A ∧ A.Nonempty ∧ z ∈ hull g.interp A ∧
      b*a*δ*R^2/(2*LG) ≤ Metric.infDist z A ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ t : I,
        Metric.infDist (g.interp x y t) A ≤ (225/(256*κ*c))*a*δ^3 := by
  obtain ⟨hSA,hzA,hgap⟩ := deep_witness_gap (g := g) ha.le hδ.le hR hLf hLG hκ.le
    hS hSU hU hzero hV hsmall hthreshold hLipf hLipG hp hheight hz hreplay
  refine ⟨compact_sublevel hcompact hG,hS.mono hSA,hzA,hgap,?_⟩
  apply approximate_convexity_of_correction (g := g) (by positivity) hU hcorrect
  intro x hx y hy t
  have hd := penalized_chord_defect (g := g) (show 0 < κ*a*δ by positivity) hc hf hpen hx hy t
  rw [show ((15/4 : ℝ)*a*δ^2)^2/(16*(κ*a*δ)*c) = (225/(256*κ*c))*a*δ^3 by
    field_simp [hκ.ne',ha.ne',hδ.ne',hc.ne']
    ring] at hd
  exact hd

/-- Separation of an ordinary hull point gives a lower bound on the
Hausdorff distance to the closed hull. -/
theorem hull_gap_le_hausdorff {A : Set X} (hA : A.Nonempty) {D gap : ℝ}
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    {z : X} (hz : z ∈ hull g.interp A) (hgap : gap ≤ Metric.infDist z A) :
    gap ≤ Metric.hausdorffDist A (closure (hull g.interp A)) := by
  obtain ⟨N,hN⟩ := mem_iUnion.mp hz
  exact (stage_separation_of_pairwise hA hdiam hN
    (m := 0) (fun _ hw => hgap.trans (Metric.infDist_le_dist_of_mem hw))).2

end Sublevels

/-- A positive cube root calibrates the normalized oscillation length
when the physical error is at most (KD^3). -/
theorem cube_root_parameter {ε Q : ℝ} (hε : 0 < ε) (hQ : 0 < Q) (hεQ : ε ≤ Q) :
    let r := (ε/Q) ^ (1/3 : ℝ)
    0 < r ∧ r ≤ 1 ∧ r^3 = ε/Q ∧ Q*r = Q^(2/3 : ℝ)*ε^(1/3 : ℝ) := by
  dsimp only
  have hp := div_pos hε hQ
  have hcube : ((ε/Q)^(1/3 : ℝ))^3 = ε/Q := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
    norm_num
  refine ⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_one hp.le ((div_le_one hQ).2 hεQ)
    (by norm_num),hcube,?_⟩
  rw [Real.div_rpow hε.le hQ.le]
  have hpos := Real.rpow_pos_of_pos hQ (1/3 : ℝ)
  have hsplit : Q^(2/3 : ℝ)*Q^(1/3 : ℝ) = Q := by
    rw [← Real.rpow_add hQ,show (2/3 : ℝ)+1/3 = 1 by norm_num,Real.rpow_one]
  have hd : Q^(2/3 : ℝ) = Q/Q^(1/3 : ℝ) := (eq_div_iff hpos.ne').2 hsplit
  rw [hd]
  ring

/-- Rescaling converts the uniform cubic error into the prescribed
physical error and the linear witness gap into its cube root. -/
theorem stability_scale_budget {s K D ρ R θ δ r ε a b L C : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hD : 0 < D) (hε : 0 ≤ ε)
    (hsq : s^2 = 2/K) (hR : R = ρ*D/s)
    (hr : r^3 = ε/(K*D^3)) (hδ : δ = θ*R*r)
    (hbudget : C*a*θ^3*ρ^3/2 ≤ 1) :
    s*(C*a*δ^3) ≤ ε ∧
    s*(b*a*δ*R^2/(2*L)) = (b*a*θ*ρ^3/(4*L))*(K*D^3)*r := by
  have hQ : K*D^3 ≠ 0 := by positivity
  have hscale := scale_cubic_gap hs hsq hR
  constructor
  · calc
      _ = (C*a*θ^3)*(s*R^3)*r^3 := by rw [hδ]; ring
      _ = (C*a*θ^3*ρ^3/2)*ε := by
        rw [hscale,hr]
        field_simp [hQ]
        ring
      _ ≤ ε := (mul_le_mul_of_nonneg_right hbudget hε).trans_eq (one_mul ε)
  · calc
      _ = (b*a*θ/(2*L))*(s*R^3)*r := by rw [hδ]; ring
      _ = _ := by rw [hscale]; ring

section PhysicalMetric

open Metric

variable {X : Type*} [original : MetricSpace X]

/-- Point-to-set distance scales by the length factor for every nonempty set. -/
theorem stability_infDist_rescaled {s : ℝ} (hs : 0 < s)
    {A : Set X} (hA : A.Nonempty) {p : X} :
    @Metric.infDist X (depthRescaledMetric s hs).toPseudoMetricSpace p A = s*infDist p A := by
  let M := @depthRescaledMetric X original s hs
  let n := @Metric.infDist X M.toPseudoMetricSpace p A
  let o := @Metric.infDist X original.toPseudoMetricSpace p A
  have hlow : s*o ≤ n := by
    refine (@Metric.le_infDist X M.toPseudoMetricSpace A p _ hA).2 ?_
    intro w hw
    change s*o ≤ s*@dist X original.toDist p w
    exact mul_le_mul_of_nonneg_left
      (@Metric.infDist_le_dist_of_mem X original.toPseudoMetricSpace A p w hw) hs.le
  have hhigh : n/s ≤ o := by
    refine (@Metric.le_infDist X original.toPseudoMetricSpace A p _ hA).2 ?_
    intro w hw
    apply (div_le_iff₀ hs).2
    have hd := @Metric.infDist_le_dist_of_mem X M.toPseudoMetricSpace A p w hw
    change n ≤ s*@dist X original.toDist p w at hd
    simpa only [mul_comm s] using hd
  change n = s*o
  exact le_antisymm (by simpa only [mul_comm s] using (div_le_iff₀ hs).mp hhigh) hlow

/-- The set bound in physical units, from the normalized chord-defect
and deep-witness estimates. -/
theorem cube_root_stability_rescaled {g : Interpolation X} {A : Set X} {z : X}
    {s K D ρ R θ δ ε a b L C D₁ : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hD : 0 < D) (hε : 0 < ε) (hεQ : ε ≤ K*D^3)
    (hsq : s^2 = 2/K) (hR : R = ρ*D/s) (hρD : D₁*ρ ≤ 1)
    (hδ : δ = θ*R*(ε/(K*D^3))^(1/3 : ℝ))
    (hbudget : C*a*θ^3*ρ^3/2 ≤ 1)
    (hAc : IsCompact A) (hA : A.Nonempty) (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D₁*R)
    (hz : z ∈ hull g.interp A) (hgap : b*a*δ*R^2/(2*L) ≤ infDist z A)
    (hdef : ∀ x ∈ A, ∀ y ∈ A, ∀ t : I, infDist (g.interp x y t) A ≤ C*a*δ^3) :
    letI : MetricSpace X := depthRescaledMetric s hs
    let g' := @depthRescaledInterpolation X original g s hs
    IsCompact A ∧ diam A ≤ D ∧ z ∈ hull g'.interp A ∧
      (b*a*θ*ρ^3/(4*L))*(K*D^3)^(2/3 : ℝ)*ε^(1/3 : ℝ) ≤ infDist z A ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ t : I, infDist (g'.interp x y t) A ≤ ε := by
  obtain ⟨_,_,hr,hfactor⟩ := cube_root_parameter hε (show 0 < K*D^3 by positivity) hεQ
  obtain ⟨herr,hval⟩ := stability_scale_budget hs hK hD hε.le hsq hR hr hδ hbudget
  have hd : ∀ x ∈ A, ∀ y ∈ A, @dist X (depthRescaledMetric s hs).toDist x y ≤ D := by
    intro x hx y hy
    change s*dist x y ≤ D
    calc
      _ ≤ s*(D₁*R) := mul_le_mul_of_nonneg_left (hdiam x hx y hy) hs.le
      _ = (D₁*ρ)*D := by rw [hR]; field_simp [hs.ne']; ring
      _ ≤ D := (mul_le_mul_of_nonneg_right hρD hD.le).trans_eq (one_mul D)
  refine ⟨hAc,@diam_le_of_forall_dist_le X (depthRescaledMetric s hs).toPseudoMetricSpace
    A D hD.le hd,hz,?_,?_⟩
  · rw [stability_infDist_rescaled hs hA]
    calc
      _ = s*(b*a*δ*R^2/(2*L)) := by
        rw [hval,mul_assoc (b*a*θ*ρ^3/(4*L)) (K*D^3),hfactor]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap hs.le
  · intro x hx y hy t
    change @Metric.infDist X (depthRescaledMetric s hs).toPseudoMetricSpace (g.interp x y t) A ≤ ε
    rw [stability_infDist_rescaled hs hA]
    exact (mul_le_mul_of_nonneg_left (hdef x hx y hy t) hs.le).trans herr

end PhysicalMetric

end

end KKM.InterpolationSetStability
