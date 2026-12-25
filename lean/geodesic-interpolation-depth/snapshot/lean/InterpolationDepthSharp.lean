import InterpolationShallowHeight
import InterpolationDepthCompactness

/-! Combining the deep witness with the bound on the height of a shallow stage. -/

open Set Metric
open scoped unitInterval

namespace KKM.InterpolationTreeClipping

open HullStageDescent

noncomputable section

variable {X : Type*} [MetricSpace X] {g : Interpolation X}

/-- A decreasing barrier constructs an actual finite tree by induction on
the remaining depth. A terminal node needs no split. -/
theorem exists_stopped_tree_of_split {U A : Set X} {H : X → ℝ} {d B : ℝ} {N : ℕ}
    (hactive : ∀ x ∈ U, x ∉ A → -B < H x)
    (hsplit : ∀ x ∈ U, x ∉ A → ∃ y ∈ U, ∃ z ∈ U, ∃ t : I,
      g.interp y z t = x ∧ H y ≤ H x-d ∧ H z ≤ H x-d)
    {p : X} (hp : p ∈ U) (hH : H p ≤ (N : ℝ)*d-B) :
    ∃ T : Tree X, T.value g = p ∧ T.LeavesIn A ∧ T.interpolationDepth ≤ N := by
  classical
  induction N generalizing p with
  | zero =>
    have ha : p ∈ A := by
      by_contra h
      simp only [Nat.cast_zero,zero_mul,zero_sub] at hH
      exact (not_lt_of_ge hH) (hactive p hp h)
    exact ⟨.leaf p,rfl,ha,le_rfl⟩
  | succ n ih =>
    by_cases ha : p ∈ A
    · exact ⟨.leaf p,rfl,ha,Nat.zero_le _⟩
    obtain ⟨y,hy,z,hz,t,ht,hY,hZ⟩ := hsplit p hp ha
    rw [Nat.cast_succ] at hH
    obtain ⟨T,hT,hTA,hTn⟩ := ih hy (by linarith only [hY,hH])
    obtain ⟨V,hV,hVA,hVn⟩ := ih hz (by linarith only [hZ,hH])
    exact ⟨.join t T V,by simpa only [Tree.value,hT,hV] using ht,⟨hTA,hVA⟩,
      Nat.succ_le_succ (max_le hTn hVn)⟩

/-- The oscillatory barrier has a finite budget, and replacing its stopped
leaves by second-stage points produces an ordinary hull point. -/
theorem deep_stage_of_stopping {K R δ a b lam error : ℝ}
    (hc : SquareComparison g K) (hs : EndpointSpeed g)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    {U A S : Set X} {H : X → ℝ}
    (hactive : ∀ x ∈ U, x ∉ A → -(b*a*δ*R^2) < H x)
    (hsplit : ∀ x ∈ U, x ∉ A → ∃ y ∈ U, ∃ z ∈ U, ∃ t : I,
      g.interp y z t = x ∧ H y ≤ H x-a*lam^2*δ^3/4 ∧ H z ≤ H x-a*lam^2*δ^3/4)
    {p : X} (hp : p ∈ U) (hH : H p ≤ 0)
    (hleaf : ∀ x ∈ A, ∃ y ∈ stage g.interp S 2, dist x y ≤ error) :
    ∃ N : ℕ, ∃ z ∈ stage g.interp S N, dist p z ≤ error := by
  let d := a*lam^2*δ^3/4
  have hd : 0 < d := by dsimp [d]; positivity
  let B := b*a*δ*R^2
  obtain ⟨N,hN⟩ := exists_nat_ge (B/d)
  have hheight : H p ≤ (N : ℝ)*d-B :=
    hH.trans (sub_nonneg.mpr ((div_le_iff₀ hd).mp hN))
  have hs' : ∀ x ∈ U, x ∉ A → ∃ y ∈ U, ∃ z ∈ U, ∃ t : I,
      g.interp y z t = x ∧ H y ≤ H x-d ∧ H z ≤ H x-d := by
    intro x hx hA
    obtain ⟨y,hy,z,hz,t,ht,hY,hZ⟩ := hsplit x hx hA
    exact ⟨y,hy,z,hz,t,ht,by dsimp [d]; linarith only [hY],by dsimp [d]; linarith only [hZ]⟩
  obtain ⟨T,hT,hTA,_⟩ := exists_stopped_tree_of_split hactive hs' hp hheight
  obtain ⟨z,hz,hr⟩ := Tree.exists_stage_replay hc hs hTA hleaf
  exact ⟨_,z,hz,by simpa only [hT] using hr⟩

/-- A common positive frequency factor works at depth zero and at every
positive depth. -/
theorem exists_oscillation_factor {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ*C ≤ b/2 := by
  have hp : 0 < (2*(1+b+C)) := by positivity
  refine ⟨b/(2*(1+b+C)),div_pos hb hp,(div_le_iff₀ hp).mpr (by linarith),?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  nlinarith only [sq_nonneg b,hb]

/-- A derivative bound for normalized height along a chord also bounds
the change of its positive part between the endpoints. -/
theorem clipped_height_distance_along {h y dh dy : ℝ → ℝ} {A B ell : ℝ}
    (hB : 0 ≤ B)
    (hypos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < y t)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (dh t) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (dy t) t)
    (hhvel : ∀ t ∈ Icc (0 : ℝ) 1, |dh t/y t| ≤ A*ell)
    (hyvel : ∀ t ∈ Icc (0 : ℝ) 1, |dy t/y t| ≤ ell)
    (hval : ∀ t ∈ Icc (0 : ℝ) 1, |h t/y t| ≤ B) :
    |max (h 0/y 0) 0-max (h 1/y 1) 0| ≤ (A+B)*ell := by
  let F (t : ℝ) := h t/y t
  let dF (t : ℝ) := dh t/y t-F t*(dy t/y t)
  have hF (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (dF t) t := by
    have hne := (hypos t ht).ne'
    convert (hh t ht).div (hy t ht) hne using 1
    dsimp only [dF,F]
    field_simp [hne]
    ring
  obtain ⟨t,ht,hmean⟩ := exists_hasDerivAt_eq_slope F dF
    (show (0 : ℝ) < 1 by norm_num)
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => hF s (Ioo_subset_Icc_self hs))
  have hmean' : dF t = F 1-F 0 := by simpa only [sub_zero,div_one] using hmean
  have ht' := Ioo_subset_Icc_self ht
  have hprod : |F t*(dy t/y t)| ≤ B*ell := by
    rw [abs_mul]
    exact mul_le_mul (hval t ht') (hyvel t ht') (abs_nonneg _) hB
  calc
    _ ≤ |F 0-F 1| := abs_max_sub_max_le_abs _ _ _
    _ = |dF t| := by rw [abs_sub_comm, hmean']
    _ ≤ |dh t/y t|+|F t*(dy t/y t)| := by
      dsimp only [dF]
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (dh t/y t) (-(F t*(dy t/y t)))
    _ ≤ _ := (add_le_add (hhvel t ht') hprod).trans_eq (add_mul A B ell).symm

/-- Turning the height gap into distance uses the same Lipschitz bound at
the deep root, its replay, and all points at the shallow stage. -/
theorem height_gap_distance {a b θ R D₁ C L : ℝ} (ha : 0 < a)
    (hθ : 0 < θ) (hR : 0 < R) (hD₁ : 0 ≤ D₁) (hC : 0 ≤ C) (hL : 0 < L)
    (hθsmall : θ*(L*C+(15/8)*D₁) ≤ b/2) {m : ℕ} {δ : ℝ}
    (hδ : δ = θ*R/Real.sqrt ((m : ℝ)+1)) {p z w : X} {f : X → ℝ}
    (hp : b*a*δ*R^2 ≤ f p)
    (hdeep : dist p z ≤ C*a*δ^2*R)
    (hshallow : f w ≤ (15/8)*D₁*a*δ^2*R*Real.sqrt (m : ℝ))
    (hLp : |f p-f z| ≤ L*dist p z)
    (hLw : |f z-f w| ≤ L*dist z w) :
    (b*a*θ/(2*L))*R^3/Real.sqrt ((m : ℝ)+1) ≤ dist z w := by
  let r := Real.sqrt ((m : ℝ)+1)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have h1 : 1 ≤ r := by
    change (1 : ℝ) ≤ Real.sqrt ((m : ℝ)+1)
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg m))
  have hδp : 0 < δ := by rw [hδ]; positivity
  have hδr : δ*r = θ*R := by rw [hδ]; exact div_mul_cancel₀ _ hr.ne'
  have hδr₀ : δ ≤ θ*R := by
    rw [← hδr]
    exact le_mul_of_one_le_right hδp.le h1
  have hm : Real.sqrt (m : ℝ) ≤ r := Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
  have hδr₁ : δ*Real.sqrt (m : ℝ) ≤ θ*R :=
    (mul_le_mul_of_nonneg_left hm hδp.le).trans_eq hδr
  have htotal : L*(C*a*δ^2*R)+(15/8)*D₁*a*δ^2*R*Real.sqrt (m : ℝ) ≤
      b*a*δ*R^2/2 := by
    have h₁ := mul_le_mul_of_nonneg_left hδr₀
      (show 0 ≤ L*C*a*δ*R by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hδr₁
      (show 0 ≤ (15/8 : ℝ)*D₁*a*δ*R by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hθsmall (show 0 ≤ a*δ*R^2 by positivity)
    linarith only [h₁,h₂,h₃]
  have hcomp : b*a*δ*R^2/2 ≤ L*dist z w := by
    have h₁ := (le_abs_self (f p-f z)).trans
      (hLp.trans (mul_le_mul_of_nonneg_left hdeep hL.le))
    have h₂ := (le_abs_self (f z-f w)).trans hLw
    linarith only [hp,h₁,h₂,hshallow,htotal]
  calc
    _ = (b*a*δ*R^2/2)/L := by rw [hδ]; ring
    _ ≤ _ := (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hcomp)

/-- The distance lower bound applies to an actual finite-stage witness and
all of the shallow stage of the same generators. -/
theorem oscillatory_depth_separation {K a b θ R D₁ C L : ℝ} (hc : SquareComparison g K)
    (ha : 0 < a) (hθ : 0 < θ) (hR : 0 < R) (hD₁ : 0 ≤ D₁)
    (hC : 0 ≤ C) (hL : 0 < L) (hθsmall : θ*(L*C+(15/8)*D₁) ≤ b/2)
    {m : ℕ} {δ : ℝ} (hδ : δ = θ*R/Real.sqrt ((m : ℝ)+1))
    {U S : Set X} {f : X → ℝ} (hSU : S ⊆ U) (hclosed : SegmentClosed g.interp U)
    {p₀ p : X} (hp : p ∈ U) (hheight : b*a*δ*R^2 ≤ f p)
    (hrad : ∀ x ∈ S, dist x p₀ ≤ D₁*R) (hzero : ∀ x ∈ S, f x ≤ 0)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, |f x-f y| ≤ L*dist x y)
    (coords : ∀ x ∈ U, ∀ y ∈ U, ClippedChordHeight.MomentumChord ((3/2)*a*δ^2*dist x y))
    (hcoord : ∀ x (hx : x ∈ U) y (hy : y ∈ U) (t : I),
      f (g.interp x y t) = (coords x hx y hy).height t)
    (hdeep : ∃ N : ℕ, ∃ z ∈ stage g.interp S N, dist p z ≤ C*a*δ^2*R) :
    ∃ N : ℕ, ∃ z ∈ stage g.interp S N, ∀ w ∈ stage g.interp S m,
      (b*a*θ/(2*L))*R^3/Real.sqrt ((m : ℝ)+1) ≤ dist z w := by
  obtain ⟨N,z,hz,her⟩ := hdeep
  have hU : hull g.interp S ⊆ U := hull_minimal _ _ hSU hclosed
  have hzU := hU (mem_iUnion.mpr ⟨N,hz⟩)
  refine ⟨N,z,hz,?_⟩
  intro w hw
  have hwU := hU (mem_iUnion.mpr ⟨m,hw⟩)
  have hh := oscillatory_stage_height_le hc ha.le hR.le hD₁ coords hcoord
    hSU hclosed hw hrad hzero
  exact height_gap_distance ha hθ hR hD₁ hC hL hθsmall hδ hheight her hh
    (hLip p hp z hzU) (hLip z hzU w hwU)

/-- A point of a later finite stage gives the same lower bound on both the
distance to the shallow stage and its Hausdorff distance to the closed hull. -/
theorem stage_separation_of_pairwise {S : Set X} (hS : S.Nonempty)
    {D gap : ℝ} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    {m N : ℕ} {z : X} (hz : z ∈ stage g.interp S N)
    (hgap : ∀ w ∈ stage g.interp S m, gap ≤ dist z w) :
    gap ≤ infDist z (stage g.interp S m) ∧
      gap ≤ hausdorffDist (stage g.interp S m) (closure (hull g.interp S)) := by
  let H := stage g.interp S m
  let Q := closure (hull g.interp S)
  have hHQ : H ⊆ Q := fun x hx => subset_closure (mem_iUnion.mpr ⟨m,hx⟩)
  have hzQ : z ∈ Q := subset_closure (mem_iUnion.mpr ⟨N,hz⟩)
  have hH : H.Nonempty := hS.mono (stage_mono g.interp S (Nat.zero_le m))
  have hbQ : Bornology.IsBounded Q := Metric.isBounded_iff.2
    ⟨D,closure_hull_dist_le (g := g) hD⟩
  have hfin := hausdorffEdist_ne_top_of_nonempty_of_bounded ⟨z,hzQ⟩ hH hbQ (hbQ.subset hHQ)
  have hi : gap ≤ infDist z H := (le_infDist hH).2 hgap
  have hh := hi.trans (infDist_le_hausdorffDist_of_mem hzQ hfin)
  refine ⟨hi,?_⟩
  change gap ≤ hausdorffDist H Q
  rwa [hausdorffDist_comm (s := H) (t := Q)]

/-- In the small-curvature-diameter regime, the chosen model radius
lies in the same coordinate patch for all depths. -/
theorem depth_scale_parameters {K D ρ R₀ : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hρ : 0 < ρ) (hρR : ρ ≤ R₀) (hKD : K*D^2 ≤ 1) :
    let s := Real.sqrt (2/K)
    let R := ρ*D/s
    0 < s ∧ s^2 = 2/K ∧ 0 < R ∧ R ≤ R₀ := by
  dsimp only
  have hp : 0 < 2/K := by positivity
  have hs : 0 < Real.sqrt (2/K) := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  have hDs : D ≤ Real.sqrt (2/K) := by
    apply le_of_sq_le_sq _ hs.le
    rw [hsq]
    apply (le_div_iff₀ hK).2
    linarith only [hKD]
  refine ⟨hs,hsq,by positivity,?_⟩
  apply le_trans _ hρR
  exact (div_le_iff₀ hs).2 (mul_le_mul_of_nonneg_left hDs hρ.le)

/-- Length rescaling takes the cubic model gap to a linear curvature factor. -/
theorem scale_cubic_gap {s K ρ D R : ℝ} (hs : 0 < s)
    (hsq : s^2 = 2/K) (hR : R = ρ*D/s) :
    s*R^3 = (ρ^3/2)*K*D^3 := by
  calc
    _ = (ρ^3*D^3)/s^2 := by rw [hR]; field_simp [hs.ne']; ring
    _ = _ := by rw [hsq,div_div_eq_mul_div]; ring

/-- The normalized pinching interval after length rescaling. -/
theorem scaled_pinching_interval {κ K s : ℝ} (hK : 0 < K)
    (hsq : s^2 = 2/K) (hκ₀ : -2 ≤ κ) (hκ₁ : κ ≤ -(1/2)) :
    -K ≤ κ/s^2 ∧ κ/s^2 ≤ -K/4 := by
  rw [hsq,div_div_eq_mul_div]
  have hl := mul_le_mul_of_nonneg_right hκ₀ hK.le
  have hu := mul_le_mul_of_nonneg_right hκ₁ hK.le
  constructor <;> linarith only [hl,hu]


section Rescaling

variable {Y : Type*} [original : MetricSpace Y]

/-- Multiplying all distances by a positive factor preserves the original
topology. -/
def depthRescaledMetric (s : ℝ) (hs : 0 < s) : MetricSpace Y :=
  MetricSpace.ofDistTopology (fun x y : Y => s*dist x y)
    (by intro x; change s*dist x x = 0; rw [dist_self,mul_zero])
    (fun x y => by change s*dist x y = s*dist y x; rw [dist_comm x y])
    (fun x y z => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hs.le)
    (by
      intro U
      rw [Metric.isOpen_iff]
      constructor
      · intro h x hx
        obtain ⟨ε,hε,hball⟩ := h x hx
        refine ⟨s*ε,mul_pos hs hε,?_⟩
        intro y hy
        exact hball (mem_ball.2 ((mul_lt_mul_left hs).mp
          (by simpa only [dist_comm x y] using hy)))
      · intro h x hx
        obtain ⟨ε,hε,hu⟩ := h x hx
        refine ⟨ε/s,div_pos hε hs,?_⟩
        intro y hy
        have hxy : dist x y < ε/s := by simpa only [dist_comm y x] using (mem_ball.1 hy)
        exact hu y (by simpa only [mul_comm s] using (lt_div_iff₀ hs).mp hxy))
    (fun x y h => eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left hs.ne'))

/-- Length rescaling uses the identical interpolation map at each stage. -/
def depthRescaledInterpolation (g : Interpolation Y) {s : ℝ} (hs : 0 < s) :
    @Interpolation Y (depthRescaledMetric s hs) := by
  refine @Interpolation.mk Y (depthRescaledMetric s hs) g.point g.left g.right
    g.continuousOn g.subsegment ?_
  intro x y p t ht
  change s*dist (g.point x y t) p ≤ (1-t)*(s*dist x p)+t*(s*dist y p)
  have h := mul_le_mul_of_nonneg_left (g.dist_le x y p ht) hs.le
  linarith only [h]

/-- Under metric rescaling the witness stays in the same finite stage and
gives the cubic-curvature lower bound in the rescaled metric. -/
theorem rescaled_depth_lower_bound {g : Interpolation Y} {S : Set Y}
    {s K ρ R D D₁ a b θ L : ℝ} (hs : 0 < s) (hD : 0 < D)
    (hρD : 2*D₁*ρ ≤ 1) (hsq : s^2 = 2/K) (hR : R = ρ*D/s)
    (hS : S.Nonempty) {p₀ : Y} (hrad : ∀ x ∈ S, dist x p₀ ≤ D₁*R)
    {m N : ℕ} {z : Y} (hz : z ∈ stage g.interp S N)
    (hsep : ∀ w ∈ stage g.interp S m,
      (b*a*θ/(2*L))*R^3/Real.sqrt ((m : ℝ)+1) ≤ dist z w) :
    letI : MetricSpace Y := depthRescaledMetric s hs
    let g' := @depthRescaledInterpolation Y original g s hs
    let gap := (b*a*θ*ρ^3/(4*L))*K*D^3/Real.sqrt ((m : ℝ)+1)
    diam S ≤ D ∧ z ∈ stage g'.interp S N ∧
      gap ≤ infDist z (stage g'.interp S m) ∧
      gap ≤ hausdorffDist (stage g'.interp S m) (closure (hull g'.interp S)) := by
  let g' := @depthRescaledInterpolation Y original g s hs
  let gap := (b*a*θ*ρ^3/(4*L))*K*D^3/Real.sqrt ((m : ℝ)+1)
  have hbnd : ∀ x ∈ S, ∀ y ∈ S,
      @dist Y (depthRescaledMetric s hs).toDist x y ≤ D := by
    intro x hx y hy
    change s*dist x y ≤ D
    have hy' : dist p₀ y ≤ D₁*R := by rw [dist_comm]; exact hrad y hy
    have hxy : dist x y ≤ 2*D₁*R := by
      linarith only [dist_triangle x p₀ y,hrad x hx,hy']
    calc
      _ ≤ s*(2*D₁*R) := mul_le_mul_of_nonneg_left hxy hs.le
      _ = (2*D₁*ρ)*D := by rw [hR]; field_simp [hs.ne']; ring
      _ ≤ D := (mul_le_mul_of_nonneg_right hρD hD.le).trans_eq (one_mul D)
  have hgap : ∀ w ∈ stage (@Interpolation.interp Y (depthRescaledMetric s hs) g') S m,
      gap ≤ @dist Y (depthRescaledMetric s hs).toDist z w := by
    intro w hw
    change gap ≤ s*dist z w
    calc
      _ = s*((b*a*θ/(2*L))*R^3/Real.sqrt ((m : ℝ)+1)) := by
        dsimp [gap]
        rw [show s*((b*a*θ/(2*L))*R^3/Real.sqrt ((m : ℝ)+1)) =
          (b*a*θ/(2*L))*(s*R^3)/Real.sqrt ((m : ℝ)+1) by ring,
          scale_cubic_gap hs hsq hR]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsep w hw) hs.le
  have hresult := @stage_separation_of_pairwise Y (depthRescaledMetric s hs) g' S hS D gap hbnd
    m N z hz hgap
  exact ⟨@diam_le_of_forall_dist_le Y (depthRescaledMetric s hs).toPseudoMetricSpace
    S D hD.le hbnd,hz,hresult⟩

/-- The finite witness and the shallow-tree estimate imply the physical
lower bound in the same rescaled metric. The geometric inputs are the
oscillatory chord data and the finite replay estimate. -/
theorem oscillatory_rescaled_depth_lower_bound {g : Interpolation Y}
    {K₀ K D a b ρ R θ δ s D₁ C L : ℝ} (hc : SquareComparison g K₀)
    (hs : 0 < s) (hD : 0 < D) (ha : 0 < a) (hθ : 0 < θ) (hR' : 0 < R)
    (hD₁ : 0 ≤ D₁) (hC : 0 ≤ C) (hL : 0 < L)
    (hρD : 2*D₁*ρ ≤ 1) (hsq : s^2 = 2/K) (hR : R = ρ*D/s)
    (hθsmall : θ*(L*C+(15/8)*D₁) ≤ b/2) {m : ℕ}
    (hδ : δ = θ*R/Real.sqrt ((m : ℝ)+1))
    {U S : Set Y} {f : Y → ℝ} (hS : S.Nonempty) (hSU : S ⊆ U)
    (hclosed : SegmentClosed g.interp U) {p₀ p : Y} (hp : p ∈ U)
    (hheight : b*a*δ*R^2 ≤ f p)
    (hrad : ∀ x ∈ S, dist x p₀ ≤ D₁*R) (hzero : ∀ x ∈ S, f x ≤ 0)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, |f x-f y| ≤ L*dist x y)
    (coords : ∀ x ∈ U, ∀ y ∈ U, ClippedChordHeight.MomentumChord ((3/2)*a*δ^2*dist x y))
    (hcoord : ∀ x (hx : x ∈ U) y (hy : y ∈ U) (t : I),
      f (g.interp x y t) = (coords x hx y hy).height t)
    (hdeep : ∃ N : ℕ, ∃ z ∈ stage g.interp S N, dist p z ≤ C*a*δ^2*R) :
    letI : MetricSpace Y := depthRescaledMetric s hs
    let g' := @depthRescaledInterpolation Y original g s hs
    let gap := (b*a*θ*ρ^3/(4*L))*K*D^3/Real.sqrt ((m : ℝ)+1)
    diam S ≤ D ∧ ∃ N, ∃ z ∈ stage g'.interp S N,
      gap ≤ infDist z (stage g'.interp S m) ∧
      gap ≤ hausdorffDist (stage g'.interp S m) (closure (hull g'.interp S)) := by
  obtain ⟨N,z,hz,hsep⟩ := oscillatory_depth_separation hc ha hθ hR' hD₁ hC hL
    hθsmall hδ hSU hclosed hp hheight hrad hzero hLip coords hcoord hdeep
  obtain ⟨hd,hz',hgap⟩ := rescaled_depth_lower_bound hs hD hρD hsq hR hS hrad hz hsep
  exact ⟨hd,N,z,hz',hgap⟩

end Rescaling

end

end KKM.InterpolationTreeClipping
