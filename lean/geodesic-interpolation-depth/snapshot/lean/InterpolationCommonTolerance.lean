import InterpolationPublicationRate

/-!
# A common replay tolerance for interpolation depth and gate cost

The witnesses come from `reusable_bound`. The interpolation on the length
metric is unique, so its shallow stages agree with the ones in the height
comparison. The lower bound is uniform on a nonempty stage, including stage
zero. The accuracy in the cost problem is exactly the stage test's tolerance.
-/

open Real Filter Metric
open scoped Topology unitInterval
open KKM KKM.HullStageDescent KKM.InterpolationTreeClipping
open KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open KKM.OscillatoryDepthLowerBound
open KKM.OscillatoryChordHeight
open KKM.OscillatoryCollarSplit
open private apex apex_coordinates apex_distance_le from OscillatoryDepthLowerBound

noncomputable section
namespace Excursion.Publication
set_option maxHeartbeats 1600000

/-- The closed exponential threshold in Proposition 2, including A = 1. -/
theorem witness_threshold {s K A : ℝ} {N : ℕ}
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hs : exp (K * A^5000) ≤ s)
    (rate : (log s / K)^((5000:ℝ)⁻¹) * s^3 < (N:ℝ)) :
    A * s^3 < (N:ℝ) := by
  have hpos := zero_lt_one.trans_le hA
  have hs0 := (exp_pos _).trans_le hs
  have hpow : A^5000 ≤ log s / K := by
    rw [le_div_iff₀ (zero_lt_one.trans_le hK), mul_comm]
    exact (Real.le_log_iff_exp_le hs0).mpr hs
  have hroot := Real.rpow_le_rpow (pow_nonneg hpos.le _)
    hpow (by norm_num : (0:ℝ) ≤ (5000:ℝ)⁻¹)
  rw [← Real.rpow_natCast_mul hpos.le, Nat.cast_ofNat,
    mul_inv_cancel₀ (by norm_num : (5000:ℝ) ≠ 0), Real.rpow_one] at hroot
  exact (mul_le_mul_of_nonneg_right hroot (pow_nonneg hs0.le 3)).trans_lt rate

/-- The fixed accuracy schedule preserves the logarithmic factor in the gate bound. -/
theorem common_tolerance_growth {K θ : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ)
    (N : ℕ → ℕ)
    (h : ∀ m : ℕ, (log (sqrt ((m : ℝ)+1)/θ) / K)^((5000:ℝ)⁻¹) *
      (sqrt ((m : ℝ)+1)/θ)^3 < (N m : ℝ)) :
    Tendsto (fun m => (N m : ℝ) / (((m : ℝ)+1)^((3:ℝ)/2))) atTop atTop := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun m : ℕ => sqrt ((m : ℝ)+1)/θ) atTop atTop :=
    (show Tendsto (fun m : ℕ => sqrt ((m : ℝ)+1)) atTop atTop by
      simpa only [sqrt_eq_rpow, Function.comp_def] using
        (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/2)).comp ht).atTop_div_const hθ
  have hl := (tendsto_rpow_atTop (by norm_num : 0 < (5000:ℝ)⁻¹)).comp
    ((tendsto_log_atTop.comp hs).atTop_div_const (lt_of_lt_of_le zero_lt_one hK))
  have H : Tendsto (fun m : ℕ => (log (sqrt ((m : ℝ)+1)/θ) / K)^((5000:ℝ)⁻¹) *
      (1/θ)^3) atTop atTop := hl.atTop_mul_const (by positivity)
  apply tendsto_atTop_mono' _ _ H
  filter_upwards [] with m
  have hp : 0 < (m : ℝ)+1 := by positivity
  have he : (((m : ℝ)+1)^((3:ℝ)/2)) = (sqrt ((m : ℝ)+1))^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]
    congr 1
    norm_num
  rw [he]
  apply (le_div_iff₀ (pow_pos (sqrt_pos.2 hp) _)).2
  have hm := (h m).le
  convert hm using 1
  ring

/-- The replay is uniformly separated from even the closure of stage m.  The
formal height estimate has constant 24; this leaves room for strict separation
at the publication accuracy with denominator 64. -/
private theorem replay_stage_distance {a fan R θ δ : ℝ} {m : ℕ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < a) (hf : 0 < fan) (hR : 0 < R) (hR₁ : R ≤ 1/100000)
    (hbR : fan * R ≤ 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hsmall : θ * (24 * 670 + (15/8) * 600) ≤ fan/2)
    (he : δ = θ*R/sqrt ((m:ℝ)+1))
    (geo : ∀ (d : ℝ) (hd : d ∈ Set.Icc (0:ℝ) 1), 0 < d →
      letI : MetricSpace Domain := lengthMetric ha hd
      ∃ g : Interpolation Domain, HasMinimizingChartChords a d (Equiv.refl Domain) g ∧
        EndpointSpeed g ∧ CatZeroVertexComparison g ∧ SquareComparison g 2)
    (z P : Domain)
    (hP : toCoordinates P.val = ![0,1,fan*a*δ*R^2])
    (hnear : lengthDist a δ P z ≤ 670*a*δ^2*R) :
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    ∀ g : Interpolation Domain, (∀ h : Interpolation Domain, h.interp = g.interp) →
      (∃ j : ℕ, z ∈ stage g.interp (seeds R) j) →
      fan/64*(a*δ*R^2) < infDist z (stage g.interp (seeds R) m) := by
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  have hr : 1 ≤ sqrt ((m:ℝ)+1) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg m)))
  have hd : 0 < δ := by rw [he]; positivity
  have hdr : δ ≤ R := by
    rw [he]
    exact (div_le_iff₀ (by positivity)).mpr
      ((mul_le_of_le_one_left hR.le hθ₁).trans (le_mul_of_one_le_right hR.le hr))
  have hd1 : δ ≤ 1/2 := by linarith only [hdr,hR₁]
  obtain ⟨g,hchord,hs,hcat,hc⟩ := geo δ hδ hd
  let e := Equiv.refl Domain
  have hdist := hasLengthDistance ha hδ
  obtain ⟨x,y,u,named,card,ball,_,shallow⟩ :=
    named_bounded_triple ha.1 ha.2 hd hd1 hR hR₁ e g hc hs hcat hdist hchord
  let S : Set Domain := {e (flatLift x),e (flatLift y),e (flatLift u)}
  let U : Set Domain := closedBall (e center) (600*R)
  have hseed : S ⊆ U := ball
  have inside : hull g.interp S ⊆ U := by
    apply hull_minimal _ _ hseed
    intro u hu v hv t
    exact g.mem_closedBall (show u ∈ closedBall (e center) (600*R) from hu) hv t
  have hne : (stage g.interp S m).Nonempty :=
    ⟨e (flatLift x),stage_mono g.interp S (Nat.zero_le m) (by change e (flatLift x) ∈ S; exact Set.mem_insert _ _)⟩
  have hP' : P = apex (fan*a*δ*R^2) := by
    apply Subtype.ext
    apply toCoordinates.injective
    rw [hP,apex_coordinates]
  have hpu : P ∈ U := by
    rw [hP']
    apply mem_closedBall.mpr
    apply (apex_distance_le e hdist _).trans
    rw [abs_of_nonneg (by positivity)]
    have H := mul_le_mul_of_nonneg_left hbR (show 0 ≤ a*δ*R by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hd.le ha.2) hR.le
    have h₂ := mul_le_mul_of_nonneg_right hdr hR.le
    have h₃ := mul_le_mul_of_nonneg_right (show R ≤ 1 by linarith only [hR₁]) hR.le
    linarith only [H,h₁,h₂,h₃,hR.le]
  have htop : fan*a*δ*R^2 = height P := by
    rw [height,hP]
    change _ = max (fan*a*δ*R^2/1) 0
    rw [div_one,max_eq_left (by positivity)]
  have hLip {u v : Domain} (hu : u ∈ U) (hv : v ∈ U) :=
    height_lipschitz ha.1 ha.2 hd.le hδ.2
      (by linarith only [hR₁] : 600*R < 1/64) e g hdist hchord hu hv
  intro q uniq replay
  have hS : seeds R = S := named
  rw [← uniq g,hS] at replay ⊢
  have hzU : z ∈ U := inside (Set.mem_iUnion.mpr replay)
  apply lt_of_lt_of_le _ ((le_infDist (r := fan*a*θ/(2*24)*R^3/sqrt ((m:ℝ)+1)) hne).mpr ?_)
  · rw [he]
    rw [show fan/64*(a*(θ*R/sqrt ((m:ℝ)+1))*R^2) =
            (fan*a*θ*R^3/64)/sqrt ((m:ℝ)+1) by ring,
        show fan*a*θ/(2*24)*R^3 = fan*a*θ*R^3/48 by ring]
    exact div_lt_div_of_pos_right
      (div_lt_div_of_pos_left (by positivity) (by norm_num) (by norm_num))
      (by positivity)
  intro w hw
  have hwU := inside (Set.mem_iUnion.mpr ⟨m,hw⟩)
  exact height_gap_distance hp hθ hR (by norm_num : (0:ℝ) ≤ 600)
    (by norm_num : (0:ℝ) ≤ 670) (by norm_num : (0:ℝ) < 24)
    hsmall (f := height) he htop.le hnear
    ((shallow m w hw).trans_eq (by ring))
    (hLip hpu hzU) (hLip hzU hwU)

/-- The replay and minimum in Theorem 1, including the fixed-parameter limit.
Keeping this predicate explicit ties the discrete and continuous conclusions to
the very same witnesses. -/
def ReplayFamily (a fan R K : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (z : ℝ → Domain) (Nδ : ℝ → ℕ) : Prop :=
    let S := seeds R
    (∀ δ : ℝ, 0 < δ → exp K ≤ R/δ →
      ∃ hδ : δ ∈ Set.Icc (0:ℝ) 1,
      letI : MetricSpace Domain := lengthMetric ha hδ
      letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
      let d := lengthDist a δ
      let tol := fan/64*(a*δ*R^2)
      let s := R/δ
      S.ncard = 3 ∧ S ⊆ closedBall center (600*R) ∧
      ∃ g : Interpolation Domain,
      (∀ x y : Domain, ∀ t : I, ∀ p : Domain, g.interp x y t = p ↔
        d p x = (t:ℝ)*d x y ∧ d p y = (1-(t:ℝ))*d x y) ∧
      (∀ x y : Domain, ∀ u v : I, d (g.interp x y u) (g.interp x y v) =
          |(u:ℝ)-(v:ℝ)| * d x y) ∧
      (∀ h : Interpolation Domain, h.interp = g.interp) ∧
      ∃ P : Domain, KKM.OscillatoryCollarSplit.toCoordinates P.val = ![0,1,fan*a*δ*R^2] ∧
      (∃ j : ℕ, z δ ∈ stage g.interp S j) ∧ d P (z δ) ≤ 670*a*δ^2*R ∧
      (∀ {V : Type} [Fintype V] (D : Program d S V),
        (∃ L : Finset (Fin (Fintype.card V)), ∃ T : Excursion.Witness.Tape _ L,
          ∃ w : Fin (Fintype.card V) → Domain, ∃ out : Fin (Fintype.card V),
          T.Realizes g w ∧ (∀ i ∉ L, w i ∈ S) ∧ w out = D.val D.out ∧ L.card = D.cost) ∧
        ∀ y : Domain, d P y ≤ 670*a*δ^2*R → d (D.val D.out) y ≤ tol →
          (log s / K)^((5000:ℝ)⁻¹) * s^3 < (D.cost:ℝ) ∧
          ∀ A : ℝ, 1 ≤ A → exp (K*A^5000) ≤ s → A*s^3 < (D.cost:ℝ)) ∧
      IsLeast (Costs d S (z δ) tol) (Nδ δ) ∧
      (log s / K)^((5000:ℝ)⁻¹) * s^3 < (Nδ δ:ℝ)) ∧
    Tendsto (fun δ : ℝ => (Nδ δ:ℝ)/(R/δ)^3) (𝓝[>] (0:ℝ)) atTop

/-- Paper B, Corollary 3. Fix the amplitude and radius and one three-point
set. At the replay accuracy the stage misses strictly and the minimum cost
divided by (m+1)^(3/2) tends to infinity. The metric varies with the stage. -/
theorem common_tolerance :
    ∃ a₁ > (0:ℝ), ∃ fan > (0:ℝ), ∃ R₁ > (0:ℝ), ∃ G : ℝ, 0 ≤ G ∧
    let K := 3*(10000+1000*G+exp (500*G))^2
    1 ≤ K ∧ ∀ a : ℝ, 0 < a → a ≤ a₁ → ∃ ha : a ∈ Set.Icc (0:ℝ) 1,
    ∀ R : ℝ, 0 < R → R ≤ R₁ →
    ∃ z : ℝ → Domain, ∃ Nδ : ℝ → ℕ,
    ReplayFamily a fan R K ha z Nδ ∧
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * (32*670 + (15/8)*600) ≤ fan/2 ∧ exp K ≤ 1/θ ∧
    let δm : ℕ → ℝ := fun m => θ*R/sqrt ((m:ℝ)+1)
    (∀ m : ℕ, 0 < δm m ∧ exp K ≤ R / δm m ∧
      ∃ hδ : δm m ∈ Set.Icc (0:ℝ) 1,
      letI : MetricSpace Domain := lengthMetric ha hδ
      letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
      let tol := fan / (2*32) * (a * δm m * R^2)
      let S := seeds R
      S.ncard = 3 ∧
      ∃ g : Interpolation Domain, (∀ h : Interpolation Domain, h.interp = g.interp) ∧
      (∃ j : ℕ, z (δm m) ∈ stage g.interp S j) ∧
      (stage g.interp S m).Nonempty ∧
      tol < infDist (z (δm m)) (stage g.interp S m) ∧
      IsLeast (Costs (lengthDist a (δm m)) S (z (δm m)) tol) (Nδ (δm m))) ∧
    Tendsto (fun m : ℕ => (Nδ (δm m) : ℝ) / (((m:ℝ)+1)^((3:ℝ)/2))) atTop atTop := by
  classical
  obtain ⟨a₁,ha₁,fan,hf,R₁,hR₁,G,hG,hK,F⟩ := reusable_bound
  obtain ⟨A,hA,charts⟩ := oscillatory_global_comparisons
  let K := 3*(10000+1000*G+exp (500*G))^2
  refine ⟨min a₁ A,lt_min ha₁ hA,fan,hf,min R₁ (min (1/100000) (1/fan)),
    by positivity,G,hG,hK,?_⟩
  intro a hp small
  obtain ⟨ha,H⟩ := F a hp (le_min_iff.mp small).1
  refine ⟨ha,?_⟩
  intro R hR radius
  obtain ⟨hr,hr₁,hfan⟩ := show R ≤ R₁ ∧ R ≤ 1/100000 ∧ R ≤ 1/fan by
    simpa only [le_min_iff] using radius
  have hbR := (le_div_iff₀ hf).mp hfan
  obtain ⟨z,Nδ,all,lim⟩ := H R hR hr
  let C : ℝ := 32*670+(15/8)*600
  let θ := min 1 (min (1/exp K) (fan/2/C))
  have hC : 0 < C := by norm_num [C]
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ₁ : θ ≤ 1 := min_le_left _ _
  have ht : θ * exp K ≤ 1 := (le_div_iff₀ (exp_pos K)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hs : θ * (24*670 + (15/8)*600) ≤ fan/2 := by
    apply le_trans _ ((le_div_iff₀ hC).mp
      (show θ ≤ fan/2/C from (min_le_right _ _).trans (min_le_right _ _)))
    exact mul_le_mul_of_nonneg_left (by norm_num [C]) hθ.le
  let δm : ℕ → ℝ := fun m => θ*R/sqrt ((m:ℝ)+1)
  have scale (m : ℕ) : 0 < δm m ∧ exp K ≤ R / δm m ∧
      R / δm m = sqrt ((m:ℝ)+1) / θ := by
    have hr' : 1 ≤ sqrt ((m:ℝ)+1) := Real.sqrt_one.symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg m)))
    have eq : R / δm m = sqrt ((m:ℝ)+1) / θ := by
      dsimp only [δm]
      field_simp
      ring
    refine ⟨by unfold δm; positivity,?_,eq⟩
    rw [eq,le_div_iff₀ hθ,mul_comm]
    exact ht.trans hr'
  refine ⟨z,Nδ,⟨?_,lim⟩,θ,hθ,hθ₁,(le_div_iff₀ hC).mp ((min_le_right _ _).trans (min_le_right _ _)),
    (le_div_iff₀ hθ).mpr ((mul_comm _ _).le.trans ht),?_,?_⟩
  · intro δ hd hbig
    obtain ⟨hδ,card,ball,g,segment,speed,unique,P,coord,reach,near,cost,least,rate⟩ :=
      all δ hd hbig
    refine ⟨hδ,card,ball,g,segment,speed,unique,P,coord,reach,near,?_,least,rate⟩
    intro V inst D
    obtain ⟨tape,test⟩ := cost D
    refine ⟨tape,?_⟩
    intro y hnear hacc
    have lower := test y hnear hacc
    exact ⟨lower,fun A hA hs => witness_threshold hK hA hs lower⟩
  · intro m
    obtain ⟨hd,hbig,_⟩ := scale m
    obtain ⟨hδ,hcard,_,g,_,_,same,P,hP,replay,near,_,least,_⟩ := all _ hd hbig
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    have hn : (stage g.interp (seeds R) m).Nonempty := by
      have hn : (seeds R).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hcard]; decide)
      exact hn.mono (show stage g.interp (seeds R) 0 ⊆ stage g.interp (seeds R) m from
        stage_mono _ _ (Nat.zero_le m))
    have geo (d : ℝ) (hd' : d ∈ Set.Icc (0:ℝ) 1) (hpos : 0 < d) :=
      charts a d ha hd' (le_min_iff.mp small).2 hpos
    have sep := replay_stage_distance ha hδ hp hf hR hr₁ (by rwa [mul_comm]) hθ hθ₁ hs
      (m := m) rfl (fun d hd' hpos => by
        obtain ⟨g',hc,hs',hcat,_,hsq⟩ := geo d hd' hpos
        exact ⟨g',hc,hs',hcat,hsq⟩) (z (δm m)) P hP near g same replay
    exact ⟨hd,hbig,hδ,hcard,g,same,replay,hn,by norm_num; exact sep,
      by norm_num; exact least⟩
  · apply common_tolerance_growth hK hθ (fun m => Nδ (δm m))
    intro m
    obtain ⟨hd,hbig,eq⟩ := scale m
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rate⟩ := all _ hd hbig
    rw [← eq]
    exact rate

end Excursion.Publication
