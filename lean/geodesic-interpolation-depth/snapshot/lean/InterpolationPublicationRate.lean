import InterpolationPublicationReplay
import InterpolationPublicationReach
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Real Filter Metric
open scoped Topology unitInterval
open KKM KKM.HullStageDescent KKM.InterpolationTreeClipping
open KKM.OscillatoryKleinFan KKM.OscillatoryHadamard
open KKM.OscillatoryDepthLowerBound
open KKM KKM.OscillatoryChordHeight Excursion.Witness.Tape
open private apex apex_coordinates from OscillatoryDepthLowerBound

noncomputable section
namespace Excursion.Publication
set_option maxHeartbeats 1600000
/-- Distances between interpolants are measured in the given metric. -/
private theorem segment_length {X : Type} [MetricSpace X] (g : Interpolation X)
    (x y : X) (s t : I) : dist (g.interp x y s) (g.interp x y t) =
      |(s:ℝ)-(t:ℝ)| * dist x y := by
  have ordered (u v : I) (h : (u:ℝ) ≤ v) :
      dist (g.interp x y u) (g.interp x y v) = ((v:ℝ)-u)*dist x y := by
    by_cases hv : (v:ℝ) = 0
    · have eq : u = v := Subtype.ext (le_antisymm h (hv.le.trans u.property.1))
      rw [eq, dist_self, sub_self, zero_mul]
    have vp := lt_of_le_of_ne v.property.1 (Ne.symm hv)
    let t' : I := ⟨(u:ℝ)/v,div_nonneg u.property.1 vp.le,(div_le_one vp).mpr h⟩
    have sub : g.interp x (g.interp x y v) t' = g.interp x y u := by
      have w := g.subsegment x y (Set.left_mem_Icc.mpr zero_le_one)
        v.property v.property.1 t'.property
      rw [g.left,mul_zero,zero_add,show (t':ℝ)*(v:ℝ) = u from div_mul_cancel₀ _ hv] at w
      exact w
    rw [← sub,(speeds g x _ t').2,dist_comm x,(speeds g x y v).1]
    change (1-(u:ℝ)/v)*(v*dist x y) = _
    field_simp
    ring
  rcases le_total (s:ℝ) (t:ℝ) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact ordered _ _ h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),dist_comm]
    exact ordered _ _ h

private theorem growth {K R : ℝ} (hK : 1 ≤ K) (hR : 0 < R) {n : ℝ → ℕ}
    (large : ∀ δ : ℝ, 0 < δ → exp K ≤ R/δ →
      (log (R/δ) / K)^((5000:ℝ)⁻¹) * (R/δ)^3 < (n δ:ℝ)) :
    Tendsto (fun δ => (n δ:ℝ)/(R/δ)^3) (𝓝[>] (0:ℝ)) atTop := by
  have htop : Tendsto (fun δ : ℝ => R/δ) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hR
  have lim : Tendsto (fun δ : ℝ => (log (R/δ) / K)^((5000:ℝ)⁻¹))
      (𝓝[>] (0:ℝ)) atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (5000:ℝ)⁻¹)).comp
      ((tendsto_log_atTop.comp htop).atTop_div_const (lt_of_lt_of_le zero_lt_one hK))
  apply tendsto_atTop_mono' _ _ lim
  filter_upwards [self_mem_nhdsWithin,htop.eventually (eventually_ge_atTop (exp K))] with δ hp hb
  exact ((lt_div_iff₀ (pow_pos ((exp_pos _).trans_le hb) 3)).mpr (large δ hp hb)).le

/-- The oscillatory witness and the cost of all reusable binary programs.
The constants precede the amplitude and radius. The lifts depend on the radius
alone. The replay and its stage are chosen before the target and the program. -/
theorem reusable_bound :
    ∃ a₁ > (0:ℝ), ∃ fan > (0:ℝ), ∃ R₁ > (0:ℝ), ∃ G : ℝ, 0 ≤ G ∧
    let K := 3*(10000+1000*G+exp (500*G))^2
    1 ≤ K ∧ ∀ a : ℝ, 0 < a → a ≤ a₁ → ∃ ha : a ∈ Set.Icc (0:ℝ) 1,
    ∀ R : ℝ, 0 < R → R ≤ R₁ →
    let S := KKM.OscillatoryKleinFan.seeds R
    ∃ z : ℝ → Domain, ∃ Nδ : ℝ → ℕ,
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
          (log s / K)^((5000:ℝ)⁻¹) * s^3 < (D.cost:ℝ)) ∧
      IsLeast (Costs d S (z δ) tol) (Nδ δ) ∧
      (log s / K)^((5000:ℝ)⁻¹) * s^3 < (Nδ δ:ℝ)) ∧
    Tendsto (fun δ : ℝ => (Nδ δ:ℝ)/(R/δ)^3) (𝓝[>] (0:ℝ)) atTop := by
  classical
  obtain ⟨a₁,ha₁,fan,hf,R₁,hR₁,G,hG,hK,F⟩ := Excursion.Uniform.Plan.unrestricted_replay
  let K := 3*(10000+1000*G+exp (500*G))^2
  refine ⟨a₁,ha₁,fan,hf,R₁,hR₁,G,hG,hK,?_⟩
  intro a hp hsmall
  obtain ⟨ha,F'⟩ := F a hp hsmall
  refine ⟨ha,?_⟩
  intro R hR hr
  let S := seeds R
  let good (δ : ℝ) := 0 < δ ∧ exp K ≤ R/δ
  have data (δ : ℝ) (h : good δ) :
      ∃ hδ : δ ∈ Set.Icc (0:ℝ) 1,
      letI : MetricSpace Domain := lengthMetric ha hδ
      letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
      S.ncard = 3 ∧ S ⊆ closedBall center (600*R) ∧
      ∃ g : Interpolation Domain, CatZeroVertexComparison g ∧
      (∃ j : ℕ, ∃ v ∈ stage g.interp S j, dist (apex (fan*a*δ*R^2)) v ≤ 670*a*δ^2*R) ∧
      ∀ y : Domain, dist (apex (fan*a*δ*R^2)) y ≤ 670*a*δ^2*R →
      ∀ {N : ℕ} {L : Finset (Fin N)} {w : Fin N → Domain} {T : Excursion.Witness.Tape N L} {out : Fin N},
        T.Realizes g w → (∀ i ∉ L, w i ∈ S) → dist (w out) y ≤ fan/64*(a*δ*R^2) →
        (log (R/δ) / K)^((5000:ℝ)⁻¹) * (R/δ)^3 < (L.card:ℝ) := by
    have D := F' R hR hr (R/δ) h.2
    rw [div_div_cancel₀ hR.ne'] at D
    obtain ⟨hδ,g,cat,T,rfl,hcard,hball,reach,bound⟩ := D
    exact ⟨hδ,hcard,hball,g,cat,reach,@bound⟩
  let Near (δ : ℝ) (z : Domain) (m : ℕ) : Prop :=
    ∃ hδ : δ ∈ Set.Icc (0:ℝ) 1,
    letI : MetricSpace Domain := lengthMetric ha hδ
    letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
    let d := lengthDist a δ
    let tol := fan/64*(a*δ*R^2)
    let s := R/δ
    S.ncard = 3 ∧ S ⊆ closedBall center (600*R) ∧
    ∃ g : Interpolation Domain,
    Division d g.interp ∧
    (∀ x y : Domain, ∀ u v : I, d (g.interp x y u) (g.interp x y v) = |(u:ℝ)-(v:ℝ)| * d x y) ∧
    (∀ h : Interpolation Domain, h.interp = g.interp) ∧
    ∃ P : Domain, KKM.OscillatoryCollarSplit.toCoordinates P.val = ![0,1,fan*a*δ*R^2] ∧
    (∃ j : ℕ, z ∈ stage g.interp S j) ∧ d P z ≤ 670*a*δ^2*R ∧
    (∀ {V : Type} [Fintype V] (D : Program d S V),
        (∃ L : Finset (Fin (Fintype.card V)), ∃ T : Excursion.Witness.Tape _ L,
          ∃ w : Fin (Fintype.card V) → Domain, ∃ out : Fin (Fintype.card V),
          T.Realizes g w ∧ (∀ i ∉ L, w i ∈ S) ∧ w out = D.val D.out ∧ L.card = D.cost) ∧
        ∀ y : Domain, d P y ≤ 670*a*δ^2*R → d (D.val D.out) y ≤ tol →
          (log s / K)^((5000:ℝ)⁻¹) * s^3 < (D.cost:ℝ)) ∧
    IsLeast (Costs d S z tol) m ∧
    (log s / K)^((5000:ℝ)⁻¹) * s^3 < (m:ℝ)
  have one (δ : ℝ) (h : good δ) : ∃ z m, Near δ z m := by
    obtain ⟨hd,three,ball,g,cat,⟨j,v,hv,hnear⟩,hard⟩ := data δ h
    letI : MetricSpace Domain := lengthMetric ha hd
    letI : PseudoMetricSpace Domain := (lengthMetric ha hd).toPseudoMetricSpace
    let tol := fan/64*(a*δ*R^2)
    let p := apex (fan*a*δ*R^2)
    let rate := (log (R/δ)/K)^((5000:ℝ)⁻¹)*(R/δ)^3
    have hd' : 0 < δ := h.1
    have law := divides g (identify g cat)
    have same (q : Interpolation Domain) : q.interp = g.interp := by
      funext x y t
      exact (identify g cat x y _ t (speeds q x y t).1 (speeds q x y t).2).symm
    have found := attained g hv (tol := tol) (by unfold tol; positivity)
    have all (V : Type) [Fintype V] (D : Program dist S V) :
        ∀ y : Domain, dist p y ≤ 670*a*δ^2*R → dist (D.val D.out) y ≤ tol →
          rate < (D.cost:ℝ) := by
      obtain ⟨L,T,w,o,he,hs,ho,sz⟩ := programs (S := S) g (identify g cat) D
      intro y hy close
      rw [← sz]
      exact hard y hy he hs (by rw [ho]; exact close)
    refine ⟨v,minimum dist S v tol,hd,three,ball,g,law,segment_length g,same,p,apex_coordinates _,
      ⟨j,hv⟩,hnear,?_,found,?_⟩
    · intro V _ D
      exact ⟨programs (S := S) g (identify g cat) D,all V D⟩
    · obtain ⟨V,inst,D,close,hc⟩ := found.1
      rw [← hc]
      exact all V D _ hnear close
  have any (δ : ℝ) : ∃ z m, good δ → Near δ z m := by
    by_cases hd : good δ
    · obtain ⟨z,m,H⟩ := one δ hd
      exact ⟨z,m,fun _ => H⟩
    · exact ⟨center,0,fun h => (hd h).elim⟩
  choose z count spec using any
  refine ⟨z,count,fun δ hδ hb => spec δ ⟨hδ,hb⟩,growth hK hR ?_⟩
  intro δ hδ hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,large⟩ := spec δ ⟨hδ,hb⟩
  exact large

end Excursion.Publication
