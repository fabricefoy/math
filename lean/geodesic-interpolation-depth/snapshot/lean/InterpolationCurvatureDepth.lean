import InterpolationMidpointReplay
import InterpolationRauch
import InterpolationTreeSampling
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Prod

open Set Metric Filter
open scoped unitInterval InnerProductSpace BigOperators Topology

namespace KKM.InterpolationTreeClipping
open HullStageDescent Tree

noncomputable section

variable {X : Type*} [MetricSpace X]

omit [MetricSpace X] in
/-- Realize a probability supported on at most 2^L labels at depth at most L. -/
private theorem balanced_weights {ι : Type*} (z : ι → X) (L : ℕ)
    (s : Finset ι) (w : ι → ℝ) (hcard : s.card ≤ 2^L)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    ∃ T : Tree X, T.LeavesIn (z '' (s : Set ι)) ∧ T.interpolationDepth ≤ L ∧
      Fintype.card T.LeafIndex ≤ s.card ∧
      ∀ f : X → ℝ, T.average f = ∑ i ∈ s, w i * f (z i) := by
  classical
  induction L generalizing s w with
  | zero =>
    have hne : s.Nonempty := by by_contra! h; simp [Finset.not_nonempty_iff_eq_empty.mp h] at hsum
    have hc : s.card = 1 := by have := Finset.card_pos.mpr hne; simp at hcard; omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.sum_singleton] at hsum
    exact ⟨.leaf (z i),⟨i,Finset.mem_singleton_self _,rfl⟩,le_rfl, (by change Fintype.card Unit ≤ _; simp), by simp [average,hsum]⟩
  | succ L ih =>
    by_cases hsmall : s.card ≤ 2^L
    · obtain ⟨T,hT,hd,hN,ha⟩ := ih s w hsmall hw hsum
      exact ⟨T,hT,hd.trans (Nat.le_succ _),hN,ha⟩
    obtain ⟨l,hls,hlc⟩ := Finset.exists_subset_card_eq (show 2^L ≤ s.card by omega)
    let r := s \ l
    have hrs : r ⊆ s := Finset.sdiff_subset
    have hdis : Disjoint l r := Finset.disjoint_sdiff
    have hu : l ∪ r = s := Finset.union_sdiff_of_subset hls
    have hrc : r.card ≤ 2^L := by
      have hh := Finset.card_sdiff_add_card_eq_card hls
      change r.card + l.card = s.card at hh
      rw [pow_succ] at hcard
      omega
    let a := ∑ i ∈ l, w i
    let b := ∑ i ∈ r, w i
    have ha : 0 ≤ a := Finset.sum_nonneg fun i hi => hw i (hls hi)
    have hb : 0 ≤ b := Finset.sum_nonneg fun i hi => hw i (hrs hi)
    have hab : a+b = 1 := by rw [← hsum,← hu,Finset.sum_union hdis]
    have hsplit (f : X → ℝ) :
        (∑ i ∈ s, w i*f (z i)) = (∑ i ∈ l, w i*f (z i)) + ∑ i ∈ r, w i*f (z i) := by
      rw [← Finset.sum_union hdis,hu]
    have branch {v : Finset ι} (hvs : v ⊆ s) (hvc : v.card ≤ 2^L)
        (hp : 0 < ∑ i ∈ v, w i) :
        ∃ T : Tree X, T.LeavesIn (z '' (s : Set ι)) ∧ T.interpolationDepth ≤ L ∧
          Fintype.card T.LeafIndex ≤ v.card ∧
          ∀ f : X → ℝ, (∑ i ∈ v, w i)*T.average f = ∑ i ∈ v, w i*f (z i) := by
      let c := ∑ i ∈ v, w i
      obtain ⟨T,hT,hd,hN,hav⟩ := ih v (fun i => w i/c) hvc
        (fun i hi => div_nonneg (hw i (hvs hi)) hp.le)
        (by simp only [← Finset.sum_div]; exact div_self hp.ne')
      refine ⟨T,leaves_mono hT (Set.image_mono hvs),hd,hN,?_⟩
      intro f
      rw [hav,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change c*(w i/c*f (z i)) = _
      rw [← mul_assoc, mul_comm c, div_mul_cancel₀ _ (show c ≠ 0 from hp.ne')]
    have zero_branch {v : Finset ι} (hv : v ⊆ s) (hzero : ∑ i ∈ v, w i = 0)
        (f : X → ℝ) : ∑ i ∈ v, w i*f (z i) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hw i (hv hi))).1 hzero
      exact Finset.sum_eq_zero fun i hi => by rw [h i hi,zero_mul]
    by_cases hza : a = 0
    · have hbo : b = 1 := by linarith
      obtain ⟨R,hR,hd,hN,hav⟩ := branch hrs hrc (show 0 < b by linarith)
      refine ⟨R,hR,hd.trans (Nat.le_succ _),hN.trans (Finset.card_le_card hrs),?_⟩
      intro f
      rw [hsplit,zero_branch hls hza,zero_add,← hav f,show (∑ i ∈ r, w i) = 1 from hbo,one_mul]
    by_cases hzb : b = 0
    · have hao : a = 1 := by linarith
      obtain ⟨T,hT,hd,hN,hav⟩ := branch hls hlc.le (show 0 < a by linarith)
      refine ⟨T,hT,hd.trans (Nat.le_succ _),hN.trans (Finset.card_le_card hls),?_⟩
      intro f
      rw [hsplit,zero_branch hrs hzb,add_zero,← hav f,show (∑ i ∈ l, w i) = 1 from hao,one_mul]
    obtain ⟨P,hP,hPd,hPN,hPa⟩ := branch hls hlc.le (lt_of_le_of_ne ha (Ne.symm hza))
    obtain ⟨Q,hQ,hQd,hQN,hQa⟩ := branch hrs hrc (lt_of_le_of_ne hb (Ne.symm hzb))
    let t : I := ⟨b,hb,by linarith⟩
    refine ⟨.join t P Q,⟨hP,hQ⟩,Nat.succ_le_succ (max_le hPd hQd),?_,?_⟩
    · change Fintype.card (P.LeafIndex ⊕ Q.LeafIndex) ≤ s.card
      rw [Fintype.card_sum, ← hu, Finset.card_union_of_disjoint hdis]
      exact Nat.add_le_add hPN hQN
    intro f
    change (1-b)*P.average f+b*Q.average f = _
    rw [show 1-b = a by linarith, hsplit, ← hPa f, ← hQa f]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- At each hull base point the finite-dimensional logarithm realizes all
directions, has the radial norm, and satisfies squared-distance first variation. -/
structure RadialLogarithms (g : Interpolation X) (H : Set X) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  log : X → X → E
  norm_log : ∀ p ∈ H, ∀ x, ‖log p x‖ = dist x p
  onto : ∀ p ∈ H, Function.Surjective (log p)
  first : ∀ p ∈ H, ∀ b x, FirstVariation g p b (log p) x

omit [MetricSpace X] in
/-- Carathéodory preserves the vector mean and one scalar moment with at most n+2 leaves. -/
theorem compress_moments_with_card {A : Set X} {T : Tree X} (hT : T.LeavesIn A)
    (log : X → E) (f : X → ℝ) {L : ℕ}
    (hL : Module.finrank ℝ E+2 ≤ 2^L) :
    ∃ U : Tree X, U.LeavesIn A ∧ U.interpolationDepth ≤ L ∧
      Fintype.card U.LeafIndex ≤ Module.finrank ℝ E + 2 ∧ U.vectorAverage log = T.vectorAverage log ∧ U.average f = T.average f := by
  classical
  let v : X → E × ℝ := fun x => (log x,f x)
  have hc : (T.vectorAverage log,T.average f) ∈ convexHull ℝ (v '' A) := by
    induction T with
    | leaf x => exact subset_convexHull ℝ _ ⟨x,hT,rfl⟩
    | join t l r hl hr =>
      exact (convex_convexHull ℝ (v '' A)) (hl hT.1) (hr hT.2)
        (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  let s := Caratheodory.minCardFinsetOfMemConvexHull hc
  have hsub : (s : Set (E × ℝ)) ⊆ v '' A :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq hc
  have hcard : Fintype.card s ≤ Module.finrank ℝ (E × ℝ)+1 :=
    (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hc).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Fintype.card_coe,Module.finrank_prod,Module.finrank_self] at hcard
  have hmem : (T.vectorAverage log,T.average f) ∈ convexHull ℝ (s : Set (E × ℝ)) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull hc
  rw [s.convexHull_eq] at hmem
  obtain ⟨w,hw,hsum,hval⟩ := hmem
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at hval
  have hex (i : s) : ∃ x ∈ A, v x = (i : E × ℝ) := hsub i.2
  choose z hzA hz using hex
  have hs₁ : ∑ i : s, w i = 1 := by simpa [Finset.sum_attach] using hsum
  obtain ⟨U,hU,hd,hN,hav⟩ := balanced_weights z L Finset.univ (fun i => w i)
    (by simpa using hcard.trans hL) (fun i _ => hw i i.2) (by simpa using hs₁)
  have hU' : U.LeavesIn A := leaves_mono hU (by rintro _ ⟨i,_,rfl⟩; exact hzA i)
  have hs₁' : ∑ i : s, w i • (i : E × ℝ) = (T.vectorAverage log,T.average f) := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (f := fun i => w i • i)]
    exact hval
  have hm (u : E) : U.average (fun x => ⟪u,log x⟫_ℝ) = T.average (fun x => ⟪u,log x⟫_ℝ) := by
    rw [hav, ← inner_vectorAverage]
    have h := congrArg (fun z : E × ℝ => ⟪u,z.1⟫_ℝ) hs₁'
    change ⟪u,LinearMap.fst ℝ E ℝ (∑ i : s, w i • (i : E × ℝ))⟫_ℝ = _ at h
    rw [map_sum, inner_sum] at h
    simp only [map_smul, LinearMap.fst_apply,real_inner_smul_right] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← hz i]
  have hf : U.average f = T.average f := by
    rw [hav]
    have h := congrArg (fun z : E × ℝ => z.2) hs₁'
    change LinearMap.snd ℝ E ℝ (∑ i : s, w i • (i : E × ℝ)) = _ at h
    rw [map_sum] at h
    simp only [map_smul, LinearMap.snd_apply,smul_eq_mul] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← hz i]
  exact ⟨U, hU', hd, (hN.trans (by simpa using hcard)),
    ext_inner_left ℝ (fun u => by rw [inner_vectorAverage, inner_vectorAverage, hm]), hf⟩

omit [MetricSpace X] in
/-- Carathéodory preserves the vector mean and one scalar moment. -/
theorem compress_moments {A : Set X} {T : Tree X} (hT : T.LeavesIn A)
    (log : X → E) (f : X → ℝ) {L : ℕ}
    (hL : Module.finrank ℝ E+2 ≤ 2^L) :
    ∃ U : Tree X, U.LeavesIn A ∧ U.interpolationDepth ≤ L ∧
      U.vectorAverage log = T.vectorAverage log ∧ U.average f = T.average f := by
  obtain ⟨U, hU, hd, _, hm, hf⟩ := compress_moments_with_card hT log f hL
  exact ⟨U, hU, hd, hm, hf⟩

omit [FiniteDimensional ℝ E] in
/-- Cubic control of the difference between the log mean and the log of the root. -/
theorem RadialLogarithms.mean_error {g : Interpolation X} {H : Set X}
    (R : RadialLogarithms g H E) {K δ : ℝ} {U : Set X} (hc : SquareComparisonOn g K U)
    (hK : 0 ≤ K) (hδ : 0 < δ) {p : X} (hp : p ∈ H)
    (hU : closedBall p δ ⊆ U)
    {T : Tree X} (hT : T.NodesIn g (closedBall p δ)) :
    ‖T.vectorAverage (R.log p)-R.log p (T.value g)‖ ≤
      (5*K*δ/6)*T.average (fun x => dist x p^2) := by
  let u := T.vectorAverage (R.log p)-R.log p (T.value g)
  have hV : 0 ≤ T.average (fun x => dist x p^2) := by
    rw [← T.average_const 0]
    exact average_mono_on_leaves (leavesIn_of_nodesIn hT) (fun x _ => sq_nonneg (dist x p))
  by_cases hu : u = 0
  · change ‖u‖ ≤ _
    rw [hu,norm_zero]
    positivity
  have hn := norm_pos_iff.mpr hu
  obtain ⟨b,hb⟩ := R.onto p hp ((δ/‖u‖) • u)
  have hbδ : dist b p = δ := by
    rw [← R.norm_log p hp b,hb,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ hn.ne'
  have hpU : p ∈ U := hU (mem_closedBall_self hδ.le)
  have he := tree_directional_inner_bound_on hc hK hδ.le hbδ.le hpU (hU hbδ.le)
    (nodesIn_mono hT fun x hx => ⟨hx,hU hx,R.first p hp b x⟩)
  change |⟪R.log p b,u⟫_ℝ| ≤ _ at he
  rw [hb,real_inner_smul_left,real_inner_self_eq_norm_sq,
    show (δ/‖u‖)*‖u‖^2 = δ*‖u‖ by field_simp [hn.ne']; ring,
    abs_of_nonneg (by positivity)] at he
  change ‖u‖ ≤ _
  apply (mul_le_mul_left hδ).mp
  convert he using 1; ring

private theorem average_potential (T : Tree X) (D : ℝ) (o : X) :
    T.average (Depth.potential D o) = 2*D^2-T.average (fun x => dist x o^2) := by
  unfold Depth.potential
  rw [show (fun x : X => 2*D^2-dist x o^2) = (fun x => 2*D^2+(-1)*dist x o^2) by
    funext x; ring,average_add,average_const,average_mul]
  ring

/-- Compress a clipped tree within a fixed depth while preserving the moments
needed for the replacement error. -/
private theorem compress_near_root {g : Interpolation X} {H A : Set X}
    (R : RadialLogarithms g H E) {K D δ : ℝ} {B : Set X} (hc : SquareComparisonOn g K B)
    (hK : 0 ≤ K) (hδ : 0 < δ) {L : ℕ} (hL : Module.finrank ℝ E+2 ≤ 2^L)
    {o p : X} (hp : p ∈ H) (hop : dist o p ≤ D)
    (hoU : o ∈ B) (hpU : closedBall p δ ⊆ B)
    {T : Tree X} (hroot : T.value g = p) (hT : T.LeavesIn A)
    (hball : A ⊆ closedBall p δ) :
    ∃ U : Tree X, U.LeavesIn A ∧ U.interpolationDepth ≤ L ∧
      dist p (U.value g) ≤ (5*K/3)*δ*U.average (fun x => dist x p^2) ∧
      U.average (Depth.potential D o) ≤ Depth.potential D o p -
        (1-(5*K/3)*D*δ)*U.average (fun x => dist x p^2) := by
  let f := fun x : X => dist x p^2
  obtain ⟨U,hU,hd,hmean,hV⟩ := compress_moments hT (R.log p) f hL
  have hn : R.log p p = 0 := norm_eq_zero.mp (by rw [R.norm_log p hp,dist_self])
  have ht := R.mean_error hc hK hδ hp hpU (nodes_of_leaves_ball g (leaves_mono hT hball))
  have hu := R.mean_error hc hK hδ hp hpU (nodes_of_leaves_ball g (leaves_mono hU hball))
  change ‖T.vectorAverage (R.log p)-R.log p (T.value g)‖ ≤ (5*K*δ/6)*T.average f at ht
  change ‖U.vectorAverage (R.log p)-R.log p (U.value g)‖ ≤ (5*K*δ/6)*U.average f at hu
  rw [hroot,hn,sub_zero,← hmean,← hV] at ht
  refine ⟨U,hU,hd,?_,?_⟩
  · rw [dist_comm p,← R.norm_log p hp]
    have hh := norm_add_le (R.log p (U.value g)-U.vectorAverage (R.log p))
      (U.vectorAverage (R.log p))
    rw [sub_add_cancel,norm_sub_rev] at hh
    change ‖R.log p (U.value g)‖ ≤ (5*K/3)*δ*U.average f
    linarith only [hh,ht,hu]
  · have hrad : ∀ x ∈ A, dist p o^2+(-2)*⟪R.log p o,R.log p x⟫_ℝ+f x ≤ dist x o^2 := by
      intro x hx
      have hh := (directionalError_bounds_on hc (hpU (mem_closedBall_self hδ.le)) hoU (hpU (hball hx))
        (dist_nonneg.trans (le_max_left (dist o p) (dist p x)))
        (le_max_left (dist o p) (dist p x)) (le_max_right (dist o p) (dist p x))
        (R.first p hp o x)).1
      unfold directionalError at hh
      rw [dist_comm o p,dist_comm o x,dist_comm p x] at hh
      simpa only [f] using (show dist p o^2+(-2)*⟪R.log p o,R.log p x⟫_ℝ+
        dist x p^2 ≤ dist x o^2 by linarith only [hh])
    have ha := average_mono_on_leaves hU hrad
    rw [average_add,average_add,average_const,average_mul,← inner_vectorAverage] at ha
    have hi := real_inner_le_norm (R.log p o) (U.vectorAverage (R.log p))
    rw [R.norm_log p hp] at hi
    have h₁ := mul_le_mul_of_nonneg_right hop (norm_nonneg (U.vectorAverage (R.log p)))
    have h₂ := mul_le_mul_of_nonneg_left ht (dist_nonneg.trans hop)
    rw [average_potential]
    unfold Depth.potential
    change _ ≤ 2*D^2-dist p o^2-(1-(5*K/3)*D*δ)*U.average f
    linarith only [ha,hi,h₁,h₂]


private theorem value_replace_mem_stage {g : Interpolation X} {S A : Set X}
    {U : Tree X} (hU : U.LeavesIn A) {m : ℕ} {f : X → X}
    (hf : ∀ x ∈ A, f x ∈ stage g.interp S m) :
    (U.replace f).value g ∈ stage g.interp S (m+U.interpolationDepth) := by
  induction U with
  | leaf x => simpa [replace,value,interpolationDepth] using hf x hU
  | join t l r hl hr =>
    have h₁ := stage_mono g.interp S (Nat.add_le_add_left
      (le_max_left l.interpolationDepth r.interpolationDepth) m) (hl hU.1)
    have h₂ := stage_mono g.interp S (Nat.add_le_add_left
      (le_max_right l.interpolationDepth r.interpolationDepth) m) (hr hU.2)
    exact Or.inr ⟨_,h₁,_,h₂,t,rfl⟩

private theorem potential_bounds {D : ℝ} {o x : X} (h : dist x o ≤ D) :
    D^2 ≤ Depth.potential D o x ∧ Depth.potential D o x ≤ 2*D^2 := by
  have hh := pow_le_pow_left₀ dist_nonneg h 2
  unfold Depth.potential
  constructor <;> linarith only [hh,sq_nonneg (dist x o)]

private def decay (C D k : ℝ) : ℝ := 8*C*D/Real.sqrt k

private theorem curvature_depth_step_bound {C D k V mass W : ℝ}
    (hC : 0 ≤ C) (hD : 0 < D) (hk : 4 ≤ k)
    (hlarge : (8*C*D^2)^2 < k+1)
    (hV : 0 ≤ V) (hmass : 0 ≤ mass) (hW : D^2 ≤ W) (hW' : W ≤ 2*D^2)
    (hMoment : (1-mass)*(2*D/Real.sqrt k)^2 ≤ V) :
    let δ := 2*D/Real.sqrt k
    C*δ*V+decay C D k*(W-(1-C*D*δ)*V-mass*D^2) ≤ decay C D (k+1)*W := by
  dsimp only
  let δ := 2*D/Real.sqrt k
  let b := decay C D k
  have hk₀ : 0 < k := by linarith
  have hb : 0 ≤ b := by dsimp [b,decay]; positivity
  have hsqrt : Real.sqrt (k+1) ≤ 2*Real.sqrt k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hk₀.le,Real.sq_sqrt (by linarith : 0 ≤ k+1)]
    linarith only [hk]
  have hlarge' : 8*C*D^2 ≤ Real.sqrt (k+1) :=
    (Real.le_sqrt (by positivity) (show 0 ≤ k+1 by linarith)).2 hlarge.le
  have hCD : C*D*δ ≤ 1/2 := by
    change C*D*(2*D/Real.sqrt k) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr hk₀)]
    nlinarith only [hlarge',hsqrt]
  have hbδ : C*δ = b/4 := by dsimp [δ,b,decay]; ring
  have hδ₂ : δ^2 = 4*D^2/k := by
    dsimp only [δ]
    rw [div_pow, Real.sq_sqrt hk₀.le]
    ring
  have hcharge : D^2/k ≤ V/4+mass*D^2 := by
    change (1-mass)*δ^2 ≤ V at hMoment
    rw [hδ₂, ← mul_div_assoc,div_le_iff₀ hk₀] at hMoment
    apply (div_le_iff₀ hk₀).2
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ k by linarith) (mul_nonneg hmass (sq_nonneg D))
    linear_combination hMoment/4 + hh
  have hlast : b*(W-D^2/k) ≤ decay C D (k+1)*W := by
    have hb' : decay C D (k+1) = b*(Real.sqrt k/Real.sqrt (k+1)) := by
      dsimp [b,decay]
      field_simp [(Real.sqrt_pos.2 hk₀).ne', (Real.sqrt_pos.2 (by linarith : 0 < k+1)).ne']
    have hw := (sq_nonneg D).trans hW
    have ht := mul_le_mul_of_nonneg_right (Depth.step_ratio hk₀) hw
    have ht' := mul_le_mul_of_nonneg_left hW' (show 0 ≤ 1/(2*k) by positivity)
    rw [show 1/(2*k)*(2*D^2) = D^2/k by ring] at ht'
    rw [hb',mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht,ht']) hb
  change C*δ*V+b*(W-(1-C*D*δ)*V-mass*D^2) ≤ _
  rw [hbδ]
  apply le_trans _ hlast
  have ht := mul_le_mul_of_nonneg_right hCD hV
  have hh := mul_le_mul_of_nonneg_left (show 0 ≤ (1-C*D*δ)*V-V/2 by linarith only [ht]) hb
  have hh' := mul_le_mul_of_nonneg_left hcharge hb
  linarith only [hh,hh']

/-- The pointwise curvature-dependent estimate at depth kL, with the
potential retained for the induction. -/
theorem curvature_depth_pointwise_on {g : Interpolation X} {S : Set X} {K D : ℝ}
    (R : RadialLogarithms g (hull g.interp S) E) {B : Set X} (hc : SquareComparisonOn g K B)
    (hballB : ∀ p ∈ hull g.interp S, closedBall p D ⊆ B)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hD : 0 < D)
    {L : ℕ} (hL : Module.finrank ℝ E+2 ≤ 2^L) {o : X} (ho : o ∈ S)
    (hdiam : ∀ x ∈ hull g.interp S, ∀ y ∈ hull g.interp S, dist x y ≤ D)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ p ∈ hull g.interp S, ∃ y ∈ stage g.interp S (k*L),
      dist p y ≤ decay (5*K/3) D k * Depth.potential D o p := by
  classical
  let H := hull g.interp S
  let C := 5*K/3
  let W := Depth.potential D o
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hoH : o ∈ H := mem_iUnion.mpr ⟨0,ho⟩
  have hoB : o ∈ B := hballB o hoH (mem_closedBall_self hD.le)
  have hstage₀ (m : ℕ) : S ⊆ stage g.interp S m := stage_mono _ _ (Nat.zero_le _)
  have hW (p : X) (hp : p ∈ H) : D^2 ≤ W p ∧ W p ≤ 2*D^2 :=
    potential_bounds (hdiam p hp o hoH)
  have hbase (p : X) (hp : p ∈ H) :
      ∃ y ∈ stage g.interp S L, dist p y ≤ C*D^3 := by
    obtain ⟨T,hT,hroot⟩ := (Tree.mem_hull_iff g S p).1 hp
    have hsH (x : X) (hx : x ∈ S) : x ∈ H := mem_iUnion.mpr ⟨0,hx⟩
    have hball : S ⊆ closedBall p D := fun x hx => hdiam x (hsH x hx) p hp
    obtain ⟨U,hU,hd,he,_⟩ := compress_near_root R hc hK hD hL hp
      (hdiam o hoH p hp) hoB (hballB p hp) hroot hT hball
    have hm := value_replace_mem_stage (g := g) hU (m := 0) (f := id) (fun _ hx => hx)
    have hid (V : Tree X) : V.replace id = V := by
      induction V with
      | leaf => rfl
      | join t l r hl hr => simp [replace,hl,hr]
    rw [hid,zero_add] at hm
    refine ⟨U.value g,stage_mono _ _ hd hm,he.trans ?_⟩
    have hv : U.average (fun x => dist x p^2) ≤ D^2 := by
      rw [← average_const U (D^2)]
      exact average_mono_on_leaves hU (fun x hx => pow_le_pow_left₀ dist_nonneg (hball hx) 2)
    change C*D*U.average (fun x => dist x p^2) ≤ _
    exact (mul_le_mul_of_nonneg_left hv (mul_nonneg hC hD.le)).trans_eq (by ring)
  have hsmall (j : ℕ) (hj : 1 ≤ j) (hj₄ : j ≤ 4) (p : X) (hp : p ∈ H) :
      ∃ y ∈ stage g.interp S (j*L), dist p y ≤ decay C D j * W p := by
    obtain ⟨y,hy,hd⟩ := hbase p hp
    have hj₀ : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hr : Real.sqrt (j:ℝ) ≤ 2 := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by norm_num, by norm_num; exact_mod_cast hj₄⟩
    refine ⟨y,stage_mono _ _ (by simpa using Nat.mul_le_mul_right L hj) hy,hd.trans ?_⟩
    change C*D^3 ≤ (8*C*D/Real.sqrt (j:ℝ))*W p
    calc
      _ ≤ (8*C*D*W p)/Real.sqrt (j:ℝ) := by
        apply (le_div_iff₀ (Real.sqrt_pos.mpr hj₀)).2
        have h₁ := mul_le_mul_of_nonneg_left (hW p hp).1 (show 0 ≤ 8*C*D by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hr (show 0 ≤ C*D^3 by positivity)
        have h₃ : 0 ≤ C*D^3 := by positivity
        linear_combination h₂+h₁+6*h₃
      _ = _ := by ring
  induction k, hk using Nat.le_induction with
  | base => exact hsmall 1 (by decide) (by decide)
  | succ k hk ih =>
    intro p hp
    by_cases hsmallk : k+1 ≤ 4
    · exact hsmall (k+1) (by omega) hsmallk p hp
    have hk₄ : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    have hk₀ : (0:ℝ) < k := by linarith
    have hcast : ((k+1:ℕ):ℝ) = (k:ℝ)+1 := by push_cast; rfl
    by_cases hlarge : (8*C*D^2)^2 < (k:ℝ)+1
    · let δ := 2*D/Real.sqrt (k:ℝ)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hδD : δ ≤ D := by
        apply (div_le_iff₀ (Real.sqrt_pos.mpr hk₀)).2
        have hsq : (2:ℝ) ≤ Real.sqrt (k:ℝ) :=
          (Real.le_sqrt (by norm_num) hk₀.le).2 (by linarith only [hk₄])
        linarith only [mul_le_mul_of_nonneg_right hsq hD.le]
      have hb : 0 ≤ decay C D k := by unfold decay; positivity
      let A := (S ∪ sphere p δ) ∩ H ∩ closedBall p δ
      obtain ⟨T,hroot,hTb,hTs,hTh⟩ := exists_clipped_of_mem_hull g hp hδ.le
      have hinter {P Q : Set X} {V : Tree X} (hP : V.LeavesIn P) (hQ : V.LeavesIn Q) :
          V.LeavesIn (P ∩ Q) := by
        induction V with
        | leaf => exact ⟨hP,hQ⟩
        | join t l r hl hr => exact ⟨hl hP.1 hQ.1,hr hP.2 hQ.2⟩
      have hTA : T.LeavesIn A := hinter (hinter hTs hTh) (leavesIn_of_nodesIn hTb)
      obtain ⟨U,hUA,huDepth,huDist,huPot⟩ := compress_near_root R hc hK hδ hL hp
        (hdiam o hoH p hp) hoB ((closedBall_subset_closedBall hδD).trans (hballB p hp))
        hroot hTA inter_subset_right
      let V := U.average (fun x => dist x p^2)
      let ind := S.indicator (fun _ => (1:ℝ))
      let mass := U.average ind
      have hV : 0 ≤ V := by
        rw [← average_const U 0]
        exact average_mono_on_leaves hUA (fun x _ => sq_nonneg (dist x p))
      have hmass : 0 ≤ mass := by
        rw [← average_const U 0]
        exact average_mono_on_leaves hUA (fun x _ => by by_cases hx : x ∈ S <;> simp [ind,hx])
      have hMoment : (1-mass)*δ^2 ≤ V :=
        sphere_leaf_second_moment (leaves_mono hUA fun _ hx => hx.1.1)
      let f (x : X) := if x ∈ S then x else if hx : x ∈ H then (ih x hx).choose else x
      have hf x (hx : x ∈ A) : f x ∈ stage g.interp S (k*L) := by
        by_cases h : x ∈ S
        · simpa [f,h] using hstage₀ (k*L) h
        · simpa [f,h,hx.1.2] using (ih x hx.1.2).choose_spec.1
      have hy := value_replace_mem_stage hUA hf
      have hbudget : U.average (fun x => dist x (f x)) ≤
          decay C D k*(U.average W-mass*D^2) := by
        have h := average_mono_on_leaves hUA
          (f := fun x => dist x (f x)) (g := fun x => decay C D k*(W x-ind x*D^2)) (by
            intro x hx
            by_cases h : x ∈ S
            · simpa [f,h,ind] using mul_nonneg hb (sub_nonneg.mpr (hW x hx.1.2).1)
            · simpa [f,h,hx.1.2,ind] using (ih x hx.1.2).choose_spec.2)
        convert h using 1
        rw [show (fun x => decay C D k*(W x-ind x*D^2)) =
            (fun x => decay C D k*W x+(-decay C D k*D^2)*ind x) by funext x; ring]
        rw [average_add,average_mul,average_mul]
        dsimp only [mass]
        ring
      refine ⟨(U.replace f).value g,stage_mono _ _ ?_ hy,?_⟩
      · rw [Nat.succ_mul]
        exact Nat.add_le_add_left huDepth _
      · rw [hcast]
        have hmove := replacement_distance_le_of_lower hc.lower hs U f
        have hPot := mul_le_mul_of_nonneg_left (sub_le_sub_right huPot (mass*D^2)) hb
        have hstep := curvature_depth_step_bound hC hD hk₄ hlarge hV hmass
          (hW p hp).1 (hW p hp).2 hMoment
        change C*δ*V+decay C D k*(W p-(1-C*D*δ)*V-mass*D^2) ≤ _ at hstep
        change dist p (U.value g) ≤ C*δ*V at huDist
        change U.average W ≤ W p-(1-C*D*δ)*V at huPot
        exact (dist_triangle _ (U.value g) _).trans
          ((add_le_add huDist (hmove.trans (hbudget.trans hPot))).trans hstep)
    · refine ⟨o,hstage₀ _ ho,(hdiam p hp o hoH).trans ?_⟩
      rw [hcast,decay,div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      have hsqrt : Real.sqrt ((k:ℝ)+1) ≤ 8*C*D^2 :=
        (Real.sqrt_le_iff).2 ⟨by positivity,le_of_not_gt hlarge⟩
      have hh := mul_le_mul_of_nonneg_left hsqrt hD.le
      have hh' := mul_le_mul_of_nonneg_left (hW p hp).1 (show 0 ≤ 8*C*D by positivity)
      change D*Real.sqrt ((k:ℝ)+1) ≤ 8*C*D*W p
      linear_combination hh+hh'


/-- Equation (6) in pointwise form, including closure points. -/
theorem curvature_depth_infDist_on {g : Interpolation X} {S : Set X} {K D : ℝ}
    (R : RadialLogarithms g (hull g.interp S) E) {B : Set X} (hc : SquareComparisonOn g K B)
    (hballB : ∀ p ∈ hull g.interp S, closedBall p D ⊆ B)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hD : 0 < D)
    {L : ℕ} (hL : Module.finrank ℝ E+2 ≤ 2^L) (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k)
    {x : X} (hx : x ∈ closure (hull g.interp S)) :
    infDist x (stage g.interp S (k*L)) ≤ min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) := by
  obtain ⟨o,ho⟩ := hne
  let P := stage g.interp S (k*L)
  have hoP : o ∈ P := stage_mono _ _ (Nat.zero_le _) ho
  have hd := closure_hull_dist_le (g := g) hdiam
  have hout : ∀ x ∈ hull g.interp S, ∀ y ∈ hull g.interp S, dist x y ≤ D :=
    fun a ha b hb => hd a (subset_closure ha) b (subset_closure hb)
  refine le_min ((infDist_le_dist_of_mem hoP).trans
    (hd x hx o (subset_closure (mem_iUnion.mpr ⟨0,ho⟩)))) ?_
  apply closure_minimal (s := hull g.interp S) (t := {x | infDist x P ≤ _}) _
    (isClosed_le (continuous_infDist_pt P) continuous_const) hx
  intro p hp
  obtain ⟨y,hy,hyb⟩ := curvature_depth_pointwise_on R hc hballB hs hK hD hL ho hout k hk p hp
  have hw := (potential_bounds (hout p hp o (mem_iUnion.mpr ⟨0,ho⟩))).2
  have hb : 0 ≤ decay (5*K/3) D k := by unfold decay; positivity
  exact (infDist_le_dist_of_mem hy).trans (hyb.trans
    ((mul_le_mul_of_nonneg_left hw hb).trans_eq (by unfold decay; ring)))

/-- The Hausdorff form of (6), with L chosen by the ceiling logarithm. -/
theorem hausdorff_curvature_depth_on {g : Interpolation X} {S : Set X} {K D : ℝ}
    (R : RadialLogarithms g (hull g.interp S) E) {B : Set X} (hc : SquareComparisonOn g K B)
    (hballB : ∀ p ∈ hull g.interp S, closedBall p D ⊆ B)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hD : 0 ≤ D) (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    let L := Nat.clog 2 (Module.finrank ℝ E+2)
    hausdorffDist (stage g.interp S (k*L)) (closure (hull g.interp S)) ≤
      min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) := by
  dsimp only
  rcases hD.eq_or_lt with hzero | hD
  · subst D
    let P := stage g.interp S (k*Nat.clog 2 (Module.finrank ℝ E+2))
    let Q := closure (hull g.interp S)
    obtain ⟨o,ho⟩ := hne
    have hoP : o ∈ P := stage_mono _ _ (Nat.zero_le _) ho
    have hPQ : P ⊆ Q := (subset_iUnion _ _).trans subset_closure
    have hQP : Q ⊆ P := by
      intro x hx
      have h := closure_hull_dist_le (g := g) hdiam x hx o (hPQ hoP)
      exact (dist_le_zero.mp h).symm ▸ hoP
    change hausdorffDist P Q ≤ _
    simp [Subset.antisymm hPQ hQP]
  apply hausdorffDist_le_of_infDist (le_min hD.le (by positivity))
  · intro p hp
    have hmem : p ∈ closure (hull g.interp S) := subset_closure (mem_iUnion.mpr ⟨_,hp⟩)
    rw [infDist_zero_of_mem hmem]
    exact le_min hD.le (by positivity)
  · intro x hx
    exact curvature_depth_infDist_on R hc hballB hs hK hD (Nat.le_pow_clog (by decide) _)
      hne hdiam k hk hx

theorem curvature_depth_pointwise {g : Interpolation X} {S : Set X} {K D : ℝ}
    (R : RadialLogarithms g (hull g.interp S) E) (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hD : 0 < D)
    {L : ℕ} (hL : Module.finrank ℝ E+2 ≤ 2^L) {o : X} (ho : o ∈ S)
    (hdiam : ∀ x ∈ hull g.interp S, ∀ y ∈ hull g.interp S, dist x y ≤ D)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ p ∈ hull g.interp S, ∃ y ∈ stage g.interp S (k*L),
      dist p y ≤ decay (5*K/3) D k * Depth.potential D o p :=
  curvature_depth_pointwise_on R (hc.on univ) (fun _ _ => subset_univ _) hs hK hD hL ho hdiam k hk

theorem curvature_depth_infDist {g : Interpolation X} {S : Set X} {K D : ℝ}
    (R : RadialLogarithms g (hull g.interp S) E) (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hD : 0 < D)
    {L : ℕ} (hL : Module.finrank ℝ E+2 ≤ 2^L) (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k)
    {x : X} (hx : x ∈ closure (hull g.interp S)) :
    infDist x (stage g.interp S (k*L)) ≤ min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) :=
  curvature_depth_infDist_on R (hc.on univ) (fun _ _ => subset_univ _) hs hK hD hL hne hdiam k hk hx

theorem hausdorff_curvature_depth {g : Interpolation X} {S : Set X} {K D : ℝ}
    (R : RadialLogarithms g (hull g.interp S) E) (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (hK : 0 ≤ K) (hD : 0 ≤ D) (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    let L := Nat.clog 2 (Module.finrank ℝ E+2)
    hausdorffDist (stage g.interp S (k*L)) (closure (hull g.interp S)) ≤
      min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) :=
  hausdorff_curvature_depth_on R (hc.on univ) (fun _ _ => subset_univ _) hs hK hD hne hdiam k hk

/-- The sharp upper rate in dimension three, with the depth hypothesis
supplied by the curvature-dependent approximation theorem. -/
theorem hausdorff_power_stability_three {g : Interpolation X} {A : Set X}
    (R : RadialLogarithms g (hull g.interp A) E) (hdim : Module.finrank ℝ E = 3)
    {K D ε q : ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    (hD : 0 < D) (hdiam : diam A ≤ D) (hK : 0 < K)
    (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K)
    (hs : EndpointSpeed g) (hq : 0 ≤ q) (hq₂ : q ≤ 2)
    (hε : 0 < ε) (hεD : ε ≤ K*D^(3-q))
    (hdef : ∀ x ∈ A, ∀ y ∈ A, infDist (g.interp x y FiniteSampling.half) A ≤ ε*(dist x y)^q) :
    hausdorffDist A (closure (hull g.interp A)) ≤
      368*InterpolationPowerStability.stabilityGapScale q K D ε := by
  have hc := squareComparison_of_triangleComparison hK.le hcat hcbb
  have hL : Module.finrank ℝ E+2 ≤ 2^3 := by rw [hdim]; decide
  have h := hausdorff_power_stability_upper (C₀ := 80/3) hA hne hD hdiam hK
    (by norm_num) hcat hcbb hs hq hq₂ hε hεD hdef
    (by
      intro k hk x hx
      have hh := curvature_depth_infDist R hc hs hK.le hD hL hne
        (fun a ha b hb => (dist_le_diam_of_mem hA.isBounded ha hb).trans hdiam) k hk hx
      rw [mul_comm k] at hh
      exact hh.trans (min_le_right _ _))
  simpa only [show (3:ℝ)*(96+80/3) = 368 by norm_num] using h

section Atlas

open ManifoldLength NormalChartLength InterpolationRauch

variable {ι : Type*} (A : MetricAtlas ι E X)

omit [FiniteDimensional ℝ E] in
theorem normal_chart_ray {g : Interpolation X} (hc : LowerSquareComparison g)
    {i : ι} (H : NormalAtlasData A i) (x : X) (t : I) :
    A.chart i (g.interp ((A.chart i).symm 0) x t) = (t:ℝ) • A.chart i x := by
  let c := A.chart i
  let m := A.metric i
  let p := c.symm 0
  let u := c x
  let y := c.symm ((t:ℝ) • u)
  have hy : c y = (t:ℝ) • u := c.right_inv (by simp [c,H.target])
  have hpx : ‖u‖ = dist p x := H.radialDistance x
  have hpy := H.radialDistance y
  change ‖c y‖ = dist p y at hpy
  rw [hy,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1,hpx] at hpy
  have hdom : m.domain = univ := (A.domain i).trans H.target
  have hrad (s : ℝ) : m.g (s • u) u u = ‖u‖^2 := by
    by_cases h : s = 0
    · simpa [h,m,real_inner_self_eq_norm_sq] using H.metricZero u u
    · have hh := normal_gauss m hdom H.metricZero H.radial (s • u) u
      rw [map_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
      exact mul_left_cancel₀ h hh
  let P : Piece A y x :=
    { index := i
      start_mem := by simp [H.source]
      finish_mem := by simp [H.source]
      curve :=
        { pos := fun s => (((1-(t:ℝ))*s+(t:ℝ)) • u)
          vel := fun _ => (1-(t:ℝ)) • u
          start := by simpa using hy.symm
          finish := by simp [show (1-(t:ℝ))*1+(t:ℝ) = 1 by ring,u,c]
          mem := by rw [H.target]; exact mapsTo_univ _ _
          deriv := fun s _ => by
            simpa using (((hasDerivAt_id s).const_mul (1-(t:ℝ))).add_const (t:ℝ)).smul_const u
              |>.hasDerivWithinAt
          vel_cont := continuousOn_const } }
  have hlen : P.length = (1-(t:ℝ))*dist p x := by
    change (∫ s in (0:ℝ)..1,
      Real.sqrt (m.g (((1-(t:ℝ))*s+(t:ℝ)) • u) ((1-(t:ℝ)) • u) ((1-(t:ℝ)) • u))) = _
    calc
      _ = ∫ _ in (0:ℝ)..1, (1-(t:ℝ))*dist p x := by
        apply intervalIntegral.integral_congr
        intro s _
        simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hrad, ← hpx]
        rw [show (1-(t:ℝ))*((1-(t:ℝ))*‖u‖^2) = ((1-(t:ℝ))*‖u‖)^2 by ring]
        exact Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr t.2.2) (norm_nonneg _))
      _ = _ := by simp
  have hd := H.dist_le_length P
  rw [hlen] at hd
  have hxy : dist x y ≤ (1-(t:ℝ))*dist p x := by rwa [dist_comm]
  have hq := hc y p x t
  change (1-(t:ℝ))*(t:ℝ)*dist p x^2 ≤
    (1-(t:ℝ))*dist p y^2+(t:ℝ)*dist x y^2-dist (g.interp p x t) y^2 at hq
  have ht := t.2.1
  have ht' := sub_nonneg.mpr t.2.2
  have hx₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hxy 2) ht
  have he : g.interp p x t = y := dist_le_zero.mp (by
    rw [← hpy] at hq
    have hz : dist (g.interp p x t) y ^ 2 ≤ 0 := by linear_combination hx₂ + hq
    nlinarith only [hz,dist_nonneg (x := g.interp p x t) (y := y)])
  change c (g.interp p x t) = _
  rw [he,hy]

private theorem reverse_interp {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (p b : X) (t : I) :
    g.interp p b t =
      g.interp b p ⟨1-(t:ℝ),sub_nonneg.mpr t.2.2,by linarith [t.2.1]⟩ := by
  let t' : I := ⟨1-(t:ℝ),sub_nonneg.mpr t.2.2,by linarith [t.2.1]⟩
  let y := g.interp b p t'
  have hy := hs b p t'
  have h := hc y p b t
  rw [dist_comm p y,dist_comm b y,hy.1,hy.2,dist_comm b p] at h
  change splitCost p b t ≤ (1-(t:ℝ))*((1-(1-(t:ℝ)))*dist p b)^2 +
    (t:ℝ)*((1-(t:ℝ))*dist p b)^2 - dist (g.interp p b t) y^2 at h
  unfold splitCost at h
  have hsq : dist (g.interp p b t) y^2 ≤ 0 := by linear_combination h
  exact dist_le_zero.mp (by nlinarith only [hsq,dist_nonneg (x := g.interp p b t) (y := y)])

omit [FiniteDimensional ℝ E] in
/-- In a global exponential atlas the radial curves, Gauss lemma, and the
metric transition law identify the logarithm and its first variation. -/
def radialLogarithms_of_normalAtlas_of_lower {g : Interpolation X} (hc : LowerSquareComparison g)
    (hs : EndpointSpeed g) (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p) (H : Set X) :
    RadialLogarithms g H E where
  log p := A.chart (i p)
  norm_log p _ x := by simpa only [hcenter,dist_comm p x] using (hi p).radialDistance x
  onto p _ u := ⟨(A.chart (i p)).symm u,
    (A.chart (i p)).right_inv (by rw [(hi p).target]; trivial)⟩
  first p _ b x := by
    let u := A.chart (i p) b
    let v := A.chart (i b) p
    let w := A.chart (i p) x
    let F := A.chart (i b) ∘ (A.chart (i p)).symm
    let J := fderiv ℝ F 0
    have hF : HasFDerivAt F J 0 :=
      ((A.smooth (i p) (i b) 0 (by rw [(hi p).target]; trivial)
        (by rw [(hi b).source]; trivial)).differentiableAt (by norm_num)).hasFDerivAt
    have hFv : F 0 = v := congrArg (A.chart (i b)) (hcenter p)
    have hlin (z : E) : HasDerivAt (fun t : ℝ => F (t • z)) (J z) 0 := by
      have h := hF.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0:ℝ)).smul_const z)
        (by simp)
      simpa only [id_eq,one_smul,zero_smul,Function.comp_apply] using h
    have hray (a z : X) (t : I) :
        A.chart (i a) (g.interp a z t) = (t:ℝ) • A.chart (i a) z := by
      simpa only [hcenter] using normal_chart_ray A hc (hi a) z t
    have hpath (z : X) (t : I) :
        F ((t:ℝ) • A.chart (i p) z) = A.chart (i b) (g.interp p z t) := by
      rw [← hray p z t]
      exact congrArg (A.chart (i b)) ((A.chart (i p)).left_inv (by rw [(hi p).source]; trivial))
    have hj : J u = -v := by
      have ha : HasDerivAt (fun t : ℝ => (1-t) • v) (-v) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).const_sub 1).smul_const v
      have hb : HasDerivWithinAt (fun t : ℝ => (1-t) • v) (J u) (Icc 0 1) 0 :=
        (hlin u).hasDerivWithinAt.congr (fun t ht => by
          let s : I := ⟨t,ht⟩
          change (1-(s:ℝ)) • v = F ((s:ℝ) • A.chart (i p) b)
          rw [hpath b s, reverse_interp hc hs p b s, hray]) (by simp [hFv])
      have hu : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) 0 :=
        uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl,zero_le_one⟩
      exact (hb.derivWithin hu).symm.trans (ha.hasDerivWithinAt.derivWithin hu)
    have hm := A.overlap (i p) (i b) 0 (by rw [(hi p).target]; trivial)
      (by rw [(hi b).source]; trivial) u w
    change (A.metric (i b)).g (F 0) (J u) (J w) = _ at hm
    rw [hFv,hj,map_neg,ContinuousLinearMap.neg_apply,
      normal_gauss _ ((A.domain (i b)).trans (hi b).target) (hi b).metricZero (hi b).radial,
      (hi p).metricZero] at hm
    have hder : HasDerivAt (fun t : ℝ => ‖F (t • w)‖^2) (-2*⟪u,w⟫_ℝ) 0 := by
      have hd := (hlin w).norm_sq
      simp only [zero_smul,hFv] at hd
      exact hd.congr_deriv (by linarith only [hm])
    unfold FirstVariation
    apply hder.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
          with t ht ht₁
      let s : I := ⟨t,le_of_lt ht,le_of_lt ht₁⟩
      change dist b (g.interp p x s)^2 = ‖F ((s:ℝ) • A.chart (i p) x)‖^2
      rw [hpath]
      have h := (hi b).radialDistance (g.interp p x s)
      rw [hcenter] at h
      rw [h]
    · rw [g.left,zero_smul,hFv]
      have h := (hi b).radialDistance p
      rw [hcenter] at h
      rw [h]

omit [FiniteDimensional ℝ E] in
def radialLogarithms_of_normalAtlas {g : Interpolation X} {K : ℝ} (hc : SquareComparison g K)
    (hs : EndpointSpeed g) (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p) (H : Set X) :
    RadialLogarithms g H E :=
  radialLogarithms_of_normalAtlas_of_lower A hc.lower hs i hi hcenter H

/-- Equation (6) for the global normal-atlas distance and a supplied
squared-distance comparison. -/
theorem hausdorff_curvature_depth_of_normalAtlas {g : Interpolation X} {S : Set X}
    {K D : ℝ} (hc : SquareComparison g K) (hs : EndpointSpeed g)
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    let L := Nat.clog 2 (Module.finrank ℝ E+2)
    hausdorffDist (stage g.interp S (k*L)) (closure (hull g.interp S)) ≤
      min D ((80/3)*K*D^3/Real.sqrt (k:ℝ)) :=
  hausdorff_curvature_depth (radialLogarithms_of_normalAtlas A hc hs i hi hcenter _)
    hc hs hK hD hne hdiam k hk

/-- The three-dimensional sharp upper bound in the global normal atlas. -/
theorem hausdorff_power_stability_three_of_normalAtlas {g : Interpolation X} {S : Set X}
    (i : X → ι) (hi : ∀ p, NormalAtlasData A (i p))
    (hcenter : ∀ p, (A.chart (i p)).symm 0 = p)
    (hdim : Module.finrank ℝ E = 3)
    {K D ε q : ℝ} (hS : IsCompact S) (hne : S.Nonempty)
    (hD : 0 < D) (hdiam : diam S ≤ D) (hK : 0 < K)
    (hcat : CatZeroVertexComparison g) (hcbb : CbbVertexComparison g K)
    (hs : EndpointSpeed g) (hq : 0 ≤ q) (hq₂ : q ≤ 2)
    (hε : 0 < ε) (hεD : ε ≤ K*D^(3-q))
    (hdef : ∀ x ∈ S, ∀ y ∈ S, infDist (g.interp x y FiniteSampling.half) S ≤ ε*(dist x y)^q) :
    hausdorffDist S (closure (hull g.interp S)) ≤
      368*InterpolationPowerStability.stabilityGapScale q K D ε :=
  hausdorff_power_stability_three
    (radialLogarithms_of_normalAtlas A (squareComparison_of_triangleComparison hK.le hcat hcbb)
      hs i hi hcenter _) hdim hS hne hD hdiam hK hcat hcbb hs hq hq₂ hε hεD hdef

end Atlas

end
end KKM.InterpolationTreeClipping

#print axioms KKM.InterpolationTreeClipping.hausdorff_curvature_depth_of_normalAtlas
#print axioms KKM.InterpolationTreeClipping.hausdorff_power_stability_three_of_normalAtlas
