import OscillatoryDepthLowerBound
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Zorn

/-! The length metric of the oscillatory half-space. -/

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology unitInterval

namespace KKM.OscillatoryHadamard

open OscillatoryMetric OscillatoryCollarSplit OscillatorySplitMinimization
open NormalChartLength AmbientChartDistance OscillatoryDepthLowerBound
open OscillatoryKleinFan (Domain)
open private coord_norm_sq metric_continuous abs_potential_le sumSq verticalSum speed_eq
  from OscillatorySplitMinimization
open private coordinate_cap_change_le length_nonneg from AmbientChartDistance

noncomputable section

private abbrev J := Icc (0 : ℝ) 1
private abbrev met (a δ : ℝ) := (lengthConnection a δ).g
private abbrev U (a δ : ℝ) := (lengthConnection a δ).domain
private abbrev ycoord (p : XE) := toCoordinates p 1

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : Set E} {p q r : E}

private def relabelCurve (P : ChartCurve W p q) {p' q' : E} (hp : p = p') (hq : q = q') :
    ChartCurve W p' q' :=
  { P with start := P.start.trans hp, finish := P.finish.trans hq }

private theorem relabelCurve_length (P : ChartCurve W p q) {p' q' : E}
    (hp : p = p') (hq : q = q') (g : MetricPairing E) :
    (relabelCurve P hp hq).length g = P.length g := rfl

private def reverseCurve (P : ChartCurve W p q) : ChartCurve W q p := by
  let f (t : ℝ) := 1-t
  have hf : MapsTo f J J := fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  refine ⟨P.pos ∘ f,fun t => -P.vel (f t),?_,?_,P.mem.comp hf,?_,?_⟩
  · simpa [f] using P.finish
  · simpa [f] using P.start
  · intro t ht
    have H : HasDerivWithinAt f (-1) J t := by
      simpa only [f,id_eq] using ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt (s := J)
    simpa only [neg_smul,one_smul] using (P.deriv _ (hf ht)).scomp t H hf
  · exact (P.vel_cont.comp (by unfold f; fun_prop) hf).neg

private theorem reverseCurve_length (P : ChartCurve W p q) (g : MetricPairing E) :
    (reverseCurve P).length g = P.length g := by
  unfold ChartCurve.length
  change (∫ t in (0:ℝ)..1, √(g (P.pos (1-t)) (-P.vel (1-t)) (-P.vel (1-t)))) = _
  simp only [map_neg,ContinuousLinearMap.neg_apply,neg_neg]
  simpa only [sub_self,sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun t => √(g (P.pos t) (P.vel t) (P.vel t))) 1)

private def reversePieces (P : PiecewiseCurve W p q) : PiecewiseCurve W q p := by
  refine ⟨P.n,fun i => P.point (P.n-i),?_,?_,fun i => ?_⟩
  · simpa only [Nat.sub_zero] using P.finish
  · simpa only [Nat.sub_self] using P.start
  · have h₁ : i.rev.val+1 = P.n-i.val := by rw [Fin.val_rev]; omega
    have h₂ : i.rev.val = P.n-(i.val+1) := Fin.val_rev i
    exact relabelCurve (reverseCurve (P.piece i.rev))
      (congrArg P.point h₁) (congrArg P.point h₂)

private theorem reversePieces_length (P : PiecewiseCurve W p q) (g : MetricPairing E) :
    (reversePieces P).length g = P.length g := by
  unfold PiecewiseCurve.length
  calc
    _ = ∑ i : Fin P.n, (P.piece i.rev).length g := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [reversePieces,relabelCurve_length,reverseCurve_length]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun i => (P.piece i).length g)

private def appendPieces (P : PiecewiseCurve W p q) (Q : PiecewiseCurve W q r) :
    PiecewiseCurve W p r := by
  let f (i : ℕ) := if i < P.n then P.point i else Q.point (i-P.n)
  have f₁ (i : ℕ) (hi : i ≤ P.n) : f i = P.point i := by
    rcases hi.lt_or_eq with h|rfl
    · simp [f,h]
    · simp [f,P.finish,Q.start]
  have f₂ (i : ℕ) : f (P.n+i) = Q.point i := by simp [f, Nat.not_lt_of_ge]
  refine ⟨P.n+Q.n,f,(f₁ 0 (Nat.zero_le _)).trans P.start,(f₂ Q.n).trans Q.finish,?_⟩
  refine Fin.addCases ?_ ?_
  · intro i
    exact relabelCurve (P.piece i) (f₁ (i:ℕ) i.isLt.le).symm (f₁ (i.val+1) i.isLt).symm
  · intro i
    have he : P.n+i.val+1 = P.n+(i.val+1) := by omega
    exact relabelCurve (Q.piece i) (f₂ i).symm (show f (P.n+i.val+1) = Q.point (i.val+1) by rw [he,f₂]).symm

private theorem appendPieces_length (P : PiecewiseCurve W p q) (Q : PiecewiseCurve W q r)
    (g : MetricPairing E) : (appendPieces P Q).length g = P.length g+Q.length g := by
  unfold PiecewiseCurve.length
  change (∑ i : Fin (P.n+Q.n), ((appendPieces P Q).piece i).length g) = _
  rw [Fin.sum_univ_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi
  · simp only [appendPieces,Fin.addCases_left,relabelCurve_length]
  · simp only [appendPieces,Fin.addCases_right,relabelCurve_length]

end Pieces

private def straight (a δ : ℝ) (p q : Domain) : ChartCurve (U a δ) p q :=
  { pos := fun t => (p : XE)+t • ((q : XE)-(p : XE))
    vel := fun _ => (q : XE)-(p : XE)
    start := by simp
    finish := by simp [add_sub_cancel]
    mem := fun t ht => by
      change 0 < ycoord ((p : XE)+t • ((q : XE)-(p : XE)))
      simp only [ycoord,map_add,map_smul,map_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      have hp := p.2
      have hq := q.2
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hp.le, mul_nonneg ht.1 hq.le,
        show 0 < (1-t)*ycoord p+t*ycoord q from
          if h : t = 0 then by simpa [h] using hp
          else add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le)
            (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) hq)]
    deriv := fun t _ => by
      simpa only [id_eq,one_smul] using
        (((hasDerivAt_id t).smul_const ((q : XE)-(p : XE))).const_add (p : XE)).hasDerivWithinAt
    vel_cont := continuousOn_const }

private def lengths (a δ : ℝ) (p q : Domain) : Set ℝ :=
  {l | ∃ P : PiecewiseCurve (U a δ) p q, P.length (met a δ) = l}

private theorem lengths_nonempty (a δ : ℝ) (p q : Domain) : (lengths a δ p q).Nonempty :=
  ⟨_,PiecewiseCurve.exists_one_piece (straight a δ p q) (met a δ)⟩

private theorem lengths_bdd (a δ : ℝ) (p q : Domain) : BddBelow (lengths a δ p q) :=
  ⟨0,fun _ ⟨P,hP⟩ => hP ▸ length_nonneg P (met a δ)⟩

/-- The infimum of lengths of piecewise continuously differentiable paths
in the oscillatory half-space. -/
def lengthDist (a δ : ℝ) (p q : Domain) : ℝ :=
  piecewiseLengthDistance (met a δ) (U a δ) p q

private theorem le_pieceLength {a δ : ℝ} {p q : Domain}
    (P : PiecewiseCurve (U a δ) p q) : lengthDist a δ p q ≤ P.length (met a δ) :=
  csInf_le (lengths_bdd a δ p q) ⟨P,rfl⟩

private theorem le_curveLength {a δ : ℝ} {p q : Domain}
    (P : ChartCurve (U a δ) p q) : lengthDist a δ p q ≤ P.length (met a δ) := by
  obtain ⟨Q,hQ⟩ := PiecewiseCurve.exists_one_piece P (met a δ)
  exact (le_pieceLength Q).trans_eq hQ

private theorem lengthDist_nonneg (a δ : ℝ) (p q : Domain) : 0 ≤ lengthDist a δ p q :=
  le_csInf (lengths_nonempty a δ p q) (fun _ ⟨P,hP⟩ => hP ▸ length_nonneg P (met a δ))

private theorem lengthDist_self (a δ : ℝ) (p : Domain) : lengthDist a δ p p = 0 := by
  apply le_antisymm _ (lengthDist_nonneg a δ p p)
  apply (le_curveLength (straight a δ p p)).trans_eq
  unfold straight ChartCurve.length
  simp

private theorem lengthDist_comm (a δ : ℝ) (p q : Domain) :
    lengthDist a δ p q = lengthDist a δ q p := by
  change sInf (lengths a δ p q) = sInf (lengths a δ q p)
  congr 1
  ext x
  constructor <;> rintro ⟨P,rfl⟩ <;> exact ⟨reversePieces P,reversePieces_length P _⟩

private theorem exists_shorter_path {a δ : ℝ} {p q : Domain} {L : ℝ}
    (hL : lengthDist a δ p q < L) :
    ∃ P : PiecewiseCurve (U a δ) p q, P.length (met a δ) < L := by
  obtain ⟨l,⟨P,hP⟩,hl⟩ := exists_lt_of_csInf_lt (lengths_nonempty a δ p q) hL
  exact ⟨P,hP.trans_lt hl⟩

private theorem lengthDist_triangle (a δ : ℝ) (p q r : Domain) :
    lengthDist a δ p r ≤ lengthDist a δ p q+lengthDist a δ q r := by
  by_contra! h
  let ε := (lengthDist a δ p r-(lengthDist a δ p q+lengthDist a δ q r))/3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨P,hP⟩ := exists_shorter_path (lt_add_of_pos_right (lengthDist a δ p q) hε)
  obtain ⟨Q,hQ⟩ := exists_shorter_path (lt_add_of_pos_right (lengthDist a δ q r) hε)
  have H := le_pieceLength (a := a) (δ := δ) (p := p) (q := r) (appendPieces P Q)
  rw [appendPieces_length] at H
  dsimp only [ε] at hP hQ
  linarith only [h,H,hP,hQ]

private theorem coord_abs (v : XE) (i : Fin 3) : |toCoordinates v i| ≤ ‖v‖ := by
  exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i

private theorem scale_sub_le (p q : XE) : |ycoord p-ycoord q| ≤ dist p q := by
  simpa only [ycoord,map_sub,Pi.sub_apply,dist_eq_norm] using coord_abs (p-q) 1

private theorem component_le (a δ : ℝ) (p : XE) (u : XE) :
    let v := toCoordinates u
    let S := √(sumSq a δ (toCoordinates p) v)
    |v 0| ≤ S ∧ |v 1| ≤ S ∧ |verticalSum a δ (toCoordinates p) v| ≤ S := by
  dsimp only
  have H := Real.sq_sqrt (show 0 ≤ sumSq a δ (toCoordinates p) (toCoordinates u) by
    unfold sumSq
    positivity)
  have hn := Real.sqrt_nonneg (sumSq a δ (toCoordinates p) (toCoordinates u))
  refine ⟨le_of_sq_le_sq ?_ hn,le_of_sq_le_sq ?_ hn,le_of_sq_le_sq ?_ hn⟩ <;>
    rw [sq_abs,H] <;> unfold sumSq <;>
      linarith only [sq_nonneg (toCoordinates u 0),sq_nonneg (toCoordinates u 1),
        sq_nonneg (verticalSum a δ (toCoordinates p) (toCoordinates u))]

private theorem speed_lower_global {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    {p : XE} (hp : 0 < ycoord p) (u : XE) :
    ‖u‖/(4*ycoord p) ≤ √(met a δ p u u) := by
  let v := toCoordinates u
  let z := toCoordinates p
  let k := verticalSum a δ z v
  let S := √(sumSq a δ z v)
  obtain ⟨h0,h1,h2⟩ := component_le a δ p u
  have hA (i : Fin 3) (hi : |v i| ≤ S) : |potential a δ i z*v i| ≤ S := by
    rw [abs_mul]
    exact (mul_le_mul (abs_potential_le a δ ha.1 ha.2 hδ.1 hδ.2 z i)
      hi (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hv : |v 2| ≤ 3*S := by
    rw [show v 2 = k-potential a δ 0 z*v 0-potential a δ 1 z*v 1 by
      unfold k verticalSum
      ring]
    have H := (abs_sub (k-potential a δ 0 z*v 0) (potential a δ 1 z*v 1)).trans
      (add_le_add_right (abs_sub k (potential a δ 0 z*v 0)) _)
    change |k| ≤ S at h2
    linarith only [H,h2,hA 0 h0,hA 1 h1]
  have hU : ‖u‖ ≤ 4*S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [coord_norm_sq]
    have h (x z : ℝ) (hh : |x| ≤ z) : x^2 ≤ z^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    change (v 0)^2+(v 1)^2+(v 2)^2 ≤ _
    nlinarith only [h _ _ h0,h _ _ h1,h _ _ hv,sq_nonneg S]
  change ‖u‖/(4*ycoord p) ≤ √((connection 1 a δ one_ne_zero).g z v v)
  rw [speed_eq a δ (p := z) hp v,show ‖u‖/(4*ycoord p) = (‖u‖/4)/ycoord p by ring]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num)).2 (by linarith only [hU])) hp.le

private theorem speed_upper_global {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    {p : XE} (hp : 0 < ycoord p) (u : XE) :
    √(met a δ p u u) ≤ 4*‖u‖/ycoord p := by
  let v := toCoordinates u
  let z := toCoordinates p
  have hA (i : Fin 3) : |potential a δ i z*v i| ≤ ‖u‖ := by
    rw [abs_mul]
    exact (mul_le_mul (abs_potential_le a δ ha.1 ha.2 hδ.1 hδ.2 z i)
      (coord_abs u i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hv : |verticalSum a δ z v| ≤ 3*‖u‖ := by
    unfold verticalSum
    have H := (abs_add_le (v 2+potential a δ 0 z*v 0) (potential a δ 1 z*v 1)).trans
      (add_le_add_right (abs_add_le (v 2) (potential a δ 0 z*v 0)) _)
    linarith only [H,coord_abs u 2,hA 0,hA 1]
  change √((connection 1 a δ one_ne_zero).g z v v) ≤ _
  rw [speed_eq a δ (p := z) hp v]
  apply div_le_div_of_nonneg_right _ hp.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by unfold sumSq; positivity)]
  unfold sumSq
  have h (x z : ℝ) (hh : |x| ≤ z) : x^2 ≤ z^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  nlinarith only [h _ _ (coord_abs u 0),h _ _ (coord_abs u 1),h _ _ hv,sq_nonneg ‖u‖]

private theorem coordinate_cap_le {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    (p q : Domain) {R : ℝ} (hR : 0 ≤ R) :
    (1/(4*(ycoord p+R)))*min R (dist (q : XE) p) ≤ lengthDist a δ p q := by
  have hp : 0 < ycoord p := p.2
  have hY : 0 < ycoord p+R := add_pos_of_pos_of_nonneg hp hR
  apply le_csInf (lengths_nonempty a δ p q)
  rintro _ ⟨P,rfl⟩
  have H := coordinate_cap_change_le (c := (p : XE)) (R := R) P (metric_continuous a δ)
    (by positivity : 0 ≤ 1/(4*(ycoord p+R))) (fun w hw v => by
      have hy : 0 < ycoord w := hw.1
      have hd : dist w p ≤ R := hw.2
      have hY' : ycoord w ≤ ycoord p+R := by linarith only [hd,(abs_le.mp (scale_sub_le w p)).2]
      have h := speed_lower_global ha hδ hy v
      rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hY' (by norm_num))).trans h)
  simpa only [dist_self,min_eq_right hR,sub_zero] using H

private theorem near_straight_length {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    (p q : Domain) (hq : dist p q ≤ ycoord p/2) :
    lengthDist a δ p q ≤ (8/ycoord p)*dist p q := by
  let P := straight a δ p q
  have hp : 0 < ycoord p := p.2
  have hy : ycoord p/2 ≤ ycoord q := by
    have H := (abs_le.mp (scale_sub_le (p : XE) q)).2
    change dist (p : XE) q ≤ _ at hq
    linarith only [H,hq]
  have hpy (t : ℝ) (ht : t ∈ J) : ycoord p/2 ≤ ycoord (P.pos t) := by
    change ycoord p/2 ≤ ycoord ((p : XE)+t • ((q : XE)-(p : XE)))
    have e : ycoord ((p : XE)+t • ((q : XE)-(p : XE))) = (1-t)*ycoord p+t*ycoord q := by
      simp only [ycoord,map_add,map_smul,map_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [e]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ ycoord p-ycoord p/2 by linarith),
      mul_nonneg ht.1 (sub_nonneg.mpr hy)]
  let F (t : ℝ) := √(met a δ (P.pos t) (P.vel t) (P.vel t))
  have hF : ContinuousOn F J := by
    apply ContinuousOn.sqrt
    exact (((metric_continuous a δ).comp (fun t ht => (P.deriv t ht).continuousWithinAt)
      P.mem).clm_apply P.vel_cont).clm_apply P.vel_cont
  have HF (t : ℝ) (ht : t ∈ J) : F t ≤ (8/ycoord p)*dist p q := by
    have H := speed_upper_global ha hδ (P.mem ht) (P.vel t)
    refine H.trans ?_
    have hvel : ‖P.vel t‖ = dist p q := by
      change ‖(q : XE)-(p : XE)‖ = dist (p : XE) q
      rw [dist_comm,dist_eq_norm]
    rw [hvel]
    calc
      _ ≤ 4*dist p q/(ycoord p/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hpy t ht)
      _ = _ := by ring
  apply (le_curveLength P).trans
  change (∫ t in (0:ℝ)..1, F t) ≤ _
  have H := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hF.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const HF
  simpa using H

/-- The path-length metric on the half-space, with its coordinate topology. -/
def lengthMetric {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1) : MetricSpace Domain := by
  apply MetricSpace.ofDistTopology (lengthDist a δ) (lengthDist_self a δ)
    (lengthDist_comm a δ) (lengthDist_triangle a δ)
  · intro V
    rw [Metric.isOpen_iff]
    constructor
    · intro h p hp
      obtain ⟨ε,hε,hball⟩ := h p hp
      let r := ε
      let k := 1/(4*(ycoord p+r))
      have hy : 0 < ycoord p := p.2
      have hk : 0 < k := by dsimp [k,r]; positivity
      refine ⟨k*r,mul_pos hk hε,fun q hq => hball (mem_ball.mpr ?_)⟩
      have H := coordinate_cap_le ha hδ p q hε.le
      have hi : min r (dist (q : XE) p) < r :=
        (mul_lt_mul_left hk).mp (H.trans_lt hq)
      exact (min_lt_iff.mp hi).resolve_left (lt_irrefl _)
    · intro h p hp
      obtain ⟨ε,hε,hball⟩ := h p hp
      let η := min (ycoord p/2) (ε*ycoord p/8)
      have hy : 0 < ycoord p := p.2
      refine ⟨η,lt_min (by positivity) (by positivity),fun q hq => hball q ?_⟩
      have hd : dist p q < η := by rw [dist_comm]; exact mem_ball.mp hq
      have H := near_straight_length ha hδ p q (hd.le.trans (min_le_left _ _))
      refine H.trans_lt ?_
      calc
        _ < (8/ycoord p)*(ε*ycoord p/8) :=
          mul_lt_mul_of_pos_left (hd.trans_le (min_le_right _ _)) (by positivity)
        _ = _ := by field_simp [hy.ne']; ring
  · intro p q hpq
    have H := coordinate_cap_le ha hδ p q (R := 1) zero_le_one
    rw [hpq] at H
    have hpos : 0 < 1/(4*(ycoord p+1)) := by have hp : 0 < ycoord p := p.2; positivity
    have hmin := nonpos_of_mul_nonpos_right H hpos
    have hdist : dist (q : XE) p ≤ 0 := (min_le_iff.mp hmin).resolve_left (by norm_num)
    exact (Subtype.ext (dist_le_zero.mp hdist)).symm

/-- The identity on the half-space realizes the specified path-length distance. -/
theorem hasLengthDistance {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1) :
    @HasLengthDistance Domain (lengthMetric ha hδ) a δ (Equiv.refl Domain) :=
  fun _ _ => rfl

private theorem velocity_scale_le {a δ : ℝ} {z : XE} (hz : 0 < ycoord z) (u : XE) :
    |ycoord u/ycoord z| ≤ √(met a δ z u u) := by
  change _ ≤ √((connection 1 a δ one_ne_zero).g (toCoordinates z)
    (toCoordinates u) (toCoordinates u))
  rw [speed_eq a δ (p := toCoordinates z) hz (toCoordinates u),abs_div,abs_of_pos hz]
  exact div_le_div_of_nonneg_right (component_le a δ z u).2.1 hz.le

private theorem log_change_curve {a δ : ℝ} {p q : XE} (P : ChartCurve (U a δ) p q) :
    |Real.log (ycoord q)-Real.log (ycoord p)| ≤ P.length (met a δ) := by
  let f (t : ℝ) := ycoord (P.pos t)
  let df (t : ℝ) := ycoord (P.vel t)
  let F (t : ℝ) := Real.log (f t)
  have hy (t : ℝ) (ht : t ∈ J) : 0 < f t := P.mem ht
  have hd (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt f (df t) J t :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp
      toCoordinates.toContinuousLinearMap).hasFDerivAt).comp_hasDerivWithinAt _ (P.deriv t ht)
  let D (t : ℝ) := df t/f t
  have hD (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt F (D t) J t := by
    simpa only [D,div_eq_mul_inv,mul_comm (df t)] using
      (Real.hasDerivAt_log (hy t ht).ne').comp_hasDerivWithinAt t (hd t ht)
  have hDcont : ContinuousOn D J := by
    have hc : Continuous ycoord :=
      (continuous_apply 1).comp toCoordinates.continuous
    exact (hc.comp_continuousOn P.vel_cont).div
      (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => (hy t ht).ne')
  have hFcont : ContinuousOn F J := fun t ht => (hD t ht).continuousWithinAt
  have hFTC : ∫ t in (0 : ℝ)..1, D t = F 1-F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hFcont _
      (hDcont.intervalIntegrable_of_Icc zero_le_one)
    intro t ht
    exact (hD t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le,ht.2⟩)
  let speed (t : ℝ) := √(met a δ (P.pos t) (P.vel t) (P.vel t))
  have hs : ContinuousOn speed J := by
    have hpos : ContinuousOn P.pos J := fun t ht => (P.deriv t ht).continuousWithinAt
    have hg := (metric_continuous a δ).comp hpos P.mem
    exact ((hg.clm_apply P.vel_cont).clm_apply P.vel_cont).sqrt
  have hend : F 1-F 0 = Real.log (ycoord q)-Real.log (ycoord p) := by
    simp [F,f,P.finish,P.start]
  rw [← hend,← hFTC,← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one (hDcont.norm.intervalIntegrable_of_Icc zero_le_one)
      (hs.intervalIntegrable_of_Icc zero_le_one) (fun t ht => by
        simpa only [Real.norm_eq_abs] using velocity_scale_le (P.mem ht) (P.vel t)))

private theorem piece_displacement_bound {a δ : ℝ} {p q : XE}
    (P : PiecewiseCurve (U a δ) p q) (f : XE → ℝ)
    (h : ∀ i : Fin P.n, |f (P.point (i.val+1))-f (P.point i)| ≤ (P.piece i).length (met a δ)) :
    |f q-f p| ≤ P.length (met a δ) := by
  have H := dist_le_range_sum_dist (f ∘ P.point) P.n
  rw [Function.comp_apply,Function.comp_apply,P.start,P.finish] at H
  rw [← Real.dist_eq,dist_comm]
  refine H.trans ?_
  unfold PiecewiseCurve.length
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => by simpa only [Function.comp_apply,Real.dist_eq,abs_sub_comm] using h i)

private theorem log_change_pieces {a δ : ℝ} {p q : XE} (P : PiecewiseCurve (U a δ) p q) :
    |Real.log (ycoord q)-Real.log (ycoord p)| ≤ P.length (met a δ) :=
  piece_displacement_bound P (fun z => Real.log (ycoord z)) (fun i => log_change_curve (P.piece i))

private def takePieces {a δ : ℝ} {p q : XE} (P : PiecewiseCurve (U a δ) p q) (i : ℕ) (hi : i ≤ P.n) :
    PiecewiseCurve (U a δ) p (P.point i) :=
  ⟨i,P.point,P.start,rfl,fun j => P.piece ⟨j,j.isLt.trans_le hi⟩⟩

private theorem prefix_piece_length {a δ : ℝ} {p q : XE}
    (P : PiecewiseCurve (U a δ) p q) (i : Fin P.n) :
    (takePieces P i i.isLt.le).length (met a δ)+(P.piece i).length (met a δ) ≤ P.length (met a δ) := by
  classical
  let l (j : ℕ) := if hj : j < P.n then (P.piece ⟨j,hj⟩).length (met a δ) else 0
  have hl (j : Fin P.n) : l j = (P.piece j).length (met a δ) := dif_pos j.isLt
  have hn (j : ℕ) : 0 ≤ l j := by
    unfold l
    split
    · exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
    · exact le_rfl
  have hp : (takePieces P i i.isLt.le).length (met a δ) = ∑ j ∈ Finset.range i.val, l j := by
    rw [← Fin.sum_univ_eq_sum_range l,PiecewiseCurve.length]
    exact Finset.sum_congr rfl fun j _ => (hl ⟨j,j.isLt.trans i.isLt⟩).symm
  rw [hp,← hl i,← Finset.sum_range_succ,PiecewiseCurve.length]
  simp_rw [← hl,Fin.sum_univ_eq_sum_range l]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt) (fun j _ _ => hn j)

private theorem path_height_upper {a δ : ℝ} {p q : XE} (P : PiecewiseCurve (U a δ) p q)
    (i : Fin P.n) (t : ℝ) (ht : t ∈ J) :
    ycoord ((P.piece i).pos t) ≤ Real.exp (Real.log (ycoord p)+P.length (met a δ)) := by
  let C := P.piece i
  have hsub : MapsTo C.pos (Icc 0 t) (U a δ) :=
    fun s hs => C.mem (Icc_subset_Icc_right ht.2 hs)
  have H₁ := log_change_pieces (takePieces P i i.isLt.le)
  have H₂ := log_change_curve (cutCurve C ht hsub)
  have H₃ := prefix_length_le C (metric_continuous a δ) ht hsub
  have H₄ := prefix_piece_length P i
  have H : Real.log (ycoord (C.pos t)) ≤ Real.log (ycoord p)+P.length (met a δ) := by
    linarith only [(abs_le.mp H₁).2,(abs_le.mp H₂).2,H₃,H₄]
  have hy : 0 < ycoord (C.pos t) := C.mem ht
  exact (Real.log_le_iff_le_exp hy).mp H

private theorem path_coordinate_bound {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    {p q : XE} (P : PiecewiseCurve (U a δ) p q) {L : ℝ} (hL : P.length (met a δ) ≤ L) :
    dist p q ≤ 4*Real.exp (Real.log (ycoord p)+L)*L := by
  let Y := Real.exp (Real.log (ycoord p)+L)
  have hk : 0 < 1/(4*Y) := by dsimp [Y]; positivity
  have h₁ (i : Fin P.n) : (1/(4*Y))*dist (P.point i) (P.point (i.val+1)) ≤
      (P.piece i).length (met a δ) := by
    let C : ChartCurve (U a δ ∩ {z | ycoord z ≤ Y}) (P.point i) (P.point (i.val+1)) :=
      { P.piece i with mem := fun t ht => ⟨(P.piece i).mem ht,
          (path_height_upper P i t ht).trans (Real.exp_le_exp.mpr (add_le_add_left hL _))⟩ }
    rw [dist_comm]
    exact coordinate_displacement_le_length C ((metric_continuous a δ).mono inter_subset_left) hk.le
      (fun z hz u => by
        have hy : 0 < ycoord z := hz.1
        rw [one_div,mul_comm,← div_eq_mul_inv]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hz.2 (by norm_num))).trans (speed_lower_global ha hδ hy u))
  have H := dist_le_range_sum_dist P.point P.n
  rw [P.start,P.finish] at H
  have H' := (mul_le_mul_of_nonneg_left H hk.le)
  rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range] at H'
  have H'' := H'.trans (Finset.sum_le_sum (fun i _ => h₁ i))
  rw [one_div,mul_comm,← div_eq_mul_inv] at H''
  exact ((div_le_iff₀ (by dsimp [Y]; positivity)).1 (H''.trans hL)).trans_eq (by dsimp [Y]; ring)

/-- Closed balls stay bounded in the original coordinates and stay away
from the boundary at scale zero. -/
theorem coordinate_bounds {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    {p q : Domain} {R : ℝ} (hR : lengthDist a δ p q ≤ R) :
    dist (p : XE) q ≤ 4*Real.exp (Real.log (ycoord p)+(R+1))*(R+1) ∧
      Real.exp (Real.log (ycoord p)-(R+1)) ≤ ycoord q := by
  obtain ⟨P,hP⟩ := exists_shorter_path (hR.trans_lt (lt_add_one R))
  refine ⟨path_coordinate_bound ha hδ P hP.le,?_⟩
  have h := (abs_le.mp (log_change_pieces P)).1
  have hq : 0 < ycoord q := q.2
  calc
    _ ≤ Real.exp (Real.log (ycoord q)) := Real.exp_le_exp.mpr (by linarith only [h,hP])
    _ = _ := Real.exp_log hq

/-- The actual oscillatory length metric is proper and hence complete. -/
theorem lengthMetric_proper {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1) :
    @ProperSpace Domain (lengthMetric ha hδ).toPseudoMetricSpace := by
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  letI : Dist Domain := (lengthMetric ha hδ).toDist
  refine @ProperSpace.mk Domain (lengthMetric ha hδ).toPseudoMetricSpace ?_
  intro p R
  let B := 4*Real.exp (Real.log (ycoord p)+(R+1))*(R+1)
  let ε := Real.exp (Real.log (ycoord p)-(R+1))
  let C : Set XE := closedBall (p : XE) B ∩ {z | ε ≤ ycoord z}
  have hC : IsCompact C := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const ((continuous_apply 1).comp toCoordinates.continuous))
  have hC' : C ⊆ Set.range (Subtype.val : Domain → XE) := by
    intro w hw
    exact ⟨⟨w,(Real.exp_pos _).trans_le hw.2⟩,rfl⟩
  have hsub : @IsCompact Domain (lengthMetric ha hδ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      ((Subtype.val : Domain → XE) ⁻¹' C) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset hC']
    exact hC
  refine hsub.of_isClosed_subset isClosed_closedBall ?_
  intro q hq
  have hR : lengthDist a δ p q ≤ R := by
    rw [lengthDist_comm a δ]
    exact mem_closedBall.mp hq
  obtain ⟨H₁,H₂⟩ := coordinate_bounds ha hδ hR
  exact ⟨mem_closedBall.mpr (by rwa [dist_comm]),H₂⟩

theorem lengthMetric_complete {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1) :
    @CompleteSpace Domain (lengthMetric ha hδ).toUniformSpace := by
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := (lengthMetric ha hδ).toPseudoMetricSpace
  letI : UniformSpace Domain := (lengthMetric ha hδ).toUniformSpace
  letI : ProperSpace Domain := lengthMetric_proper ha hδ
  infer_instance

open private pathWindow speed window_length speed_cont from OscillatoryKleinFan

private def dropPieces {a δ : ℝ} {p q : XE} (P : PiecewiseCurve (U a δ) p q)
    (i : ℕ) (hi : i ≤ P.n) : PiecewiseCurve (U a δ) (P.point i) q := by
  refine ⟨P.n-i,fun j => P.point (i+j),by simp,?_,fun j => ?_⟩
  · change P.point (i+(P.n-i)) = q
    rw [Nat.add_comm,Nat.sub_add_cancel hi,P.finish]
  · have hj : i+j.val < P.n := by omega
    exact relabelCurve (P.piece ⟨_,hj⟩) rfl rfl

private theorem pieces_length_split {a δ : ℝ} {p q : XE}
    (P : PiecewiseCurve (U a δ) p q) (i : Fin P.n) :
    (takePieces P i i.isLt.le).length (met a δ)+(P.piece i).length (met a δ)+
      (dropPieces P (i.val+1) i.isLt).length (met a δ) = P.length (met a δ) := by
  classical
  let l (j : ℕ) := if hj : j < P.n then (P.piece ⟨j,hj⟩).length (met a δ) else 0
  have hl (j : Fin P.n) : l j = (P.piece j).length (met a δ) := dif_pos j.isLt
  have hp : (takePieces P i i.isLt.le).length (met a δ) = ∑ j ∈ Finset.range i.val, l j := by
    rw [← Fin.sum_univ_eq_sum_range l,PiecewiseCurve.length]
    exact Finset.sum_congr rfl fun j _ => (hl ⟨j,j.isLt.trans i.isLt⟩).symm
  have hd : (dropPieces P (i.val+1) i.isLt).length (met a δ) =
      ∑ j ∈ Finset.range (P.n-(i.val+1)), l (i.val+1+j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => l (i.val+1+j)),PiecewiseCurve.length]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (dropPieces P (i.val+1) i.isLt).piece j =
      relabelCurve (P.piece ⟨i.val+1+j.val,by have hj : j.val < P.n-(i.val+1) := j.isLt; omega⟩) rfl rfl from rfl,
      relabelCurve_length]
    exact (hl _).symm
  rw [hp,hd,← hl i,← Finset.sum_range_succ,← Finset.sum_range_add,
    Nat.add_sub_of_le i.isLt,PiecewiseCurve.length,← Fin.sum_univ_eq_sum_range l]
  exact Finset.sum_congr rfl fun j _ => hl j

private theorem exists_crossing_index (F : ℕ → ℝ) (r : ℝ) {n : ℕ}
    (hn : 0 < n) (h0 : F 0 ≤ r) (h1 : r ≤ F n) :
    ∃ i : Fin n, F i.val ≤ r ∧ r ≤ F (i.val+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : F n ≤ r
    · exact ⟨⟨n,Nat.lt_succ_self _⟩,h,h1⟩
    · have hpos : 0 < n := by
        by_contra! hle
        have hnzero : n = 0 := by omega
        exact h (hnzero ▸ h0)
      obtain ⟨i,hi⟩ := ih hpos (le_of_not_ge h)
      exact ⟨i.castSucc,hi⟩

private theorem curve_split_length {a δ : ℝ} {p q : XE} (P : ChartCurve (U a δ) p q)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ P.length (met a δ)) :
    ∃ t : I, (pathWindow P 0 t t.2.1).length (met a δ) = r ∧
      (pathWindow P t 1 t.2.2).length (met a δ) = P.length (met a δ)-r := by
  let F (t : ℝ) := ∫ u in (0 : ℝ)..t, speed P u
  have hI : IntervalIntegrable (speed P) volume 0 1 := (speed_cont P).intervalIntegrable_of_Icc zero_le_one
  have hc : ContinuousOn F J := by
    simpa only [uIcc_of_le zero_le_one] using
      (intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc)
  have hc0 : F 0 = 0 := by simp [F]
  have hc1 : F 1 = P.length (met a δ) := rfl
  have hm : r ∈ Icc (F 0) (F 1) := by rw [hc0,hc1]; exact ⟨hr,hr'⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc hm
  let v : I := ⟨t,ht⟩
  refine ⟨v,?_,?_⟩
  · rw [window_length]
    exact he
  · rw [window_length,← he,← hc1]
    have h₁ : IntervalIntegrable (speed P) volume 0 t := ((speed_cont P).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h₂ : IntervalIntegrable (speed P) volume t 1 := ((speed_cont P).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have H := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
    change (∫ u in t..(1:ℝ),speed P u) = (∫ u in (0:ℝ)..1,speed P u)-(∫ u in (0:ℝ)..t,speed P u)
    linarith only [H]

private theorem split_length {a δ : ℝ} {p q : Domain} (P : PiecewiseCurve (U a δ) p q)
    (hn : 0 < P.n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ P.length (met a δ)) :
    ∃ z : Domain, ∃ A : PiecewiseCurve (U a δ) p z, ∃ B : PiecewiseCurve (U a δ) z q,
      A.length (met a δ) = r ∧ B.length (met a δ) = P.length (met a δ)-r := by
  classical
  let l (j : ℕ) := if hj : j < P.n then (P.piece ⟨j,hj⟩).length (met a δ) else 0
  let F (j : ℕ) := ∑ k ∈ Finset.range j, l k
  have hl (j : Fin P.n) : l j = (P.piece j).length (met a δ) := dif_pos j.isLt
  have hf : F P.n = P.length (met a δ) := by
    rw [show F P.n = ∑ i ∈ Finset.range P.n, l i from rfl,
      ← Fin.sum_univ_eq_sum_range,PiecewiseCurve.length]
    exact Finset.sum_congr rfl fun j _ => hl j
  obtain ⟨i,hi0,hi1⟩ := exists_crossing_index F r hn (by simpa [F] using hr) (by rwa [hf])
  have hi : F (i.val+1) = F i+(P.piece i).length (met a δ) := by
    rw [show F (i.val+1) = ∑ j ∈ Finset.range (i.val+1), l j from rfl,Finset.sum_range_succ,hl i]
  have hp : (takePieces P i i.isLt.le).length (met a δ) = F i := by
    rw [show F i = ∑ j ∈ Finset.range i.val, l j from rfl,
      ← Fin.sum_univ_eq_sum_range,PiecewiseCurve.length]
    exact Finset.sum_congr rfl fun j _ => (hl ⟨j,j.isLt.trans i.isLt⟩).symm
  obtain ⟨t,ht0,ht1⟩ := curve_split_length (P.piece i)
    (sub_nonneg.mpr hi0) (by linarith only [hi1,hi])
  obtain ⟨A,hA⟩ := PiecewiseCurve.exists_one_piece (pathWindow (P.piece i) 0 t t.2.1) (met a δ)
  obtain ⟨B,hB⟩ := PiecewiseCurve.exists_one_piece (pathWindow (P.piece i) t 1 t.2.2) (met a δ)
  have hstart : (P.piece i).pos (0 : I) = P.point i := (P.piece i).start
  have hend : (P.piece i).pos (1 : I) = P.point (i.val+1) := (P.piece i).finish
  let A' : PiecewiseCurve (U a δ) (P.point i) ((P.piece i).pos t) :=
    { A with start := A.start.trans hstart }
  let B' : PiecewiseCurve (U a δ) ((P.piece i).pos t) (P.point (i.val+1)) :=
    { B with finish := B.finish.trans hend }
  have hA' : A'.length (met a δ) = r-F i := by
    change A.length _ = _
    exact hA.trans ht0
  have hB' : B'.length (met a δ) = (P.piece i).length (met a δ)-(r-F i) := by
    change B.length _ = _
    exact hB.trans ht1
  refine ⟨⟨(P.piece i).pos t,(P.piece i).mem t.2⟩,
    appendPieces (takePieces P i i.isLt.le) A',
    appendPieces B' (dropPieces P (i.val+1) i.isLt), ?_,?_⟩
  · rw [appendPieces_length,hp,hA']
    ring
  · rw [appendPieces_length,hB']
    linarith only [pieces_length_split P i,hp]

private theorem division_of_approximate {M : Type*} [MetricSpace M] [ProperSpace M]
    (p q : M) (t : I)
    (happrox : ∀ ε > (0 : ℝ), ∃ z : M, dist p z ≤ (t:ℝ)*(dist p q+ε) ∧
      dist z q ≤ (1-(t:ℝ))*(dist p q+ε)) :
    ∃ z : M, dist p z = (t:ℝ)*dist p q ∧ dist z q = (1-(t:ℝ))*dist p q := by
  let d := dist p q
  let B := closedBall p (d+1)
  let F (z : M) := max (dist p z-(t:ℝ)*d) (dist z q-(1-(t:ℝ))*d)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hmem : p ∈ B := mem_closedBall.mpr (by rw [dist_self]; positivity)
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨z,hz,hmin⟩ := hB.exists_isMinOn ⟨p,hmem⟩ hF.continuousOn
  have hFz : F z ≤ 0 := by
    by_contra! hf
    let ε := min 1 (F z/2)
    have hε : 0 < ε := lt_min zero_lt_one (by linarith)
    obtain ⟨w,hw₁,hw₂⟩ := happrox ε hε
    have hwb : w ∈ B := by
      apply mem_closedBall.mpr
      rw [dist_comm]
      exact (hw₁.trans (mul_le_of_le_one_left (by positivity) t.2.2)).trans
        (add_le_add_left (min_le_left _ _) _)
    have hFw : F w ≤ ε := by
      apply max_le
      · have H := mul_le_of_le_one_left hε.le t.2.2
        linarith only [hw₁,H]
      · have H := mul_le_of_le_one_left hε.le (show 1-(t:ℝ) ≤ 1 by linarith only [t.2.1])
        linarith only [hw₂,H]
    have H : F z ≤ F w := hmin hwb
    have he : ε ≤ F z/2 := min_le_right _ _
    linarith only [H,hFw,he,hf]
  have h₁ := (max_le_iff.mp hFz).1
  have h₂ := (max_le_iff.mp hFz).2
  have htri := dist_triangle p z q
  change dist p q ≤ dist p z+dist z q at htri
  change dist p z-(t:ℝ)*d ≤ 0 at h₁
  change dist z q-(1-(t:ℝ))*d ≤ 0 at h₂
  exact ⟨z,by linarith only [h₁,h₂,htri,show d = dist p q from rfl],
    by linarith only [h₁,h₂,htri,show d = dist p q from rfl]⟩

/-- Every pair admits an exact metric division point at each fraction.
The minimizing limit uses properness of the path metric. -/
theorem exists_division_point {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    (p q : Domain) (t : I) :
    ∃ z : Domain, lengthDist a δ p z = (t:ℝ)*lengthDist a δ p q ∧
      lengthDist a δ z q = (1-(t:ℝ))*lengthDist a δ p q := by
  by_cases hpq : p = q
  · subst q
    exact ⟨p,by simp [lengthDist_self],by simp [lengthDist_self]⟩
  apply @division_of_approximate Domain (lengthMetric ha hδ) (lengthMetric_proper ha hδ) p q t
  intro ε hε
  obtain ⟨P,hP⟩ := exists_shorter_path (lt_add_of_pos_right (lengthDist a δ p q) hε)
  have hn : 0 < P.n := by
    by_contra! h
    have hzero : P.n = 0 := by omega
    exact hpq (Subtype.ext (P.start.symm.trans (hzero ▸ P.finish)))
  let L := P.length (met a δ)
  have hL : 0 ≤ L := length_nonneg P _
  obtain ⟨w,A',B',ha',hb'⟩ := split_length P hn
    (show 0 ≤ (t:ℝ)*L from mul_nonneg t.2.1 hL)
    (mul_le_of_le_one_left hL t.2.2)
  refine ⟨w,?_,?_⟩
  · exact (le_pieceLength A').trans (ha'.trans_le (mul_le_mul_of_nonneg_left hP.le t.2.1))
  · have H := (le_pieceLength B').trans_eq (hb'.trans (show L-(t:ℝ)*L = (1-(t:ℝ))*L by ring))
    exact H.trans (mul_le_mul_of_nonneg_left hP.le (sub_nonneg.mpr t.2.2))

/-- The coordinate half-space is contractible in the length-metric topology. -/
theorem halfSpace_contractible : ContractibleSpace Domain := by
  let l := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp
    toCoordinates.toContinuousLinearMap
  have hc : Convex ℝ {x : XE | 0 < ycoord x} := convex_halfSpace_gt l.toLinearMap.isLinear 0
  exact hc.contractibleSpace ⟨OscillatoryChordHeight.center.1,OscillatoryChordHeight.center.2⟩

/-- Properness and exact division points give a constant-speed segment.
A maximal distance-preserving graph is closed and can be extended across
each gap of its time projection. -/
private theorem metric_segment_of_division {M : Type*} [MetricSpace M] [ProperSpace M]
    (p q : M) (hdiv : ∀ x y : M, ∀ t : I,
      ∃ z, dist x z = (t:ℝ)*dist x y ∧ dist z y = (1-(t:ℝ))*dist x y) :
    ∃ γ : I → M, γ 0 = p ∧ γ 1 = q ∧
      ∀ s t : I, dist (γ s) (γ t) = |(s:ℝ)-t| * dist p q := by
  classical
  let d := dist p q
  let G₀ : Set (ℝ × M) := {(0,p),(1,q)}
  let S : Set (Set (ℝ × M)) := {G | G₀ ⊆ G ∧ (∀ x ∈ G, x.1 ∈ J) ∧
    ∀ x ∈ G, ∀ y ∈ G, dist x.2 y.2 = |x.1-y.1| * d}
  have hG₀ : G₀ ∈ S := by
    refine ⟨Subset.rfl,?_,?_⟩
    · intro x hx
      simp only [G₀,mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num [J]
    · intro x hx y hy
      simp only [G₀,mem_insert_iff,mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [d,dist_comm p q]
  have hChains (c : Set (Set (ℝ × M))) (hcs : c ⊆ S) (hc : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    obtain ⟨b,hb⟩ := hne
    refine ⟨⋃₀ c, ⟨(hcs hb).1.trans (subset_sUnion_of_mem hb),?_,?_⟩,
      fun z hz => subset_sUnion_of_mem hz⟩
    · rintro x ⟨g,hg,hx⟩
      exact (hcs hg).2.1 x hx
    · rintro x ⟨g,hg,hx⟩ y ⟨k,hk,hy⟩
      rcases hc.total hg hk with H | H
      · exact (hcs hk).2.2 x (H hx) y hy
      · exact (hcs hg).2.2 x hx y (H hy)
  obtain ⟨G,hG₀G,hG⟩ := zorn_subset_nonempty S hChains G₀ hG₀
  have he₀ : (0,p) ∈ G := hG₀G (by simp [G₀])
  have he₁ : (1,q) ∈ G := hG₀G (by simp [G₀])
  have hpair := hG.prop.2.2
  have hclose : closure G ∈ S := by
    refine ⟨hG₀G.trans subset_closure,?_,?_⟩
    · intro x hx
      exact (closure_minimal hG.prop.2.1 (isClosed_Icc.preimage continuous_fst)) hx
    · intro x hx y hy
      let F : Set ((ℝ × M) × (ℝ × M)) :=
        {w | dist w.1.2 w.2.2 = |w.1.1-w.2.1| * d}
      have hF : IsClosed F := by
        apply isClosed_eq <;> fun_prop
      have hGF : G ×ˢ G ⊆ F := fun w hw => hpair w.1 hw.1 w.2 hw.2
      have h := closure_minimal hGF hF
      rw [closure_prod_eq] at h
      exact h (show (x,y) ∈ closure G ×ˢ closure G from ⟨hx,hy⟩)
  have hEq : G = closure G := hG.eq_of_subset hclose subset_closure
  have hGc : IsClosed G := by rw [hEq]; exact isClosed_closure
  have hGbound : G ⊆ J ×ˢ closedBall p d := by
    intro x hx
    have ht := hG.prop.2.1 x hx
    have h := hpair x hx (0,p) he₀
    change dist x.2 p = |x.1-0| * d at h
    rw [sub_zero,abs_of_nonneg ht.1] at h
    exact ⟨ht,mem_closedBall.mpr (h.trans_le (mul_le_of_le_one_left dist_nonneg ht.2))⟩
  have hcompact : IsCompact G := (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset hGc hGbound
  let A := Prod.fst '' G
  have hA := hcompact.image continuous_fst
  have ha₀ : (0 : ℝ) ∈ A := ⟨_,he₀,rfl⟩
  have ha₁ : (1 : ℝ) ∈ A := ⟨_,he₁,rfl⟩
  have hAll (t : I) : ∃ z : M, ((t:ℝ),z) ∈ G := by
    by_cases ht : (t:ℝ) ∈ A
    · obtain ⟨⟨r,z⟩,hz,hr⟩ := ht
      exact ⟨z,hr ▸ hz⟩
    · obtain ⟨l,hl,hmax⟩ := (hA.inter_right isClosed_Iic).exists_isGreatest
        ⟨0,ha₀,t.2.1⟩
      obtain ⟨r,hr,hmin⟩ := (hA.inter_right isClosed_Ici).exists_isLeast
        ⟨1,ha₁,t.2.2⟩
      have hlt : l < t := lt_of_le_of_ne hl.2 (fun h => ht (h ▸ hl.1))
      have htr : (t:ℝ) < r := lt_of_le_of_ne hr.2 (fun h => ht (h.symm ▸ hr.1))
      obtain ⟨⟨lx,x⟩,hx,he⟩ := hl.1
      obtain ⟨⟨ry,y⟩,hy,he'⟩ := hr.1
      change lx = l at he
      change ry = r at he'
      have hx' : (l,x) ∈ G := he ▸ hx
      have hy' : (r,y) ∈ G := he' ▸ hy
      have hSpan := sub_pos.mpr (hlt.trans htr)
      let u : I := ⟨((t:ℝ)-l)/(r-l),
        div_nonneg (sub_nonneg.mpr hlt.le) hSpan.le,
        (div_le_one hSpan).mpr (sub_le_sub_right htr.le _)⟩
      obtain ⟨z,hxz,hzy⟩ := hdiv x y u
      have hxy := hpair (l,x) hx' (r,y) hy'
      change dist x y = |l-r| * d at hxy
      rw [abs_of_neg (sub_neg.mpr (hlt.trans htr))] at hxy
      have hzl : dist z x = ((t:ℝ)-l)*d := by
        rw [dist_comm,hxz,hxy]
        change (((t:ℝ)-l)/(r-l))*(-(l-r)*d) = _
        field_simp [hSpan.ne']
        ring
      have hzr : dist z y = (r-(t:ℝ))*d := by
        rw [hzy,hxy]
        change (1-((t:ℝ)-l)/(r-l))*(-(l-r)*d) = _
        field_simp [hSpan.ne']
        ring
      have hins (w : ℝ × M) (hw : w ∈ G) : dist z w.2 = |(t:ℝ)-w.1| * d := by
        rcases le_total w.1 t with hlw | hrw
        · have hs : w.1 ≤ l := hmax ⟨⟨w,hw,rfl⟩,hlw⟩
          have Hl := hpair (l,x) hx' w hw
          have Hr := hpair (r,y) hy' w hw
          change dist x w.2 = |l-w.1| * d at Hl
          change dist y w.2 = |r-w.1| * d at Hr
          rw [abs_of_nonneg (sub_nonneg.mpr hs)] at Hl
          rw [abs_of_nonneg (sub_nonneg.mpr (hs.trans (hlt.trans htr).le))] at Hr
          rw [abs_of_nonneg (sub_nonneg.mpr hlw)]
          have H₁ := dist_triangle z x w.2
          have H₂ := dist_triangle y z w.2
          rw [dist_comm y z] at H₂
          linarith only [Hl,Hr,H₁,H₂,hzl,hzr]
        · have hs : r ≤ w.1 := hmin ⟨⟨w,hw,rfl⟩,hrw⟩
          have Hl := hpair (l,x) hx' w hw
          have Hr := hpair (r,y) hy' w hw
          change dist x w.2 = |l-w.1| * d at Hl
          change dist y w.2 = |r-w.1| * d at Hr
          rw [abs_of_nonpos (sub_nonpos.mpr ((hlt.trans htr).le.trans hs))] at Hl
          rw [abs_of_nonpos (sub_nonpos.mpr hs)] at Hr
          rw [abs_of_nonpos (sub_nonpos.mpr hrw)]
          have H₁ := dist_triangle z y w.2
          have H₂ := dist_triangle x z w.2
          rw [dist_comm x z] at H₂
          linarith only [Hl,Hr,H₁,H₂,hzl,hzr]
      let G' := insert ((t:ℝ),z) G
      have hG' : G' ∈ S := by
        refine ⟨hG₀G.trans (subset_insert ..),?_,?_⟩
        · intro w hw
          rcases mem_insert_iff.mp hw with rfl | hw
          · exact t.2
          · exact hG.prop.2.1 w hw
        · intro w hw v hv
          rcases mem_insert_iff.mp hw with rfl | hw <;> rcases mem_insert_iff.mp hv with rfl | hv
          · simp
          · exact hins v hv
          · rw [dist_comm,abs_sub_comm]
            exact hins w hw
          · exact hpair w hw v hv
      have hfinal : G = G' := hG.eq_of_subset hG' (subset_insert ..)
      exact ⟨z,hfinal.symm ▸ mem_insert _ _⟩
  choose γ hg using hAll
  refine ⟨γ,?_,?_,fun s t => hpair _ (hg s) _ (hg t)⟩
  · apply dist_eq_zero.mp
    simpa using hpair _ (hg 0) _ he₀
  · apply dist_eq_zero.mp
    simpa using hpair _ (hg 1) _ he₁

/-- Each pair of points is joined by a constant-speed metric segment for
the actual piecewise smooth length distance. -/
theorem exists_metric_segment {a δ : ℝ} (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    (p q : Domain) :
    ∃ γ : I → Domain, γ 0 = p ∧ γ 1 = q ∧
      ∀ s t : I, lengthDist a δ (γ s) (γ t) = |(s:ℝ)-t| * lengthDist a δ p q :=
  @metric_segment_of_division Domain (lengthMetric ha hδ) (lengthMetric_proper ha hδ)
    p q (exists_division_point ha hδ)

open InterpolationTreeClipping

/-- On the constructed metric the CAT(0) vertex inequality at metric
division points supplies the interpolation laws and the endpoint speeds
used in the depth witness. -/
theorem exists_interpolation_of_vertex_comparison {a δ : ℝ}
    (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    (hcat : ∀ p x y z : Domain, ∀ t : I,
      lengthDist a δ x z = (t:ℝ)*lengthDist a δ x y →
      lengthDist a δ z y = (1-(t:ℝ))*lengthDist a δ x y →
      lengthDist a δ z p ^ 2 ≤ euclideanModelSq (lengthDist a δ x p)
        (lengthDist a δ y p) (lengthDist a δ x y) t) :
    letI : MetricSpace Domain := lengthMetric ha hδ
    ∃ g : Interpolation Domain, EndpointSpeed g ∧ CatZeroVertexComparison g := by
  classical
  letI : MetricSpace Domain := lengthMetric ha hδ
  letI : PseudoMetricSpace Domain := MetricSpace.toPseudoMetricSpace
  letI : Dist Domain := PseudoMetricSpace.toDist
  choose γ hleft hright hspeed using exists_metric_segment ha hδ
  let point (x y : Domain) (t : ℝ) : Domain :=
    if ht : t ∈ J then γ x y ⟨t,ht⟩ else x
  have hp (x y : Domain) (t : I) : point x y t = γ x y t := dif_pos t.2
  have hl (x y : Domain) : point x y 0 = x := (hp x y 0).trans (hleft x y)
  have hr (x y : Domain) : point x y 1 = y := (hp x y 1).trans (hright x y)
  have hs (x y : Domain) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
      dist (point x y s) (point x y t) = |s-t| * dist x y := by
    rw [hp x y ⟨s,hs⟩,hp x y ⟨t,ht⟩]
    exact hspeed x y ⟨s,hs⟩ ⟨t,ht⟩
  have h₀ (x y : Domain) (t : I) : dist (point x y t) x = (t:ℝ)*dist x y := by
    have H := hs x y t.2 (left_mem_Icc.mpr zero_le_one)
    rw [hl,sub_zero,abs_of_nonneg t.2.1] at H
    exact H
  have h₁ (x y : Domain) (t : I) : dist (point x y t) y = (1-(t:ℝ))*dist x y := by
    have H := hs x y t.2 (right_mem_Icc.mpr zero_le_one)
    rw [hr,abs_of_nonpos (sub_nonpos.mpr t.2.2),neg_sub] at H
    exact H
  have hcmp (x y p : Domain) (t : I) :
      dist (point x y t) p ^ 2 ≤ euclideanModelSq (dist x p) (dist y p) (dist x y) t :=
    hcat p x y (point x y t) t ((dist_comm _ _).trans (h₀ x y t)) (h₁ x y t)
  exact ⟨Interpolation.ofCatZero point hl hr hs (fun x y p t ht => hcmp x y p ⟨t,ht⟩),
    fun x y t => ⟨h₀ x y t,h₁ x y t⟩,fun p x y t => hcmp x y p t⟩

end
end KKM.OscillatoryHadamard
