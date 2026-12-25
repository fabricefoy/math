import OscillatoryGlobalFlow
import InterpolationTreeEntropy

/-! The sharp depth witness in the actual oscillatory length metric. -/

open Metric Set

namespace KKM.OscillatoryDepthLowerBound

open OscillatoryHadamard OscillatoryCollarSplit AmbientChartDistance
open InterpolationTreeClipping HullStageDescent
open OscillatoryKleinFan (Domain)

/-- One choice of constants gives the sharp depth lower bound in the
rescaled oscillatory half-space for every admissible (K,D,m). -/
theorem sharp_depth_lower_bound_oscillatory :
    ∃ (a ρ θ c : ℝ) (ha : a ∈ Icc 0 1), 0 < a ∧ 0 < ρ ∧ 0 < θ ∧ 0 < c ∧
      ∀ (K D : ℝ) (hK : 0 < K), 0 < D → K*D^2 ≤ 1 → ∀ m : ℕ,
        let s := Real.sqrt (2/K)
        let hs : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
        let δ := θ*(ρ*D/s)/Real.sqrt ((m : ℝ)+1)
        ∃ hδ : δ ∈ Icc 0 1,
          SectionalPinching s a δ K hs ∧
          ∃ g : @Interpolation Domain (lengthMetric ha hδ),
            let d := @depthRescaledMetric Domain (lengthMetric ha hδ) s hs
            letI : MetricSpace Domain := d
            letI : PseudoMetricSpace Domain := d.toPseudoMetricSpace
            letI : Dist Domain := d.toDist
            letI : TopologicalSpace Domain := d.toUniformSpace.toTopologicalSpace
            let g' := @depthRescaledInterpolation Domain (lengthMetric ha hδ) g s hs
            (∀ p q : Domain, dist p q =
              piecewiseLengthDistance (scaledPairing s a δ) (lengthConnection a δ).domain p q) ∧
            ∃ S : Set Domain, S.ncard = 3 ∧ diam S ≤ D ∧
              ∃ N : ℕ, ∃ z ∈ stage g'.interp S N,
                c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤ infDist z (stage g'.interp S m) ∧
                c*K*D^3/Real.sqrt ((m : ℝ)+1) ≤
                  hausdorffDist (stage g'.interp S m) (closure (hull g'.interp S)) := by
  obtain ⟨A,hA,hcomparison⟩ := oscillatory_global_comparisons
  obtain ⟨a,ρ,θ,c,ha,hab,hρ,hθ,hc,hbound⟩ := sharp_depth_lower_bound_below A hA
  have ha' : a ∈ Icc 0 1 := ⟨ha.le,hab.trans (min_le_right _ _)⟩
  refine ⟨a,ρ,θ,c,ha',ha,hρ,hθ,hc,?_⟩
  intro K D hK hD hKD m
  obtain ⟨hδ,hpin,H⟩ := hbound K D hK hD hKD m
  let δ := θ*(ρ*D/Real.sqrt (2/K))/Real.sqrt ((m : ℝ)+1)
  have hδ' : δ ∈ Icc 0 1 := ⟨hδ.1.le,hδ.2⟩
  letI : MetricSpace Domain := lengthMetric ha' hδ'
  obtain ⟨g,hchord,hspeed,hcat,_,hsq⟩ :=
    hcomparison a δ ha' hδ' (hab.trans (min_le_left _ _)) hδ.1
  refine ⟨hδ',hpin,g,?_⟩
  have hreal := @H Domain (lengthMetric ha' hδ') (Equiv.refl Domain) g 2 hsq hspeed hcat
    (hasLengthDistance ha' hδ') hchord
  simpa only [Equiv.refl_apply] using hreal

/-- In the actual oscillatory metric a finite-stage point stays separated
from every expanded expression with at most the given number of leaves. -/
theorem sharp_leaf_lower_bound_oscillatory :
    ∃ c > (0 : ℝ), ∀ (K D : ℝ) (hK : 0 < K), 0 < D → K*D^2 ≤ 1 →
      ∀ n : ℕ, 0 < n →
      let s := Real.sqrt (2/K)
      let hs : 0 < s := Real.sqrt_pos.2 (div_pos (by norm_num) hK)
      ∃ (a δ : ℝ) (ha : a ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1),
        0 < a ∧ 0 < δ ∧ SectionalPinching s a δ K hs ∧
        ∃ g : @Interpolation Domain (lengthMetric ha hδ),
          let d := @depthRescaledMetric Domain (lengthMetric ha hδ) s hs
          letI : MetricSpace Domain := d
          letI : PseudoMetricSpace Domain := d.toPseudoMetricSpace
          letI : Dist Domain := d.toDist
          letI : TopologicalSpace Domain := d.toUniformSpace.toTopologicalSpace
          let G := @depthRescaledInterpolation Domain (lengthMetric ha hδ) g s hs
          (∀ p q : Domain, dist p q =
            piecewiseLengthDistance (scaledPairing s a δ) (lengthConnection a δ).domain p q) ∧
          ∃ S : Set Domain, S.ncard = 3 ∧ diam S ≤ D ∧
            ∃ N : ℕ, ∃ z ∈ stage G.interp S N,
              ∀ T : InterpolationTreeClipping.Tree Domain, T.LeavesIn S → T.leafCount ≤ n →
                c*K*D^3/Real.sqrt (1+Real.log n) ≤ dist z (T.value G) := by
  obtain ⟨A,hA,hcomparison⟩ := oscillatory_global_comparisons
  obtain ⟨a,ρ,θ,c,ha,hab,_,_,hc,hbound⟩ := sharp_depth_lower_bound_below_with_tree_bounds A hA
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le,hab.trans (min_le_right _ _)⟩
  refine ⟨c/2,by positivity,?_⟩
  intro K D hK hD hKD n hn
  let b := Real.log (n : ℝ)
  have hb : 0 ≤ b := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr hn))
  let m := ⌈2*b⌉₊+1
  have hm : 0 < m := Nat.succ_pos _
  have hmlo : 2*b ≤ (m : ℝ) := by
    have H := Nat.le_ceil (2*b)
    dsimp only [m]
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [H]
  have hmhi : (m : ℝ)+1 ≤ 4*(1+b) := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 2*b by positivity)
    dsimp only [m]
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [H,hb]
  have hsqrt : Real.sqrt ((m : ℝ)+1) ≤ 2*Real.sqrt (1+b) := by
    have H := Real.sqrt_le_sqrt hmhi
    simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] using H
  obtain ⟨hδ,hpin,hresult⟩ := hbound K D hK hD hKD m
  let δ := θ*(ρ*D/Real.sqrt (2/K))/Real.sqrt ((m : ℝ)+1)
  have hδ' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le,hδ.2⟩
  letI : MetricSpace Domain := lengthMetric ha' hδ'
  obtain ⟨g,hchord,hspeed,hcat,_,hsq⟩ :=
    hcomparison a δ ha' hδ' (hab.trans (min_le_left _ _)) hδ.1
  obtain ⟨hlen,S,hcard,hdiam,N,z,hz,_,_,htree⟩ :=
    @hresult Domain (lengthMetric ha' hδ') (Equiv.refl Domain) g 2 hsq hspeed hcat
      (hasLengthDistance ha' hδ') hchord
  refine ⟨a,δ,ha',hδ',ha,hδ.1,hpin,g,hlen,S,hcard,hdiam,N,z,hz,?_⟩
  intro T hT hcount
  have hlog : Real.log T.leafCount ≤ b :=
    Real.log_le_log (by exact_mod_cast T.leafCount_pos) (by exact_mod_cast hcount)
  have hvar : T.splitVariance ≤ (m : ℝ)/4 := by
    linarith only [T.splitVariance_le_log_leafCount,hlog,hmlo]
  apply le_trans _ (htree T hm hT hvar)
  have hnum : 0 ≤ c*K*D^3 := by positivity
  calc
    _ = c*K*D^3/(2*Real.sqrt (1+b)) := by
      change (c/2)*K*D^3/Real.sqrt (1+b) = _
      ring
    _ ≤ _ := div_le_div_of_nonneg_left hnum (Real.sqrt_pos.2 (by positivity)) hsqrt

end KKM.OscillatoryDepthLowerBound
