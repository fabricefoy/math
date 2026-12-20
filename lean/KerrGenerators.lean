import KerrUniformChord
import CoordinateWeylJoin

/-! The cyclic generator plane at the Euclidean Kerr test point. -/

open Filter Set
open scoped Matrix BigOperators Topology

namespace KKM.Kerr

open Certificate CoordinateMetricJet ShortGeodesicChart ParallelJacobi CoordinateWeylJoin

/-- The unnormalized base and the three Jacobi eigenvectors in Carter coordinates. -/
def baseC : X := ![0, 1, -1, 0]
def plusC : X := ![1, 0, 0, -1]
def minusC : X := ![1, 0, 0, 1]
def middleC : X := ![0, 1, 1, 0]

def apexC (η : ℝ) : X := plusC + η • minusC + η • middleC

def transverseC (η : ℝ) : X := minusC - η • plusC

theorem base_coords : baseC 0 = 0 ∧ baseC 1 = 1 ∧ baseC 2 = -1 ∧ baseC 3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem plus_coords : plusC 0 = 1 ∧ plusC 1 = 0 ∧ plusC 2 = 0 ∧ plusC 3 = -1 :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem minus_coords : minusC 0 = 1 ∧ minusC 1 = 0 ∧ minusC 2 = 0 ∧ minusC 3 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem middle_coords : middleC 0 = 0 ∧ middleC 1 = 1 ∧ middleC 2 = 1 ∧ middleC 3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem dot_base (v : X) : dotProduct v baseC = v 1 - v 2 := by
  simp only [dotProduct, Fin.sum_univ_four, base_coords.1, base_coords.2.1, base_coords.2.2.1,
    base_coords.2.2.2]
  ring

theorem dot_plus (v : X) : dotProduct v plusC = v 0 - v 3 := by
  simp only [dotProduct, Fin.sum_univ_four, plus_coords.1, plus_coords.2.1, plus_coords.2.2.1,
    plus_coords.2.2.2]
  ring

private theorem dot_minus (v : X) : dotProduct v minusC = v 0 + v 3 := by
  simp only [dotProduct, Fin.sum_univ_four, minus_coords.1, minus_coords.2.1, minus_coords.2.2.1,
    minus_coords.2.2.2]
  ring

private theorem dot_middle (v : X) : dotProduct v middleC = v 1 + v 2 := by
  simp only [dotProduct, Fin.sum_univ_four, middle_coords.1, middle_coords.2.1, middle_coords.2.2.1,
    middle_coords.2.2.2]
  ring

private theorem J_base_pos : standardJ true *ᵥ baseC = plusC := by
  rw [standardJ_branch]
  change KerrBranch.J 1 baseC = plusC
  have h₀ : KerrBranch.J 1 baseC 0 = plusC 0 := by rw [KerrBranch.J_0, base_coords.2.1, plus_coords.1]
  have h₁ : KerrBranch.J 1 baseC 1 = plusC 1 := by rw [KerrBranch.J_1, base_coords.1, plus_coords.2.1, neg_zero]
  have h₂ : KerrBranch.J 1 baseC 2 = plusC 2 := by rw [KerrBranch.J_2, base_coords.2.2.2, plus_coords.2.2.1, mul_zero]
  have h₃ : KerrBranch.J 1 baseC 3 = plusC 3 := by rw [KerrBranch.J_3, base_coords.2.2.1, plus_coords.2.2.2, one_mul]
  funext i
  fin_cases i <;> assumption

private theorem J_base_neg : standardJ false *ᵥ baseC = minusC := by
  rw [standardJ_branch]
  change KerrBranch.J (-1) baseC = minusC
  have h₀ : KerrBranch.J (-1) baseC 0 = minusC 0 := by rw [KerrBranch.J_0, base_coords.2.1, minus_coords.1]
  have h₁ : KerrBranch.J (-1) baseC 1 = minusC 1 := by rw [KerrBranch.J_1, base_coords.1, minus_coords.2.1, neg_zero]
  have h₂ : KerrBranch.J (-1) baseC 2 = minusC 2 := by rw [KerrBranch.J_2, base_coords.2.2.2, minus_coords.2.2.1, mul_zero]
  have h₃ : KerrBranch.J (-1) baseC 3 = minusC 3 := by rw [KerrBranch.J_3, base_coords.2.2.1, minus_coords.2.2.2]; ring
  funext i
  fin_cases i <;> assumption

noncomputable def generatorFrame (v : X) : X := carter testPoint *ᵥ v

/-- The base and tilted apex velocities in the actual Kerr coordinates. -/
noncomputable def generatorBase : X := generatorFrame baseC
noncomputable def generatorApex (η : ℝ) : X := generatorFrame (apexC η)

private noncomputable def Jbase : X →L[ℝ] X :=
  curvatureOperator (metricChristoffel metric) testPoint generatorBase

private noncomputable def lambdaP := 2 * alpha true testPoint - alpha false testPoint
private noncomputable def lambdaM := 2 * alpha false testPoint - alpha true testPoint
private noncomputable def lambdaB := -(alpha true testPoint + alpha false testPoint)

private theorem alpha_values :
    alpha true testPoint = 64 / 3375 ∧ alpha false testPoint = 64 / 4913 := by
  norm_num [alpha, alphaExpr, Expr.eval_inv, Expr.eval_mul, test_z_plus, test_z_minus]

private theorem distinct_eigenvalues :
    lambdaP ≠ lambdaM ∧ lambdaP ≠ lambdaB ∧ lambdaM ≠ lambdaB := by
  simp only [lambdaP, lambdaM, lambdaB, alpha_values.1, alpha_values.2]
  norm_num

private theorem carter_base_pairing (v n : X) :
    metricPairing metric testPoint (generatorFrame n) (Jbase (generatorFrame v)) =
      lambdaB * (dotProduct v n - dotProduct v baseC * dotProduct baseC n / 2) +
        (3 / 2 : ℝ) *
          (alpha true testPoint * dotProduct v plusC * dotProduct n plusC +
           alpha false testPoint * dotProduct v minusC * dotProduct n minusC) := by
  rw [Jbase, curvatureOperator_apply]
  change metricPairing metric testPoint (carter testPoint *ᵥ n)
    (CovariantJacobi.curvature (metricChristoffel metric) testPoint (carter testPoint *ᵥ baseC)
      (carter testPoint *ᵥ v)) = _
  rw [local_chord_curvature_full test_domain]
  simp only [pair_metric, carter_pairing test_exterior, carter_omega test_domain, J_base_pos, J_base_neg]
  rw [dot_base baseC, base_coords.2.1, base_coords.2.2.1]
  unfold lambdaB
  ring

private theorem eigen_from_pairing (v : X) (c : ℝ)
    (h : ∀ n, metricPairing metric testPoint (generatorFrame n) (Jbase (generatorFrame v)) =
      c * dotProduct n v) : Jbase (generatorFrame v) = c • generatorFrame v := by
  let w := Jbase (generatorFrame v) - c • generatorFrame v
  have hw : generatorFrame (carterComponents testPoint w) = w := carter_components_map test_exterior w
  have hzero : metricPairing metric testPoint w w = 0 := by
    let n := carterComponents testPoint w
    have hp := h n
    have hN : generatorFrame n = w := hw
    change metricPairing metric testPoint w (Jbase (generatorFrame v) - c • generatorFrame v) = 0
    rw [map_sub, map_smul, smul_eq_mul, ← hN, hp]
    have hpair := carter_pairing test_exterior n v
    change metricPairing metric testPoint (generatorFrame n) (generatorFrame v) = dotProduct n v at hpair
    rw [hpair, sub_self]
  by_contra he
  exact (metricPairing_positive (metric_posDef test_exterior) (sub_ne_zero.mpr he)).ne' hzero

theorem kerr_generator_eigenvectors :
    Jbase (generatorFrame plusC) = lambdaP • generatorFrame plusC ∧
      Jbase (generatorFrame minusC) = lambdaM • generatorFrame minusC ∧
      Jbase (generatorFrame middleC) = lambdaB • generatorFrame middleC := by
  refine ⟨eigen_from_pairing _ _ ?_, eigen_from_pairing _ _ ?_, eigen_from_pairing _ _ ?_⟩
  all_goals
    intro n
    rw [carter_base_pairing]
    simp only [dotProduct_comm _ n, dot_base, dot_plus, dot_minus, dot_middle,
      base_coords.1, base_coords.2.1, base_coords.2.2.1, base_coords.2.2.2,
      plus_coords.1, plus_coords.2.1, plus_coords.2.2.1, plus_coords.2.2.2,
      minus_coords.1, minus_coords.2.1, minus_coords.2.2.1, minus_coords.2.2.2,
      middle_coords.1, middle_coords.2.1, middle_coords.2.2.1, middle_coords.2.2.2]
    simp only [lambdaP, lambdaM, lambdaB]
    ring

private theorem F_add (v w : X) : generatorFrame (v + w) = generatorFrame v + generatorFrame w :=
  Matrix.mulVec_add _ _ _

private theorem F_smul (a : ℝ) (v : X) : generatorFrame (a • v) = a • generatorFrame v :=
  Matrix.mulVec_smul _ _ _

set_option maxHeartbeats 600000 in
private theorem all_in_span (S : Submodule ℝ X) (h0 : generatorFrame baseC ∈ S)
    (h1 : generatorFrame plusC ∈ S) (h2 : generatorFrame minusC ∈ S) (h3 : generatorFrame middleC ∈ S) : S = ⊤ := by
  apply top_unique
  intro y _
  let z := carterComponents testPoint y
  have hz : z = ((z 1 - z 2) / 2) • baseC + ((z 0 - z 3) / 2) • plusC +
      ((z 0 + z 3) / 2) • minusC + ((z 1 + z 2) / 2) • middleC := by
    funext i
    fin_cases i
    · change z 0 = ((z 1 - z 2) / 2) * 0 + ((z 0 - z 3) / 2) * 1 +
        ((z 0 + z 3) / 2) * 1 + ((z 1 + z 2) / 2) * 0
      ring
    · change z 1 = ((z 1 - z 2) / 2) * 1 + ((z 0 - z 3) / 2) * 0 +
        ((z 0 + z 3) / 2) * 0 + ((z 1 + z 2) / 2) * 1
      ring
    · change z 2 = ((z 1 - z 2) / 2) * (-1) + ((z 0 - z 3) / 2) * 0 +
        ((z 0 + z 3) / 2) * 0 + ((z 1 + z 2) / 2) * 1
      ring
    · change z 3 = ((z 1 - z 2) / 2) * 0 + ((z 0 - z 3) / 2) * (-1) +
        ((z 0 + z 3) / 2) * 1 + ((z 1 + z 2) / 2) * 0
      ring
  have hfz : y = generatorFrame (((z 1 - z 2) / 2) • baseC + ((z 0 - z 3) / 2) • plusC +
      ((z 0 + z 3) / 2) • minusC + ((z 1 + z 2) / 2) • middleC) :=
    (show generatorFrame z = y from carter_components_map test_exterior y).symm.trans (congrArg generatorFrame hz)
  rw [hfz]
  simp only [F_add, F_smul]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1))
    (S.smul_mem _ h2)) (S.smul_mem _ h3)

private theorem isolate_eigenvector (A : X →L[ℝ] X) (S : Submodule ℝ X)
    (hA : MapsTo A S S) {v w z : X} {a b c x y d : ℝ}
    (hv : A v = a • v) (hw : A w = b • w) (hz : A z = c • z)
    (hab : a ≠ b) (hac : a ≠ c) (hx : x ≠ 0)
    (hs : x • v + y • w + d • z ∈ S) : v ∈ S := by
  let L := fun k : ℝ => A - k • ContinuousLinearMap.id ℝ X
  have hL (k : ℝ) : MapsTo (L k) S S := fun _ h => S.sub_mem (hA h) (S.smul_mem k h)
  have hEval (k t m : ℝ) (u : X) (hu : A u = t • u) :
      L k (m • u) = (m * (t - k)) • u := by
    simp only [L, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, hu, smul_smul, ← sub_smul]

  have h := hL c (hL b hs)
  simp only [map_add, hEval _ _ _ _ hv, hEval _ _ _ _ hw, hEval _ _ _ _ hz,
    sub_self, mul_zero, zero_smul, zero_add, add_zero] at h
  have hn : x * (a - b) * (a - c) ≠ 0 := mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr hab))
    (sub_ne_zero.mpr hac)
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using
    S.smul_mem (x * (a - b) * (a - c))⁻¹ h

set_option maxHeartbeats 600000 in
/-- The tilted apex is cyclic for the base Jacobi operator on its transverse space.
Any invariant subspace containing both actual generator velocities is the whole space. -/
theorem kerr_generator_plane_spans {η : ℝ} (hη : η ≠ 0) (S : Submodule ℝ X)
    (hbase : generatorBase ∈ S) (hapex : generatorApex η ∈ S)
    (hJ : MapsTo (curvatureOperator (metricChristoffel metric) testPoint generatorBase) S S) :
    S = ⊤ := by
  have ⟨hP, hM, hB⟩ := kerr_generator_eigenvectors
  have ⟨hPM, hPB, hMB⟩ := distinct_eigenvalues
  have h : generatorFrame plusC + η • generatorFrame minusC + η • generatorFrame middleC ∈ S := by
    simpa only [generatorApex, apexC, F_add, F_smul] using hapex
  refine all_in_span S hbase ?_ ?_ ?_
  · exact isolate_eigenvector Jbase S hJ hP hM hB hPM hPB one_ne_zero (by simpa using h)
  · exact isolate_eigenvector Jbase S hJ (y := η) (d := 1) hM hB hP hMB hPM.symm hη
      (by simpa [add_comm, add_left_comm, add_assoc] using h)
  · exact isolate_eigenvector Jbase S hJ (y := 1) (d := η) hB hP hM hPB.symm hMB.symm hη
      (by simpa [add_comm, add_left_comm, add_assoc] using h)

theorem carterComponents_F (v : X) : carterComponents testPoint (generatorFrame v) = v := by
  rw [carterComponents, generatorFrame, Matrix.mulVec_mulVec,
    carter_gram test_exterior, Matrix.one_mulVec]

private theorem stationary_components (i : I) :
    carterComponents testPoint (axis 0) i =
      rawNorm testPoint i * Expr.eval testPoint (rawStationaryExpr i) := by
  let z : X := fun j => rawNorm testPoint j * Expr.eval testPoint (rawStationaryExpr j)
  have hz : generatorFrame z = axis 0 := by
    rw [generatorFrame, carter, ← Matrix.mulVec_mulVec]
    have he : Matrix.diagonal (fun i => (rawNorm testPoint i)⁻¹) *ᵥ z =
        fun i => Expr.eval testPoint (rawStationaryExpr i) := by
      funext j
      rw [Matrix.mulVec_diagonal]
      dsimp only [z]
      rw [← mul_assoc, inv_mul_cancel₀ (rawNorm_pos test_exterior j).ne', one_mul]
    rw [he, raw_stationary test_exterior]
  rw [← hz, carterComponents_F]

private theorem stationary_transverse_at_zero :
    0 < dotProduct (transverseC 0) (carterComponents testPoint (axis 0)) := by
  have hp0 : 0 < Expr.eval testPoint (rawStationaryExpr 0) := by
    simp only [rawStationaryExpr, if_pos rfl, Expr.eval_inv]
    exact inv_pos.mpr test_exterior.1
  have hp3 : 0 < Expr.eval testPoint (rawStationaryExpr 3) := by
    rw [show rawStationaryExpr 3 = spin / sigma from by rfl]
    rw [show spin / sigma = spin * sigma⁻¹ from rfl, Expr.eval_mul, Expr.eval_inv]
    exact mul_pos (by norm_num [spin]) (inv_pos.mpr test_exterior.1)
  rw [transverseC, zero_smul, sub_zero, dotProduct_comm, dot_minus, stationary_components,
    stationary_components]
  exact add_pos (mul_pos (rawNorm_pos test_exterior 0) hp0)
    (mul_pos (rawNorm_pos test_exterior 3) hp3)

theorem generator_transverse_equations (η : ℝ) :
    dotProduct (transverseC η) baseC = 0 ∧ dotProduct (transverseC η) (apexC η) = 0 := by
  simp only [apexC, transverseC, dotProduct_add, dotProduct_smul, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, dot_base, dot_plus, dot_minus, dot_middle,
    plus_coords.1, plus_coords.2.1, plus_coords.2.2.1, plus_coords.2.2.2,
    minus_coords.1, minus_coords.2.1, minus_coords.2.2.1, minus_coords.2.2.2]
  constructor <;> ring

private theorem dot_continuous : Continuous (fun z : X × X => dotProduct z.1 z.2) := by
  unfold dotProduct
  fun_prop

/-- The tilt can be chosen with a transverse stationary direction, while the
unit normals to the tilted plane stay in the open uniform-exclusion region. -/
theorem exists_kerr_generator_plane {N : Set X} (hN : IsOpen N) (hbal : balancedNormals ⊆ N) :
    ∃ η : ℝ, η ≠ 0 ∧
      0 < dotProduct (transverseC η) (carterComponents testPoint (axis 0)) ∧
      ∀ n ∈ unitDirections, dotProduct n baseC = 0 → dotProduct n (apexC η) = 0 → n ∈ N := by
  let U : Set (ℝ × X) := Prod.snd ⁻¹' N ∪
    ({z | dotProduct z.2 baseC = 0} : Set (ℝ × X))ᶜ ∪
    ({z | dotProduct z.2 (apexC z.1) = 0} : Set (ℝ × X))ᶜ
  have ha : Continuous apexC := by unfold apexC; fun_prop
  have ht : Continuous transverseC := by unfold transverseC; fun_prop
  have hb : Continuous (fun z : ℝ × X => dotProduct z.2 baseC) :=
    dot_continuous.comp (continuous_snd.prodMk continuous_const)
  have hc : Continuous (fun z : ℝ × X => dotProduct z.2 (apexC z.1)) :=
    dot_continuous.comp (continuous_snd.prodMk (ha.comp continuous_fst))
  have hU : IsOpen U := ((hN.preimage continuous_snd).union
    (isClosed_eq hb continuous_const).isOpen_compl).union
      (isClosed_eq hc continuous_const).isOpen_compl
  have hUnit : {(0 : ℝ)} ×ˢ unitDirections ⊆ U := by
    rintro ⟨a, n⟩ ⟨ha, hn⟩
    have he : a = 0 := ha
    subst a
    by_cases hb : dotProduct n baseC = 0
    · by_cases hp : dotProduct n (apexC 0) = 0
      · rw [dot_base] at hb
        simp only [apexC, zero_smul, add_zero, dot_plus] at hp
        exact Or.inl (Or.inl (hbal ⟨sub_eq_zero.mp hp, sub_eq_zero.mp hb, hn⟩))
      · exact Or.inr hp
    · exact Or.inl (Or.inr hb)
  obtain ⟨P, W, hP, _, h0, hW, hPW⟩ :=
    generalized_tube_lemma isCompact_singleton compact_unitDirections hU hUnit
  have hm : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ P :=
    nhdsWithin_le_nhds (hP.mem_nhds (h0 (by simp)))
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0,
      0 < dotProduct (transverseC η) (carterComponents testPoint (axis 0)) := by
    have hd : Continuous (fun η : ℝ => dotProduct (transverseC η)
        (carterComponents testPoint (axis 0))) :=
      dot_continuous.comp (ht.prodMk continuous_const)
    exact (hd.continuousAt (x := (0 : ℝ))).tendsto.eventually
      (lt_mem_nhds stationary_transverse_at_zero) |>.filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hp, hη, hpos⟩ := (hm.and (hgt.and hpos)).exists
  refine ⟨η, (show 0 < η from hη).ne', hpos, ?_⟩
  intro n hn h₁ h₂
  rcases hPW (show (η,n) ∈ P ×ˢ W from ⟨hp, hW hn⟩) with (hn | h) | h
  · exact hn
  · exact (h h₁).elim
  · exact (h h₂).elim

#print axioms kerr_generator_plane_spans
#print axioms exists_kerr_generator_plane

end KKM.Kerr
