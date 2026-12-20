import EinsteinConstantGapIsometry

/-! A calibrated complex two-plane for a positive Hermitian tangent metric. -/

open Complex ContinuousLinearMap
open scoped InnerProductSpace BigOperators ComplexConjugate Topology

namespace KKM.EinsteinConstantGap

open WeylJacobiCompression EinsteinKahlerAxis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev ModelTangent := EuclideanSpace ℂ (Fin 2)

noncomputable local instance : InnerProductSpace ℝ ModelTangent :=
  InnerProductSpace.complexToReal

/-- A metric-orthogonal complex structure in real dimension four
admits a tangent identification with the standard complex two-plane. -/
theorem exists_complex_tangent_identification (B : Pairing E) (J : E →L[ℝ] E)
    (hdim : Module.finrank ℝ E = 4)
    (hp : ∀ w ≠ 0, 0 < B w w) (hs : ∀ w z, B w z = B z w)
    (hI : ∀ w z, B (J w) (J z) = B w z) (hJ : ∀ w, J (J w) = -w) :
    ∃ T : E ≃L[ℝ] ModelTangent,
      (∀ w z, B w z = (⟪T w,T z⟫_ℂ).re) ∧ ∀ w, T (J w) = Complex.I • T w := by
  classical
  have hex : ∃ u : E, u ≠ 0 := by
    by_contra! h
    haveI : Subsingleton E := ⟨fun a b => (h a).trans (h b).symm⟩
    have hdim' : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨u,hu⟩ := hex
  have norm_pair (x : E) (hx : x ≠ 0) :
      B ((Real.sqrt (B x x))⁻¹ • x) ((Real.sqrt (B x x))⁻¹ • x) = 1 := by
    let r := Real.sqrt (B x x)
    have hr : 0 < r := Real.sqrt_pos.2 (hp x hx)
    have he : r^2 = B x x := Real.sq_sqrt (hp x hx).le
    change B (r⁻¹ • x) (r⁻¹ • x) = 1
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [← he]
    field_simp [hr.ne']
    ring
  let a := (Real.sqrt (B u u))⁻¹ • u
  have haa : B a a = 1 := norm_pair u hu
  let S := (B a).prod (B (J a))
  have hn : ¬ Function.Injective S := by
    intro h
    have he := LinearMap.finrank_le_finrank_of_injective (f := S.toLinearMap) h
    change Module.finrank ℝ E ≤ Module.finrank ℝ (ℝ × ℝ) at he
    simp [hdim,Module.finrank_prod] at he
  have hv : ∃ v : E, v ≠ 0 ∧ S v = 0 := by
    by_cases h : ∃ v : E, v ≠ 0 ∧ S v = 0
    · exact h
    exfalso
    apply hn
    intro w z he
    apply sub_eq_zero.mp
    by_cases hz : w-z = 0
    · exact hz
    exact False.elim (h ⟨w-z,hz,by simp [map_sub,he]⟩)
  obtain ⟨v,hv,hk⟩ := hv
  let b := (Real.sqrt (B v v))⁻¹ • v
  have hbb : B b b = 1 := norm_pair v hv
  have hab : B a b = 0 := by
    have h : B a v = 0 := congrArg Prod.fst hk
    simp [b,h]
  have hJab : B (J a) b = 0 := by
    have h : B (J a) v = 0 := congrArg Prod.snd hk
    simp [b,h]
  have hsk (w z : E) : B w (J z) = -B (J w) z := by
    have h := hI w (J z)
    rw [hJ,map_neg] at h
    linarith
  have haJb : B a (J b) = 0 := by rw [hsk,hJab,neg_zero]
  have haJa : B a (J a) = 0 := complex_structure_orthogonal B hs J hI hJ a
  have hbJb : B b (J b) = 0 := complex_structure_orthogonal B hs J hI hJ b
  let f : Fin 4 → E := ![a,J a,b,J b]
  have horth (i j : Fin 4) : B (f i) (f j) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [f,haa,hbb,hab,hJab,haJb,haJa,hbJb,hI,hs (J a) a,hs b a,hs b (J a),
        hs (J b) a,hs (J b) (J a),hs (J b) b]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro x hx j
    have h := congrArg (B (f j)) hx
    simpa only [map_sum,map_smul,smul_eq_mul,horth j,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,map_zero] using h
  let basis := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hbas : (basis : Fin 4 → E) = f := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hsum (x : E) : ∑ i, B (f i) x • f i = x := by
    have hsum₀ := basis.sum_equivFun x
    change ∑ i, basis.equivFun x i • basis i = x at hsum₀
    rw [hbas] at hsum₀
    have hcoef (j : Fin 4) : B (f j) x = basis.equivFun x j := by
      have h := congrArg (B (f j)) hsum₀
      simpa only [map_sum,map_smul,smul_eq_mul,horth j,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ,if_true] using h.symm
    simp_rw [hcoef]
    exact hsum₀
  let coord (w : E) : E →L[ℝ] ℂ :=
    ofRealCLM.comp (B w) + Complex.I • ofRealCLM.comp (B (J w))
  let L₀ : E →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi ![coord a,coord b]
  let M := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)
  let L : E →L[ℝ] ModelTangent := M.symm.toContinuousLinearMap.comp L₀
  have hL₀ (x : E) : L x 0 = (B a x : ℂ) + Complex.I * (B (J a) x : ℂ) := rfl
  have hL₁ (x : E) : L x 1 = (B b x : ℂ) + Complex.I * (B (J b) x : ℂ) := rfl
  have hBL (x y : E) : B x y = (⟪L x,L y⟫_ℂ).re := by
    have h := congrArg (fun z => B z y) (hsum x)
    simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,smul_apply,smul_eq_mul,
      Fin.sum_univ_four,f,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three] at h
    rw [PiLp.inner_apply,Fin.sum_univ_two,hL₀,hL₀,hL₁,hL₁]
    simp only [RCLike.inner_apply]
    rw [← h]
    simp
    ring
  have hJL (x : E) : L (J x) = Complex.I • L x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change L (J x) 0 = Complex.I * L x 0
      rw [hL₀,hL₀,hI,hsk]
      push_cast
      rw [mul_add,← mul_assoc,Complex.I_mul_I]
      ring
    · change L (J x) 1 = Complex.I * L x 1
      rw [hL₁,hL₁,hI,hsk]
      push_cast
      rw [mul_add,← mul_assoc,Complex.I_mul_I]
      ring
  have hinj : Function.Injective L := by
    intro x y he
    apply sub_eq_zero.mp
    by_cases h : x-y = 0
    · exact h
    have hz : L (x-y) = 0 := by rw [map_sub,he,sub_self]
    have hh := hBL (x-y) (x-y)
    rw [hz,inner_zero_left] at hh
    exact False.elim ((hp _ h).ne' hh)
  have hsurj : Function.Surjective L := by
    intro z
    let x := (z 0).re • a + (z 0).im • J a + (z 1).re • b + (z 1).im • J b
    refine ⟨x,?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change L x 0 = z 0
      rw [hL₀]
      simp [x,map_add,ContinuousLinearMap.add_apply,smul_apply,smul_eq_mul,haa,haJa,hab,haJb,hI,
        hs (J a) a,hJab]
      apply Complex.ext <;> simp
    · change L x 1 = z 1
      rw [hL₁]
      simp [x,map_add,ContinuousLinearMap.add_apply,smul_apply,smul_eq_mul,hbb,hbJb,hI,
        hs b a,hab,hs b (J a),hJab,hs (J b) a,haJb,hs (J b) (J a),hs (J b) b]
      apply Complex.ext <;> simp
  let T := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv
  exact ⟨T,hBL,hJL⟩

open GaussLemma EinsteinRepeatedJacobi EinsteinWeylFrameDerivative GibbonsHawkingFamily
  RadialJacobiIsometry ComplexSpaceFormJacobi
open Filter
open scoped Matrix

/-- No tangent identification is assumed in the four-dimensional
constant-gap local isometry. The sign selects the affine model. -/
theorem constant_gap_isometric_to_complex_two_plane [CompleteSpace E]
    (m : MetricConnection E) (hdim : Module.finrank ℝ E = 4)
    (κ d : ℝ) (hd : d ≠ 0) (p : E) (e : E → I4 → E)
    (hE : ∀ᶠ x in 𝓝 p, EinsteinFrameAt m κ x (e x))
    (hΓ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 m.Γ x)
    (he : ∀ i, ContDiffAt ℝ 1 (fun y => e y i) p)
    (hminus : ∀ᶠ x in 𝓝 p, ∀ i j, chiralBlock (metricWeylTensor m x (e x)) (-1) (-1) i j = 0)
    (hplus : ∀ᶠ x in 𝓝 p, ∃ n : I3 → ℝ, n ⬝ᵥ n = 1 ∧
      chiralBlock (metricWeylTensor m x (e x)) 1 1 = repeatedBlock n (2*d/3) (-d/3)) :
    let ε : ℝ := if 0 < d then 1 else -1
    let n : MetricConnection ModelTangent := metricConnection ε
    ∃ L : LocalMetricIsometry m n (6/|d|), p ∈ L.chart.source ∧ L.chart p = 0 := by
  let ε : ℝ := if 0 < d then 1 else -1
  let n : MetricConnection ModelTangent := metricConnection ε
  obtain ⟨_,J,hJ,hI,hiso⟩ := constant_gap_local_isometry (V := ModelTangent) m hdim κ d hd p e
    hE hΓ he hminus hplus
  let B := (|d|/6) • m.g p
  have hpos : 0 < |d|/6 := div_pos (abs_pos.mpr hd) (by norm_num)
  have hp (w : E) (hw : w ≠ 0) : 0 < B w w :=
    mul_pos hpos (pairing_self_pos _ (e p) hE.self_of_nhds.frame hw)
  have hs (a b : E) : B a b = B b a := by
    simp only [B,smul_apply,smul_eq_mul,m.symmetric p (mem_of_mem_nhds hE.self_of_nhds.domain) a b]
  have hIso (a b : E) : B (J p a) (J p b) = B a b := by
    simp only [B,smul_apply,smul_eq_mul,hI]
  obtain ⟨T,hT,hTJ⟩ := exists_complex_tangent_identification B (J p) hdim hp hs hIso hJ
  refine hiso T (fun a b => ?_) hTJ
  change m.g p a b = (6/|d|) * realPairing ε 0 (T a) (T b)
  rw [realPairing_apply]
  simp only [hermitian,density,inner_zero_left,inner_zero_right,mul_zero,add_zero,inv_one,
    one_mul,sub_zero,← hT,B,smul_apply,smul_eq_mul]
  field_simp [abs_ne_zero.mpr hd]
  ring

end KKM.EinsteinConstantGap

#print axioms KKM.EinsteinConstantGap.constant_gap_isometric_to_complex_two_plane
