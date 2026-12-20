import EinsteinKahlerAxis

/-! The limiting cap for the repeated-Weyl hull criterion. The fixed
radius (1/4) follows from the explicit generator-plane calculation. -/

open Filter Set
open scoped Topology InnerProductSpace

namespace KKM.EinsteinKahlerCap

open MaximizingHullContact EinsteinKahlerAxis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def k : ℝ := (Real.sqrt 2)⁻¹

private theorem k_pos : 0 < k := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
private theorem k_sq : k * k = 1/2 := by
  have h := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  unfold k
  rw [← mul_inv, ← pow_two, h]
  norm_num

private theorem k_half : (1/2 : ℝ) < k := by nlinarith only [k_pos,k_sq]

private theorem inner_skew (I : E →L[ℝ] E)
    (hI : ∀ v w, ⟪I v,I w⟫_ℝ = ⟪v,w⟫_ℝ) (hI2 : ∀ v, I (I v) = -v)
    (v w : E) : ⟪v,I w⟫_ℝ = -⟪I v,w⟫_ℝ := by
  have h := hI (I v) w
  rw [hI2,inner_neg_left] at h
  linarith only [h]

private theorem choose_unit_orthogonal [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 4) (e f : E) :
    ∃ u : E, ⟪u,u⟫_ℝ = 1 ∧ ⟪e,u⟫_ℝ = 0 ∧ ⟪f,u⟫_ℝ = 0 := by
  classical
  let s : Finset E := {e,f}
  let L := Submodule.span ℝ (s : Set E)
  have hL : Module.finrank ℝ L ≤ 2 := by
    exact (finrank_span_finset_le_card (R := ℝ) s).trans
      ((Finset.card_insert_le e {f}).trans (by simp))
  have hdim' := L.finrank_add_finrank_orthogonal
  have hne : Lᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, add_zero, hdim] at hdim'
    omega
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hV : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · have hh : ‖‖v‖⁻¹ • v‖ = 1 := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hV),hV.ne']
    rw [real_inner_self_eq_norm_sq,hh,one_pow]
  · rw [real_inner_smul_right, (Submodule.mem_orthogonal L v).mp hv e
      (Submodule.subset_span (by simp [s])),mul_zero]
  · rw [real_inner_smul_right, (Submodule.mem_orthogonal L v).mp hv f
      (Submodule.subset_span (by simp [s])),mul_zero]

/-- There is a generator plane and a unit selected normal for which the
mixed-pairing contradiction holds on the entire closed cap of radius 1/4. -/
theorem exists_generator_cap [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 4)
    (I : E →L[ℝ] E) (hI : ∀ v w, ⟪I v,I w⟫_ℝ = ⟪v,w⟫_ℝ)
    (hI2 : ∀ v, I (I v) = -v) {G : E} (hG : G ≠ 0) :
    ∃ u v n : E, OrthonormalPair u v ∧ ‖n‖ = 1 ∧ plane u v n = 0 ∧
      ∀ U ν : E, ⟪U,U⟫_ℝ = 1 → plane u v U = U → plane u v ν = 0 → ‖ν-n‖ ≤ 1/4 →
        ‖plane u v (I U)‖ = (Real.sqrt 2)⁻¹ ∧
        (⟪I U,ν⟫_ℝ = 0 →
          let D := axisVelocity (innerSL ℝ) I G U
          ⟪D,ν⟫_ℝ ≠ 0 ∧ plane u v D ≠ 0) := by
  let s := ‖G‖
  let e := s⁻¹ • G
  let f := I e
  have hs : 0 < s := norm_pos_iff.mpr hG
  have hGe : G = s • e := by simp [e, smul_smul,hs.ne']
  have hee : ⟪e,e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hh : ‖e‖ = 1 := by
      simp only [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
      exact inv_mul_cancel₀ hs.ne'
    rw [hh,one_pow]
  have hff : ⟪f,f⟫_ℝ = 1 := (hI e e).trans hee
  have hef : ⟪e,f⟫_ℝ = 0 := by
    have h := inner_skew I hI hI2 e e
    rw [real_inner_comm e (I e)] at h
    change ⟪e,I e⟫_ℝ = 0
    linarith only [h]
  have hfe : ⟪f,e⟫_ℝ = 0 := (real_inner_comm _ _).trans hef
  obtain ⟨u,huu,heu,hfu⟩ := choose_unit_orthogonal hdim e f
  let w := I u
  have hww : ⟪w,w⟫_ℝ = 1 := (hI u u).trans huu
  have huw : ⟪u,w⟫_ℝ = 0 := by
    have h := inner_skew I hI hI2 u u
    rw [real_inner_comm u (I u)] at h
    change ⟪u,I u⟫_ℝ = 0
    linarith only [h]
  have hew : ⟪e,w⟫_ℝ = 0 := by
    rw [show ⟪e,w⟫_ℝ = -⟪f,u⟫_ℝ from inner_skew I hI hI2 _ _, hfu,neg_zero]
  have hfw : ⟪f,w⟫_ℝ = 0 := (hI e u).trans heu
  let n := k • (e - f)
  let z := k • (e + f)
  let v := k • (w + z)
  have hnn : ⟪n,n⟫_ℝ = 1 := by
    simp only [n,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hee,hff,hef,hfe,sub_zero,zero_sub]
    nlinarith only [k_sq]
  have hzz : ⟪z,z⟫_ℝ = 1 := by
    simp only [z,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hee,hff,hef,hfe,add_zero,zero_add]
    nlinarith only [k_sq]
  have hnz : ⟪n,z⟫_ℝ = 0 := by
    simp [n,z,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hee,hff,hef,hfe]
  have hnu : ⟪n,u⟫_ℝ = 0 := by simp only [n,real_inner_smul_left,inner_sub_left,heu,hfu,sub_self,mul_zero]
  have hnw : ⟪n,w⟫_ℝ = 0 := by simp only [n,real_inner_smul_left,inner_sub_left,hew,hfw,sub_self,mul_zero]
  have hun : ⟪u,n⟫_ℝ = 0 := (real_inner_comm _ _).trans hnu
  have hzu : ⟪z,u⟫_ℝ = 0 := by simp only [z,real_inner_smul_left,inner_add_left,heu,hfu,add_zero,mul_zero]
  have hzw : ⟪z,w⟫_ℝ = 0 := by simp only [z,real_inner_smul_left,inner_add_left,hew,hfw,add_zero,mul_zero]
  have hwz : ⟪w,z⟫_ℝ = 0 := (real_inner_comm _ _).trans hzw
  have huz : ⟪u,z⟫_ℝ = 0 := (real_inner_comm _ _).trans hzu
  have hwf : ⟪w,f⟫_ℝ = 0 := (real_inner_comm _ _).trans hfw
  have hnv : ⟪n,v⟫_ℝ = 0 := by simp only [v,real_inner_smul_right,inner_add_right,hnw,hnz,add_zero,mul_zero]
  have huv : ⟪u,v⟫_ℝ = 0 := by simp only [v,real_inner_smul_right,inner_add_right,huw,huz,add_zero,mul_zero]
  have hvn : ⟪v,n⟫_ℝ = 0 := (real_inner_comm _ _).trans hnv
  have hvu : ⟪v,u⟫_ℝ = 0 := (real_inner_comm _ _).trans huv
  have hvw : ⟪v,w⟫_ℝ = k := by simp only [v,real_inner_smul_left,inner_add_left,hww,hzw,add_zero,mul_one]
  have hvv : ⟪v,v⟫_ℝ = 1 := by
    simp only [v,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
      hww,hzz,hzw,hwz,zero_add,add_zero]
    nlinarith only [k_sq]
  have hvI : I v = (-k) • (u+n) := by
    have hIz : I z = -n := by
      simp only [z,n,e,f,map_smul,map_add,hI2,smul_neg,smul_sub,smul_add]
      abel
    simp only [v,map_smul,map_add,show I w = -u from hI2 u,hIz,smul_add,neg_smul,smul_neg]
  have hnN : plane u v n = 0 := by
    simp only [plane_apply,hun,hvn,zero_smul,add_zero]
  have hn1 : ‖n‖ = 1 := (⟨hnn,huu,hnu⟩ : OrthonormalPair n u).norm_left
  have hIG : I G = s • f := by rw [hGe,map_smul]
  have hnIG : ⟪n,I G⟫_ℝ = -(s*k) := by
    simp only [hIG,n,real_inner_smul_left,real_inner_smul_right,inner_sub_left,hef,hff,zero_sub]
    ring
  have hvIG : ⟪v,I G⟫_ℝ = s/2 := by
    simp only [hIG,v,z,inner_add_left,real_inner_smul_left,real_inner_smul_right,
      hwf,hef,hff,zero_add,one_mul,mul_one]
    linear_combination s * k_sq
  have hGu : ⟪G,u⟫_ℝ = 0 := by simp only [hGe,real_inner_smul_left,heu,mul_zero]
  have hGw : ⟪G,w⟫_ℝ = 0 := by simp only [hGe,real_inner_smul_left,hew,mul_zero]
  have hGn : ⟪G,n⟫_ℝ = s*k := by
    simp only [hGe,n,real_inner_smul_left,real_inner_smul_right,inner_sub_right,hee,hef,sub_zero,mul_one,mul_zero,mul_comm s k]
  have hGv : ⟪G,v⟫_ℝ = s/2 := by
    simp only [hGe,v,z,inner_add_right,real_inner_smul_left,real_inner_smul_right,hew,
      hee,hef,add_zero,zero_add,mul_one]
    linear_combination s * k_sq
  refine ⟨u,v,n,⟨huu,hvv,huv⟩,hn1,hnN,?_⟩
  intro U ν hU hUL hνN hcap
  let x := ⟪u,U⟫_ℝ
  let y := ⟪v,U⟫_ℝ
  have hxy : x • u + y • v = U := hUL
  have hxU : x*x+y*y = 1 := by
    have hh := congrArg (fun X => ⟪X,U⟫_ℝ) hxy
    simpa only [inner_add_left,real_inner_smul_left,hU,x,y] using hh
  have hIU : I U = x • w - (k*y) • (u+n) := by
    rw [← hxy,map_add,map_smul,map_smul,hvI,smul_smul,sub_eq_add_neg]
    simp only [mul_neg,neg_smul,mul_comm y k,w]
  have huIU : ⟪u,I U⟫_ℝ = -(k*y) := by
    simp only [hIU,inner_sub_right,inner_add_right,real_inner_smul_right,huu,huw,hun,add_zero,mul_zero,mul_one,zero_sub]
  have hvIU : ⟪v,I U⟫_ℝ = k*x := by
    simp only [hIU,inner_sub_right,inner_add_right,real_inner_smul_right,hvw,hvu,hvn,add_zero,mul_zero,sub_zero,mul_comm x k]
  have hnIU : ⟪n,I U⟫_ℝ = -(k*y) := by
    simp only [hIU,inner_sub_right,inner_add_right,real_inner_smul_right,hnw,hnu,hnn,zero_add,mul_zero,mul_one,zero_sub]
  have hh : OrthonormalPair u v := ⟨huu,hvv,huv⟩
  have hwP : ‖plane u v (I U)‖ = k := by
    have hj : ⟪plane u v (I U),plane u v (I U)⟫_ℝ = (k*y)^2+(k*x)^2 := by
      rw [← plane_selfAdjoint,hh.plane_plane,plane_apply]
      simp [inner_add_left,real_inner_smul_left,huIU,hvIU,pow_two]
    rw [real_inner_self_eq_norm_sq] at hj
    have ht : (k*y)^2+(k*x)^2 = k^2 := by linear_combination k^2 * hxU
    rw [ht] at hj
    nlinarith only [hj,k_pos,norm_nonneg (plane u v (I U))]
  refine ⟨hwP,?_⟩
  intro hzero
  let D := axisVelocity (innerSL ℝ) I G U
  have hUν : ⟪U,ν⟫_ℝ = 0 := by
    rw [← hUL,plane_selfAdjoint,hνN,inner_zero_right]
  have hp : ⟪D,ν⟫_ℝ = -⟪I G,ν⟫_ℝ := by
    simp [D,axisVelocity,inner_sub_left,inner_add_left,real_inner_smul_left,hUν,hzero]
  have hIGnorm : ‖I G‖ = s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hs.le,← real_inner_self_eq_norm_sq,hI,real_inner_self_eq_norm_sq]
  have hnorm := (abs_real_inner_le_norm (I G) (ν-n)).trans
    (mul_le_mul_of_nonneg_left hcap (norm_nonneg (I G)))
  have hIGn := (real_inner_comm n (I G)).trans hnIG
  rw [inner_sub_right,hIGn,hIGnorm] at hnorm
  have hneg : ⟪I G,ν⟫_ℝ < 0 := by
    have hh := (abs_le.mp hnorm).2
    have hquarter : (1/4 : ℝ) < k := (by norm_num : (1/4 : ℝ) < 1/2).trans k_half
    nlinarith only [hh,mul_pos hs (sub_pos.mpr hquarter)]
  refine ⟨by rw [hp]; linarith only [hneg],?_⟩
  have hIUnorm : ‖I U‖ = 1 := by
    have h := (hI U U).trans hU
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h,norm_nonneg (I U)]
  have hyk : |k*y| ≤ 1/4 := by
    have h := (abs_real_inner_le_norm (ν-n) (I U)).trans
      (mul_le_mul_of_nonneg_right hcap (norm_nonneg (I U)))
    rw [inner_sub_left, real_inner_comm (I U) ν,hzero,hnIU,zero_sub,neg_neg,hIUnorm,mul_one] at h
    exact h
  have hx : |x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hxU,sq_nonneg y]
  have hy : y*y ≤ 1/8 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hyk 2
    rw [sq_abs,mul_pow,pow_two k,k_sq] at H
    nlinarith only [H]
  have hxy' : k*x*y ≤ 1/4 := by
    calc
      k*x*y ≤ |k*x*y| := le_abs_self _
      _ = |x| * |k*y| := by rw [show k*x*y = x*(k*y) by ring,abs_mul]
      _ ≤ 1/4 := by simpa using mul_le_mul hx hyk (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hGU : ⟪G,U⟫_ℝ = (s/2)*y := by
    rw [← hxy]
    simp [inner_add_right,real_inner_smul_right,hGu,hGv,mul_comm y]
  have hGIU : ⟪G,I U⟫_ℝ = -(s/2*y) := by
    rw [hIU]
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right,hGw,hGu,hGn,mul_zero,zero_add,zero_sub]
    linear_combination (-s*y) * k_sq
  have hGU' : (innerSL ℝ G) U = (s/2)*y := hGU
  have hGIU' : (innerSL ℝ G) (I U) = -(s/2*y) := hGIU
  have htest : ⟪v,D⟫_ℝ = (s/2) * (y*y+k*x*y-1) := by
    simp only [D,axisVelocity,inner_add_right,inner_sub_right,
      real_inner_smul_right,hGU',hGIU',hvIU,hvIG,neg_neg,show ⟪v,U⟫_ℝ = y from rfl]
    ring
  have hDneg : ⟪v,D⟫_ℝ < 0 := by rw [htest]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  intro hD
  have h := congrArg (fun V => ⟪v,V⟫_ℝ) hD
  change ⟪v,plane u v D⟫_ℝ = ⟪v,(0 : E)⟫_ℝ at h
  rw [← plane_selfAdjoint,hh.plane_right,inner_zero_right] at h
  exact hDneg.ne h

end KKM.EinsteinKahlerCap

#print axioms KKM.EinsteinKahlerCap.exists_generator_cap
