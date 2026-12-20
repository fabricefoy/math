import EinsteinRepeatedJacobi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A smooth local choice of the unit eigenform on the repeated,
nonzero self-dual stratum, including either sign of the gap. -/

open Filter
open scoped Matrix Topology BigOperators

namespace KKM.EinsteinWeylEigenline

open EinsteinRepeatedJacobi

private def outer (n : I3 → ℝ) : Block := fun i j => n i*n j

private theorem outer_sq (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    outer n * outer n = outer n := by
  ext i j
  simp only [Matrix.mul_apply,outer]
  calc
    _ = (n i*n j) * ∑ k, n k*n k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [← dotProduct,hn,mul_one]

private theorem outer_trace (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    Matrix.trace (outer n) = 1 := hn

/-- The eigenvalue gap is recovered without choosing an eigenvector. -/
noncomputable def gap (A : Block) : ℝ := 3 * Matrix.trace (A ^ 3) / Matrix.trace (A ^ 2)

/-- In the trace-free repeated spectrum, the two traces determining the gap
are nonzero for a nonzero block. -/
theorem repeated_traces (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) (d : ℝ) :
    let A := repeatedBlock n (2*d/3) (-d/3)
    Matrix.trace (A^2) = (2/3)*d^2 ∧ Matrix.trace (A^3) = (2/9)*d^3 := by
  let P := outer n
  let B := P - (1/3 : ℝ) • (1 : Block)
  have hP : P*P=P := outer_sq n hn
  have htrace : Matrix.trace P = 1 := outer_trace n hn
  have hA : repeatedBlock n (2*d/3) (-d/3) = d • B := by
    ext i j
    simp only [repeatedBlock,B,P,outer,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul]
    by_cases h : i = j <;> simp only [h,if_true,if_false] <;> ring
  have hB2 : B^2 = (1/3 : ℝ) • P + (1/9 : ℝ) • (1 : Block) := by
    simp only [pow_two,B,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_one,one_mul,hP]
    module
  have hB3 : B^3 = (1/3 : ℝ) • P - (1/27 : ℝ) • (1 : Block) := by
    rw [pow_succ,hB2]
    change _ * (P - (1/3 : ℝ) • (1 : Block)) = _
    simp only [mul_sub,add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_one,one_mul,hP]
    module
  have htrace1 : Matrix.trace (1 : Block) = 3 := by simp [Matrix.trace_one]
  dsimp only
  have hs2 : (d • B)^2 = d^2 • B^2 := by
    simp only [pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs3 : (d • B)^3 = d^3 • B^3 := by
    calc
      (d • B)^3 = (d • B)^2 * (d • B) := pow_succ _ _
      _ = (d^2 * d) • (B^2 * B) := by
        rw [hs2,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      _ = d^3 • B^3 := rfl
  rw [hA,hs2,hs3,hB2,hB3]
  simp only [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_sub,smul_eq_mul,htrace,htrace1]
  constructor <;> ring

theorem gap_of_repeated (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) {d : ℝ} (hd : d ≠ 0) :
    gap (repeatedBlock n (2*d/3) (-d/3)) = d := by
  obtain ⟨h₂,h₃⟩ := repeated_traces n hn d
  rw [gap,h₂,h₃]
  field_simp
  ring

private noncomputable def project (A : Block) : Block :=
  (gap A)⁻¹ • A + (1/3 : ℝ) • (1 : Block)

private theorem project_of_repeated (n : I3 → ℝ) (hn : n ⬝ᵥ n = 1) {d : ℝ} (hd : d ≠ 0) :
    project (repeatedBlock n (2*d/3) (-d/3)) = outer n := by
  ext i j
  rw [project,gap_of_repeated n hn hd]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,outer,repeatedBlock,Matrix.one_apply]
  by_cases h : i = j <;> simp only [h,if_true,if_false] <;> field_simp <;> ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem smooth_trace_pow2 {A : X → Block} {p : X} {k : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffAt ℝ k (fun x => A x i j) p) :
    ContDiffAt ℝ k (fun x => Matrix.trace (A x ^ 2)) p := by
  simp only [pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hA i j).mul (hA j i)

private theorem smooth_trace_pow3 {A : X → Block} {p : X} {k : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffAt ℝ k (fun x => A x i j) p) :
    ContDiffAt ℝ k (fun x => Matrix.trace (A x ^ 3)) p := by
  simp only [pow_succ _ 2,pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (ContDiffAt.sum fun l _ => (hA i l).mul (hA l j)).mul (hA j i)

/-- The signed trace ratio has the same regularity as the block
entries wherever its denominator is nonzero. -/
theorem gap_contDiffAt {A : X → Block} {p : X} {k : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffAt ℝ k (fun x => A x i j) p)
    (htrace : Matrix.trace (A p^2) ≠ 0) :
    ContDiffAt ℝ k (fun x => gap (A x)) p :=
  (contDiffAt_const.mul (smooth_trace_pow3 hA)).div (smooth_trace_pow2 hA) htrace

/-- Choose a fixed nonzero column of the rank-one projector at the marked
point, then normalize that column throughout a smaller neighborhood. -/
theorem exists_smooth_signed_eigenform {A : X → Block} {p : X} {k : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffAt ℝ k (fun x => A x i j) p)
    (hrep : ∀ᶠ x in 𝓝 p, ∃ (n : I3 → ℝ) (d : ℝ),
      n ⬝ᵥ n = 1 ∧ d ≠ 0 ∧ A x = repeatedBlock n (2*d/3) (-d/3)) :
    ∃ n : X → I3 → ℝ, (∀ i, ContDiffAt ℝ k (fun x => n x i) p) ∧
      ContDiffAt ℝ k (fun x => gap (A x)) p ∧
      ∀ᶠ x in 𝓝 p, n x ⬝ᵥ n x = 1 ∧ gap (A x) ≠ 0 ∧
        A x = repeatedBlock (n x) (2*gap (A x)/3) (-(gap (A x))/3) := by
  obtain ⟨n₀,d₀,hn₀,hd₀,hA₀⟩ := hrep.self_of_nhds
  have hgap₀ : gap (A p) = d₀ := by rw [hA₀,gap_of_repeated n₀ hn₀ hd₀]
  have htrace₀ : Matrix.trace (A p^2) ≠ 0 := by
    rw [hA₀,(repeated_traces n₀ hn₀ d₀).1]
    positivity
  have hdif := gap_contDiffAt hA htrace₀
  have hp (i j) : ContDiffAt ℝ k (fun x => project (A x) i j) p := by
    simp only [project,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((hdif.inv (hgap₀ ▸ hd₀)).mul (hA i j)).add contDiffAt_const
  have hj : ∃ j, n₀ j ≠ 0 := by
    by_contra! h
    simp only [dotProduct,h,mul_zero,Finset.sum_const_zero] at hn₀
    exact zero_ne_one hn₀
  obtain ⟨j,hj⟩ := hj
  let C x (i : I3) := project (A x) i j
  let len x := Real.sqrt (C x ⬝ᵥ C x)
  have hC (x : X) (n : I3 → ℝ) (d : ℝ) (hn : n ⬝ᵥ n = 1) (hd : d ≠ 0)
      (he : A x = repeatedBlock n (2*d/3) (-d/3)) : C x = n j • n := by
    funext i
    change project (A x) i j = n j * n i
    rw [he,project_of_repeated n hn hd]
    exact mul_comm _ _
  have hS (x : X) (n : I3 → ℝ) (d : ℝ) (hn : n ⬝ᵥ n = 1) (hd : d ≠ 0)
      (he : A x = repeatedBlock n (2*d/3) (-d/3)) : C x ⬝ᵥ C x = (n j)^2 := by
    rw [hC x n d hn hd he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hn,mul_one,pow_two]
  have hpos : 0 < C p ⬝ᵥ C p := by rw [hS p n₀ d₀ hn₀ hd₀ hA₀]; positivity
  have hSq : ContDiffAt ℝ k (fun x => C x ⬝ᵥ C x) p :=
    ContDiffAt.sum fun i _ => (hp i j).mul (hp i j)
  have hsqrt : ContDiffAt ℝ k Real.sqrt (C p ⬝ᵥ C p) := Real.contDiffAt_sqrt hpos.ne'
  have hlen : ContDiffAt ℝ k len p := by
    exact ContDiffAt.comp (f := fun x : X => C x ⬝ᵥ C x) (g := Real.sqrt) p hsqrt hSq
  have hnz : len p ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  let n x i := C x i / len x
  refine ⟨n,fun i => (hp i j).div hlen hnz,hdif,?_⟩
  filter_upwards [hrep,hlen.continuousAt (isOpen_ne.mem_nhds hnz)] with x hx hL
  obtain ⟨v,d,hv,hd,he⟩ := hx
  have hg : gap (A x) = d := by rw [he,gap_of_repeated v hv hd]
  have hL' : len x = |v j| := by
    change Real.sqrt (C x ⬝ᵥ C x) = _
    rw [hS x v d hv hd he,Real.sqrt_sq_eq_abs]
  have hvj : v j ≠ 0 := by
    change len x ≠ 0 at hL
    simpa only [hL',abs_ne_zero] using hL
  have hncomp (i : I3) : n x i = (v j / |v j|) * v i := by
    simp only [n,hC x v d hv hd he,hL',Pi.smul_apply,smul_eq_mul]
    ring
  have hprod (i l : I3) : n x i * n x l = v i * v l := by
    rw [hncomp,hncomp]
    have hval : (v j / |v j|)^2 = 1 := by rw [div_pow,sq_abs,div_self (pow_ne_zero _ hvj)]
    calc
      _ = (v j / |v j|)^2 * (v i*v l) := by ring
      _ = _ := by rw [hval,one_mul]
  refine ⟨?_,by rwa [hg],?_⟩
  · simpa only [dotProduct,hprod] using hv
  · rw [hg,he]
    ext i l
    simp only [repeatedBlock]
    rw [mul_assoc _ (n x i) (n x l),hprod,mul_assoc]

end KKM.EinsteinWeylEigenline

#print axioms KKM.EinsteinWeylEigenline.exists_smooth_signed_eigenform
