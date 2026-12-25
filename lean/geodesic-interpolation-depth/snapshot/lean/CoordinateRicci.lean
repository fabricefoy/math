import CoordinateMetricJet

/-! Matrix curvature and change of frame for the coordinate connection. -/

open Filter
open scoped Topology BigOperators Matrix

namespace KKM.CoordinateRicci

open CoordinateMetricJet ShortGeodesicChart CoordinateCurvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℝ

noncomputable def matrixD (i : ι) (f : Coords ι → Mat ι) (x : Coords ι) : Mat ι :=
  fun k l => D i (fun y => f y k l) x

def EntryDiff (f : Coords ι → Mat ι) (x : Coords ι) : Prop :=
  ∀ k l, DifferentiableAt ℝ (fun y => f y k l) x

theorem partial_congr {f g : Coords ι → Mat ι} {x : Coords ι} (i : ι)
    (h : f =ᶠ[𝓝 x] g) : matrixD i f x = matrixD i g x := by
  ext k l
  exact (D_congr i (h.mono fun _ h => congrArg (fun M : Mat ι => M k l) h)).self_of_nhds

theorem partial_add (i : ι) {f g : Coords ι → Mat ι} {x : Coords ι}
    (hf : EntryDiff f x) (hg : EntryDiff g x) :
    matrixD i (fun y => f y + g y) x = matrixD i f x + matrixD i g x := by
  ext k l
  exact D_add i (hf k l) (hg k l)

theorem partial_sub (i : ι) {f g : Coords ι → Mat ι} {x : Coords ι}
    (hf : EntryDiff f x) (hg : EntryDiff g x) :
    matrixD i (fun y => f y - g y) x = matrixD i f x - matrixD i g x := by
  ext k l
  exact D_sub i (hf k l) (hg k l)

theorem partial_mul (i : ι) {f g : Coords ι → Mat ι} {x : Coords ι}
    (hf : EntryDiff f x) (hg : EntryDiff g x) :
    matrixD i (fun y => f y * g y) x = matrixD i f x * g x + f x * matrixD i g x := by
  ext k l
  change D i (fun y => ∑ j, f y k j * g y j l) x = _
  rw [D_sum i (fun j => (hf k j).mul (hg j l))]
  simp_rw [D_mul i (hf k _) (hg _ l)]
  simp only [matrixD, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

theorem partial_smul (i : ι) {s : Coords ι → ℝ} {f : Coords ι → Mat ι} {x : Coords ι}
    (hs : DifferentiableAt ℝ s x) (hf : EntryDiff f x) :
    matrixD i (fun y => s y • f y) x = D i s x • f x + s x • matrixD i f x := by
  ext k l
  exact D_mul i hs (hf k l)

theorem partial_swap {f : Coords ι → Mat ι} {x : Coords ι}
    (h : ∀ k l, ContDiffAt ℝ 2 (fun y => f y k l) x) (i j : ι) :
    matrixD i (matrixD j f) x = matrixD j (matrixD i f) x := by
  ext k l
  exact (D2_swap_near i j (h k l)).self_of_nhds

noncomputable def connection (g : Coords ι → Mat ι) (i : ι) (x : Coords ι) : Mat ι :=
  fun k l => christoffelEntry g k i l x

noncomputable def curvature (A : ι → Coords ι → Mat ι) (i j : ι) (x : Coords ι) : Mat ι :=
  matrixD i (A j) x - matrixD j (A i) x + A i x * A j x - A j x * A i x

/-- Coordinate formula for the trace of the actual curvature operator. -/
noncomputable def ricci (g : Coords ι → Mat ι) (x v w : Coords ι) : ℝ :=
  ∑ i, riemann (metricChristoffel g) x (axis i) v w i

theorem curvature_apply {g : Coords ι → Mat ι} {x : Coords ι}
    (hΓ : DifferentiableAt ℝ (metricChristoffel g) x) (i j l k : ι) :
    curvature (connection g) i j x k l =
      riemann (metricChristoffel g) x (axis i) (axis j) (axis l) k := by
  have he (a : ι) (v : Coords ι) :
      metricChristoffel g x (axis a) v k = ∑ s, christoffelEntry g k a s x * v s := by
    rw [metricChristoffel_apply, Finset.sum_eq_single a]
    · simp [axis]
    · intro l _ hl
      simp [axis, Pi.single_apply, Ne.symm hl]
    · simp
  simp only [riemann, Pi.add_apply, Pi.sub_apply, christoffel_component_deriv hΓ]
  rw [he, he]
  simp only [curvature, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, matrixD, connection]
  simp_rw [show ∀ a l s, metricChristoffel g x (axis a) (axis l) s = christoffelEntry g s a l x
    from christoffel_basis g x]

/-- The curvature transformation follows by differentiating the equation
for the connection in the new frame. -/
theorem curvature_change_frame {A L : ι → Coords ι → Mat ι} {B : Coords ι → Mat ι}
    {x : Coords ι} (i j : ι) (hA : ∀ i, EntryDiff (A i) x) (hL : ∀ i, EntryDiff (L i) x)
    (hB : ∀ k l, ContDiffAt ℝ 2 (fun y => B y k l) x)
    (h : ∀ i, (fun y => B y * L i y) =ᶠ[𝓝 x] fun y => matrixD i B y + A i y * B y) :
    curvature A i j x * B x = B x * curvature L i j x := by
  have hb : EntryDiff B x := fun k l => (hB k l).differentiableAt (by norm_num)
  have hdb (i : ι) : EntryDiff (matrixD i B) x := fun k l => D_diff i (hB k l)
  have hp (i j : ι) := partial_congr i (h j)
  have hmul (j : ι) : EntryDiff (fun y => A j y * B y) x := fun k l =>
    DifferentiableAt.sum fun s _ => (hA j k s).mul (hb s l)
  simp only [partial_mul _ hb (hL _), partial_add _ (hdb _) (hmul _),
    partial_mul _ (hA _) hb] at hp
  have hi := (h i).self_of_nhds
  have hj := (h j).self_of_nhds
  let dB := fun i => matrixD i B x
  have hdi : matrixD i B x = B x * L i x - A i x * B x := eq_sub_of_add_eq hi.symm
  have hdj : matrixD j B x = B x * L j x - A j x * B x := eq_sub_of_add_eq hj.symm
  have hd := partial_swap hB i j
  have he := congrArg₂ (fun p q : Mat ι => p - q) (hp i j) (hp j i)
  rw [hd, hdi, hdj] at he
  unfold curvature
  linear_combination (norm := noncomm_ring) -he

omit [DecidableEq ι] in
theorem riemann_add_first (Γ : KKM.CovariantJacobi.Symbols (Coords ι))
    (x u v a b : Coords ι) :
    riemann Γ x (u + v) a b = riemann Γ x u a b + riemann Γ x v a b := by
  rw [riemann_swap Γ x (u + v), riemann_add_middle, neg_add, ← riemann_swap, ← riemann_swap]

theorem riemann_mulVec {g : Coords ι → Mat ι} {x : Coords ι}
    (hΓ : DifferentiableAt ℝ (metricChristoffel g) x) (i j : ι) (v : Coords ι) :
    riemann (metricChristoffel g) x (axis i) (axis j) v = curvature (connection g) i j x *ᵥ v := by
  have hv : ∑ l, v l • axis l = v := by
    simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← hv]
  have hsum (s : Finset ι) :
      riemann (metricChristoffel g) x (axis i) (axis j) (∑ l ∈ s, v l • axis l) =
        ∑ l ∈ s, v l • riemann (metricChristoffel g) x (axis i) (axis j) (axis l) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [riemann]
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl, riemann_add_last, riemann_smul_last, ih]
  rw [hsum]
  ext k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [curvature_apply hΓ, mul_comm]

theorem ricci_eq_zero_of_basis {g : Coords ι → Mat ι} {x : Coords ι}
    {v w : Coords ι} (h : ∀ i j, ricci g x (axis i) (axis j) = 0) :
    ricci g x v w = 0 := by
  have expand (v : Coords ι) : ∑ l, v l • axis l = v := by
    simp_rw [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have ha (v v' w : Coords ι) : ricci g x (v + v') w = ricci g x v w + ricci g x v' w := by
    simp [ricci, riemann_add_middle, Finset.sum_add_distrib]
  have hb (v w w' : Coords ι) : ricci g x v (w + w') = ricci g x v w + ricci g x v w' := by
    simp [ricci, riemann_add_last, Finset.sum_add_distrib]
  have hc (s : ℝ) (v w : Coords ι) : ricci g x (s • v) w = s * ricci g x v w := by
    simp [ricci, riemann_smul_middle, Finset.mul_sum]
  have hd (s : ℝ) (v w : Coords ι) : ricci g x v (s • w) = s * ricci g x v w := by
    simp [ricci, riemann_smul_last, Finset.mul_sum]
  have hz (i : ι) (s : Finset ι) : ricci g x (axis i) (∑ j ∈ s, w j • axis j) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [ricci, riemann]
    | insert j s hj ih => rw [Finset.sum_insert hj, hb, hd, h, ih, mul_zero, add_zero]
  have hx (s : Finset ι) : ricci g x (∑ i ∈ s, v i • axis i) w = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [ricci, riemann]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ha, hc, ih, ← expand w, hz, mul_zero, add_zero]
  rw [← expand v, hx]

end KKM.CoordinateRicci
