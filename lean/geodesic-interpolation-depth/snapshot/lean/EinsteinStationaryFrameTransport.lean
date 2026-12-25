import EinsteinStationaryTestCharts

/-! Change of frame on covariant coordinate arrays. -/

open scoped Matrix BigOperators

namespace KKM.EinsteinStationaryFrameTransport

open EinsteinStationarySecondJet (I)
open EinsteinStationaryTestCharts (frame frame_dot)
open EinsteinStationaryIncidence (TestCoordinates)

abbrev CovariantArray (ι : Type*) (q : ℕ) := (Fin q → ι) → ℝ

abbrev TensorArray (q : ℕ) := CovariantArray I q

section CovariantArray

variable {ι : Type*} [Fintype ι]

/-- Apply the same coordinate change in all tensor slots. -/
noncomputable def transport {q : ℕ} (M : Matrix ι ι ℝ) (T : CovariantArray ι q) (i : Fin q → ι) : ℝ :=
  ∑ j : Fin q → ι, (∏ k, M (i k) (j k)) * T j

theorem transport_add {q : ℕ} (M : Matrix ι ι ℝ) (T U : CovariantArray ι q) :
    transport M (T + U) = transport M T + transport M U := by
  funext i
  simp [transport, mul_add, Finset.sum_add_distrib]

theorem transport_sub {q : ℕ} (M : Matrix ι ι ℝ) (T U : CovariantArray ι q) :
    transport M (T - U) = transport M T - transport M U := by
  funext i
  simp [transport, mul_sub, Finset.sum_sub_distrib]

theorem transport_smul {q : ℕ} (M : Matrix ι ι ℝ) (c : ℝ) (T : CovariantArray ι q) :
    transport M (c • T) = c • transport M T := by
  funext i
  simp only [transport, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem transport_one [DecidableEq ι] {q : ℕ} (T : CovariantArray ι q) : transport (1 : Matrix ι ι ℝ) T = T := by
  classical
  funext i
  rw [transport, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    obtain ⟨k,hk⟩ : ∃ k, i k ≠ j k := by
      by_contra! h
      exact hji (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.one_apply, hk]), zero_mul]
  · simp

theorem transport_mul {q : ℕ} (M N : Matrix ι ι ℝ) (T : CovariantArray ι q) :
    transport M (transport N T) = transport (M * N) T := by
  classical
  funext i
  simp only [transport, Matrix.mul_apply]
  simp_rw [Finset.mul_sum, Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib]
  ring

/-- Permuting covariant slots commutes with a change of coordinates. -/
theorem transport_permute {q : ℕ} (M : Matrix ι ι ℝ) (T : CovariantArray ι q)
    (e : Equiv.Perm (Fin q)) (i : Fin q → ι) :
    transport M (fun j => T (j ∘ e)) i = transport M T (i ∘ e) := by
  let f : (Fin q → ι) ≃ (Fin q → ι) :=
    ⟨fun j => j ∘ e, fun j => j ∘ e.symm,
      fun j => by funext k; simp, fun j => by funext k; simp⟩
  unfold transport
  apply Fintype.sum_equiv f
  intro j
  change (∏ k, M (i k) (j k)) * T (j ∘ e) =
    (∏ k, M (i (e k)) (j (e k))) * T (j ∘ e)
  rw [Equiv.prod_comp e (fun k => M (i k) (j k))]

theorem sum_cons {q : ℕ} (f : (Fin (q + 1) → ι) → ℝ) :
    ∑ j, f j = ∑ a, ∑ w : Fin q → ι, f (Fin.cons a w) := by
  calc
    (∑ j, f j) = ∑ z : ι × (Fin q → ι), f (Fin.cons z.1 z.2) :=
      (Equiv.sum_comp (Fin.consEquiv (fun _ => ι)) f).symm
    _ = _ := Fintype.sum_prod_type _

theorem transport_zero {q : ℕ} (M : Matrix ι ι ℝ) :
    transport M (0 : CovariantArray ι q) = 0 := by
  funext i
  simp [transport]

theorem transport_cons {q : ℕ} (M : Matrix ι ι ℝ) (T : CovariantArray ι (q + 1))
    (a : ι) (w : Fin q → ι) :
    transport M T (Fin.cons a w) =
      ∑ j, M a j * transport M (fun v => T (Fin.cons j v)) w := by
  rw [transport, sum_cons]
  apply Finset.sum_congr rfl
  intro j _
  rw [transport, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem transport_empty (M : Matrix ι ι ℝ) (T : CovariantArray ι 0) (w : Fin 0 → ι) :
    transport M T w = T w := by
  classical
  rw [show w = default from Subsingleton.elim _ _]
  simp [transport]

theorem transport_cons₂ {q : ℕ} (M : Matrix ι ι ℝ) (T : CovariantArray ι (q + 2))
    (a b : ι) (w : Fin q → ι) :
    transport M T (Fin.cons a (Fin.cons b w)) =
      ∑ j, ∑ k, ∑ v : Fin q → ι, (M a j * M b k) *
        ((∏ l, M (w l) (v l)) * T (Fin.cons j (Fin.cons k v))) := by
  rw [transport, sum_cons]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro v _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Contract the leading two slots against the Euclidean inner product. -/
noncomputable def traceFront {q : ℕ} (T : CovariantArray ι (q + 2)) (w : Fin q → ι) : ℝ :=
  ∑ a, T (Fin.cons a (Fin.cons a w))

/-- Euclidean contraction commutes with orthogonal change of frame. -/
theorem traceFront_transport [DecidableEq ι] {q : ℕ} (M : Matrix ι ι ℝ) (hM : M.transpose * M = 1)
    (T : CovariantArray ι (q + 2)) : traceFront (transport M T) = transport M (traceFront T) := by
  funext w
  unfold traceFront
  simp_rw [transport_cons₂]
  rw [Finset.sum_comm]
  calc
    (∑ j, ∑ a, ∑ k, ∑ v : Fin q → ι, (M a j * M a k) *
        ((∏ l, M (w l) (v l)) * T (Fin.cons j (Fin.cons k v)))) =
      ∑ j, ∑ k, ∑ v : Fin q → ι, (if j = k then 1 else 0) *
        ((∏ l, M (w l) (v l)) * T (Fin.cons j (Fin.cons k v))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_mul]
      have h := congrFun (congrFun hM j) k
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrArg (fun x : ℝ => x * ((∏ l, M (w l) (v l)) * T (Fin.cons j (Fin.cons k v)))) h
    _ = transport M (fun v => ∑ j, T (Fin.cons j (Fin.cons j v))) w := by
      simp_rw [ite_mul, one_mul, zero_mul]
      conv_lhs => enter [2, j]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp [transport, Finset.mul_sum]

end CovariantArray

noncomputable def frameMatrix (t : TestCoordinates) : Matrix I I ℝ := frame t

theorem frameMatrix_mul_transpose (t : TestCoordinates) :
    frameMatrix t * (frameMatrix t).transpose = 1 := by
  ext i j
  exact (frame_dot t i j).trans (Matrix.one_apply (i := i) (j := j)).symm

theorem frameMatrix_transpose_mul (t : TestCoordinates) :
    (frameMatrix t).transpose * frameMatrix t = 1 :=
  Matrix.mul_eq_one_comm.mp (frameMatrix_mul_transpose t)

/-- Transporting a covariant array from the adapted frame and reading
it back in that frame recovers every component. -/
theorem transport_to_frame_back {q : ℕ} (t : TestCoordinates) (T : TensorArray q) :
    transport (frameMatrix t) (transport (frameMatrix t).transpose T) = T := by
  rw [transport_mul, frameMatrix_mul_transpose, transport_one]

end KKM.EinsteinStationaryFrameTransport
