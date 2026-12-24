import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Precomposition of based torus maps with power maps on each angular coordinate. -/

open scoped BigOperators unitInterval Topology Topology.Homotopy
open Set

namespace KKM.FoldedAnnulus.AngularLoops

noncomputable section

variable {ι X : Type*} [DecidableEq ι] [TopologicalSpace X] {x : X}

private def angle (n : ℤ) (u : I) : Circle :=
  Circle.exp ((n : ℝ) * (u : ℝ) * (2 * Real.pi))

@[simp] private theorem angle_zero (n : ℤ) : angle n 0 = 1 := by simp [angle]

@[simp] private theorem angle_one (n : ℤ) : angle n 1 = 1 := by
  simpa [angle] using Circle.exp_int_mul_two_pi n

private theorem continuous_angle (n : ℤ) : Continuous (angle n) := by
  unfold angle
  exact Circle.exp.continuous.comp (by fun_prop)

def powerLoop (F : C((ι → Circle), X)) (hF : ∀ z, (∃ i, z i = 1) → F z = x)
    (n : ι → ℤ) : Ω^ ι X x :=
  ⟨F.comp ⟨fun u i => angle (n i) (u i),
    continuous_pi fun i => (continuous_angle _).comp (continuous_apply i)⟩,
    fun u ⟨i, hi⟩ => hF _ ⟨i, by rcases hi with h | h <;> simp [h]⟩⟩

omit [DecidableEq ι] in
@[simp] theorem powerLoop_apply (F : C((ι → Circle), X))
    (hF : ∀ z, (∃ i, z i = 1) → F z = x) (n : ι → ℤ) (u : I^ι) :
    powerLoop F hF n u = F (fun i => angle (n i) (u i)) := rfl

private def splitLift (m n : ℤ) (u : ℝ) : ℝ :=
  (m : ℝ) * min (2*u) 1 + (n : ℝ) * max (2*u-1) 0

private theorem angle_split (m n : ℤ) (u : I) :
    Circle.exp (splitLift m n (u : ℝ) * (2*Real.pi)) =
      if (u : ℝ) ≤ 1/2 then angle m (projIcc 0 1 zero_le_one (2*u))
      else angle n (projIcc 0 1 zero_le_one (2*u-1)) := by
  split_ifs with h
  · have h0 : 0 ≤ (2:ℝ)*u := by linarith only [u.2.1]
    have h1 : (2:ℝ)*u ≤ 1 := by linarith only [h]
    simp only [splitLift, min_eq_left h1, max_eq_right (sub_nonpos.mpr h1), angle,
      coe_projIcc, min_eq_right h1, max_eq_right h0, mul_zero, add_zero]
  · have h0 : 0 ≤ (2:ℝ)*u-1 := by linarith only [le_of_not_ge h]
    have h1 : (2:ℝ)*u-1 ≤ 1 := by linarith only [u.2.2]
    have hh : (1:ℝ) ≤ 2*u := by linarith only [h0]
    rw [splitLift, min_eq_right hh, max_eq_left h0, mul_one, add_mul, Circle.exp_add,
      Circle.exp_int_mul_two_pi, one_mul]
    simp only [angle, coe_projIcc, min_eq_right h1, max_eq_right h0]

theorem powerLoop_add (F : C((ι → Circle), X))
    (hF : ∀ z, (∃ i, z i = 1) → F z = x) (n : ι → ℤ) (i : ι) (k l : ℤ) :
    GenLoop.Homotopic (powerLoop F hF (Function.update n i (k+l)))
      (GenLoop.transAt i (powerLoop F hF (Function.update n i k))
        (powerLoop F hF (Function.update n i l))) := by
  let lift (t : I × I^ι) : ℝ :=
    (1 - (t.1 : ℝ)) * (((k+l : ℤ) : ℝ) * (t.2 i : ℝ)) +
      (t.1 : ℝ) * splitLift k l (t.2 i : ℝ)
  let z (t : I × I^ι) (j : ι) :=
    if j = i then Circle.exp (lift t * (2 * Real.pi)) else angle (n j) (t.2 j)
  have hz : Continuous z := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · simp only [z, if_pos hj]
      apply Circle.exp.continuous.comp
      unfold lift splitLift
      fun_prop
    · simp only [z, if_neg hj]
      exact (continuous_angle _).comp ((continuous_apply _).comp continuous_snd)
  refine ⟨⟨⟨fun t => F (z t), F.continuous.comp hz⟩, ?_, ?_⟩, ?_⟩
  · intro u
    change F (z (0,u)) = F (fun j => angle ((Function.update n i (k+l)) j) (u j))
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [z, lift, angle, Function.update]
    · simp [z, hj, Function.update]
  · intro u
    change F (z (1,u)) = (GenLoop.transAt i (powerLoop F hF (Function.update n i k))
      (powerLoop F hF (Function.update n i l))) u
    rw [GenLoop.transAt, GenLoop.coe_copy]
    simp only [powerLoop_apply]
    split_ifs with hu
    · congr 1
      funext j
      by_cases hj : j = i
      · subst j
        have hsplit := angle_split k l (u i)
        rw [if_pos hu] at hsplit
        simpa [z, lift] using hsplit
      · simp [z, hj, Function.update]
    · congr 1
      funext j
      by_cases hj : j = i
      · subst j
        have hsplit := angle_split k l (u i)
        rw [if_neg hu] at hsplit
        simpa [z, lift] using hsplit
      · simp [z, hj, Function.update]
  · rintro t u ⟨j,hj⟩
    change F (z (t,u)) = powerLoop F hF (Function.update n i (k+l)) u
    rw [powerLoop_apply]
    have hv : F (fun j => angle ((Function.update n i (k+l)) j) (u j)) = x := by
      apply hF
      exact ⟨j, by rcases hj with h | h <;> simp [h]⟩
    rw [hv]
    apply hF
    refine ⟨j, ?_⟩
    by_cases hji : j = i
    · subst j
      rcases hj with h | h
      · simp [z, lift, splitLift, h]
      · have he : lift (t,u) = ((k+l : ℤ) : ℝ) := by
          simp [lift, splitLift, h]
          ring
        simpa [z, he] using Circle.exp_int_mul_two_pi (k+l)
    · rcases hj with h | h <;> simp [z, hji, h]

def loopClass (L : Ω^ ι X x) : HomotopyGroup ι X x := ⟦L⟧

variable [Nonempty ι]

theorem powerLoop_class_one_coordinate (F : C((ι → Circle), X))
    (hF : ∀ z, (∃ i, z i = 1) → F z = x)
    (n : ι → ℤ) (i : ι) (k : ℤ) :
    loopClass (powerLoop F hF (Function.update n i k)) =
      loopClass (powerLoop F hF (Function.update n i 1)) ^ k := by
  let P : Multiplicative ℤ →* HomotopyGroup ι X x :=
    { toFun := fun k => ⟦powerLoop F hF (Function.update n i k.toAdd)⟧
      map_one' := by
        rw [HomotopyGroup.one_def]
        congr 1
        ext u
        apply hF
        exact ⟨i, by simp [angle]⟩
      map_mul' := by
        intro s t
        have hh := powerLoop_add F hF n i t.toAdd s.toAdd
        rw [add_comm] at hh
        exact (Quotient.sound hh).trans
          (HomotopyGroup.mul_spec (i := i)
            (p := powerLoop F hF (Function.update n i s.toAdd))
            (q := powerLoop F hF (Function.update n i t.toAdd))).symm }
  have h := map_zpow P (Multiplicative.ofAdd (1 : ℤ)) k
  change P (Multiplicative.ofAdd (k • (1 : ℤ))) = _ at h
  simpa only [zsmul_eq_mul, mul_one] using h

variable [Fintype ι]

theorem powerLoop_class (F : C((ι → Circle), X))
    (hF : ∀ z, (∃ i, z i = 1) → F z = x) (n : ι → ℤ) :
    loopClass (powerLoop F hF n) = loopClass (powerLoop F hF (fun _ => 1)) ^ (∏ i, n i) := by
  let exponent (s : Finset ι) (i : ι) : ℤ := if i ∈ s then n i else 1
  have h (s : Finset ι) : loopClass (powerLoop F hF (exponent s)) =
      loopClass (powerLoop F hF (fun _ => 1)) ^ (∏ i ∈ s, n i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp [exponent]
    | @insert i s hi ih =>
      have hmul := powerLoop_class_one_coordinate F hF (exponent s) i (n i)
      have hupdate : Function.update (exponent s) i (n i) = exponent (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [exponent]
        · simp [Function.update_of_ne hj, exponent, hj]
      have hone : Function.update (exponent s) i 1 = exponent s := by
        funext j
        by_cases hj : j = i
        · subst j; simp [exponent, hi]
        · simp [Function.update_of_ne hj]
      rw [hupdate, hone, ih] at hmul
      rw [hmul, Finset.prod_insert hi, mul_comm, zpow_mul]
  simpa [exponent] using h Finset.univ

theorem angle_eq_zpow (n : ℤ) (u : I) :
    angle n u = Circle.exp ((2 * Real.pi) * (u : ℝ)) ^ n := by
  change Circle.exp _ = Circle.exp _ ^ n
  have h := Circle.expHom.map_zsmul ((2 * Real.pi) * (u : ℝ)) n
  have he : Circle.exp (n • ((2 * Real.pi) * (u : ℝ))) = Circle.exp ((2 * Real.pi) * (u : ℝ)) ^ n := h
  calc
    _ = Circle.exp (n • ((2 * Real.pi) * (u : ℝ))) := by
      rw [zsmul_eq_mul]
      congr 1
      ring
    _ = _ := he


end

end KKM.FoldedAnnulus.AngularLoops
