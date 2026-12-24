import FoldedAnnulusAngularLoops
import FoldedAnnulusDisjointLoops
import FoldedAnnulusHeightRotation
import FoldedAnnulusConeDescent

/-! The top and bottom face contributions to the extension obstruction. -/

open Set Metric
open scoped unitInterval Topology Topology.Homotopy BigOperators

namespace KKM.FoldedAnnulus.HeightBoundary

open AngularLoops DisjointLoops

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def base (k : ι) : Punctured (ι → ℂ) :=
  ⟨-cornerVector k, by
    intro h
    have hn := congrArg norm h
    simp [norm_cornerVector] at hn⟩

def basedMap (k : ι) (R : Boundary ι → Boundary ι) (hR : Continuous R) :
    C((ι → Circle), C(Boundary ι, Punctured (ι → ℂ))) :=
  (⟨fun q : (ι → Circle) × Boundary ι =>
    ⟨localized k (R q.2) q.1, localized_ne_zero _ _ _⟩,
    (continuous_localized k |>.comp ((hR.comp continuous_snd).prodMk continuous_fst)).subtype_mk _⟩ :
      C((ι → Circle) × Boundary ι, Punctured (ι → ℂ))).curry

theorem basedMap_based (k : ι) {R : Boundary ι → Boundary ι} (hR : Continuous R)
    (z : ι → Circle) (hz : ∃ i, z i = 1) :
    basedMap k R hR z = ContinuousMap.const _ (base k) := by
  obtain ⟨i, hi⟩ := hz
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  exact localized_eq_base_of_angle_one k (R y) z hi

def faceLoop (k : ι) {R : Boundary ι → Boundary ι} (hR : Continuous R) (n : ι → ℤ) :
    MapLoop ι (Boundary ι) (ι → ℂ) (base k) :=
  powerLoop (basedMap k R hR) (basedMap_based k hR) n

theorem faceLoop_apply (k : ι) {R : Boundary ι → Boundary ι} (hR : Continuous R)
    (n : ι → ℤ) (u : I^ι) (y : Boundary ι) : (faceLoop k hR n u y : ι → ℂ) =
      localized k (R y) (fun i => Circle.exp ((2*Real.pi)*(u i : ℝ)) ^ n i) := by
  change ((powerLoop (basedMap k R hR) (basedMap_based k hR) n) u y : ι → ℂ) = _
  rw [powerLoop_apply]
  change localized k (R y) _ = _
  apply congrArg (localized k (R y))
  funext i
  exact angle_eq_zpow _ _

theorem faceLoop_homotopic (k : ι) (R : I × Boundary ι → Boundary ι) (hR : Continuous R)
    (h0 : ∀ y, R (0,y) = y) (n : ι → ℤ) :
    GenLoop.Homotopic (faceLoop k continuous_id n)
      (faceLoop k (hR.comp ((continuous_const : Continuous (fun _ : Boundary ι => (1 : I))).prodMk continuous_id)) n) := by
  let Z (u : I^ι) (i : ι) := Circle.exp ((2*Real.pi)*(u i : ℝ)) ^ n i
  have hz : Continuous Z :=
    continuous_pi fun i => (Circle.exp.continuous.comp (continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply i)))).zpow _
  let F (q : (I × I^ι) × Boundary ι) : Punctured (ι → ℂ) :=
    ⟨localized k (R (q.1.1,q.2)) (Z q.1.2), localized_ne_zero _ _ _⟩
  have hc : Continuous F := by
    exact ((continuous_localized k).comp
      ((hR.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (hz.comp (continuous_snd.comp continuous_fst)))).subtype_mk _
  refine ⟨⟨(⟨F,hc⟩ : C((I × I^ι) × Boundary ι, Punctured (ι → ℂ))).curry, ?_, ?_⟩, ?_⟩
  · intro u
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    change localized k (R (0,y)) (Z u) = _
    rw [h0]
    exact (faceLoop_apply k continuous_id n u y).symm
  · intro u
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    change localized k (R (1,y)) (Z u) = _
    exact (faceLoop_apply k (hR.comp ((continuous_const : Continuous
      (fun _ : Boundary ι => (1 : I))).prodMk continuous_id)) n u y).symm
  · intro t u hu
    apply ContinuousMap.ext
    intro y
    change F ((t,u),y) = faceLoop k continuous_id n u y
    rw [GenLoop.boundary (faceLoop k continuous_id n) _ hu]
    apply Subtype.ext
    obtain ⟨i, hi⟩ := hu
    have hz1 : Z u i = 1 := by
      rcases hi with h | h
      · simp [Z,h]
      · simpa [Z,h] using congrArg (· ^ n i) (Circle.exp_int_mul_two_pi 1)
    exact localized_eq_base_of_angle_one k _ _ hz1

variable [Nontrivial ι]

abbrev Rotations (ι : Type) [Fintype ι] := ι → I × Boundary ι → Boundary ι

def Exponents (a b : ι → ℕ) (c : ι → ℤ) (j : Option ι) (i : ι) : ℤ :=
  match j with
  | none => b i
  | some j => if i = j then (a i : ℤ)*c i else 1

def faces (a b : ι → ℕ) (c : ι → ℤ) (k : ι) (R : Rotations ι)
    (hR : ∀ i, Continuous (R i)) (j : Option ι) :
    MapLoop ι (Boundary ι) (ι → ℂ) (base k) :=
  match j with
  | none => faceLoop k continuous_id (Exponents a b c none)
  | some i => faceLoop k ((hR i).comp ((continuous_const : Continuous (fun _ : Boundary ι => (1 : I))).prodMk continuous_id))
      (Exponents a b c (some i))

theorem on_face_of_deviation (a b : ι → ℕ) (c : ι → ℤ) (k : ι) (R : Rotations ι)
    (hR : ∀ i, Continuous (R i)) (hf : ∀ i y, (R i (1,y)).1 k = -y.1 i)
    (hs : ∀ i y j, j ≠ i → ∃ l ≠ k, |(R i (1,y)).1 l| = |y.1 j|)
    {j : Option ι} {u : I^ι} {y : Boundary ι}
    (hn : faces a b c k R hR j u y ≠ base k) :
    (match j with
    | none => y.1 k = 1 ∧ ∀ i ≠ k, |y.1 i| < 1
    | some i => y.1 i = -1 ∧ ∀ j ≠ i, |y.1 j| < 1) := by
  cases j with
  | none =>
    apply face_of_bump_ne_zero k y
      (fun i => Circle.exp ((2*Real.pi)*(u i : ℝ)) ^ (b i : ℤ))
    intro hz
    apply hn
    apply Subtype.ext
    change (faceLoop k continuous_id (Exponents a b c none) u y : ι → ℂ) = _
    rw [faceLoop_apply]
    dsimp [Exponents]
    unfold localized
    rw [hz, zero_smul, add_zero]
    rfl
  | some i =>
    let z (j : ι) := Circle.exp ((2*Real.pi)*(u j : ℝ)) ^ Exponents a b c (some i) j
    have hb : bump k (radialVector (R i (1,y)) z) ≠ 0 := by
      intro hz
      apply hn
      apply Subtype.ext
      change (faceLoop k ((hR i).comp ((continuous_const : Continuous (fun _ : Boundary ι => (1 : I))).prodMk continuous_id))
        (Exponents a b c (some i)) u y : ι → ℂ) = _
      rw [faceLoop_apply]
      change localized k (R i (1,y)) z = _
      simp [localized, hz, base]
    obtain ⟨h1,h2⟩ := face_of_bump_ne_zero k _ z hb
    rw [hf] at h1
    refine ⟨by linarith only [h1], fun j hj => ?_⟩
    obtain ⟨l,hl,he⟩ := hs i y j hj
    exact he ▸ h2 l hl

theorem disjoint_faces (a b : ι → ℕ) (c : ι → ℤ) (k : ι) (R : Rotations ι)
    (hR : ∀ i, Continuous (R i)) (hf : ∀ i y, (R i (1,y)).1 k = -y.1 i)
    (hs : ∀ i y j, j ≠ i → ∃ l ≠ k, |(R i (1,y)).1 l| = |y.1 j|) :
    Pairwise fun i j => DisjointDeviations (faces a b c k R hR i) (faces a b c k R hR j) := by
  intro i j hij u v y
  by_contra! h
  have A := on_face_of_deviation a b c k R hR hf hs h.1
  have B := on_face_of_deviation a b c k R hR hf hs h.2
  cases i <;> cases j
  · exact hij rfl
  · rename_i j
    by_cases he : j = k
    · subst j; linarith only [A.1,B.1]
    · have hh := A.2 j he
      rw [B.1] at hh
      norm_num at hh
  · rename_i i
    by_cases he : i = k
    · subst i; linarith only [A.1,B.1]
    · have hh := B.2 i he
      rw [A.1] at hh
      norm_num at hh
  · rename_i i j
    have hh := A.2 j (fun he => hij (congrArg some he.symm))
    rw [B.1] at hh
    norm_num at hh

private theorem prod_update_exponents (a b : ι → ℕ) (c : ι → ℤ) (i : ι) :
    (∏ j, Exponents a b c (some i) j) = (a i : ℤ) * c i := by
  rw [Finset.prod_eq_single i (fun j _ h => by simp [Exponents, h])
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp [Exponents]

theorem faces_nullhomotopic (a b : ι → ℕ) (c : ι → ℤ) (k : ι) (R : Rotations ι)
    (hR : ∀ i, Continuous (R i)) (h0 : ∀ i y, R i (0,y) = y)
    (hdisj : Pairwise fun i j => DisjointDeviations (faces a b c k R hR i) (faces a b c k R hR j))
    (hbal : (∏ i, (b i : ℤ)) + ∑ i, (a i : ℤ) * c i = 0) :
    GenLoop.Homotopic GenLoop.const (finiteJoin (faces a b c k R hR) hdisj Finset.univ) := by
  let g := classOf (faceLoop k continuous_id (fun _ : ι => 1))
  have hcls (j : Option ι) : classOf (faces a b c k R hR j) = g ^ (∏ i, Exponents a b c j i) := by
    cases j with
    | none => exact powerLoop_class _ _ _
    | some i =>
      calc
        _ = classOf (faceLoop k continuous_id (Exponents a b c (some i))) :=
          (Quotient.sound (faceLoop_homotopic k (R i) (hR i) (h0 i) _)).symm
        _ = _ := powerLoop_class _ _ _
  have hsum : (∑ j, ∏ i, Exponents a b c j i) = 0 := by
    rw [Fintype.sum_option]
    simp only [prod_update_exponents]
    exact hbal
  have hpow (s : Finset (Option ι)) :
      (∏ j ∈ s, g ^ (∏ i, Exponents a b c j i)) =
        g ^ (∑ j ∈ s, ∏ i, Exponents a b c j i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]
  have he := finiteJoin_class (faces a b c k R hR) hdisj Finset.univ
  simp_rw [hcls] at he
  rw [hpow, hsum, zpow_zero, HomotopyGroup.one_def] at he
  exact Quotient.exact he.symm

def angles (u : I^ι) (i : ι) : Circle := Circle.exp ((2*Real.pi)*(u i : ℝ))

theorem foldedConeMap_toDisk (a b : ι → ℕ) (y : Boundary ι) (u : I^ι) (i : ι) :
    (toDisk (foldedConeMap a b 1 y u i) : ℂ) =
      radialVector y (fun i => angles u i ^ b i) i := by
  change ((1+(1:I).1*y.1 i)/2) • ((angles u i : Circle) : ℂ) ^ b i =
    height y i • (((angles u i ^ b i : Circle)) : ℂ)
  rw [show (((angles u i ^ b i : Circle)) : ℂ) = ((angles u i : Circle) : ℂ) ^ b i from
    map_pow Circle.coeHom _ _]
  simp [height]

theorem faces_none_apply (a b : ι → ℕ) (c : ι → ℤ) (k : ι) (R : Rotations ι)
    (hR : ∀ i, Continuous (R i)) (u : I^ι) (y : Boundary ι) :
    (faces a b c k R hR none u y : ι → ℂ) =
      localized k y (fun i => angles u i ^ b i) := by
  change (faceLoop k continuous_id (Exponents a b c none) u y : ι → ℂ) = _
  rw [faceLoop_apply]
  simp [Exponents, angles]

theorem faces_some_apply (a b : ι → ℕ) (c : ι → ℤ) (k : ι) (R : Rotations ι)
    (hR : ∀ i, Continuous (R i)) (j : ι) (u : I^ι) (y : Boundary ι) :
    (faces a b c k R hR (some j) u y : ι → ℂ) =
      localized k (R j (1,y)) (fun i => angles u i ^ Exponents a b c (some j) i) :=
  faceLoop_apply k ((hR j).comp ((continuous_const : Continuous (fun _ : Boundary ι => (1 : I))).prodMk continuous_id)) _ _ _

theorem faces_invariant (a b : ι → ℕ) (c : ι → ℤ) (k : ι) (R : Rotations ι)
    (hR : ∀ i, Continuous (R i)) (hf : ∀ i y, (R i (1,y)).1 k = -y.1 i)
    (hs : ∀ i y j, j ≠ i → ∃ l ≠ k, |(R i (1,y)).1 l| = |y.1 j|)
    (y : Boundary ι) (u v : I^ι)
    (h : foldedConeMap a b 1 y u = foldedConeMap a b 1 y v) (j : Option ι) :
    faces a b c k R hR j u y = faces a b c k R hR j v y := by
  cases j with
  | none =>
    apply Subtype.ext
    rw [faces_none_apply, faces_none_apply]
    have he : radialVector y (fun i => angles u i ^ b i) =
        radialVector y (fun i => angles v i ^ b i) := by
      funext i
      rw [← foldedConeMap_toDisk, ← foldedConeMap_toDisk, h]
    unfold localized
    rw [he]
  | some j =>
    by_cases hh : y.1 j = -1 ∧ ∀ i ≠ j, |y.1 i| < 1
    · obtain ⟨hj,hnot⟩ := hh
      apply Subtype.ext
      rw [faces_some_apply, faces_some_apply]
      apply congrArg (localized k (R j (1,y)))
      funext i
      have hmap := (project_eq_iff (a i) (b i) _ _).mp (congrFun h i)
      have ht : (radialHeight 1 y i : ℝ) = height y i := by simp [radialHeight,height]
      have hpow : (if height y i = 0 then angles u i ^ a i = angles v i ^ a i
        else if height y i = 1 then angles u i ^ b i = angles v i ^ b i
        else angles u i = angles v i) := by
        have he := hmap.2
        change (if (radialHeight 1 y i : ℝ) = 0 then _ else if (radialHeight 1 y i : ℝ) = 1 then _ else _) at he
        rw [ht] at he
        exact he
      by_cases hi : i = j
      · subst i
        have hzero : height y j = 0 := by simp [height,hj]
        rw [if_pos hzero] at hpow
        rw [Exponents, if_pos rfl, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hpow]
      · obtain ⟨hl,hu⟩ := abs_lt.mp (hnot i hi)
        have h0 : height y i ≠ 0 := by unfold height; linarith only [hl]
        have h1 : height y i ≠ 1 := by unfold height; linarith only [hu]
        rw [if_neg h0, if_neg h1] at hpow
        rw [hpow]
    · have he (w : I^ι) : faces a b c k R hR (some j) w y = base k := by
        by_contra hn
        exact hh (on_face_of_deviation a b c k R hR hf hs hn)
      rw [he,he]

theorem joined_at_top (a b : ι → ℕ) (c : ι → ℤ) (k : ι) (R : Rotations ι)
    (hR : ∀ i, Continuous (R i)) (hf : ∀ i y, (R i (1,y)).1 k = -y.1 i)
    (hs : ∀ i y j, j ≠ i → ∃ l ≠ k, |(R i (1,y)).1 l| = |y.1 j|)
    (hdisj : Pairwise fun i j => DisjointDeviations (faces a b c k R hR i) (faces a b c k R hR j))
    {y : Boundary ι} (u : I^ι) {j : ι} (hj : y.1 j = 1) :
    (finiteJoin (faces a b c k R hR) hdisj Finset.univ u y : ι → ℂ) =
      localized k y (fun i => angles u i ^ b i) := by
  classical
  have he (i : ι) : faces a b c k R hR (some i) u y = base k := by
    by_contra hn
    obtain ⟨hi,hnot⟩ := on_face_of_deviation a b c k R hR hf hs hn
    by_cases hji : j = i
    · subst j
      linarith only [hi,hj]
    · have hh := hnot j hji
      rw [hj, abs_one] at hh
      exact lt_irrefl _ hh
  rw [finiteJoin_apply]
  rw [Fintype.sum_option]
  simp only [he, sub_self, Finset.sum_const_zero, add_zero, add_sub_cancel]
  exact faces_none_apply a b c k R hR u y


end

end KKM.FoldedAnnulus.HeightBoundary
