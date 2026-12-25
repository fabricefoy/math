import SprayAuxiliaryOverlap

/-! The covariance disk for the two-component profile, and an obstruction to
saturating its scalar bound with three-generator recipes. -/

open scoped BigOperators unitInterval Topology

namespace KKM.SprayRecipeCovariance

noncomputable section

open KKM.SprayAuxiliaryOverlap (speedSq scalarProfile auxProfile scalarQuad)

def directionY (x y : ℝ) : ℝ := y^2 / speedSq x y

def directionXY (x y : ℝ) : ℝ := x*y / speedSq x y

/-- Weighted directions on a circle encode both profiles. At a zero split
the direction variables are zero and the weight is zero. -/
theorem direction_moments (x y : ℝ) :
    let S := speedSq x y
    let p := directionY x y
    let q := directionXY x y
    p^2+q^2=p ∧ S*p=y^2 ∧ S*q=x*y ∧
      S*q^2=scalarProfile x y ∧ S*p*q=auxProfile x y := by
  dsimp [directionY, directionXY]
  by_cases hs : speedSq x y = 0
  · have hx2 : x^2 = 0 := by
      unfold speedSq at hs
      nlinarith only [hs, sq_nonneg x, sq_nonneg y]
    have hy2 : y^2 = 0 := by
      unfold speedSq at hs
      nlinarith only [hs, sq_nonneg x, sq_nonneg y]
    simp [pow_eq_zero hx2, pow_eq_zero hy2, scalarProfile, auxProfile]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { failIfUnchanged := false }) only [scalarProfile, auxProfile] <;>
      field_simp [hs] <;> simp (config := { failIfUnchanged := false }) only [speedSq] <;> ring

private theorem weighted_center {ι : Type*} (s : Finset ι) (w p q : ι → ℝ)
    {V P Q : ℝ} (hV : V ≠ 0)
    (hv : (∑ i ∈ s, w i) = V) (hp : (∑ i ∈ s, w i*p i) = P)
    (hq : (∑ i ∈ s, w i*q i) = Q) :
    (∑ i ∈ s, w i*(p i-P/V)*(q i-Q/V)) = (∑ i ∈ s, w i*p i*q i)-P*Q/V := by
  calc
    _ = (∑ i ∈ s, w i*p i*q i)-(P/V)*(∑ i ∈ s, w i*q i)-
        (Q/V)*(∑ i ∈ s, w i*p i)+(P/V)*(Q/V)*(∑ i ∈ s, w i) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = _ := by rw [hv, hp, hq]; field_simp; ring

private theorem weighted_cs {ι : Type*} (s : Finset ι) (w p q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i*p i*q i)^2 ≤
      (∑ i ∈ s, w i*p i*p i)*(∑ i ∈ s, w i*q i*q i) := by
  let f i := √(w i)*p i
  let g i := √(w i)*q i
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hprod (p q : ι → ℝ) :
      ∑ i ∈ s, (√(w i)*p i)*(√(w i)*q i) = ∑ i ∈ s, w i*p i*q i := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = (√(w i))^2*p i*q i := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i hi)]
  simp only [f, g, pow_two] at h ⊢
  simpa only [hprod] using h

/-- The two normal coordinates of every finite weighted list of split
directions lie in a disk determined by the horizontal second moments. -/
theorem covariance_disk {ι : Type*} (s : Finset ι) (w p q : ι → ℝ)
    {V Y C A z : ℝ} (hV : 0 < V)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hcircle : ∀ i ∈ s, (p i)^2+(q i)^2=p i)
    (hv : (∑ i ∈ s, w i) = V) (hy : (∑ i ∈ s, w i*p i) = Y)
    (hc : (∑ i ∈ s, w i*q i) = C)
    (ha : (∑ i ∈ s, w i*p i*q i) = A)
    (hz : (∑ i ∈ s, w i*q i*q i) = z) :
    0 ≤ Y-Y^2/V-z ∧ 0 ≤ z-C^2/V ∧
      (A-Y*C/V)^2 ≤ (Y-Y^2/V-z)*(z-C^2/V) := by
  have hpy : (∑ i ∈ s, w i*p i*p i) = Y-z := by
    have h : (∑ i ∈ s, (w i*p i*p i+w i*q i*q i)) = ∑ i ∈ s, w i*p i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (by nlinarith only [congrArg (w i * ·) (hcircle i hi)])
    rw [Finset.sum_add_distrib, hy, hz] at h
    linarith only [h]
  let P i := p i-Y/V
  let Q i := q i-C/V
  have hPP : (∑ i ∈ s, w i*P i*P i) = Y-Y^2/V-z := by
    simp only [P, weighted_center s w p p hV.ne' hv hy hy, hpy]
    ring
  have hQQ : (∑ i ∈ s, w i*Q i*Q i) = z-C^2/V := by
    simp only [Q, weighted_center s w q q hV.ne' hv hc hc, hz]
    ring
  have hPQ : (∑ i ∈ s, w i*P i*Q i) = A-Y*C/V := by
    simp only [P, Q, weighted_center s w p q hV.ne' hv hy hc, ha]
  have hn (f : ι → ℝ) : 0 ≤ ∑ i ∈ s, w i*f i*f i := Finset.sum_nonneg fun i hi ↦ by
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  exact ⟨hPP ▸ hn P, hQQ ▸ hn Q, by simpa only [hPP, hQQ, hPQ] using weighted_cs s w P Q hw⟩

/-- The two intersections of a line through an interior mean with the
direction circle give a centered covariance of rank one. -/
private theorem chord_law {m n x y : ℝ} (hD : 0 < m-m^2-n^2)
    (hunit : x^2+y^2=1) :
    ∃ w p q : Fin 2 → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∀ i, (p i)^2+(q i)^2=p i) ∧
      (∑ i, w i)=1 ∧ (∑ i, w i*p i)=m ∧ (∑ i, w i*q i)=n ∧
      (∑ i, w i*p i*q i)=m*n+(m-m^2-n^2)*x*y ∧
      (∑ i, w i*(q i)^2)=n^2+(m-m^2-n^2)*y^2 := by
  let D := m-m^2-n^2
  let b := (m-1/2)*x+n*y
  let r := Real.sqrt (b^2+D)
  have hr : r^2 = b^2+D := Real.sq_sqrt (by positivity)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hab : |b| < r := by
    apply (sq_lt_sq₀ (abs_nonneg b) hr₀).mp
    rw [sq_abs,hr]
    exact lt_add_of_pos_right _ hD
  let a := r-b
  let c := r+b
  have ha : 0 < a := sub_pos.mpr ((le_abs_self b).trans_lt hab)
  have hc : 0 < c := by dsimp [c]; linarith only [(neg_le_abs b).trans_lt hab]
  have hac : 0 < a+c := add_pos ha hc
  have hp : a*c=D := by dsimp [a,c]; nlinarith only [hr]
  let mass := c/(a+c)
  have hmass : 0 ≤ mass := div_nonneg hc.le hac.le
  have hmass₁ : mass ≤ 1 := (div_le_iff₀ hac).mpr (by linarith)
  have hmasst : mass*(a+c)=c := div_mul_cancel₀ _ hac.ne'
  have hmean : mass*a+(1-mass)*(-c)=0 := by linarith only [hmasst]
  have hsecond : mass*a^2+(1-mass)*(-c)^2=D := by
    linear_combination (a-c)*hmean+hp
  have onCircle (t : ℝ) (ht : t^2+2*b*t=D) :
      (m+t*x)^2+(n+t*y)^2=m+t*x := by
    dsimp only [D,b] at ht
    linear_combination ht+t^2*hunit
  have haCircle := onCircle a (by dsimp [a]; nlinarith only [hr])
  have hcCircle := onCircle (-c) (by dsimp [c]; nlinarith only [hr])
  refine ⟨![mass,1-mass], ![m+a*x,m+(-c)*x], ![n+a*y,n+(-c)*y],
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [hmass, sub_nonneg.mpr hmass₁]
  · intro i
    fin_cases i
    · simpa using haCircle
    · simpa using hcCircle
  all_goals simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ring
  · linear_combination x*hmean
  · linear_combination y*hmean
  · change _ = m*n+D*x*y
    linear_combination (m*y+n*x)*hmean+(x*y)*hsecond
  · change _ = n^2+D*y^2
    linear_combination (2*n*y)*hmean+y^2*hsecond

/-- A covariance in the disk with positive first centered variance is
represented by a mixture of two chord laws. There are at most four atoms. -/
private theorem disk_moment_law_pos {m n a z : ℝ} (hD : 0 < m-m^2-n^2)
    (hp : 0 < m-m^2-z) (hc : (a-m*n)^2 ≤ (m-m^2-z)*(z-n^2)) :
    ∃ w p q : Fin 2 ⊕ Fin 2 → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∀ i, (p i)^2+(q i)^2=p i) ∧
      (∑ i, w i)=1 ∧ (∑ i, w i*p i)=m ∧ (∑ i, w i*q i)=n ∧
      (∑ i, w i*p i*q i)=a ∧ (∑ i, w i*(q i)^2)=z := by
  let D := m-m^2-n^2
  let P := m-m^2-z
  let B := a-m*n
  let T := Real.sqrt (P^2+B^2)
  have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
  have hTsq : T^2=P^2+B^2 := Real.sq_sqrt (by positivity)
  let x := P/T
  let y := B/T
  have hxy : x^2+y^2=1 := by
    dsimp [x,y]
    rw [div_pow,div_pow,← add_div,← hTsq,div_self (pow_ne_zero _ hT.ne')]
  let mass := T^2/(P*D)
  have hPD : 0 < P*D := mul_pos hp hD
  have hmass : 0 ≤ mass := div_nonneg (sq_nonneg _) hPD.le
  have hmass₁ : mass ≤ 1 := by
    apply (div_le_iff₀ hPD).mpr
    rw [hTsq,one_mul]
    change B^2 ≤ P*(z-n^2) at hc
    have he : P+z-n^2=D := by dsimp [P,D]; ring
    calc
      P^2+B^2 ≤ P^2+P*(z-n^2) := add_le_add_left hc _
      _ = P*D := by linear_combination P*he
  have hmixed : mass*D*x*y=B := by
    dsimp [mass,x,y]
    field_simp [hT.ne', hp.ne', hD.ne']
    ring
  have hvar : mass*D*y^2+(1-mass)*D=z-n^2 := by
    have hx : mass*D*x^2=P := by
      dsimp [mass,x]
      field_simp [hT.ne', hp.ne', hD.ne']
      ring
    calc
      _ = D-mass*D*x^2 := by linear_combination mass*D*hxy
      _ = _ := by rw [hx]; dsimp [D,P]; ring
  obtain ⟨w₀,p₀,q₀,hw₀,hc₀,hs₀,hm₀,hn₀,ha₀,hz₀⟩ := chord_law hD hxy
  obtain ⟨w₁,p₁,q₁,hw₁,hc₁,hs₁,hm₁,hn₁,ha₁,hz₁⟩ :=
    chord_law (x:=0) (y:=1) hD (by norm_num)
  refine ⟨Sum.elim (fun i => mass*w₀ i) (fun i => (1-mass)*w₁ i),
    Sum.elim p₀ p₁, Sum.elim q₀ q₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | inl i => exact mul_nonneg hmass (hw₀ i)
    | inr i => exact mul_nonneg (sub_nonneg.mpr hmass₁) (hw₁ i)
  · intro i
    cases i with
    | inl i => exact hc₀ i
    | inr i => exact hc₁ i
  all_goals
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum]
  · rw [hs₀,hs₁]; ring
  · rw [hm₀,hm₁]; ring
  · rw [hn₀,hn₁]; ring
  · simp only [← mul_assoc, ha₀, ha₁, mul_zero, zero_mul, add_zero]
    change mass*(m*n+D*x*y)+(1-mass)*m*n=a
    have he : a=m*n+B := by dsimp [B]; ring
    linear_combination hmixed-he
  · rw [hz₀,hz₁]
    simp only [one_pow, mul_one]
    linear_combination hvar

/-- The disk conditions suffice for the isolated direction moment
problem, including the degenerate first variance on its boundary. -/
theorem disk_moment_law {m n a z : ℝ} (hD : 0 < m-m^2-n^2)
    (hp : 0 ≤ m-m^2-z) (hc : (a-m*n)^2 ≤ (m-m^2-z)*(z-n^2)) :
    ∃ w p q : Fin 2 ⊕ Fin 2 → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∀ i, (p i)^2+(q i)^2=p i) ∧
      (∑ i, w i)=1 ∧ (∑ i, w i*p i)=m ∧ (∑ i, w i*q i)=n ∧
      (∑ i, w i*p i*q i)=a ∧ (∑ i, w i*(q i)^2)=z := by
  rcases hp.eq_or_lt with hz | hpos
  · have ha : a=m*n := by rw [← hz,zero_mul] at hc; nlinarith only [hc]
    obtain ⟨w,p,q,hw,hc',hs,hm,hn,ha',hq⟩ :=
      chord_law (x:=0) (y:=1) hD (by norm_num)
    refine ⟨Sum.elim w (fun _ => 0), Sum.elim p (fun _ => 0),
      Sum.elim q (fun _ => 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i with
      | inl i => exact hw i
      | inr i => exact le_rfl
    · intro i
      cases i with
      | inl i => exact hc' i
      | inr i => norm_num
    all_goals simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
    · exact hs
    · exact hm
    · exact hn
    · rw [ha',ha]; ring
    · rw [hq]; nlinarith only [hz]
  · exact disk_moment_law_pos hD hpos hc

/-- Each atom on the direction circle arises from a horizontal unit vector. -/
theorem circle_direction {p q : ℝ} (hcircle : p^2+q^2=p) :
    ∃ x y : ℝ, speedSq x y=1 ∧ directionY x y=p ∧ directionXY x y=q := by
  have hp : 0 ≤ p := by nlinarith only [hcircle,sq_nonneg p,sq_nonneg q]
  rcases hp.eq_or_lt with hp | hp
  · rw [← hp] at hcircle
    have hq : q=0 := by nlinarith only [hcircle]
    exact ⟨1,0,by norm_num [speedSq],by norm_num [directionY,speedSq,← hp],
      by norm_num [directionXY,speedSq,hq]⟩
  · let y := Real.sqrt p
    have hy : 0 < y := Real.sqrt_pos.2 hp
    have hy2 : y^2=p := Real.sq_sqrt hp.le
    let x := q/y
    have hs : speedSq x y=1 := by
      change (q/y)^2+y^2=1
      rw [div_pow,hy2]
      field_simp [hp.ne']
      nlinarith only [hcircle]
    refine ⟨x,y,hs,by rw [directionY,hs,div_one,hy2],?_⟩
    rw [directionXY,hs,div_one]
    exact div_mul_cancel₀ _ hy.ne'

/-- The fourth harmonic of a unit split has these two coordinates in
the frame of the original profiles. -/
theorem circle_fourth_coordinates {p q : ℝ} (hcircle : p^2+q^2=p) :
    (1-2*p)^2-(2*q)^2=1-8*q^2 ∧
    2*(1-2*p)*(2*q)=4*q-8*p*q := by
  constructor
  · linear_combination 4*hcircle
  · ring

/-- Keeping one auxiliary normal coordinate at both projections makes
the prescribed scalar difference the entire displacement. -/
theorem common_aux_has_slack {Hm Hp K L d : ℝ} (hd : 0 < d) (hKL : K < L)
    (hheight : |Hp-Hm| ≤ 2*K*d) :
    Real.sqrt ((0:ℝ)^2+(Hp-Hm)^2) < 2*L*d := by
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq_eq_abs]
  exact hheight.trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hKL (by norm_num)) hd)

/-- The quadratic majorant defect equals the square of the signed direction
deviation, with the horizontal squared speed as weight. -/
theorem scalar_defect (k x y : ℝ) :
    speedSq x y*(scalarQuad k x y-scalarProfile x y) =
      (k*speedSq x y-y^2)^2 := by
  by_cases hs : speedSq x y = 0
  · have hy2 : y^2 = 0 := by
      unfold speedSq at hs
      nlinarith only [hs, sq_nonneg x, sq_nonneg y]
    simp [hs, hy2]
  · unfold scalarQuad scalarProfile
    rw [mul_sub, mul_div_cancel₀ _ hs]
    unfold speedSq
    ring

/-- Coordinates in the two directions where the quadratic majorant touches
the scalar profile. -/
theorem contact_factor {k c s : ℝ} (hc : c^2=1-k) (hs : s^2=k) (r t : ℝ) :
    k * speedSq (c*(r+t)) (s*(r-t))-(s*(r-t))^2 = 4*k*(1-k)*r*t := by
  unfold speedSq
  rw [mul_pow, mul_pow, hc, hs]
  ring

/-- A nonzero barrier at the root forces a positive scalar gap if its
chord defect is charged to mixed directional displacement. -/
theorem barrier_budget {ι : Type*} (s : Finset ι) (w S B : ι → ℝ)
    {F K : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hS : ∀ i ∈ s, 0 ≤ S i)
    (hB : ∀ i ∈ s, 0 ≤ B i)
    (hF : F ≤ K*(∑ i ∈ s, w i*√(S i*B i))) (hF₀ : 0 ≤ F) :
    F^2 ≤ K^2*(∑ i ∈ s, w i*S i)*(∑ i ∈ s, w i*B i) := by
  have hf : ∀ i ∈ s, 0 ≤ w i*S i := fun i hi ↦ mul_nonneg (hw i hi) (hS i hi)
  have hg : ∀ i ∈ s, 0 ≤ w i*B i := fun i hi ↦ mul_nonneg (hw i hi) (hB i hi)
  have hsquare : ∀ i ∈ s, (w i*√(S i*B i))^2 = (w i*S i)*(w i*B i) := by
    intro i hi
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hS i hi) (hB i hi))]
    ring
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s hf hg hsquare
  calc
    _ ≤ (K*(∑ i ∈ s, w i*√(S i*B i)))^2 := pow_le_pow_left₀ hF₀ hF 2
    _ ≤ _ := by rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg K)

/-- The signed first moment restores the absolute split cost from its negative part. -/
theorem signed_barrier_budget_of_mean {ι : Type*} (S : Finset ι) (w B : ι → ℝ)
    {F M : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hmean : (∑ i ∈ S, w i*B i)=M)
    (hF : F ≤ ∑ i ∈ S, w i*max 0 (-B i)) :
    (max 0 (2*F+M))^2 ≤ (∑ i ∈ S, w i)*(∑ i ∈ S, w i*(B i)^2) := by
  have habs : (∑ i ∈ S, w i*|B i|)=M+2*(∑ i ∈ S, w i*max 0 (-B i)) := by
    have hid : (∑ i ∈ S, w i*|B i|)=
        (∑ i ∈ S, w i*B i)+2*(∑ i ∈ S, w i*max 0 (-B i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases le_total 0 (B i) with h | h
      · rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h)]
        ring
      · rw [abs_of_nonpos h,max_eq_right (neg_nonneg.mpr h)]
        ring
    rwa [hmean] at hid
  have hcs := weighted_cs S w (fun i => |B i|) (fun _ => 1) hw
  simp only [mul_one] at hcs
  have hsq : (∑ i ∈ S, w i * |B i| * |B i|)=∑ i ∈ S, w i*(B i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← sq, sq_abs]
  rw [hsq,mul_comm] at hcs
  have hh : max 0 (2*F+M) ≤ (∑ i ∈ S, w i*|B i|) :=
    max_le (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (abs_nonneg _))
      (by linarith only [hF,habs])
  exact (pow_le_pow_left₀ (le_max_left _ _) hh 2).trans hcs

/-- The mean-zero specialization of the signed bound. -/
theorem signed_barrier_budget {ι : Type*} (S : Finset ι) (w B : ι → ℝ)
    {F : ℝ} (hF₀ : 0 ≤ F) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hmean : (∑ i ∈ S, w i*B i)=0)
    (hF : F ≤ ∑ i ∈ S, w i*max 0 (-B i)) :
    4*F^2 ≤ (∑ i ∈ S, w i)*(∑ i ∈ S, w i*(B i)^2) := by
  have h := signed_barrier_budget_of_mean S w B hw hmean hF
  rw [add_zero, max_eq_right (by positivity : 0 ≤ 2*F)] at h
  nlinarith only [h]

/-- A product of affine direction factors gives an energy affine in the
fourth moments, with the first moment fixed by the leaf covariance. -/
theorem affine_wedge_moment {ι : Type*} (S : Finset ι) (w P Q : ι → ℝ)
    {F V Y C a z l μ ν : ℝ}
    (hcircle : ∀ i ∈ S, (P i)^2+(Q i)^2=P i)
    (hW : (∑ i ∈ S, w i)=V) (hY : (∑ i ∈ S, w i*P i)=Y)
    (hC : (∑ i ∈ S, w i*Q i)=C) (hA : (∑ i ∈ S, w i*P i*Q i)=a)
    (hZ : (∑ i ∈ S, w i*(Q i)^2)=z) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hF : F ≤ ∑ i ∈ S, w i*max 0 (-(l*P i+μ*Q i+ν))) :
    (max 0 (2*F+(l*Y+μ*C+ν*V)))^2 ≤
      V*((l^2+2*l*ν)*Y+2*μ*ν*C+ν^2*V+(μ^2-l^2)*z+2*l*μ*a) := by
  have hmean : (∑ i ∈ S, w i*(l*P i+μ*Q i+ν))=l*Y+μ*C+ν*V := by
    calc
      _ = l*(∑ i ∈ S, w i*P i)+μ*(∑ i ∈ S, w i*Q i)+ν*(∑ i ∈ S, w i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [hY,hC,hW]
  have hsq : (∑ i ∈ S, w i*(l*P i+μ*Q i+ν)^2) =
      (l^2+2*l*ν)*Y+2*μ*ν*C+ν^2*V+(μ^2-l^2)*z+2*l*μ*a := by
    calc
      _ = (l^2+2*l*ν)*(∑ i ∈ S, w i*P i)+2*μ*ν*(∑ i ∈ S, w i*Q i)
          +ν^2*(∑ i ∈ S, w i)+(μ^2-l^2)*(∑ i ∈ S, w i*(Q i)^2)
          +2*l*μ*(∑ i ∈ S, w i*P i*Q i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        linear_combination l^2*w i*hcircle i hi
      _ = _ := by rw [hY,hC,hW,hZ,hA]
  simpa only [hW, hsq] using
    signed_barrier_budget_of_mean S w (fun i => l*P i+μ*Q i+ν) hw hmean hF

/-- The fixed wedge gives a fourth-moment half-plane at any projection. -/
theorem signed_wedge_moment {ι : Type*} (S : Finset ι) (w P Q : ι → ℝ)
    {F V Y C a z : ℝ}
    (hcircle : ∀ i ∈ S, (P i)^2+(Q i)^2=P i)
    (hW : (∑ i ∈ S, w i)=V) (hY : (∑ i ∈ S, w i*P i)=Y)
    (hC : (∑ i ∈ S, w i*Q i)=C) (hA : (∑ i ∈ S, w i*P i*Q i)=a)
    (hZ : (∑ i ∈ S, w i*(Q i)^2)=z) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hF : F ≤ ∑ i ∈ S, w i*max 0 (-(49*P i-2*Q i-1))) :
    (max 0 (2*F+(49*Y-2*C-V)))^2 ≤ V*(2303*Y+4*C+V-2397*z-196*a) := by
  have h := affine_wedge_moment S w P Q (l := 49) (μ := -2) (ν := -1)
    hcircle hW hY hC hA hZ hw (by convert hF using 2; ring_nf)
  convert h using 1 <;> ring_nf

/-- Changing to the profile frame gives auxiliary coefficient l² − μ². -/
theorem affine_wedge_profile_energy {V Y C Cr a z A H l μ ν : ℝ}
    (hr : V-8*z=-(4*Cr-8*A)) (hi : 4*C-8*a=V-8*H) :
    (l^2+2*l*ν)*Y+2*μ*ν*C+ν^2*V+(μ^2-l^2)*z+2*l*μ*a =
      (l^2+2*l*ν)*Y+2*μ*ν*C+ν^2*V+
      (μ^2-l^2)*(V/8+Cr/2)+2*l*μ*(C/2-V/8+H)-(μ^2-l^2)*A := by
  linear_combination ((l^2-μ^2)/8)*hr-(l*μ/4)*hi

/-- At the right disk endpoint a null energy has a negative auxiliary
coefficient, because it is positive at an interior point of the same slice. -/
theorem right_null_opposes {A Aedge B l μ : ℝ}
    (ha : A < Aedge) (hpos : 0 < B-(μ^2-l^2)*A)
    (hzero : B-(μ^2-l^2)*Aedge=0) : 0 < μ^2-l^2 := by
  by_contra! h
  nlinarith only [hpos,hzero,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ha.le)]

/-- The positivity needed for the interior comparison. -/
theorem strict_covariance_energy {p q r l μ : ℝ}
    (hp : 0 < p) (hdet : r^2 < p*q) (hnz : l ≠ 0 ∨ μ ≠ 0) :
    0 < p*l^2+2*r*l*μ+q*μ^2 := by
  by_cases hμ : μ = 0
  · simp only [hμ, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact mul_pos hp (sq_pos_of_ne_zero (hnz.resolve_right (by simp [hμ])))
  · have h := mul_pos (sq_pos_of_ne_zero hμ) (sub_pos.mpr hdet)
    have he : 0 < p*(p*l^2+2*r*l*μ+q*μ^2) := by
      nlinarith only [h,sq_nonneg (p*l+r*μ)]
    exact pos_of_mul_pos_right he hp.le

/-- The signed moment inequality gives an auxiliary upper cap. -/
theorem signed_upper_cap {V D R B A : ℝ} (hV : 0 < V) (hD : 0 < D)
    (h : R ≤ V*(B-D*A)) : A ≤ (B-R/V)/D := by
  apply (le_div_iff₀ hD).2
  have h' : R/V ≤ B-D*A := (div_le_iff₀ hV).2 (by simpa only [mul_comm] using h)
  linarith only [h']

/-- With a centered wedge, the cap improves the disk endpoint, and doubling
the intercept gives a strictly smaller cap for actual lifts. -/
theorem signed_upper_cap_center {V D B A Aedge δ : ℝ}
    (hV : 0 < V) (hD : 0 < D) (hδ : 0 < δ)
    (hzero : B-D*Aedge=0) (hstrong : 64*δ^4 ≤ V*(B-D*A)) :
    A ≤ (B-(4*δ^4)/V)/D-60*δ^4/(V*D) ∧
      (B-(4*δ^4)/V)/D = Aedge-4*δ^4/(V*D) ∧
      0 < 4*δ^4/(V*D) := by
  have h₁ := signed_upper_cap hV hD hstrong
  have h₂ : (B-(64*δ^4)/V)/D = (B-(4*δ^4)/V)/D-60*δ^4/(V*D) := by
    field_simp
    ring
  rw [h₂] at h₁
  refine ⟨h₁, ?_, by positivity⟩
  have hb : B=D*Aedge := sub_eq_zero.mp hzero
  rw [hb]
  field_simp
  ring

/-- A strict central improvement persists at both displaced projections. -/
theorem signed_upper_cap_eventually {cap edge : ℝ → ℝ}
    (hc : ContinuousAt cap 0) (he : ContinuousAt edge 0)
    {η : ℝ} (hgap : cap 0+η < edge 0) :
    ∀ᶠ d in nhds (0:ℝ), cap (-d)+η < edge (-d) ∧ cap d+η < edge d := by
  have h := (hc.add continuousAt_const).tendsto.eventually_lt he.tendsto hgap
  have hn : Filter.Tendsto (fun d : ℝ => -d) (nhds 0) (nhds 0) := by
    simpa only [id_eq, neg_zero] using (continuousAt_id : ContinuousAt (fun d : ℝ => d) 0).neg.tendsto
  exact (hn.eventually h).and h

/-- Three generator directions miss one of four quadrants. A sufficiently
small common shift, even when doubled, leaves the wedge empty at the leaves. -/
theorem three_generators_empty_wedge (r s : Fin 3 → ℝ)
    (h : ∀ i, r i ≠ 0 ∧ s i ≠ 0) :
    ∃ (ε₁ ε₂ δ : ℝ), (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ 0 < δ ∧
      ∀ i, max 0 (ε₁*r i+2*δ) * max 0 (ε₂*s i+2*δ) = 0 := by
  classical
  let code (i : Fin 3) : Bool × Bool := (decide (0 < r i), decide (0 < s i))
  have hmiss : ∃ q : Bool × Bool, ∀ i, code i ≠ q := by
    by_contra! hc
    have hsurj : Function.Surjective code := hc
    have hh := Fintype.card_le_of_surjective code hsurj
    norm_num at hh
  obtain ⟨⟨b₁,b₂⟩,hb⟩ := hmiss
  let ε (b : Bool) : ℝ := if b then 1 else -1
  let f (i : Fin 3) := min |r i| |s i|
  let m := Finset.univ.inf' Finset.univ_nonempty f
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun i _ ↦
    lt_min (abs_pos.mpr (h i).1) (abs_pos.mpr (h i).2)
  have hs (b : Bool) : ε b = 1 ∨ ε b = -1 := by cases b <;> simp [ε]
  refine ⟨ε b₁, ε b₂, m/4, hs _, hs _, by positivity, ?_⟩
  have hz (x : ℝ) (b : Bool) (hx : x ≠ 0) (hxm : m ≤ |x|)
      (hb' : decide (0 < x) ≠ b) : max 0 (ε b*x+2*(m/4)) = 0 := by
    apply max_eq_left
    cases b with
    | false =>
        have hx' : 0 < x := by by_contra! hn; simp [hn.not_lt] at hb'
        rw [abs_of_pos hx'] at hxm
        simp only [ε, Bool.false_eq_true, if_false, neg_mul, one_mul]
        linarith
    | true =>
        have hx' : x ≤ 0 := by by_contra! hp; simp [hp] at hb'
        rw [abs_of_nonpos hx'] at hxm
        simp only [ε, if_true, one_mul]
        linarith
  intro i
  have hmi : m ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
  by_cases hr : decide (0 < r i) = b₁
  · have hdiff : decide (0 < s i) ≠ b₂ := by
      intro hh
      exact hb i (Prod.ext hr hh)
    rw [hz _ _ (h i).2 (hmi.trans (min_le_right _ _)) hdiff, mul_zero]
  · rw [hz _ _ (h i).1 (hmi.trans (min_le_left _ _)) hr, zero_mul]

/-- The numerical half-plane at the barycenter. -/
theorem barycenter_signed_moment {ι : Type*} (S : Finset ι) (w P Q : ι → ℝ)
    {a z : ℝ}
    (hcircle : ∀ i ∈ S, (P i)^2+(Q i)^2=P i)
    (hW : (∑ i ∈ S, w i)=49/72) (hY : (∑ i ∈ S, w i*P i)=1/72)
    (hC : (∑ i ∈ S, w i*Q i)=0) (hA : (∑ i ∈ S, w i*P i*Q i)=a)
    (hZ : (∑ i ∈ S, w i*(Q i)^2)=z) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hF : (1:ℝ)/9 ≤ ∑ i ∈ S, w i*max 0 (-(49*P i-2*Q i-1))) :
    2397*z+196*a ≤ 98/3 - 32/441 := by
  have h := signed_wedge_moment S w P Q hcircle hW hY hC hA hZ hw hF
  norm_num [max_def] at h
  linarith only [h]

/-- A larger intercept gives another empty quadrant for the same split directions. -/
theorem wedge_intercept (x y : ℝ) :
    let f : ℝ → ℝ → ℝ := fun x y => max 0 (x-6*y+5/6)*max 0 (-x-8*y+1)
    let g : ℝ → ℝ → ℝ := fun x y => max 0 (x-6*y+1)*max 0 (-x-8*y+1)
    g (-1) 0=0 ∧ g 1 0=0 ∧ g 0 (1/4)=0 ∧ (f x y=0 ∨ f x y<g x y) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  by_cases h : 0 < max 0 (x-6*y+5/6)*max 0 (-x-8*y+1)
  · right
    have h₁ := pos_of_mul_pos_left h (le_max_left _ _)
    have h₂ := pos_of_mul_pos_right h (le_max_left _ _)
    have ha : 0 < x-6*y+5/6 := by simpa only [lt_max_iff, lt_irrefl, false_or] using h₁
    have ha' : 0 ≤ x-6*y+1 := by linarith only [ha]
    rw [max_eq_right ha.le, max_eq_right ha']
    exact mul_lt_mul_of_pos_right (by linarith) h₂
  · exact Or.inl (le_antisymm (not_lt.mp h) (by positivity))

/-- Positive definite direction covariance gives positive variance for the
linear direction functional of the wedge. -/
theorem signed_wedge_strict_variance {V Y C a z : ℝ} (hv : 0 < V)
    (hp : 0 < Y-Y^2/V-z)
    (hdet : (a-Y*C/V)^2 < (Y-Y^2/V-z)*(z-C^2/V)) :
    (49*Y-2*C-V)^2 < V*(2303*Y+4*C+V-2397*z-196*a) := by
  let p := Y-Y^2/V-z
  let b := a-Y*C/V
  let q := z-C^2/V
  change 0 < p at hp
  change b^2 < p*q at hdet
  have he : 0 < p*(2401*p-196*b+4*q) := by
    nlinarith only [sq_nonneg (49*p-2*b), hdet]
  have he' : 0 < 2401*p-196*b+4*q := pos_of_mul_pos_right he hp.le
  have hid : V*(2401*p-196*b+4*q) =
      V*(2303*Y+4*C+V-2397*z-196*a)-(49*Y-2*C-V)^2 := by
    dsimp [p,b,q]
    field_simp
    ring
  have hk := mul_pos hv he'
  rw [hid] at hk
  linarith only [hk]

/-- The stronger intercept, or positive variance when the old wedge vanishes,
makes the old test strict at the central lift. -/
theorem signed_wedge_strict_slack {F G M T : ℝ}
    (hvar : M^2 < T) (hstrong : (max 0 (2*G+M))^2 ≤ T)
    (hF : F=0 ∨ F<G) : (max 0 (2*F+M))^2 < T := by
  by_cases h : 0 < 2*F+M
  · rw [max_eq_right h.le]
    rcases hF with rfl | hFG
    · simpa only [mul_zero, zero_add] using hvar
    · have hlt : 2*F+M < 2*G+M := by linarith only [hFG]
      rw [max_eq_right (h.trans hlt).le] at hstrong
      exact (pow_lt_pow_left₀ hlt h.le (by norm_num : 2 ≠ 0)).trans_le hstrong
  · rw [max_eq_left (not_lt.mp h), zero_pow (by norm_num : 2 ≠ 0)]
    exact (sq_nonneg M).trans_lt hvar

theorem signed_wedge_at_contact {x y V Y C a z : ℝ}
    (hv : 0 < V) (hp : 0 < Y-Y^2/V-z)
    (hdet : (a-Y*C/V)^2 < (Y-Y^2/V-z)*(z-C^2/V)) :
    let F := max 0 (x-6*y+5/6)*max 0 (-x-8*y+1)
    let G := max 0 (x-6*y+1)*max 0 (-x-8*y+1)
    let M := 49*Y-2*C-V
    let T := V*(2303*Y+4*C+V-2397*z-196*a)
    (max 0 (2*G+M))^2 ≤ T → (max 0 (2*F+M))^2 < T := by
  dsimp only
  intro hg
  exact signed_wedge_strict_slack (signed_wedge_strict_variance hv hp hdet) hg
    (wedge_intercept x y).2.2.2

/-- Both continuously varying lifts pass a strict central signed bound. -/
theorem signed_wedge_eventually_pair
    {F M T : ℝ → ℝ} (hF : ContinuousAt F 0) (hM : ContinuousAt M 0)
    (hT : ContinuousAt T 0) (h₀ : (max 0 (2*F 0+M 0))^2 < T 0) :
    ∀ᶠ d in nhds (0:ℝ), (max 0 (2*F (-d)+M (-d)))^2 < T (-d) ∧
      (max 0 (2*F d+M d))^2 < T d := by
  have hl : ContinuousAt (fun d => (max 0 (2*F d+M d))^2) 0 :=
    (continuousAt_const.max ((continuousAt_const.mul hF).add hM)).pow 2
  have h := hl.tendsto.eventually_lt hT.tendsto h₀
  have hn : Filter.Tendsto (fun d : ℝ => -d) (nhds 0) (nhds 0) := by
    simpa only [id_eq, neg_zero] using (continuousAt_id : ContinuousAt (fun d : ℝ => d) 0).neg.tendsto
  exact (hn.eventually h).and h

/-- Rotation through minus pi over eight multiplies the fourth harmonic by
minus i. In the profile frame increasing the auxiliary coordinate raises
the right side of the signed wedge test. -/
theorem signed_wedge_profile_energy
    {V Y C C' a z A H : ℝ}
    (hr : V-8*z=-(4*C'-8*A)) (hi : 4*C-8*a=V-8*H) :
    2303*Y+4*C+V-2397*z-196*a =
      2303*Y-94*C+(1+196/8-2397/8)*V-2397*C'/2+2397*A-196*H := by
  linarith only [hr,hi]

/-- The maximum of the two auxiliary coordinates passes both tests at
the original scalar heights. -/
theorem signed_wedge_common_aux
    {Vl Vr Al Ar Bl Br Sl Sr : ℝ}
    (hvl : 0 ≤ Vl) (hvr : 0 ≤ Vr)
    (hl : Sl ≤ Vl*(Bl+2397*Al)) (hr : Sr ≤ Vr*(Br+2397*Ar)) :
    Sl ≤ Vl*(Bl+2397*max Al Ar) ∧ Sr ≤ Vr*(Br+2397*max Al Ar) :=
  ⟨hl.trans (mul_le_mul_of_nonneg_left (by linarith [le_max_left Al Ar]) hvl),
   hr.trans (mul_le_mul_of_nonneg_left (by linarith [le_max_right Al Ar]) hvr)⟩

/-- The shifted wedge has zero leaf values and root value one ninth. -/
theorem barycenter_wedge_values :
    let F := fun x y : ℝ => max 0 (x-6*y+1/3)*max 0 (-x-8*y+1/3)
    F (-1) (-1/12)=0 ∧ F 1 (-1/12)=0 ∧ F 0 (1/6)=0 ∧ F 0 0=1/9 := by
  norm_num [max_def]

/-- The four directions supporting the perturbation law have the
barycenter leaf covariance and positive mass on each original edge. -/
theorem barycenter_edge_law :
    let e : ℝ := 17/288
    let h : ℝ := 5/9
    let v : ℝ := 1/144
    0 < e ∧ 0 < h ∧ 0 < v ∧
    h+v+2*e=49/72 ∧ v+2*e*(1/17)=1/72 ∧
    e*(4/17)+e*(-4/17)=0 ∧
    e*(1/17)*(4/17)+e*(1/17)*(-4/17)=0 ∧
    2*e*(4/17)^2=1/153 := by
  norm_num

/-- These fourth coordinates lie on the disk boundary and have zero
energy in the direction normal to the signed wedge. -/
theorem barycenter_zero_energy :
    let a : ℝ := 4/7215
    let z : ℝ := 98/7215
    0 < z ∧ 0 < 1/72-(1/72)^2/(49/72)-z ∧
      a^2 = (1/72-(1/72)^2/(49/72)-z)*z ∧
      2397*z+196*a = 98/3 := by
  norm_num

/-- A strict disk point on the segment from the zero-variance law to
a law carrying the three edges still exceeds the signed bound. -/
theorem strict_disk_outside_signed_bound :
    let a : ℝ := (999/1000)*(4/7215)
    let z : ℝ := (999/1000)*(98/7215)+(1/1000)*(1/153)
    0 < z ∧ 0 < 1/72-(1/72)^2/(49/72)-z ∧
      a^2 < (1/72-(1/72)^2/(49/72)-z)*z ∧
      98/3-32/441 < 2397*z+196*a := by
  norm_num

/-- A product of positive parts is separately convex, with a controlled
defect for a split changing both coordinates. -/
theorem quadrant_split_one_sided (u v u' v' r s t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let f := fun x : ℝ ↦ max 0 (x-r)
    let g := fun y : ℝ ↦ max 0 (y-s)
    f ((1-t)*u+t*u')*g ((1-t)*v+t*v') ≤
      (1-t)*(f u*g v)+t*(f u'*g v')+t*(1-t)*max 0 (-((u'-u)*(v'-v))) := by
  let f := fun x : ℝ ↦ max 0 (x-r)
  let g := fun y : ℝ ↦ max 0 (y-s)
  change f ((1-t)*u+t*u')*g ((1-t)*v+t*v') ≤ _
  have h₁ := sub_nonneg.mpr ht₁
  have hβ := mul_nonneg ht₀ h₁
  have hf (r x y : ℝ) :
      max 0 ((1-t)*x+t*y-r) ≤ (1-t)*max 0 (x-r)+t*max 0 (y-r) :=
    max_le (by positivity) (by
      linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (x-r)) h₁,
        mul_le_mul_of_nonneg_left (le_max_right 0 (y-r)) ht₀])
  have habs (r x y : ℝ) : |max 0 (y-r)-max 0 (x-r)| ≤ |y-x| := by
    have h := abs_max_sub_max_le_max (0:ℝ) (y-r) 0 (x-r)
    rwa [sub_self, abs_zero, sub_sub_sub_cancel_right, max_eq_right (abs_nonneg (y-x))] at h
  have hf₀ : 0 ≤ (1-t)*f u+t*f u' := by dsimp [f]; positivity
  have hg₀ : 0 ≤ g ((1-t)*v+t*v') := le_max_left _ _
  have hprod := mul_le_mul (hf r u u') (hf s v v') hg₀ hf₀
  have habsCross : -(f u'-f u)*(g v'-g v) ≤ |(u'-u)*(v'-v)| := calc
    _ ≤ |-(f u'-f u)*(g v'-g v)| := le_abs_self _
    _ = |f u'-f u| * |g v'-g v| := by rw [abs_mul, abs_neg]
    _ ≤ |(u'-u)*(v'-v)| := by
      rw [abs_mul]
      exact mul_le_mul (habs r u u') (habs s v v') (abs_nonneg _) (abs_nonneg _)
  have hcross : -(f u'-f u)*(g v'-g v) ≤ max 0 (-((u'-u)*(v'-v))) := by
    by_cases hneg : (u'-u)*(v'-v) < 0
    · rw [abs_of_neg hneg] at habsCross
      exact habsCross.trans (le_max_right _ _)
    · have hmono (r : ℝ) : Monotone (fun x : ℝ ↦ max 0 (x-r)) :=
        fun _ _ h ↦ max_le_max_left _ (sub_le_sub_right h _)
      have hsign : 0 ≤ (f u'-f u)*(g v'-g v) := by
        rcases mul_nonneg_iff.mp (not_lt.mp hneg) with ⟨hu,hv⟩|⟨hu,hv⟩
        · exact mul_nonneg (sub_nonneg.mpr (hmono r (sub_nonneg.mp hu)))
            (sub_nonneg.mpr (hmono s (sub_nonneg.mp hv)))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono r (sub_nonpos.mp hu)))
            (sub_nonpos.mpr (hmono s (sub_nonpos.mp hv)))
      exact (by linarith only [hsign] : -(f u'-f u)*(g v'-g v) ≤ 0).trans (le_max_left _ _)
  nlinarith only [hprod, mul_le_mul_of_nonneg_left hcross hβ]

/-- A product of positive parts is separately convex, with a controlled
defect for a split changing both coordinates. -/
theorem quadrant_split (u v u' v' r s t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let f := fun x : ℝ ↦ max 0 (x-r)
    let g := fun y : ℝ ↦ max 0 (y-s)
    f ((1-t)*u+t*u')*g ((1-t)*v+t*v') ≤
      (1-t)*(f u*g v)+t*(f u'*g v')+t*(1-t)*|(u'-u)*(v'-v)| := by
  dsimp only
  apply (quadrant_split_one_sided u v u' v' r s t ht₀ ht₁).trans
  have h : max 0 (-((u'-u)*(v'-v))) ≤ |(u'-u)*(v'-v)| :=
    max_le (abs_nonneg _) (neg_le_abs _)
  exact add_le_add_left (mul_le_mul_of_nonneg_left h (mul_nonneg ht₀ (sub_nonneg.mpr ht₁))) _

/-- None of the three directions from the barycenter of the thin triangle
lies on either contact line for the covariance-optimizing scalar cap. -/
theorem barycenter_avoids_contact_lines {r : ℝ} (hr : 0 < r) :
    let k := 1/2-r*(47/49)
    1/2-r*(167/145) < k ∧ k < 1/2-r*(119/145) ∧ k < 1/2+r := by
  dsimp only
  constructor
  · linarith only [hr]
  constructor <;> linarith only [hr]

/-- In a basis of two zero lines of a binary quadratic, only the mixed
term remains. This also applies to a tilted scalar support. -/
theorem two_line_quadratic_factor (A B C a b c d r t : ℝ)
    (h₁ : A*a^2+B*a*b+C*b^2=0) (h₂ : A*c^2+B*c*d+C*d^2=0) :
    A*(a*r+c*t)^2+B*(a*r+c*t)*(b*r+d*t)+C*(b*r+d*t)^2 =
      (2*A*a*c+B*(a*d+b*c)+2*C*b*d)*r*t := by
  linear_combination r^2*h₁+t^2*h₂

/-- For the thin triangle only the base partner can point from an apex to
its opposite edge. The two other partner slopes lie outside the edge fans. -/
theorem thin_triangle_partner_slopes :
    (1-(0:ℝ))/(1+0)=1 ∧
    (1-(-1/4:ℝ))/(1+(-1/4)) > 1/4 ∧
    (1-(1/4:ℝ))/(1+(1/4)) > 0 := by
  norm_num

/-- The empty-quadrant test telescopes over an actual binary recipe. -/
theorem tree_quadrant_bound {X : Type*}
    (T : KKM.InterpolationTreeClipping.Tree X)
    (j : X → X → I → X) (x y : X → ℝ) (r s : ℝ)
    (hx : ∀ p q t, x (j p q t)=(1-(t:ℝ))*x p+(t:ℝ)*x q)
    (hy : ∀ p q t, y (j p q t)=(1-(t:ℝ))*y p+(t:ℝ)*y q)
    (hLeaves : T.LeavesIn {p | max 0 (x p-r)*max 0 (y p-s)=0}) :
    max 0 (x (T.evalJoin j)-r)*max 0 (y (T.evalJoin j)-s) ≤
      T.splitCost j (fun p q t ↦ (t:ℝ)*(1-(t:ℝ))*|(x q-x p)*(y q-y p)|) := by
  induction T with
  | leaf p =>
      change max 0 (x p-r)*max 0 (y p-s) ≤ 0
      exact (show max 0 (x p-r)*max 0 (y p-s)=0 from hLeaves).le
  | join t l r' il ir =>
      rw [KKM.InterpolationTreeClipping.Tree.evalJoin, hx, hy]
      exact (quadrant_split _ _ _ _ r s t t.2.1 t.2.2).trans
        (add_le_add_right (add_le_add
          (mul_le_mul_of_nonneg_left (il hLeaves.1) (sub_nonneg.mpr t.2.2))
          (mul_le_mul_of_nonneg_left (ir hLeaves.2) t.2.1)) _)


/-- Only the negative mixed displacement pays the empty quadrant cost. -/
theorem tree_quadrant_one_sided {X : Type*}
    (T : KKM.InterpolationTreeClipping.Tree X)
    (j : X → X → I → X) (x y : X → ℝ) (r s : ℝ)
    (hx : ∀ p q t, x (j p q t)=(1-(t:ℝ))*x p+(t:ℝ)*x q)
    (hy : ∀ p q t, y (j p q t)=(1-(t:ℝ))*y p+(t:ℝ)*y q)
    (hLeaves : T.LeavesIn {p | max 0 (x p-r)*max 0 (y p-s)=0}) :
    max 0 (x (T.evalJoin j)-r)*max 0 (y (T.evalJoin j)-s) ≤
      T.splitCost j (fun p q t ↦ (t:ℝ)*(1-(t:ℝ))*max 0 (-((x q-x p)*(y q-y p)))) := by
  induction T with
  | leaf p =>
      change max 0 (x p-r)*max 0 (y p-s) ≤ 0
      exact (show max 0 (x p-r)*max 0 (y p-s)=0 from hLeaves).le
  | join t l r' il ir =>
      rw [KKM.InterpolationTreeClipping.Tree.evalJoin, hx, hy]
      exact (quadrant_split_one_sided _ _ _ _ r s t t.2.1 t.2.2).trans
        (add_le_add_right (add_le_add
          (mul_le_mul_of_nonneg_left (il hLeaves.1) (sub_nonneg.mpr t.2.2))
          (mul_le_mul_of_nonneg_left (ir hLeaves.2) t.2.1)) _)


/-- A tree whose projected root is outside its generator set has a
positive contribution from a split between distinct generators. -/
theorem generator_edge_mass_pos {X E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : KKM.InterpolationTreeClipping.Tree X)
    (j : X → X → I → X) (v : X → E) (S : Set E) (cost : X → X → I → ℝ)
    (hproj : ∀ p q t, v (j p q t) = (1-(t:ℝ)) • v p+(t:ℝ) • v q)
    (hnonneg : ∀ p q t, 0 ≤ cost p q t)
    (hedge : ∀ p q (t : I), v p ∈ S → v q ∈ S → v p ≠ v q →
      0 < (t:ℝ) → (t:ℝ) < 1 → 0 < cost p q t)
    (hleaves : T.LeavesIn {p | v p ∈ S})
    (hroot : v (T.evalJoin j) ∉ S) : 0 < T.splitCost j cost := by
  have hnonnegTree (U : KKM.InterpolationTreeClipping.Tree X) :
      0 ≤ U.splitCost j cost := by
    induction U with
    | leaf p => exact le_rfl
    | join t l r hl hr =>
      exact add_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr t.2.2) hl) (mul_nonneg t.2.1 hr)) (hnonneg _ _ _)
  induction T with
  | leaf p => exact False.elim (hroot hleaves)
  | join t l r il ir =>
    have he := hproj (l.evalJoin j) (r.evalJoin j) t
    change v ((KKM.InterpolationTreeClipping.Tree.join t l r).evalJoin j) = _ at he
    rw [he] at hroot
    change 0 < (1-(t:ℝ))*l.splitCost j cost+(t:ℝ)*r.splitCost j cost+
      cost (l.evalJoin j) (r.evalJoin j) t
    have hl := hnonnegTree l
    have hr := hnonnegTree r
    have hcost := hnonneg (l.evalJoin j) (r.evalJoin j) t
    by_cases ht₀ : (t:ℝ) = 0
    · simp only [ht₀,sub_zero,one_smul,zero_smul,one_mul,zero_mul,add_zero] at hroot ⊢
      exact add_pos_of_pos_of_nonneg (il hleaves.1 hroot) hcost
    by_cases ht₁ : (t:ℝ) = 1
    · simp only [ht₁,sub_self,zero_smul,one_smul,zero_add] at hroot
      simpa [ht₁] using add_pos_of_pos_of_nonneg (ir hleaves.2 hroot) hcost
    have ht : 0 < (t:ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht₀)
    have ht' : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 ht₁
    by_cases hp : v (l.evalJoin j) ∈ S
    · by_cases hq : v (r.evalJoin j) ∈ S
      · have hne : v (l.evalJoin j) ≠ v (r.evalJoin j) := by
          intro h
          rw [← h,← add_smul,sub_add_cancel,one_smul] at hroot
          exact hroot hp
        exact add_pos_of_nonneg_of_pos
          (add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) hl) (mul_nonneg ht.le hr))
          (hedge _ _ t hp hq hne ht ht')
      · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr ht'.le) hl) (mul_pos ht (ir hleaves.2 hq))) hcost
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr ht') (il hleaves.1 hp)) (mul_nonneg ht.le hr)) hcost

/-- The quadratic and normal-coordinate balances used to identify the
finite split sums with a fixed leaf law. -/
theorem tree_balance {X : Type*}
    (T : KKM.InterpolationTreeClipping.Tree X)
    (j : X → X → I → X) (f : X → ℝ) (cost : X → X → I → ℝ)
    (h : ∀ p q t, f (j p q t)=(1-(t:ℝ))*f p+(t:ℝ)*f q-cost p q t) :
    T.splitCost j cost = T.average f-f (T.evalJoin j) := by
  induction T with
  | leaf p => simp [KKM.InterpolationTreeClipping.Tree.splitCost,
      KKM.InterpolationTreeClipping.Tree.average, KKM.InterpolationTreeClipping.Tree.evalJoin]
  | join t l r il ir =>
      simp only [KKM.InterpolationTreeClipping.Tree.splitCost,
        KKM.InterpolationTreeClipping.Tree.average, KKM.InterpolationTreeClipping.Tree.evalJoin,
        il, ir, h]
      ring


/-- A null test of the centered direction covariance determines all its
entries once the trace is fixed. Thus the supporting line meets the disk
in one point. -/
theorem disk_boundary_unique {g f c l m : ℝ}
    (hdet : c^2 ≤ g*f)
    (hnull : g*l^2+2*c*l*m+f*m^2=0) :
    (l^2+m^2)*g = m^2*(g+f) ∧
      (l^2+m^2)*c = -(l*m)*(g+f) := by
  have hgl : (g*l+c*m)^2 = 0 := by
    nlinarith only [sq_nonneg (g*l+c*m), mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hdet),
      congrArg (g * ·) hnull]
  have hfl : (c*l+f*m)^2 = 0 := by
    nlinarith only [sq_nonneg (c*l+f*m), mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hdet),
      congrArg (f * ·) hnull]
  have h₁ : g*l+c*m = 0 := pow_eq_zero hgl
  have h₂ : c*l+f*m = 0 := pow_eq_zero hfl
  constructor
  · linear_combination l*h₁-m*h₂
  · linear_combination m*h₁+l*h₂


/-- Rejoining a higher lift to the same apex at the same projection
preserves a strict scalar gain. The bend is identical for both joins. -/
theorem fan_gain_replay {a b apex bend t : ℝ} (hab : a < b) (ht : t < 1) :
    (1-t)*a+t*apex+bend < (1-t)*b+t*apex+bend := by
  linarith only [mul_lt_mul_of_pos_left hab (sub_pos.mpr ht)]

/-- At equality with any global scalar quadratic upper barrier, its
directional quadratic difference excludes a positive midpoint gain. -/
theorem saturated_cap_excludes_gain {hm h0 hp Um U0 Up bend major κ d : ℝ}
    (hminus : hm ≤ Um) (hplus : hp ≤ Up) (hcenter : h0 = U0)
    (hcap : (Um+Up)/2 = U0-major*d^2) (hmajor : bend ≤ major)
    (hκ : 0 < κ) (hd : 0 < d) :
    ¬ h0+κ*d^2 ≤ (hm+hp)/2+bend*d^2 := by
  intro h
  nlinarith only [hminus, hplus, hcenter, hcap, h,
    mul_nonneg (sub_nonneg.mpr hmajor) (sq_nonneg d), mul_pos hκ (sq_pos_of_pos hd)]

end

end KKM.SprayRecipeCovariance

#print axioms KKM.SprayRecipeCovariance.direction_moments
#print axioms KKM.SprayRecipeCovariance.covariance_disk
#print axioms KKM.SprayRecipeCovariance.scalar_defect
#print axioms KKM.SprayRecipeCovariance.contact_factor
#print axioms KKM.SprayRecipeCovariance.barrier_budget
#print axioms KKM.SprayRecipeCovariance.saturated_cap_excludes_gain
#print axioms KKM.SprayRecipeCovariance.quadrant_split
#print axioms KKM.SprayRecipeCovariance.barycenter_avoids_contact_lines
#print axioms KKM.SprayRecipeCovariance.two_line_quadratic_factor
#print axioms KKM.SprayRecipeCovariance.tree_quadrant_bound
#print axioms KKM.SprayRecipeCovariance.tree_balance
#print axioms KKM.SprayRecipeCovariance.disk_boundary_unique
#print axioms KKM.SprayRecipeCovariance.thin_triangle_partner_slopes
#print axioms KKM.SprayRecipeCovariance.fan_gain_replay

#print axioms KKM.SprayRecipeCovariance.disk_moment_law

#print axioms KKM.SprayRecipeCovariance.circle_direction

#print axioms KKM.SprayRecipeCovariance.circle_fourth_coordinates
#print axioms KKM.SprayRecipeCovariance.common_aux_has_slack

#print axioms KKM.SprayRecipeCovariance.generator_edge_mass_pos

#print axioms KKM.SprayRecipeCovariance.quadrant_split_one_sided
#print axioms KKM.SprayRecipeCovariance.tree_quadrant_one_sided
#print axioms KKM.SprayRecipeCovariance.signed_barrier_budget
#print axioms KKM.SprayRecipeCovariance.barycenter_signed_moment
#print axioms KKM.SprayRecipeCovariance.strict_disk_outside_signed_bound
#print axioms KKM.SprayRecipeCovariance.barycenter_wedge_values
#print axioms KKM.SprayRecipeCovariance.barycenter_edge_law
#print axioms KKM.SprayRecipeCovariance.barycenter_zero_energy

#print axioms KKM.SprayRecipeCovariance.signed_barrier_budget_of_mean
#print axioms KKM.SprayRecipeCovariance.signed_wedge_moment
#print axioms KKM.SprayRecipeCovariance.wedge_intercept
#print axioms KKM.SprayRecipeCovariance.signed_wedge_strict_variance
#print axioms KKM.SprayRecipeCovariance.signed_wedge_strict_slack
#print axioms KKM.SprayRecipeCovariance.signed_wedge_eventually_pair
#print axioms KKM.SprayRecipeCovariance.signed_wedge_at_contact
#print axioms KKM.SprayRecipeCovariance.signed_wedge_profile_energy
#print axioms KKM.SprayRecipeCovariance.signed_wedge_common_aux

#print axioms KKM.SprayRecipeCovariance.affine_wedge_moment
#print axioms KKM.SprayRecipeCovariance.affine_wedge_profile_energy
#print axioms KKM.SprayRecipeCovariance.right_null_opposes
#print axioms KKM.SprayRecipeCovariance.strict_covariance_energy
#print axioms KKM.SprayRecipeCovariance.signed_upper_cap
#print axioms KKM.SprayRecipeCovariance.signed_upper_cap_center
#print axioms KKM.SprayRecipeCovariance.signed_upper_cap_eventually
#print axioms KKM.SprayRecipeCovariance.three_generators_empty_wedge
