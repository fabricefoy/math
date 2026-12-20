import SprayFacingEndpoints

/-! Weighted finite-tree formulas for the cubic facing-displacement test. -/

open scoped unitInterval BigOperators

namespace KKM.SprayTreeCubic

open SpraySiblingResponse (Recipe root)
open SprayAuxiliaryIntervals (chord)
open InterpolationTreeClipping.Tree (LeavesIn splitCost)

noncomputable section

abbrev Plane := ℝ × ℝ

def dot (n z : Plane) : ℝ := n.1*z.1+n.2*z.2

def perp (n : Plane) : Plane := (-n.2,n.1)

/-- The split contribution after subtracting the chosen quadratic term. -/
def signedMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (q : E → ℝ) (n : Plane) (T : Recipe E Plane) : ℝ :=
  T.splitCost (fun x y t => chord P x y t)
    (fun x y t => ((t:ℝ)*(1-(t:ℝ))) * (dot n (P (y.1-x.1))-q (y.1-x.1)))

/-- Subtracting a quadratic split term from the weighted sum changes the
root functional by precisely its affine interpolant minus its root value. -/
theorem tree_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (q ℓ : E → ℝ) (n : Plane) (S : Set (E × Plane))
    (hLeaf : ∀ x ∈ S, dot n x.2 = ℓ x.1-q x.1)
    (hQ : ∀ u v (t : ℝ), (1-t)*q u+t*q v-q ((1-t) • u+t • v) = t*(1-t)*q (v-u))
    (hℓ : ∀ u v (t : ℝ), ℓ ((1-t) • u+t • v) = (1-t)*ℓ u+t*ℓ v)
    (T : Recipe E Plane) (hT : T.LeavesIn S) :
    dot n (root P T).2 = ℓ (root P T).1-q (root P T).1+signedMoment P q n T := by
  induction T with
  | leaf x =>
    change dot n x.2 = ℓ x.1-q x.1+0
    simpa using hLeaf x hT
  | join τ l r ihl ihr =>
    let a := root P l
    let b := root P r
    let t : ℝ := τ
    have hl := ihl hT.1
    have hr := ihr hT.2
    change dot n a.2 = ℓ a.1-q a.1+signedMoment P q n l at hl
    change dot n b.2 = ℓ b.1-q b.1+signedMoment P q n r at hr
    change dot n ((1-t) • a.2+t • b.2+(t*(1-t)) • P (b.1-a.1)) =
      ℓ ((1-t) • a.1+t • b.1)-q ((1-t) • a.1+t • b.1)+
      ((1-t)*signedMoment P q n l+t*signedMoment P q n r+
        t*(1-t)*(dot n (P (b.1-a.1))-q (b.1-a.1)))
    rw [hℓ]
    have haff :
        dot n ((1-t) • a.2+t • b.2+(t*(1-t)) • P (b.1-a.1)) =
          (1-t)*dot n a.2+t*dot n b.2+t*(1-t)*dot n (P (b.1-a.1)) := by
      change n.1*((1-t)*a.2.1+t*b.2.1+t*(1-t)*(P (b.1-a.1)).1)+
        n.2*((1-t)*a.2.2+t*b.2.2+t*(1-t)*(P (b.1-a.1)).2) = _
      unfold dot
      ring
    rw [haff,hl,hr]
    linarith only [hQ a.1 b.1 t]

/-- Quadratic contributions at the two pinned projections have no
second-order difference. -/
theorem symmetric_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (q ℓ : E → ℝ) (n : Plane) (T₁ T₂ : Recipe E Plane)
    (u e : E) (d A B C : ℝ)
    (h₁ : (root P T₁).1 = u- d • e) (h₂ : (root P T₂).1 = u+d • e)
    (hline : ∀ s : ℝ, ℓ (u+s • e)-q (u+s • e) = A+B*s+C*s^2)
    (hroot : ∀ T ∈ ({T₁,T₂} : Set (Recipe E Plane)),
      dot n (root P T).2 = ℓ (root P T).1-q (root P T).1+signedMoment P q n T) :
    dot n ((root P T₂).2-(root P T₁).2) =
      2*d*B+signedMoment P q n T₂-signedMoment P q n T₁ := by
  have H₁ := hroot T₁ (by simp)
  have H₂ := hroot T₂ (by simp)
  rw [h₁,show u-d • e = u+(-d) • e by rw [neg_smul,sub_eq_add_neg],hline] at H₁
  rw [h₂,hline] at H₂
  have hsub : dot n ((root P T₂).2-(root P T₁).2) =
      dot n (root P T₂).2-dot n (root P T₁).2 := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hsub,H₁,H₂]
  ring

theorem frame_sq {n : Plane} (h : n.1^2+n.2^2=1) (z : Plane) :
    (dot n z)^2+(dot (perp n) z)^2=z.1^2+z.2^2 := by
  calc
    _ = (n.1^2+n.2^2)*(z.1^2+z.2^2) := by unfold dot perp; ring
    _ = _ := by rw [h,one_mul]

/-- A signed longitudinal estimate and a weaker transverse estimate suffice.
The transverse error only enters through its square. -/
theorem directional_budget {d L a m : ℝ} (hd : 0 < d) (hL : 0 < L)
    (ha : 0 ≤ a) (hm : 0 ≤ m) {n z : Plane} (hn : n.1^2+n.2^2=1)
    (hlong : 0 ≤ dot n z) (hupper : dot n z ≤ 2*L*d+a*d^2)
    (htrans : (dot (perp n) z)^2 ≤ m*d^3) :
    max 0 (Real.sqrt (z.1^2+z.2^2)-2*L*d) ≤ (a+m/(4*L))*d^2 := by
  have hbound : 0 ≤ 2*L*d+a*d^2 := hlong.trans hupper
  have hs := (sq_le_sq₀ hlong hbound).mpr hupper
  have hM : 0 ≤ m/(4*L) := by positivity
  let c := a+m/(4*L)
  have hc : 0 ≤ c := add_nonneg ha hM
  have hcsq : a^2 ≤ c^2 := (sq_le_sq₀ ha hc).mpr (by dsimp [c]; linarith)
  have hc4 : 4*L*c = 4*L*a+m := by
    dsimp [c]
    field_simp
    ring
  change _ ≤ c*d^2
  apply (SprayFacingEndpoints.squared_budget hd hL.le hc).mpr
  rw [← frame_sq hn z]
  have hc4' := congrArg (fun x : ℝ => x*d^3) hc4
  dsimp only at hc4'
  have ht := mul_le_mul_of_nonneg_right hcsq (pow_nonneg hd.le 4)
  nlinarith only [hs,htrans,ht,hc4']

/-- Both edge resection inequalities apply to a candidate pair whose mean
scalar loss has already been subtracted from the contact gain. -/
theorem finite_pair_excludes_contact {d L K a m κ Jm Jp : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hLK : K < L) (hκ : 0 < κ)
    (ha : 0 ≤ a) (hm : 0 ≤ m) {n z : Plane} (hn : n.1^2+n.2^2=1)
    (hlong : 0 ≤ dot n z) (hupper : dot n z ≤ 2*L*d+a*d^2)
    (htrans : (dot (perp n) z)^2 ≤ m*d^3)
    (hcoef : (a+m/(4*L))*(Jm+Jp-2*κ*d) < 4*(L-K)*κ) :
    let E := max 0 (Real.sqrt (z.1^2+z.2^2)-2*L*d)
    κ*d^2 ≤ (d*(E/(L-K))/(2*d+E/(L-K)))*Jm →
    κ*d^2 ≤ (d*(E/(L-K))/(2*d+E/(L-K)))*Jp → False := by
  dsimp only
  exact SprayFacingEndpoints.excludes_budget hd hκ hLK (le_max_left _ _)
    (directional_budget hd hL ha hm hn hlong hupper htrans) hcoef

/-- For the actual profile, the last two terms are the weighted sums of
its two rational fourth harmonics, including zero split displacements. -/
theorem harmonic_integrand (x y : ℝ) (n : Plane) :
    dot n (SprayExtremeRotation.bend (x,y)) =
      (n.1*SprayAffineRetarget.harmonicCos x y-
       n.2*SprayAffineRetarget.harmonicSin x y)/8 := by
  simp only [dot,SprayExtremeRotation.bend]
  ring


/-- With the original three generators in corrected coordinates, there is no
leaf contribution to the signed fourth moment. -/
theorem original_triangle_moment (n : Plane) (T : Recipe Plane Plane)
    (hT : T.LeavesIn (Set.range fun i : Fin 3 => (SprayExtremeRotation.vertex i,(0:Plane)))) :
    dot n (root SprayExtremeRotation.bend T).2 =
      signedMoment SprayExtremeRotation.bend (fun _ => 0) n T := by
  have H := tree_moment SprayExtremeRotation.bend (fun _ => 0) (fun _ => 0) n _
    (by rintro _ ⟨i,rfl⟩; simp [dot]) (by intros; simp) (by intros; simp) T hT
  simpa using H

/-- Separates the change of total variance from the normalized angular
change. The former is determined by the generator weights. -/
theorem normalized_moment_difference (Vm Vp : ℝ) (Mm Mp : ℂ) :
    (Vp:ℂ)*Mp-(Vm:ℂ)*Mm =
      (((Vp+Vm)/2:ℝ):ℂ)*(Mp-Mm)+((Vp-Vm:ℝ):ℂ)*((Mp+Mm)/2) := by
  push_cast
  ring

/-- The fourth harmonic has a quadratic remainder when two unit directions
are matched. No lower bound on either original split length is needed. -/
theorem fourth_remainder {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y^4-x^4-4*x^3*(y-x)‖ ≤ 6*‖y-x‖^2 := by
  rw [show y^4-x^4-4*x^3*(y-x) = (y-x)^2*(y^2+2*x*y+3*x^2) by ring,
    norm_mul,norm_pow,mul_comm 6]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ‖y^2+2*x*y‖+‖(3:ℂ)*x^2‖ := norm_add_le _ _
    _ ≤ ‖y^2‖+‖(2:ℂ)*x*y‖+‖(3:ℂ)*x^2‖ :=
      add_le_add_right (norm_add_le _ _) _
    _ = 6 := by simp [norm_mul,norm_pow,hx,hy]; norm_num

/-- A matching may split the weights of either tree across multiple pairs.
The estimate depends on their weighted squared changes of direction. -/
theorem weighted_fourth_remainder {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (x y : ι → ℂ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hx : ∀ i ∈ S, ‖x i‖ = 1) (hy : ∀ i ∈ S, ‖y i‖ = 1) :
    ‖(∑ i ∈ S, (w i:ℂ)*(y i^4-x i^4))-
      (∑ i ∈ S, (w i:ℂ)*(4*x i^3*(y i-x i)))‖ ≤
      6 * ∑ i ∈ S, w i*‖y i-x i‖^2 := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le S _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
  calc
    _ ≤ w i*(6*‖y i-x i‖^2) :=
      mul_le_mul_of_nonneg_left (fourth_remainder (hx i hi) (hy i hi)) (hw i hi)
    _ = _ := by ring


private theorem unit_power_gap {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (k : ℕ) : ‖y^k-x^k‖ ≤ (k:ℝ)*‖y-x‖ := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [pow_succ y,pow_succ x,show y^k*y-x^k*x = y^k*(y-x)+(y^k-x^k)*x by ring]
    calc
      _ ≤ ‖y^k*(y-x)‖+‖(y^k-x^k)*x‖ := norm_add_le _ _
      _ = ‖y-x‖+‖y^k-x^k‖ := by simp [norm_mul,norm_pow,hx,hy]
      _ ≤ (↑(k+1):ℝ)*‖y-x‖ := by push_cast; linarith only [hk]

/-- Equality of fourth moments does not imply a small angular matching.
A nonzero sixth moment difference forces positive mean square displacement. -/
theorem sixth_matching_lower {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x y : ι → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hm : ∑ i ∈ S, w i = 1)
    (hx : ∀ i ∈ S, ‖x i‖ = 1) (hy : ∀ i ∈ S, ‖y i‖ = 1) :
    ‖∑ i ∈ S, (w i:ℂ)*(y i^6-x i^6)‖^2 ≤
      36 * ∑ i ∈ S, w i*‖y i-x i‖^2 := by
  let b i := ‖y i-x i‖
  have hsum : ‖∑ i ∈ S, (w i:ℂ)*(y i^6-x i^6)‖ ≤ 6*(∑ i ∈ S, w i*b i) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le S _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
    have h := mul_le_mul_of_nonneg_left (unit_power_gap (hx i hi) (hy i hi) 6) (hw i hi)
    dsimp [b]
    norm_num at h
    linarith only [h]
  have hb : 0 ≤ ∑ i ∈ S, w i*b i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (norm_nonneg _)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S
    (r:=fun i => w i*b i) (f:=w) (g:=fun i => w i*(b i)^2) hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => by ring)
  rw [hm,one_mul] at hc
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hb)).mpr hsum
  change _ ≤ 36 * ∑ i ∈ S, w i*(b i)^2
  nlinarith only [hsq,mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 36)]

end
end KKM.SprayTreeCubic

#print axioms KKM.SprayTreeCubic.tree_moment
#print axioms KKM.SprayTreeCubic.symmetric_moment
#print axioms KKM.SprayTreeCubic.directional_budget
#print axioms KKM.SprayTreeCubic.harmonic_integrand

#print axioms KKM.SprayTreeCubic.finite_pair_excludes_contact

#print axioms KKM.SprayTreeCubic.weighted_fourth_remainder

#print axioms KKM.SprayTreeCubic.sixth_matching_lower

#print axioms KKM.SprayTreeCubic.original_triangle_moment
#print axioms KKM.SprayTreeCubic.normalized_moment_difference
