import SprayVertexOptimization

/-! The price comparison after adding a finite interior donor. -/

namespace KKM.SprayInteriorDonorCap

open SprayAuxiliaryIntervals (chord)
open SprayTreeCubic (Plane dot)
open scoped BigOperators Topology

/-- With donor mass one, the smallest total mass makes all three
compensating vertex masses nonnegative. -/
theorem donor_mass_cutoff {ι : Type*} (center β : ι → ℝ) {R M : ℝ}
    (hcenter : ∀ i, 0 < center i) (hmax : ∀ i, β i / center i ≤ R)
    (hm : ∃ i, β i / center i = R) :
    (∀ i, 0 ≤ M*center i-β i) ↔ R ≤ M := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hm
    rw [← hi]
    apply (div_le_iff₀ (hcenter i)).2
    linarith only [h i]
  · intro h i
    have h' := (div_le_iff₀ (hcenter i)).1 ((hmax i).trans h)
    linarith only [h']

/-- The exact optimum uses the least compensating mass when the old
vertex cap has nonpositive mean score. -/
theorem donor_compensation_maximum {ι : Type*} [Fintype ι] (center β q : ι → ℝ)
    (Q R : ℝ) (hcenter : ∀ i, 0 < center i) (hmax : ∀ i, β i / center i ≤ R)
    (hatt : ∃ i, β i / center i = R) (hcap : (∑ i, center i*q i) ≤ 0) :
    (∀ i, 0 ≤ R*center i-β i) ∧
    Q+(∑ i, (R*center i-β i)*q i) = Q-(∑ i, β i*q i)+R*(∑ i, center i*q i) ∧
    ∀ M : ℝ, (∀ i, 0 ≤ M*center i-β i) →
      Q+(∑ i, (M*center i-β i)*q i) ≤ Q-(∑ i, β i*q i)+R*(∑ i, center i*q i) := by
  have he (M : ℝ) :
      Q+(∑ i, (M*center i-β i)*q i) = Q-(∑ i, β i*q i)+M*(∑ i, center i*q i) := by
    simp only [Finset.mul_sum]
    have hsum : (∑ i, (M*center i-β i)*q i) =
        (∑ i, M*(center i*q i))-(∑ i, β i*q i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    ring
  refine ⟨(donor_mass_cutoff center β hcenter hmax hatt).2 le_rfl, he R, ?_⟩
  intro M hM
  have hRM := (donor_mass_cutoff center β hcenter hmax hatt).1 hM
  rw [he M]
  have h := mul_le_mul_of_nonpos_right hRM hcap
  linarith only [h]

/-- Selecting independent signs gives the exact contribution of a
balanced finite set of donors at the trial price. -/
theorem signed_donor_sum {ι : Type*} [Fintype ι] (mass A H : ι → ℝ)
    {k C : ℝ} (hm : ∀ i, 0 ≤ mass i) :
    ∃ j : ι → ℝ, (∀ i, |j i| ≤ 1) ∧
      2*k*|(∑ i, (mass i*A i)*j i)| + C*(∑ i, mass i*H i) =
        ∑ i, mass i*(2*k*|A i|+C*H i) := by
  obtain ⟨_,j,hj,h⟩ := SprayVertexOptimization.box_maximum (fun i => mass i*A i)
  refine ⟨j,hj,?_⟩
  change (∑ i, (mass i*A i)*j i) = ∑ i, |mass i*A i| at h
  rw [h, abs_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (mass i*A i)))]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_mul, abs_of_nonneg (hm i)]
  ring

/-- The conclusion also holds for balanced moves with zero scalar loss. -/
theorem choose_donor_step {C k gain loss : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k) (hg : 0 < gain) (hl : 0 ≤ loss)
    (hprice : C*loss < 2*k*gain) :
    ∃ ρ > 0, C < 2*ρ*gain ∧ ρ*loss < k := by
  rcases eq_or_lt_of_le hl with hzero | hpos
  · let a := C/(2*gain)
    have ha : 0 ≤ a := div_nonneg hC (by positivity)
    have hden : 2*gain ≠ 0 := by positivity
    have heq : a*(2*gain)=C := div_mul_cancel₀ _ hden
    refine ⟨a+1, by linarith only [ha], by nlinarith only [hg,heq], ?_⟩
    simpa [← hzero] using hk
  · exact SprayShrinkingAnchors.choose_vertex_step hC hg hpos hprice

/-- Joining two donors adds precisely the defect of the centered
profile to their affine mean response. -/
theorem joined_response {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E → F) (u : E) (z : F)
    (p q : E × F) (t : ℝ) :
    let R (v : E × F) := v.2-z+P (v.1-u)
    R (chord P p q t) =
      (1-t) • R p + t • R q +
        (P ((1-t) • (p.1-u)+t • (q.1-u)) -
          (1-t) • P (p.1-u) - t • P (q.1-u) +
          (t*(1-t)) • P (q.1-p.1)) := by
  simp only [chord]
  rw [show (1-t) • p.1+t • q.1-u=(1-t) • (p.1-u)+t • (q.1-u) by module]
  module

/-- Strict convexity of the maximum at an opposed pair of active indices. -/
theorem midpoint_max_strict {ι : Type*} (p q : ι → ℝ) {A B M : ℝ}
    (hp : ∀ i, p i ≤ A) (hq : ∀ i, q i ≤ B)
    (hsep : ∀ i, p i < A ∨ q i < B)
    (hm : ∃ i, M=(p i+q i)/2) : M < (A+B)/2 := by
  obtain ⟨i, rfl⟩ := hm
  rcases hsep i with h | h
  · linarith only [h,hq i]
  · linarith only [h,hp i]

/-- The midpoint gains the profile defect and the Jensen gain of the
price bound, and pays the mean deficit of its two inputs. -/
theorem midpoint_price_surplus {p q r Bp Bq Br defect : ℝ}
    (hr : r=(p+q)/2+defect) :
    r-Br=defect-((Bp-p)+(Bq-q))/2+((Bp+Bq)/2-Br) := by
  linarith only [hr]

private noncomputable def profile (v : Plane) : Plane :=
  (v.1*v.2^3/(v.1^2+v.2^2), (v.1*v.2)^2/(v.1^2+v.2^2))

/-- A pair symmetric about the diagonal has an exactly positive scalar
midpoint defect and zero first normal defect. -/
theorem diagonal_donor_defect {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    profile (a,a) + (1/4 : ℝ) • profile (-2*b,2*b) -
      (1/2 : ℝ) • (profile (a+b,a-b)+profile (a-b,a+b)) =
      (0,2*a^2*b^2/(a^2+b^2)) := by
  have hsum : a^2+b^2 ≠ 0 := by positivity
  have hv : (a+b)^2+(a-b)^2=2*(a^2+b^2) := by ring
  have hp : profile (a,a)=(a^2/2,a^2/2) := by
    simp only [profile, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  have hq : profile (-2*b,2*b)=(-2*b^2,2*b^2) := by
    simp only [profile, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  have hr := hv
  rw [add_comm] at hr
  rw [hp,hq]
  ext <;> simp only [profile, hv, hr, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> ring

/-- A radial sample scales the centered response exactly. -/
theorem radial_sample {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E → F)
    (u X : E) (z R : F) (t : ℝ) :
    chord P (u,z) (u+X,z+R-P X) t = (u+t • X,z+t • R-t^2 • P X) := by
  simp only [chord, add_sub_cancel_left]
  congr 1 <;> module

/-- Exact physical normal coordinate at the midpoint of two radial samples. -/
theorem sampled_midpoint {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E → F)
    (hom : ∀ (s : ℝ) x, P (s • x) = s^2 • P x)
    (u X Y : E) (z R S : F) (t : ℝ) :
    (chord P (u+t • X,z+t • R-t^2 • P X) (u+t • Y,z+t • S-t^2 • P Y) (1/2)).2 =
      z+t • ((1/2 : ℝ) • (R+S))+t^2 •
        ((1/4 : ℝ) • P (Y-X)-(1/2 : ℝ) • (P X+P Y)) := by
  simp only [chord]
  rw [show (u+t • Y)-(u+t • X)=t • (Y-X) by module, hom]
  module

/-- Squaring the launch or input ratio of a radial sample gives a
quadratic polynomial in its sampling fraction. -/
theorem radial_ratio_polynomial (R D : Plane) (t : ℝ) :
    dot (R+t • D) (R+t • D)=dot R R+2*t*dot R D+t^2*dot D D := by
  change (R.1+t*D.1)*(R.1+t*D.1)+(R.2+t*D.2)*(R.2+t*D.2)=
    (R.1*R.1+R.2*R.2)+2*t*(R.1*D.1+R.2*D.2)+t^2*(D.1*D.1+D.2*D.2)
  ring

/-- Cancelling the common positive sampling fraction isolates the
exact strict price threshold. -/
theorem sampled_price_threshold {t gain loss : ℝ} (ht : 0 < t) :
    0 < t^2*gain-t*loss ↔ loss < t*gain := by
  rw [show t^2*gain-t*loss=t*(t*gain-loss) by ring]
  exact (mul_pos_iff_of_pos_left ht).trans sub_pos

/-- Two distinct vertex spokes spend a uniform linear amount of the
strict vertex price margin even after the gain from the affine pieces. -/
theorem spoke_loss_lower {s t li lj cap m d₁ d₂ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hcap : 0 ≤ cap)
    (hli : 0 < li) (hlj : 0 < lj) (hsum : li+lj ≤ 1)
    (hm : m=max (s/li) (t/lj)) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    cap*(s+t)/2 ≤ (s*d₁+t*d₂+cap*m)/2 := by
  have hi := (div_le_iff₀ hli).1 (hm ▸ le_max_left (s/li) (t/lj))
  have hj := (div_le_iff₀ hlj).1 (hm ▸ le_max_right (s/li) (t/lj))
  have hnon : 0 ≤ m := hm ▸ (div_nonneg hs hli.le).trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_left hsum hnon
  have hst : s+t ≤ m := by nlinarith only [hi,hj,hmul]
  have hp := mul_le_mul_of_nonneg_left hst hcap
  have h₁ := mul_nonneg hs hd₁
  have h₂ := mul_nonneg ht hd₂
  linarith only [hp,h₁,h₂]

/-- A uniform quadratic gain cannot pay the linear spoke loss at
radii below the explicit threshold. -/
theorem small_spoke_surplus_nonpos {r cap A gain loss : ℝ}
    (hr : 0 ≤ r) (hsmall : A*r ≤ cap/2)
    (hg : gain ≤ A*r^2) (hl : cap*r/2 ≤ loss) :
    gain-loss ≤ 0 := by
  have h := mul_le_mul_of_nonneg_right hsmall hr
  nlinarith only [h,hg,hl]

/-- The boundary midpoint bounds every equal contraction. -/
theorem equal_spoke_surplus {t gain loss : ℝ}
    (hboundary : gain ≤ loss) :
    t^2*gain-t*loss ≤ -(t*(1-t))*loss := by
  have h := mul_le_mul_of_nonneg_left hboundary (sq_nonneg t)
  linarith only [h, show -(t*(1-t))*loss=t^2*loss-t*loss by ring]

/-- Normalizing by the sum of the fractions leaves exactly the ray
parameter and the restriction that neither sample pass its vertex. -/
theorem relative_fraction_scale {x y r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    (r*x ≤ 1 ∧ r*y ≤ 1) ↔ r ≤ 1/max x y := by
  have hmax : 0 < max x y := hx.trans_le (le_max_left _ _)
  rw [le_div_iff₀ hmax]
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    constructor
    · exact And.right
    · intro hr'
      exact ⟨(mul_le_mul_of_nonneg_left h hr.le).trans hr',hr'⟩
  · rw [max_eq_left h]
    constructor
    · exact And.left
    · intro hr'
      exact ⟨hr',(mul_le_mul_of_nonneg_left h hr.le).trans hr'⟩

/-- The strictly feasible interval of a quadratic with positive leading
coefficient and a positive square root of its discriminant. -/
theorem ratio_root_interval {a b c d t : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (he : d^2=b^2-4*a*c) :
    a*t^2+b*t+c < 0 ↔ (-b-d)/(2*a) < t ∧ t < (-b+d)/(2*a) := by
  have hd' : 0 < 2*a := by positivity
  rw [div_lt_iff₀ hd', lt_div_iff₀ hd']
  have hh : (2*a*t+b)^2-d^2=4*a*(a*t^2+b*t+c) := by linear_combination -he
  have hf : 0 < 4*a := by positivity
  have hn : a*t^2+b*t+c < 0 ↔ (2*a*t+b)^2 < d^2 := by
    calc
      _ ↔ 4*a*(a*t^2+b*t+c) < 0 := by
        constructor
        · exact mul_neg_of_pos_of_neg hf
        · intro h
          exact lt_of_not_ge (fun hn => (not_lt_of_ge (mul_nonneg hf.le hn)) h)
      _ ↔ _ := by rw [← hh]; exact sub_neg
  rw [hn, sq_lt_sq, abs_of_nonneg hd, abs_lt]
  constructor <;> intro h <;> exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

/-- A nonpositive discriminant gives no strict feasible fraction. -/
theorem nonpositive_discriminant_blocks {a b c t : ℝ} (ha : 0 < a)
    (hd : b^2-4*a*c ≤ 0) : 0 ≤ a*t^2+b*t+c := by
  by_contra! h
  have hp := mul_neg_of_pos_of_neg (show 0 < 4*a by positivity) h
  nlinarith only [sq_nonneg (2*a*t+b),hd,hp]

/-- Intersect the two open ratio intervals, the strict price threshold
and the weak upper bound coming from the vertices. -/
theorem feasible_spoke_scale {lo₁ hi₁ lo₂ hi₂ T gain loss : ℝ} (hg : 0 < gain) :
    (∃ t : ℝ, 0 < t ∧ t ≤ T ∧ lo₁ < t ∧ t < hi₁ ∧ lo₂ < t ∧ t < hi₂ ∧ loss < t*gain) ↔
      max (max 0 (loss/gain)) (max lo₁ lo₂) < min T (min hi₁ hi₂) := by
  let lo := max (max 0 (loss/gain)) (max lo₁ lo₂)
  let hi := min T (min hi₁ hi₂)
  constructor
  · rintro ⟨t, ht, hT, hl₁, hh₁, hl₂, hh₂, hp⟩
    have hlow : lo < t := max_lt (max_lt ht ((div_lt_iff₀ hg).2 hp)) (max_lt hl₁ hl₂)
    exact hlow.trans_le (le_min hT (le_min hh₁.le hh₂.le))
  · intro h
    obtain ⟨t,hlo,hhi⟩ := exists_between h
    have hzero : 0 ≤ lo := (le_max_left _ _).trans (le_max_left _ _)
    have hprice : loss/gain ≤ lo := (le_max_right _ _).trans (le_max_left _ _)
    have hlow₁ : lo₁ ≤ lo := (le_max_left _ _).trans (le_max_right _ _)
    have hlow₂ : lo₂ ≤ lo := (le_max_right _ _).trans (le_max_right _ _)
    have hu₁ : hi ≤ hi₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hu₂ : hi ≤ hi₂ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨t,hzero.trans_lt hlo,(hhi.trans_le (min_le_left _ _)).le,
      hlow₁.trans_lt hlo,hhi.trans_le hu₁,hlow₂.trans_lt hlo,hhi.trans_le hu₂,
      (div_lt_iff₀ hg).1 (hprice.trans_lt hlo)⟩

/-- The nonquadratic harmonic part of the profile has a single
fraction for its midpoint defect. -/
theorem harmonic_midpoint_fraction (x y A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hp : A+B ≠ 0) (hm : A-B ≠ 0) :
    ((x+y)^3/(A+B)+(x-y)^3/(A-B))/4-(x^3/A+y^3/B)/2 =
      (B*x-A*y)^3/(2*A*B*((A+B)*(A-B))) := by
  field_simp
  ring

/-- Subtracting the affine-minus-quadratic reference changes only the
profile of a chord. -/
theorem chord_sub_reference {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P Q : E → F) (B : E → F)
    (hB : ∀ (x y : E) (t : ℝ),
      B ((1-t) • x+t • y) = (1-t) • B x+t • B y+(t*(1-t)) • Q (y-x))
    (p q : E × F) (t : ℝ) :
    let shear (p : E × F) : E × F := (p.1,p.2-B p.1)
    shear (chord P p q t) =
      chord (fun v => P v-Q v) (shear p) (shear q) t := by
  simp only [chord, Prod.mk.injEq, true_and]
  rw [hB]
  module

/-- At terminal scale one input is a vertex on the selected edge. In
corrected coordinates the midpoint stays within the same edge constant
of the seed, even when its projection approaches that edge. -/
theorem terminal_spoke_corrected_ratio {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (ν : E →ₗ[ℝ] ℝ) (u a b : E) (W : F) {H Hₑ C t : ℝ}
    (hν : ∀ v, |ν v| ≤ ‖v‖) (ha : ν (a-u) = -H) (hb : ν (b-u) = -H)
    (hH : 0 < H) (hC : 0 ≤ C) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hP : ∀ v, ‖P v‖ ≤ C*(ν v)^2) (hW : ‖W‖ ≤ C*H*(Hₑ-H)) :
    let q := chord P (u,W) (b,0) t
    let m := chord P q (a,0) (1/2)
    0 < ‖m.1-u‖ ∧ ‖m.2-W‖ ≤ (C*Hₑ)*‖m.1-u‖ := by
  dsimp only
  let q := chord P (u,W) (b,0) t
  let m := chord P q (a,0) (1/2)
  change 0 < ‖m.1-u‖ ∧ ‖m.2-W‖ ≤ (C*Hₑ)*‖m.1-u‖
  have hq : q.1-u = t • (b-u) := by dsimp [q, chord]; module
  have hqm : ν (q.1-u) = -t*H := by rw [hq, map_smul, hb, smul_eq_mul]; ring
  have had : ν (a-q.1) = -(1-t)*H := by
    rw [show a-q.1 = (a-u)-(q.1-u) by abel, map_sub, ha, hqm]
    ring
  have hm : ν (m.1-u) = -(1+t)/2*H := by
    rw [show m.1-u = (1/2 : ℝ) • ((q.1-u)+(a-u)) by dsimp [m, chord]; module,
      map_smul, map_add, hqm, ha, smul_eq_mul]
    ring
  have hdistance : (1+t)/2*H ≤ ‖m.1-u‖ := by
    have hd := hν (m.1-u)
    have hnon : -(1+t)/2*H ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) hH.le
    rw [hm, abs_of_nonpos hnon] at hd
    linarith only [hd]
  refine ⟨lt_of_lt_of_le (by positivity) hdistance, ?_⟩
  have hnormal : m.2-W =
      (-(1+t)/2) • W + (t*(1-t)/2) • P (b-u) + (1/4 : ℝ) • P (a-q.1) := by
    dsimp [m, q, chord]
    module
  rw [hnormal]
  have h₀ : 0 ≤ (1+t)/2 := by positivity
  have h₁ : 0 ≤ t*(1-t)/2 := div_nonneg (mul_nonneg ht (sub_nonneg.mpr ht₁)) (by norm_num)
  have hPb : ‖P (b-u)‖ ≤ C*H^2 := by simpa [hb] using hP (b-u)
  have hPa : ‖P (a-q.1)‖ ≤ C*((1-t)*H)^2 := by
    convert hP (a-q.1) using 1
    rw [had]
    ring
  have hHe : 0 ≤ C*Hₑ := by
    have hprod : 0 ≤ C*H*(Hₑ-H) := (norm_nonneg W).trans hW
    by_cases hc : C = 0
    · simp [hc]
    · have hh : 0 ≤ Hₑ-H := nonneg_of_mul_nonneg_right hprod
        (mul_pos (lt_of_le_of_ne hC (Ne.symm hc)) hH)
      exact mul_nonneg hC (by linarith only [hh,hH])
  calc
    _ ≤ ‖(-(1+t)/2) • W‖ + ‖(t*(1-t)/2) • P (b-u)‖ +
        ‖(1/4 : ℝ) • P (a-q.1)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ ((1+t)/2)*(C*H*(Hₑ-H)) + (t*(1-t)/2)*(C*H^2) +
        (1/4)*(C*((1-t)*H)^2) := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, show -(1+t)/2 = -((1+t)/2) by ring, abs_neg,
        abs_of_nonneg h₀, abs_of_nonneg h₁, abs_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/4)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hW h₀)
        (mul_le_mul_of_nonneg_left hPb h₁))
        (mul_le_mul_of_nonneg_left hPa (by norm_num))
    _ = (C*(Hₑ-H+(1-t)*H/2))*((1+t)/2*H) := by ring
    _ ≤ (C*Hₑ)*((1+t)/2*H) := by
      have hheight : Hₑ-H+(1-t)*H/2 ≤ Hₑ := by
        nlinarith only [hH, mul_nonneg ht hH.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hheight hC)
        (by positivity)
    _ ≤ (C*Hₑ)*‖m.1-u‖ := mul_le_mul_of_nonneg_left hdistance hHe

/-- Restoring the edge reference adds its Lipschitz constant to the
corrected ratio. -/
theorem restore_spoke_launch {F : Type*} [NormedAddCommGroup F]
    {Z W B B₀ : F} {A J L d : ℝ} (hd : 0 < d)
    (hZ : ‖Z-W‖ ≤ A*d) (hB : ‖B-B₀‖ ≤ J*d) (hL : A+J < L) :
    ‖(Z+B)-(W+B₀)‖ < L*d := by
  rw [show (Z+B)-(W+B₀)=(Z-W)+(B-B₀) by abel]
  calc
    _ ≤ ‖Z-W‖+‖B-B₀‖ := norm_add_le _ _
    _ ≤ (A+J)*d := by linarith only [hZ,hB]
    _ < L*d := mul_lt_mul_of_pos_right hL hd

/-- The terminal midpoint for the physical profile launches within the
original ratio bound after restoring the quadratic reference. -/
theorem terminal_spoke_launch {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P Q : E → F) (B : E → F) (ν : E →ₗ[ℝ] ℝ) (u a b : E) (z : F)
    {H Hₑ C J L t : ℝ}
    (hB : ∀ (x y : E) (s : ℝ),
      B ((1-s) • x+s • y) = (1-s) • B x+s • B y+(s*(1-s)) • Q (y-x))
    (hν : ∀ v, |ν v| ≤ ‖v‖) (ha : ν (a-u) = -H) (hb : ν (b-u) = -H)
    (hH : 0 < H) (hC : 0 ≤ C) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hP : ∀ v, ‖P v-Q v‖ ≤ C*(ν v)^2)
    (hW : ‖z-B u‖ ≤ C*H*(Hₑ-H))
    (hL : C*Hₑ+J < L)
    (hLip : let m := chord P (chord P (u,z) (b,B b) t) (a,B a) (1/2)
      ‖B m.1-B u‖ ≤ J*‖m.1-u‖) :
    let m := chord P (chord P (u,z) (b,B b) t) (a,B a) (1/2)
    0 < ‖m.1-u‖ ∧ ‖m.2-z‖ < L*‖m.1-u‖ := by
  let P' (v : E) := P v-Q v
  let shear (p : E × F) : E × F := (p.1,p.2-B p.1)
  let q := chord P (u,z) (b,B b) t
  let m := chord P q (a,B a) (1/2)
  change 0 < ‖m.1-u‖ ∧ ‖m.2-z‖ < L*‖m.1-u‖
  have hq : shear q = chord P' (u,z-B u) (b,0) t := by
    simpa only [shear, q, P', sub_self] using chord_sub_reference P Q B hB (u,z) (b,B b) t
  have hm : shear m = chord P' (chord P' (u,z-B u) (b,0) t) (a,0) (1/2) := by
    have hs : shear m = chord P' (shear q) (a,0) (1/2) := by
      simpa only [shear, m, P', sub_self] using chord_sub_reference P Q B hB q (a,B a) (1/2)
    rw [hs, hq]
  have h := terminal_spoke_corrected_ratio P' ν u a b (z-B u) hν ha hb hH hC ht ht₁ hP hW
  have hc : 0 < ‖(shear m).1-u‖ ∧
      ‖(shear m).2-(z-B u)‖ ≤ (C*Hₑ)*‖(shear m).1-u‖ := by
    rw [hm]
    exact h
  have hrestored := restore_spoke_launch hc.1 hc.2 hLip hL
  change ‖(m.2-B m.1+B m.1)-(z-B u+B u)‖ < L*‖m.1-u‖ at hrestored
  exact ⟨hc.1, by simpa only [sub_add_cancel] using hrestored⟩

/-- The terminal price cap excludes every shorter scale on the same
relative ray, for either sign of the quadratic coefficient. -/
theorem terminal_spoke_surplus_nonpos {r T gain loss : ℝ}
    (hr : 0 ≤ r) (hrT : r ≤ T) (hT : 0 < T)
    (hl : 0 ≤ loss) (hcap : T^2*gain-T*loss ≤ 0) :
    r^2*gain-r*loss ≤ -(r*(1-r/T))*loss ∧ -(r*(1-r/T))*loss ≤ 0 := by
  have hterminal : T*gain ≤ loss := by
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hcap) ((sampled_price_threshold hT).2 h)
  have hg : gain ≤ loss/T := (le_div_iff₀ hT).2 (by simpa [mul_comm] using hterminal)
  have hfactor : 0 ≤ 1-r/T := sub_nonneg.mpr ((div_le_iff₀ hT).2 (by simpa using hrT))
  refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hr hfactor)) hl⟩
  calc
    _ ≤ r^2*(loss/T)-r*loss := sub_le_sub_right (mul_le_mul_of_nonneg_left hg (sq_nonneg r)) _
    _ = _ := by ring

/-- Once the maximal scale obeys the cap, the strict sign test is false
regardless of the two ratio intervals. -/
theorem terminal_spoke_scale_test_false {lo₁ hi₁ lo₂ hi₂ T gain loss : ℝ}
    (hg : 0 < gain) (hT : 0 < T) (hcap : T^2*gain-T*loss ≤ 0) :
    ¬ (max (max 0 (loss/gain)) (max lo₁ lo₂) < min T (min hi₁ hi₂)) := by
  have hterminal : T ≤ loss/gain := by
    apply (le_div_iff₀ hg).2
    exact le_of_not_gt fun h => (not_lt_of_ge hcap)
      ((sampled_price_threshold hT).2 h)
  exact not_lt_of_ge ((min_le_left _ _).trans (hterminal.trans
    ((le_max_right _ _).trans (le_max_left _ _))))

/-- Two half-mass donors share a single set of compensating vertex weights. -/
theorem paired_donor_budget {ι : Type*} [Fintype ι] (center β vertex : ι → ℝ)
    {M Qp Qq Sp Sq : ℝ} (hc : ∀ i, 0 < center i) (hM : ∀ i, β i / center i ≤ M)
    (hcap : (∀ i, 0 ≤ M*center i-β i) →
      (Qp+Qq)/2+(∑ i, (M*center i-β i)*vertex i) ≤ 0) :
    ((Qp-Sp)+(Qq-Sq))/2 ≤
      (∑ i, β i*vertex i)-M*(∑ i, center i*vertex i)-(Sp+Sq)/2 := by
  have hm i : 0 ≤ M*center i-β i := sub_nonneg.mpr ((div_le_iff₀ (hc i)).1 (hM i))
  have h := hcap hm
  have hs : (∑ i, (M*center i-β i)*vertex i) =
      M*(∑ i, center i*vertex i)-(∑ i, β i*vertex i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [h, hs]

/-- The even quartic divided by squared speed has a quadratic remainder
after matching its value and normal derivative along the edge. -/
theorem quartic_edge_remainder (a b c d f x y : ℝ) :
    (a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4)/(x^2+y^2)-(a*x^2+b*x*y) =
      y^2*(((c-a)*x^2+(d-b)*x*y+f*y^2)/(x^2+y^2)) := by
  by_cases hs : x^2+y^2 = 0
  · have hx : x = 0 := by
      have h : x^2 = 0 := by nlinarith only [hs, sq_nonneg x, sq_nonneg y]
      exact pow_eq_zero h
    have hy : y = 0 := by
      have h : y^2 = 0 := by nlinarith only [hs, sq_nonneg x, sq_nonneg y]
      exact pow_eq_zero h
    simp [hx,hy]
  · field_simp
    ring

/-- Quartic coefficients of the actual signed profile in an orthogonal
edge frame. The normal components are kept in the original frame. -/
theorem signed_rotated_quartic (w : Plane) (c s x y : ℝ) (hcs : c^2+s^2 = 1) :
    let A := c*s
    let B := c^2-s^2
    let U := w.1*s^2+w.2*A
    let V := 2*w.1*A+w.2*B
    let W := w.1*c^2-w.2*A
    dot w (profile (c*x-s*y,s*x+c*y)) =
      (A*U*x^4+(A*V+B*U)*x^3*y+(A*W+B*V-A*U)*x^2*y^2+
        (B*W-A*V)*x*y^3-A*W*y^4)/(x^2+y^2) := by
  have hden : (c*x-s*y)^2+(s*x+c*y)^2=x^2+y^2 := by
    calc
      _ = (c^2+s^2)*(x^2+y^2) := by ring
      _ = _ := by rw [hcs, one_mul]
  simp only [dot, profile, hden, ← mul_div_assoc, ← add_div]
  congr 1
  ring

/-- The signed variance coefficient is the larger eigenvalue of the
two-by-two matrix of the remainder. -/
noncomputable def signedEdgeCoeff (A B D : ℝ) : ℝ :=
  (A+D)/2 + Real.sqrt (((A-D)/2)^2 + (B/2)^2)

theorem signed_edge_quadratic_bound (A B D x y : ℝ) :
    A*x^2+B*x*y+D*y^2 ≤ signedEdgeCoeff A B D * (x^2+y^2) := by
  let a := (A-D)/2
  let b := B/2
  let r := Real.sqrt (a^2+b^2)
  let p := x^2-y^2
  let q := 2*x*y
  have hr : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hpq : p^2+q^2=(x^2+y^2)^2 := by dsimp [p,q]; ring
  have hs : (a*p+b*q)^2 ≤ (r*(x^2+y^2))^2 := by
    calc
      _ ≤ (a*p+b*q)^2+(a*q-b*p)^2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (a^2+b^2)*(p^2+q^2) := by ring
      _ = _ := by rw [← hr,hpq]; ring
  have hdot : a*p+b*q ≤ r*(x^2+y^2) :=
    (le_abs_self _).trans (by simpa only [abs_of_nonneg (by positivity : 0 ≤ r*(x^2+y^2))]
      using (sq_le_sq.mp hs))
  change A*x^2+B*x*y+D*y^2 ≤ ((A+D)/2+r)*(x^2+y^2)
  dsimp [a,b,p,q] at hdot
  linarith only [hdot]

theorem signed_profile_edge_bound (a b c d f x y : ℝ) :
    (a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4)/(x^2+y^2) ≤
      a*x^2+b*x*y+signedEdgeCoeff (c-a) (d-b) f*y^2 := by
  by_cases hs : x^2+y^2 = 0
  · have hx : x = 0 := by
      have h : x^2 = 0 := by nlinarith only [hs, sq_nonneg x, sq_nonneg y]
      exact pow_eq_zero h
    have hy : y = 0 := by
      have h : y^2 = 0 := by nlinarith only [hs, sq_nonneg x, sq_nonneg y]
      exact pow_eq_zero h
    simp [hx,hy]
  · have hpos : 0 < x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm hs)
    have hr := (div_le_iff₀ hpos).2 (signed_edge_quadratic_bound (c-a) (d-b) f x y)
    have hh := mul_le_mul_of_nonneg_left hr (sq_nonneg y)
    have he := quartic_edge_remainder a b c d f x y
    rw [mul_comm (y^2)] at hh
    linarith only [he, hh]

/-- Apply the signed edge bound to the actual profile in a rotated frame. -/
theorem signed_actual_profile_edge_bound (w : Plane) (c s x y : ℝ) (hcs : c^2+s^2 = 1) :
    let A := c*s
    let B := c^2-s^2
    let U := w.1*s^2+w.2*A
    let V := 2*w.1*A+w.2*B
    let W := w.1*c^2-w.2*A
    let a := A*U
    let b := A*V+B*U
    let k := signedEdgeCoeff (A*W+B*V-A*U-a) (B*W-A*V-b) (-A*W)
    dot w (profile (c*x-s*y,s*x+c*y)) ≤ a*x^2+b*x*y+k*y^2 := by
  intro A B U V W a b k
  rw [signed_rotated_quartic w c s x y hcs]
  have h := signed_profile_edge_bound a b (A*W+B*V-A*U) (B*W-A*V) (-(A*W)) x y
  dsimp [A,B,U,V,W,a,b,k] at h ⊢
  simpa only [sub_eq_add_neg, neg_mul] using h

/-- The scalar profile on the rotated base has different bounds for
the two signs. -/
theorem rotated_base_signed_coefficients :
    signedEdgeCoeff (1/8) 1 (1/8) = 5/8 ∧
      signedEdgeCoeff (-1/8) (-1) (-1/8) = 3/8 := by
  have h : Real.sqrt (1/4) = 1/2 := by
    rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [signedEdgeCoeff, h]

open scoped unitInterval
open InterpolationTreeClipping.Tree (LeavesIn evalJoin)

/-- The signed edge remainder sums to a bound at every finite depth.
The coefficient may be negative. -/
theorem signed_tree_edge_bound {X : Type*} (T : InterpolationTreeClipping.Tree X)
    (join : X → X → I → X) (s err : X → ℝ) (K H : ℝ)
    (hLeaves : T.LeavesIn {p | err p = 0 ∧ (s p = 0 ∨ s p = H)})
    (hs : ∀ p q t, s (join p q t) = (1-(t:ℝ))*s p+(t:ℝ)*s q)
    (he : ∀ p q t, err (join p q t) ≤ (1-(t:ℝ))*err p+(t:ℝ)*err q+
      K*((t:ℝ)*(1-(t:ℝ))*(s q-s p)^2)) :
    err (T.evalJoin join) ≤ K*s (T.evalJoin join)*(H-s (T.evalJoin join)) := by
  induction T with
  | leaf p =>
    obtain ⟨h₀, h⟩ := hLeaves
    change err p ≤ K*s p*(H-s p)
    rcases h with h|h <;> simp [h₀,h]
  | join t l r il ir =>
    let p := l.evalJoin join
    let q := r.evalJoin join
    have hl := mul_le_mul_of_nonneg_left (il hLeaves.1) (sub_nonneg.mpr t.2.2)
    have hr := mul_le_mul_of_nonneg_left (ir hLeaves.2) t.2.1
    change err (join p q t) ≤ K*s (join p q t)*(H-s (join p q t))
    rw [hs]
    calc
      _ ≤ _ := he p q t
      _ ≤ (1-(t:ℝ))*(K*s p*(H-s p))+(t:ℝ)*(K*s q*(H-s q))+
          K*((t:ℝ)*(1-(t:ℝ))*(s q-s p)^2) := by linarith only [hl,hr]
      _ = _ := by ring

/-- A signed bound on each actual input gives a depth-independent
exclusion whenever the two upper bounds do not pay the price. -/
theorem donor_midpoint_upper {p q m B defect U V : ℝ}
    (hp : p ≤ U) (hq : q ≤ V) (hm : m = (p+q)/2+defect) :
    m-B ≤ (U+V)/2+defect-B := by
  linarith only [hp,hq,hm]

/-- A strict witness by one finite donor yields two distinct finite inputs.
Use an initial part of any permitted vertex join with a uniform ratio. -/
theorem midpoint_pair_of_strict_donor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (hP : Continuous P) (hP₀ : P 0 = 0)
    (S : Set (E × F)) (center p b : E × F) (score : E × F → ℝ) (hs : Continuous score)
    (L : ℝ) (hb : b.1 ≠ p.1)
    (hlaunch : ‖p.2-center.2‖ < L*‖p.1-center.1‖) (hscore : 0 < score p)
    (hstop : ∀ t ∈ Set.Ioo (0 : ℝ) 1, let q := chord P p b t
      q ∈ S ∧ ‖q.2-p.2‖ < L*‖q.1-p.1‖)
    (hmid : ∀ q ∈ S, ‖q.2-p.2‖ < L*‖q.1-p.1‖ → chord P p q (1/2) ∈ S) :
    ∃ q ∈ S, q.1 ≠ p.1 ∧ ‖q.2-p.2‖ < L*‖q.1-p.1‖ ∧
      ‖q.2-center.2‖ < L*‖q.1-center.1‖ ∧
      (let m := chord P p q (1/2)
       m ∈ S ∧ ‖m.2-center.2‖ < L*‖m.1-center.1‖ ∧ 0 < score m) := by
  let q (t : ℝ) := chord P p b t
  let m (t : ℝ) := chord P p (q t) (1/2)
  let allowed (v : E × F) := L*‖v.1-center.1‖-‖v.2-center.2‖
  have hq : Continuous q := by unfold q chord; fun_prop
  have hm : Continuous m := by unfold m chord; fun_prop
  have hv : Continuous allowed := by unfold allowed; fun_prop
  have hq₀ : q 0 = p := by simp [q,chord]
  have hm₀ : m 0 = p := by
    rw [show m 0 = chord P p (q 0) (1/2) from rfl, hq₀]
    simp only [chord, sub_self, hP₀, smul_zero, add_zero]
    congr 1 <;> module
  have ha : 0 < allowed p := sub_pos.mpr hlaunch
  have hopen : IsOpen {t : ℝ | 0 < allowed (q t) ∧ 0 < allowed (m t) ∧ 0 < score (m t)} :=
    (isOpen_lt continuous_const (hv.comp hq)).inter
      ((isOpen_lt continuous_const (hv.comp hm)).inter (isOpen_lt continuous_const (hs.comp hm)))
  have h₀ : (0 : ℝ) ∈ {t : ℝ | 0 < allowed (q t) ∧ 0 < allowed (m t) ∧ 0 < score (m t)} := by
    simp only [Set.mem_setOf_eq, hq₀, hm₀]
    exact ⟨ha, ha, hscore⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 h₀
  let t := min (ε/2) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht₁ : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith only [hε])
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htε
  obtain ⟨hqslack,hmslack,hpositive⟩ := hball htball
  obtain ⟨hqmem,hinput⟩ := hstop t ⟨ht,ht₁⟩
  have hdispl : (q t).1-p.1 = t • (b.1-p.1) := by dsimp [q,chord]; module
  have hdiff : (q t).1 ≠ p.1 := by
    apply sub_ne_zero.mp
    rw [hdispl]
    exact smul_ne_zero ht.ne' (sub_ne_zero.mpr hb)
  exact ⟨q t,hqmem,hdiff,hinput,sub_pos.mp hqslack,hmid _ hqmem hinput,sub_pos.mp hmslack,hpositive⟩

/-- The remainder in any orthogonal edge frame has distinct eigenvalues
for every nonzero signed covector. -/
theorem signed_rotated_edge_anisotropy (w : Plane) (c s : ℝ) (hcs : c^2+s^2=1) :
    let A := c*s
    let B := c^2-s^2
    let U := w.1*s^2+w.2*A
    let V := 2*w.1*A+w.2*B
    let W := w.1*c^2-w.2*A
    let a := A*U
    let b := A*V+B*U
    let d := B*W-A*V
    let f := -A*W
    (A*W+B*V-A*U-a-f)^2 + (d-b)^2 = w.1^2+w.2^2 := by
  intro A B U V W a b d f
  have hAB : B^2+4*A^2=1 := by
    calc
      _ = (c^2+s^2)^2 := by dsimp [A,B]; ring
      _ = 1 := by simp [hcs]
  have hUW : W-U=w.1*B-2*w.2*A := by dsimp [W,U,B,A]; ring
  have h₁ : A*W+B*V-A*U-a-f=4*A*B*w.1+(B^2-4*A^2)*w.2 := by
    change A*W+B*V-A*U-A*U-(-A*W)=_
    rw [show A*W+B*V-A*U-A*U-(-A*W)=2*A*(W-U)+B*V by ring, hUW]
    dsimp only [V]
    ring
  have h₂ : d-b=(B^2-4*A^2)*w.1-4*A*B*w.2 := by
    change B*W-A*V-(A*V+B*U)=_
    rw [show B*W-A*V-(A*V+B*U)=B*(W-U)-2*A*V by ring, hUW]
    dsimp only [V]
    ring
  rw [h₁,h₂]
  calc
    _ = (B^2+4*A^2)^2*(w.1^2+w.2^2) := by ring
    _ = _ := by simp [hAB]

/-- Subtracting a non-scalar quadratic form from its largest-eigenvalue
bound leaves a nonzero positive semidefinite form of rank one. -/
theorem signed_edge_gap_matrix {A B D : ℝ} (hn : 0 < (A-D)^2+B^2) :
    let k := signedEdgeCoeff A B D
    0 ≤ k-A ∧ 0 ≤ k-D ∧ 0 < (k-A)+(k-D) ∧ (-B)^2 = 4*(k-A)*(k-D) := by
  let R := (A-D)/2
  let r := Real.sqrt (R^2+(B/2)^2)
  have hr₀ : 0 < r := Real.sqrt_pos.2 (by dsimp [R]; nlinarith only [hn])
  have hr : r^2 = R^2+(B/2)^2 := Real.sq_sqrt (by positivity)
  have habs : |R| ≤ r := by
    have hs : R^2 ≤ r^2 := by rw [hr]; exact le_add_of_nonneg_right (sq_nonneg _)
    simpa only [abs_of_pos hr₀] using (sq_le_sq.mp hs)
  change 0 ≤ (A+D)/2+r-A ∧ 0 ≤ (A+D)/2+r-D ∧
    0 < ((A+D)/2+r-A)+((A+D)/2+r-D) ∧ (-B)^2 =
    4*((A+D)/2+r-A)*((A+D)/2+r-D)
  have hR₁ := (le_abs_self R).trans habs
  have hR₂ := (neg_le_abs R).trans habs
  dsimp only [R] at hR₁ hR₂ hr
  exact ⟨by linarith only [hR₁], by linarith only [hR₂], by linarith only [hr₀],
    by nlinarith only [hr]⟩

/-- A nonzero rank-one remainder has strictly positive expectation
against a positive definite centered direction covariance. -/
theorem strict_edge_moment_gap {a b d G F C p q V : ℝ}
    (ha : 0 ≤ a) (htr : 0 < a+d) (hb : b^2=4*a*d)
    (hF : 0 < F) (hc : C^2 < G*F) (hV : 0 < V) :
    0 < V*(a*(G+q^2)+b*(C+q*p)+d*(F+p^2)) := by
  apply mul_pos hV
  rcases eq_or_lt_of_le ha with ha₀ | ha_pos
  · subst a
    have hb₀ : b=0 := pow_eq_zero (by simpa using hb : b^2=0)
    subst b
    simp only [zero_mul, zero_add] at htr ⊢
    exact mul_pos htr (add_pos_of_pos_of_nonneg hF (sq_nonneg _))
  · have ha₄ : 0 < 4*a := by positivity
    have hleft : 0 < 4*a*F := mul_pos ha₄ hF
    have hcov : 0 < a*G+b*C+d*F := by
      apply pos_of_mul_pos_left _ hleft.le
      calc
        _ = 4*a^2*(G*F-C^2)+(2*a*C+b*F)^2 := by
          rw [show (a*G+b*C+d*F)*(4*a*F)=
            4*a^2*(G*F-C^2)+(2*a*C+b*F)^2+(4*a*d-b^2)*F^2 by ring, hb]
          ring
        _ > 0 := add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sub_pos.mpr hc))
          (sq_nonneg _)
    have hmean : 0 ≤ a*q^2+b*q*p+d*p^2 := by
      apply nonneg_of_mul_nonneg_right _ ha₄
      rw [show 4*a*(a*q^2+b*q*p+d*p^2)=(2*a*q+b*p)^2+(4*a*d-b^2)*p^2 by ring, hb,
        sub_self, zero_mul, add_zero]
      exact sq_nonneg _
    linarith only [hcov,hmean]

/-- A positive surplus of every edge upper bound at the contact persists
on a punctured ray. -/
theorem candidate_projection_on_ray {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ι → E → ℝ) (cap : E → ℝ) (u b : E)
    (hU : ∀ i, Continuous (U i)) (hcap : Continuous cap) (h : ∀ i, cap u < U i u) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, ∀ i, cap (u+t • b) < U i (u+t • b) := by
  let W := {t : ℝ | ∀ i, cap (u+t • b) < U i (u+t • b)}
  have hW : IsOpen W := by
    have he : W = ⋂ i, {t : ℝ | cap (u+t • b) < U i (u+t • b)} := by
      ext t
      simp [W]
    rw [he]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (hcap.comp (by fun_prop)) ((hU i).comp (by fun_prop))
  have h0 : (0 : ℝ) ∈ W := by simpa [W] using h
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  refine ⟨ε,hε,fun t ht ↦ hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1] using ht.2

/-- Moving a contact reference strictly inside the ratio ball leaves a
positive allowance for replacing its seed by a finite approximant. -/
theorem vertex_ray_launch_from_approximation {F : Type*} [NormedAddCommGroup F]
    (z zref zfinite : F) {K L r : ℝ}
    (href : ‖zref-z‖ ≤ K*r) (happrox : ‖zfinite-zref‖ < (L-K)*r) :
    ‖zfinite-z‖ < L*r := by
  calc
    _ = ‖(zfinite-zref)+(zref-z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖zfinite-zref‖+‖zref-z‖ := norm_add_le _ _
    _ < _ := by linarith only [href,happrox]

/-- The ratio ball permits a vertical slope larger than the scalar roof
transport bound whenever the two constants are strict. -/
theorem relaxed_vertical_increase {r K L z roof : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hKL : K < L) (hroof : roof ≤ z+K*r) :
    let δ := ((K+L)/2)*r
    roof < z+δ ∧ |δ| < L*r := by
  dsimp only
  have hpos : 0 ≤ ((K+L)/2)*r :=
    mul_nonneg (by linarith only [hK,hKL]) hr.le
  rw [abs_of_nonneg hpos]
  exact ⟨hroof.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_right (by linarith only [hKL]) hr) z),
    mul_lt_mul_of_pos_right (by linarith only [hKL]) hr⟩

/-- The price cap is linear on the ray opposite a vertex, with slope
the negative of that vertex's score. -/
theorem opposite_vertex_cap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (center vertex : ι → ℝ) (i j : ι) (hji : j ≠ i)
    (hc : ∀ k, 0 < center k) {t : ℝ} (ht : 0 ≤ t) :
    let β := fun k => (1+t)*center k - (if k=i then t else 0)
    (∀ k, β k / center k ≤ 1+t) ∧ β j / center j = 1+t ∧
      (∑ k, β k*vertex k) - (1+t)*(∑ k, center k*vertex k) = -t*vertex i := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro k
    apply (div_le_iff₀ (hc k)).2
    split <;> linarith only [ht]
  · rw [if_neg hji, sub_zero, mul_div_cancel_right₀ _ (hc j).ne']
  · simp only [sub_mul, mul_assoc, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hs : (∑ k, (if k=i then t else 0)*vertex k)=t*vertex i := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [hs]
    ring

/-- The price test over the ratio ball alone passes on the ray opposite
a vertex if the proposed slope has a larger signed component. -/
theorem opposite_vertex_relaxed_gain {S G f : ℝ}
    (hSG : 0 < S+G) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, 0 < t*(S+G)+t^2*f := by
  let ε := (S+G)/(1+|f|)
  have hden : 0 < 1+|f| := by positivity
  have hε : 0 < ε := div_pos hSG hden
  refine ⟨ε,hε,?_⟩
  intro t ht
  have h := (lt_div_iff₀ hden).1 ht.2
  have haf := mul_le_mul_of_nonneg_left (neg_abs_le f) ht.1.le
  have hpos : 0 < S+G+t*f := by nlinarith only [h,haf,ht.1]
  calc
    _ = t*(S+G+t*f) := by ring
    _ > 0 := mul_pos ht.1 hpos

/-- Along the opposite ray, a reference spoke has an exactly linear
surplus. Every lift at the same projection pays just its signed normal
difference from the reference. -/
theorem opposite_edge_return_surplus {r t price vertex Qref Qlift Δ : ℝ}
    (hr : 0 < r) (hscale : Qref=(t/r)*price) (hchange : Qlift=Qref+Δ) :
    Qlift-(-t*vertex)=t*(vertex+price/r)+Δ := by
  rw [hchange,hscale]
  have h := hr.ne'
  field_simp
  ring

/-- Replacing the seed of a chord at the exact same projection changes
the output normal by precisely the retained fraction. -/
theorem edge_return_replace_seed {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u b : E) (z zfinite h : F) (t : ℝ) :
    (chord P (u,zfinite) (b,h) t).1 = (chord P (u,z) (b,h) t).1 ∧
      (chord P (u,zfinite) (b,h) t).2-(chord P (u,z) (b,h) t).2 =
        (1-t) • (zfinite-z) := by
  refine ⟨rfl,?_⟩
  simp only [chord]
  module

/-- The same two endpoints produce the fan at the contact. Their centered
responses average to the fan's normal change. -/
theorem opposite_fan_response {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (hom : ∀ (s : ℝ) x, P (s • x) = s^2 • P x)
    (u x : E) (z zedge zv : F) {r weight : ℝ}
    (hr : 0 < r) (hweight : weight=r/(1+r)) :
    (chord P (u-r • x,zedge) (u+x,zv) weight).2-z =
      (1-weight) • (zedge-z+P (-(r • x))) + weight • (zv-z+P x) := by
  rw [show -(r • x) = (-r) • x by module, hom]
  simp only [chord]
  rw [show u+x-(u-r • x)=(1+r) • x by module, hom]
  have hcoef : weight*(1-weight)*(1+r)^2=(1-weight)*(-r)^2+weight := by
    have hden : 1+r ≠ 0 := by positivity
    rw [hweight]
    field_simp
    ring
  rw [smul_smul,hcoef]
  module

/-- The better sign for a fixed opposite-edge test is
governed by a ratio of two explicit fan quantities. -/
theorem opposite_fan_price_test {κ C a b loss plusPrice minusPrice : ℝ}
    (hκ : 0 < κ) (hloss : 0 < loss)
    (hplus : plusPrice = 2*κ*(|a|+b)-C*loss)
    (hminus : minusPrice = 2*κ*(|a|-b)-C*loss) :
    (0 < plusPrice ∨ 0 < minusPrice) ↔ C/κ < 2*(|a|+|b|)/loss := by
  rw [lt_div_iff₀ hloss]
  have hmul : (C/κ)*loss*κ = C*loss := by
    rw [mul_comm (C/κ) loss, mul_assoc, div_mul_cancel₀ _ hκ.ne', mul_comm]
  constructor
  · intro h
    have hx : C*loss < 2*(|a|+|b|)*κ := by
      rcases h with h|h
      · have hh := mul_le_mul_of_nonneg_left (le_abs_self b) (by positivity : 0 ≤ 2*κ)
        linarith only [h,hplus,hh]
      · have hh := mul_le_mul_of_nonneg_left (neg_le_abs b) (by positivity : 0 ≤ 2*κ)
        linarith only [h,hminus,hh]
    exact lt_of_mul_lt_mul_right (by rwa [hmul]) hκ.le
  · intro h
    have hx := mul_lt_mul_of_pos_right h hκ
    rw [hmul] at hx
    by_cases hb : 0 ≤ b
    · left
      rw [abs_of_nonneg hb] at hx
      linarith only [hx,hplus]
    · right
      rw [abs_of_neg (lt_of_not_ge hb)] at hx
      linarith only [hx,hminus]

/-- The opposite assignments change the two scores into their sum or
their difference. -/
theorem fan_abs_sum (a b : ℝ) :
    |a|+|b| = max |a+b| |a-b| := by
  have hm₁ : |a+b| ≤ |a|+|b| := abs_add_le a b
  have hm₂ : |a-b| ≤ |a|+|b| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  apply le_antisymm _ (max_le hm₁ hm₂)
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · calc
      |a|+|b| = |a+b| := by simp [abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg (add_nonneg ha hb)]
      _ ≤ _ := le_max_left _ _
  · rw [abs_of_nonneg ha,abs_of_nonpos hb]
    exact (le_abs_self (a-b)).trans (le_max_right _ _)
  · rw [abs_of_nonpos ha,abs_of_nonneg hb]
    have h := (neg_le_abs (a-b)).trans (le_max_right |a+b| |a-b|)
    linarith only [h]
  · calc
      |a|+|b| = |a+b| := by rw [abs_of_nonpos ha,abs_of_nonpos hb,abs_of_nonpos (add_nonpos ha hb)]; ring
      _ ≤ _ := le_max_left _ _

/-- Appending the two fan endpoints with balanced weights moves the
midpoint projection only by the small change in the retained masses. -/
theorem crossed_fan_projections {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u e X Y : E) (zp zm ap am : F) (d δ t : ℝ)
    (hbal : t • X+(1-t) • Y=0) :
    let p := chord P (u+d • e,zp) (u+X,ap) (2*δ*t)
    let q := chord P (u-d • e,zm) (u+Y,am) (2*δ*(1-t))
    (1/2 : ℝ) • (p.1+q.1) = u+(δ*(1-2*t)*d) • e ∧
      p.1-q.1 = (2*d) • e+(2*δ) • (t • X-(1-t) • Y-d • e) := by
  dsimp only [chord]
  constructor
  · have hh : (2*δ*t) • X+(2*δ*(1-t)) • Y=0 := by
      calc
        _ = (2*δ) • (t • X+(1-t) • Y) := by module
        _ = _ := by rw [hbal,smul_zero]
    have he : (1/2 : ℝ) • ((1-2*δ*t) • (u+d • e)+(2*δ*t) • (u+X)+
        ((1-2*δ*(1-t)) • (u-d • e)+(2*δ*(1-t)) • (u+Y))) =
        u+(δ*(1-2*t)*d) • e+(1/2 : ℝ) • ((2*δ*t) • X+(2*δ*(1-t)) • Y) := by
      module
    rw [he,hh,smul_zero,add_zero]
  · module

/-- The exact normal increment per fraction of an endpoint join
converges to its response at the contact. -/
theorem fan_append_response_limit (P : Plane → Plane) (hP : Continuous P)
    (u X z₀ Z : Plane) (x z : ℕ → Plane) (t : ℕ → ℝ)
    (hx : Filter.Tendsto x Filter.atTop (𝓝 u))
    (hz : Filter.Tendsto z Filter.atTop (𝓝 z₀))
    (ht : Filter.Tendsto t Filter.atTop (𝓝 0)) :
    let R := fun j => Z-z j+(1-t j) • P (u+X-x j)
    (∀ j, (chord P (x j,z j) (u+X,Z) (t j)).2-z j=t j • R j) ∧
      Filter.Tendsto R Filter.atTop (𝓝 (Z-z₀+P X)) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp only [chord]
    module
  · have hz' : Filter.Tendsto (fun j => Z-z j) Filter.atTop (𝓝 (Z-z₀)) :=
      tendsto_const_nhds.sub hz
    have ht' : Filter.Tendsto (fun j => 1-t j) Filter.atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht)
    have hx' : Filter.Tendsto (fun j => u+X-x j) Filter.atTop (𝓝 X) := by
      simpa only [add_comm u X,add_sub_cancel_right] using
        ((tendsto_const_nhds (x := u+X)).sub hx)
    simpa only [one_smul,Function.comp_def] using
      hz'.add (ht'.smul ((hP.tendsto X).comp hx'))

/-- Squaring the physical ratio after the crossed moves gives the
normalized coefficient that includes the changed projection. -/
theorem crossed_fan_ratio_square (N e H X : Plane) {d L ρ : ℝ}
    (hd : d ≠ 0) (hL : L ≠ 0) (he : dot e e=1) :
    let n := (1/(2*L*d)) • N
    let Δz := N+(2*ρ*d^2) • H
    let Δx := (2*d) • e+(2*ρ*d^2) • X
    (dot Δz Δz-L^2*dot Δx Δx)/(4*L*d^3) =
      (dot N N-4*L^2*d^2)/(4*L*d^3)+2*ρ*(dot n H-L*dot e X)
        +(ρ^2/L)*d*(dot H H-L^2*dot X X) := by
  dsimp only
  have hn : dot ((1/(2*L*d)) • N) H = dot N H/(2*L*d) := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have he' : e.1*e.1+e.2*e.2=1 := he
  have hdiff : dot (N+(2*ρ*d^2) • H) (N+(2*ρ*d^2) • H) -
      L^2*dot ((2*d) • e+(2*ρ*d^2) • X) ((2*d) • e+(2*ρ*d^2) • X) =
      dot N N-4*L^2*d^2+4*ρ*d^2*(dot N H-2*L^2*d*dot e X)+
        4*ρ^2*d^4*(dot H H-L^2*dot X X) := by
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination -4*L^2*d^2*he'
  rw [hn,hdiff]
  field_simp
  ring

/-- For a bounded quadratic excess, the original normalized squared
excess has the same limit as the unsquared excess. -/
theorem fan_squared_excess_conversion {E d L : ℝ} (hd : d ≠ 0) (hL : L ≠ 0) :
    ((2*L*d+E)^2-4*L^2*d^2)/(4*L*d^3) = (E/d^2)*(1+d*(E/d^2)/(4*L)) := by
  field_simp
  ring

/-- The normalization in the squared ratio leaves only the signed
linear term from the two new endpoint responses. -/
theorem crossed_fan_ratio_limit (e n₀ H₀ X₀ : Plane) (n H X : ℕ → Plane)
    (d base : ℕ → ℝ) (ρ L C : ℝ)
    (hn : Filter.Tendsto n Filter.atTop (𝓝 n₀))
    (hH : Filter.Tendsto H Filter.atTop (𝓝 H₀))
    (hX : Filter.Tendsto X Filter.atTop (𝓝 X₀))
    (hd : Filter.Tendsto d Filter.atTop (𝓝 0))
    (hbase : Filter.Tendsto base Filter.atTop (𝓝 C)) :
    Filter.Tendsto (fun j => base j+2*ρ*(dot (n j) (H j)-L*dot e (X j))+
      (ρ^2/L)*d j*(dot (H j) (H j)-L^2*dot (X j) (X j))) Filter.atTop
      (𝓝 (C+2*ρ*(dot n₀ H₀-L*dot e X₀))) := by
  have hdot : Continuous (fun p : Plane × Plane => dot p.1 p.2) := by
    unfold dot
    fun_prop
  have h1 : Filter.Tendsto (fun j => dot (n j) (H j)) Filter.atTop (𝓝 (dot n₀ H₀)) :=
    (hdot.tendsto (n₀,H₀)).comp (hn.prodMk_nhds hH)
  have h2 : Filter.Tendsto (fun j => dot e (X j)) Filter.atTop (𝓝 (dot e X₀)) :=
    (hdot.tendsto (e,X₀)).comp (tendsto_const_nhds.prodMk_nhds hX)
  have h3 : Filter.Tendsto (fun j => dot (H j) (H j)) Filter.atTop (𝓝 (dot H₀ H₀)) :=
    (hdot.tendsto (H₀,H₀)).comp (hH.prodMk_nhds hH)
  have h4 : Filter.Tendsto (fun j => dot (X j) (X j)) Filter.atTop (𝓝 (dot X₀ X₀)) :=
    (hdot.tendsto (X₀,X₀)).comp (hX.prodMk_nhds hX)
  have hl := hbase.add ((tendsto_const_nhds (x := 2*ρ)).mul
    (h1.sub ((tendsto_const_nhds (x := L)).mul h2)))
  have hr := (((tendsto_const_nhds (x := ρ^2/L)).mul hd).mul
    (h3.sub ((tendsto_const_nhds (x := L^2)).mul h4)))
  simpa only [mul_zero,zero_mul,add_zero] using hl.add hr

/-- At a surviving contact, a negative limit for the normalized ratio
and a positive lower limit for the height cannot hold for the same
choice of fraction. -/
theorem crossed_fan_price_bound {C κ gain loss : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hl : 0 ≤ loss) (ratio height : ℝ → ℕ → ℝ)
    (hRatio : ∀ ρ > 0, Filter.Tendsto (ratio ρ) Filter.atTop (𝓝 (C-2*ρ*gain)))
    (hHeight : ∀ ρ > 0, Filter.Tendsto (height ρ) Filter.atTop (𝓝 (κ-ρ*loss)))
    (hRoof : ∀ ρ > 0, ∀ᶠ j in Filter.atTop, ratio ρ j < 0 → height ρ j ≤ 0) :
    2*κ*gain ≤ C*loss := by
  by_contra! h
  have hg : 0 < gain := by
    by_contra! hn
    exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*κ) hn).trans
      (mul_nonneg hC hl))) h
  obtain ⟨ρ,hρ,hratio,hheight⟩ := choose_donor_step hC hκ hg hl h
  have hr := (tendsto_order.1 (hRatio ρ hρ)).2 0 (sub_neg.mpr hratio)
  have hh := (tendsto_order.1 (hHeight ρ hρ)).1 0 (sub_pos.mpr hheight)
  have hf : ∀ᶠ _ : ℕ in Filter.atTop, False := by
    filter_upwards [hr,hh,hRoof ρ hρ] with j hj hk hm
    exact (not_lt_of_ge (hm hj)) hk
  obtain ⟨_,hj⟩ := hf.exists
  exact hj

/-- The central lift and the crossed returns control complementary
signed prices. Together they exclude a strict win on this fan. -/
theorem opposite_fan_blocked {κ C a b loss : ℝ}
    (hκ : 0 < κ) (hloss : 0 < loss)
    (hCentral : 2*κ*|a+b| ≤ C*loss)
    (hCrossed : 2*κ*|a-b| ≤ C*loss) :
    2*(|a|+|b|)/loss ≤ C/κ := by
  have h : 2*κ*(|a|+|b|) ≤ C*loss := by
    rw [fan_abs_sum]
    rcases le_total |a+b| |a-b| with hh|hh
    · rw [max_eq_right hh]
      exact hCrossed
    · rw [max_eq_left hh]
      exact hCentral
  apply (div_le_iff₀ hloss).2
  have hp := (le_div_iff₀ hκ).2 (show (2*(|a|+|b|))*κ ≤ C*loss by linarith only [h])
  convert hp using 1
  ring

/-- The normalized change in midpoint bend vanishes along the crossed
joins, by degree-two homogeneity and continuity at the contact direction. -/
theorem crossed_fan_bend_limit (P : Plane → Plane) (hP : Continuous P)
    (hom : ∀ (s : ℝ) x, P (s • x) = s^2 • P x)
    (e X₀ : Plane) (X : ℕ → Plane) (ρ : ℝ) (d : ℕ → ℝ)
    (hX : Filter.Tendsto X Filter.atTop (𝓝 X₀))
    (hd : Filter.Tendsto d Filter.atTop (𝓝 0)) :
    (∀ j, (1/4 : ℝ) • P ((2*d j) • e+(2*ρ*(d j)^2) • X j) =
      (d j)^2 • P (e+(ρ*d j) • X j)) ∧
      Filter.Tendsto (fun j => P (e+(ρ*d j) • X j)-P e) Filter.atTop (𝓝 0) := by
  constructor
  · intro j
    rw [show (2*d j) • e+(2*ρ*(d j)^2) • X j =
      (2*d j) • (e+(ρ*d j) • X j) by module, hom, smul_smul]
    congr 1
    ring
  · have hs : Filter.Tendsto (fun j => ρ*d j) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := ρ)).mul hd
    have hh : Filter.Tendsto (fun j => e+(ρ*d j) • X j) Filter.atTop (𝓝 e) := by
      simpa only [zero_smul,add_zero] using (tendsto_const_nhds (x := e)).add (hs.smul hX)
    simpa only [sub_self,Function.comp_def] using
      ((hP.tendsto e).comp hh).sub (tendsto_const_nhds (x := P e))

/-- A finite seed at the contact cannot improve even a tied reference
price, because both signed central responses are nonpositive. -/
theorem centered_seed_fan_nonpos {κ C a loss s price : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (hprice : price ≤ 0)
    (hc : 2*κ*|a| ≤ C*loss) :
    price+s*(2*κ*a-C*loss) ≤ 0 ∧ price+s*(-2*κ*a-C*loss) ≤ 0 := by
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity : 0 ≤ 2*κ)
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs a) (by positivity : 0 ≤ 2*κ)
  exact ⟨add_nonpos hprice (mul_nonpos_of_nonneg_of_nonpos hs (by linarith only [h₁,hc])),
    add_nonpos hprice (mul_nonpos_of_nonneg_of_nonpos hs (by linarith only [h₂,hc]))⟩

/-- At the edge foot only the derivative of the joining fraction
contributes to the derivative of the corrected fan. -/
theorem fan_foot_corrected_derivative {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : ℝ → ℝ) (R : ℝ → F) (W R₀ R' : F) (a : ℝ)
    (ht : HasDerivAt t a 0) (hzero : t 0=0)
    (hR : HasDerivAt R R' 0) (hval : R 0=R₀) :
    HasDerivAt (fun r => t r • W+(t r*(1-t r)) • R r) (a • (W+R₀)) 0 := by
  have hc : HasDerivAt (fun r => 1-t r) (-a) 0 := by
    simpa only [zero_sub] using (hasDerivAt_const 0 (1 : ℝ)).sub ht
  have htR := (ht.mul hc).smul hR
  have hg := (ht.smul_const W).add htR
  simpa only [hzero,hval,sub_zero,one_mul,mul_one,zero_mul,mul_zero,add_zero,
    zero_add,zero_smul,smul_add] using hg

/-- The corrected derivative at the foot fits the very same constant
as the edge bound, including when the apex is close to the edge. -/
theorem fan_foot_corrected_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W R : F) {H Hₑ C : ℝ} (hH : 0 < H)
    (hW : ‖W‖ ≤ C*H*(Hₑ-H)) (hR : ‖R‖ ≤ C*H^2) :
    ‖(1/H) • (W+R)‖ ≤ C*Hₑ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hH)]
  have h := add_le_add hW hR
  have hb : ‖W+R‖ ≤ C*H*Hₑ := (norm_add_le _ _).trans (by linarith only [h])
  calc
    _ ≤ (1/H)*(C*H*Hₑ) := mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hH).le
    _ = _ := by field_simp; ring

/-- An outward normal at a fan value separates it strictly from a
contact in the interior of the same disk. -/
theorem disk_radial_fan_gain (fan center : Plane) {k : ℝ} (hk : 0 < k)
    (hinterior : dot center center < dot fan fan) :
    0 < dot (k • fan) (fan-center) := by
  have h : dot fan fan-dot center center < 2*dot fan (fan-center) := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub] at hinterior ⊢
    have hd : 0 < (fan.1-center.1)^2+(fan.2-center.2)^2 := by
      by_contra! hn
      have hx : fan.1=center.1 := sub_eq_zero.mp (pow_eq_zero (by
        nlinarith only [hn, sq_nonneg (fan.1-center.1), sq_nonneg (fan.2-center.2)] :
          (fan.1-center.1)^2=0))
      have hy : fan.2=center.2 := sub_eq_zero.mp (pow_eq_zero (by
        nlinarith only [hn, sq_nonneg (fan.1-center.1), sq_nonneg (fan.2-center.2)] :
          (fan.2-center.2)^2=0))
      rw [hx,hy] at hinterior
      exact (lt_irrefl _) hinterior
    nlinarith only [hd]
  have hp : 0 < dot fan (fan-center) := by linarith only [h,hinterior]
  have he : dot (k • fan) (fan-center)=k*dot fan (fan-center) := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  exact mul_pos hk hp

/-- A strict finite improvement inside a family subject to the price
cap excludes equality for the reference on the same ray. -/
theorem reference_deficit_strict {t D gain : ℝ} (ht : 0 < t) (hg : 0 < gain)
    (hcap : -t*D+gain ≤ 0) :
    0 < D ∧ gain ≤ t*D := by
  have hb : gain ≤ t*D := by linarith only [hcap]
  exact ⟨pos_of_mul_pos_left (by simpa only [mul_comm D t] using hg.trans_le hb) ht.le,hb⟩

/-- The shared mass comparison also allows unequal fractions of the two
edge inputs. Their signed mean score stays below the cap at their mean. -/
theorem weighted_edge_donor_budget {ι : Type*} [Fintype ι] (center β vertex : ι → ℝ)
    {M t Qp Qq Sp Sq : ℝ} (hc : ∀ i, 0 < center i)
    (hM : ∀ i, β i / center i ≤ M) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hp : Sp ≤ Qp) (hq : Sq ≤ Qq)
    (hcap : (∀ i, 0 ≤ M*center i-β i) →
      t*Qp+(1-t)*Qq+(∑ i, (M*center i-β i)*vertex i) ≤ 0) :
    t*Sp+(1-t)*Sq ≤ (∑ i, β i*vertex i)-M*(∑ i, center i*vertex i) := by
  have hweights i : 0 ≤ M*center i-β i := sub_nonneg.mpr ((div_le_iff₀ (hc i)).1 (hM i))
  have h := hcap hweights
  have hs : (∑ i, (M*center i-β i)*vertex i) =
      M*(∑ i, center i*vertex i)-(∑ i, β i*vertex i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [h, hs, mul_le_mul_of_nonneg_left hp ht,
    mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht₁)]

/-- Changing the common seed of two spokes changes the midpoint normal
by precisely the combined mass that remains on that seed. -/
theorem two_spoke_seed_change {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u b c : E) (W W' B C : F) (s t : ℝ) :
    let m (z : F) := chord P (chord P (u,z) (b,B) s) (chord P (u,z) (c,C) t) (1/2)
    (m W').1=(m W).1 ∧ (m W').2-(m W).2=(1-(s+t)/2) • (W'-W) := by
  simp only [chord]
  refine ⟨trivial,?_⟩
  module

/-- At or below the terminal scale, a midpoint with nonnegative linear
loss stays below the cap after a radial return and a change of seed. -/
theorem common_edge_return_nonpos {r T gain loss α β shift surplus : ℝ}
    (hr : 0 ≤ r) (hrT : r ≤ T) (hT : 0 < T) (hloss : 0 ≤ loss)
    (hterminal : T^2*gain-T*loss ≤ 0)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hshift : shift ≤ 0)
    (hscore : surplus=α*(r^2*gain-r*loss)+β*shift) : surplus ≤ 0 := by
  obtain ⟨hscore₁,hscore₂⟩ := terminal_spoke_surplus_nonpos hr hrT hT hloss hterminal
  rw [hscore]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (hscore₁.trans hscore₂))
    (mul_nonpos_of_nonneg_of_nonpos hβ hshift)

/-- A positive coefficient in the signed midpoint expansion gives a
strict improvement on sufficiently small actual splits. -/
theorem fan_midpoint_gain_of_limit (g d : ℕ → ℝ) {bend quad : ℝ}
    (hpos : 0 < quad+bend) (hd : ∀ j, 0 < d j)
    (hlim : Filter.Tendsto (fun j => g j/(d j)^2) Filter.atTop (𝓝 quad)) :
    ∀ᶠ j in Filter.atTop, 0 < g j+bend*(d j)^2 := by
  have h := (tendsto_order.1 hlim).1 (-bend) (by linarith only [hpos])
  filter_upwards [h] with j hj
  have hsq : 0 < (d j)^2 := sq_pos_of_pos (hd j)
  have hp := (lt_div_iff₀ hsq).1 hj
  linarith only [hp]

open SpraySiblingResponse (Recipe root Valid)

/-- The midpoint and radial return reuse a finite seed and two finite
edge lifts, with all the constituent joins retained in the recipe. -/
theorem finite_same_edge_midpoint_return {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (allows : (E × F) → (E × F) → Prop) (S : Set (E × F))
    (T A B : Recipe E F) (s t r : I)
    (hT : Valid P allows S T) (hA : Valid P allows S A) (hB : Valid P allows S B)
    (hleft : allows (root P T) (root P A)) (hright : allows (root P T) (root P B))
    (hmid : allows (chord P (root P T) (root P A) (s : ℝ))
      (chord P (root P T) (root P B) (t : ℝ)))
    (hreturn : allows (root P T) (chord P (chord P (root P T) (root P A) (s : ℝ))
      (chord P (root P T) (root P B) (t : ℝ)) (1/2))) :
    ∃ W, Valid P allows S W ∧ root P W=chord P (root P T)
      (chord P (chord P (root P T) (root P A) (s : ℝ))
        (chord P (root P T) (root P B) (t : ℝ)) (1/2)) (r : ℝ) := by
  let half : I := ⟨1/2,by norm_num,by norm_num⟩
  exact ⟨.join r T (.join half (.join s T A) (.join t T B)),
    ⟨hT,⟨⟨hT,hA,hleft⟩,⟨hT,hB,hright⟩,hmid⟩,hreturn⟩,rfl⟩

/-- Two successive joins, with the first fraction given and the final
boundary weights in the ratio α : β. -/
theorem successive_edge_projection {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (u A B : E) (z zA zB : F) {α β q : ℝ}
    (hden : α+β*q ≠ 0) :
    let r := q/(α+β*q)
    let p := chord P (u,z) (u+A,zA) q
    let m := chord P p (u+B,zB) (r*β)
    p.1=u+q • A ∧ m.1=u+r • (α • A+β • B) := by
  let r := q/(α+β*q)
  have hr : (1-r*β)*q=r*α := by
    dsimp [r]
    field_simp
    ring
  have hp : (chord P (u,z) (u+A,zA) q).1=u+q • A := by
    dsimp only [chord]
    module
  refine ⟨hp,?_⟩
  change (chord P (chord P (u,z) (u+A,zA) q) (u+B,zB) (r*β)).1=_
  simp only [chord,show (1-q) • u+q • (u+A)=u+q • A by module]
  calc
    _ = u+((1-r*β)*q) • A+(r*β) • B := by module
    _ = _ := by rw [hr]; module

/-- Subtract the quadratic that agrees on the two anchor directions and
on their mean. Only the last bend contributes a centered defect. -/
theorem successive_edge_response {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P Q : E → F) (u A B : E) (z zA zB : F) {α β q : ℝ}
    (hden : α+β*q ≠ 0)
    (hP : ∀ (s : ℝ) x, P (s • x)=s^2 • P x)
    (hQ : ∀ (s : ℝ) x, Q (s • x)=s^2 • Q x)
    (hquad : ∀ (x y : E) (s : ℝ),
      Q ((1-s) • x+s • y)=(1-s) • Q x+s • Q y-(s*(1-s)) • Q (y-x))
    (ha : P A=Q A) (hb : P B=Q B) (hmean : P (α • A+β • B)=Q (α • A+β • B)) :
    let r := q/(α+β*q)
    let p := chord P (u,z) (u+A,zA) q
    let m := chord P p (u+B,zB) (r*β)
    m.2-z+P (m.1-u) =
      r • (α • (zA-z+P A)+β • (zB-z+P B)) +
        (r*(α*β/(α+β*q))) • (P (B-q • A)-Q (B-q • A)) := by
  let r := q/(α+β*q)
  let p := chord P (u,z) (u+A,zA) q
  let m := chord P p (u+B,zB) (r*β)
  change m.2-z+P (m.1-u)=_
  obtain ⟨hp,hm⟩ := successive_edge_projection P u A B z zA zB hden
  change p.1=u+q • A at hp
  change m.1=u+r • (α • A+β • B) at hm
  have hcoef : (1-r*β)*q=r*α := by dsimp [r]; field_simp; ring
  have hret : (r*β)*(1-r*β)=r*(α*β/(α+β*q)) := by
    dsimp [r]
    field_simp
    ring
  have harg : (1-r*β) • (q • A)+(r*β) • B=r • (α • A+β • B) := by
    rw [smul_smul,hcoef]
    module
  have hnorm : r^2 • Q (α • A+β • B)+((r*β)*(1-r*β)) • Q (B-q • A) =
      (1-r*β) • (q^2 • Q A)+(r*β) • Q B := by
    have h := hquad (q • A) B (r*β)
    rw [harg,hQ,hQ] at h
    rw [h]
    abel
  have hp2 : p.2=(1-q) • z+q • zA+(q*(1-q)) • P A := by
    simp [p,chord]
  have hm2 : m.2=(1-r*β) • p.2+(r*β) • zB+((r*β)*(1-r*β)) • P (B-q • A) := by
    change (1-r*β) • p.2+(r*β) • zB+((r*β)*(1-r*β)) • P (u+B-p.1)=_
    rw [hp,show u+B-(u+q • A)=B-q • A by abel]
  rw [hm,add_sub_cancel_left,hP,hmean,hm2,hp2,ha,hb,← hret]
  calc
    _ = ((1-r*β)*q) • (zA-z) + (r*β) • (zB-z) + ((1-r*β)*q*(1-q)) • Q A +
        (r^2 • Q (α • A+β • B)+((r*β)*(1-r*β)) • Q (B-q • A)) +
        ((r*β)*(1-r*β)) • (P (B-q • A)-Q (B-q • A)) := by module
    _ = ((1-r*β)*q) • (zA-z) + (r*β) • (zB-z) +
        (((1-r*β)*q*(1-q))+(1-r*β)*q^2) • Q A+(r*β) • Q B +
        ((r*β)*(1-r*β)) • (P (B-q • A)-Q (B-q • A)) := by rw [hnorm]; module
    _ = _ := by
      rw [show ((1-r*β)*q*(1-q))+(1-r*β)*q^2=(1-r*β)*q by ring,hcoef]
      module

/-- The quartic numerator after quadratic subtraction has a root at
zero and at the negative ratio of the two anchor masses. The remaining
factor is affine once the quartic coefficient has vanished. -/
theorem successive_cubic_factor {a b c k : ℝ} (hk : k ≠ 0)
    (hroot : a*(-k)^3+b*(-k)^2+c*(-k)=0) (q : ℝ) :
    a*q^3+b*q^2+c*q = q*(q+k)*(a*q+(b-k*a)) := by
  have hfac : (-k)*(a*k^2-b*k+c)=0 := by linear_combination hroot
  have h : a*k^2-b*k+c=0 := (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hk)
  linear_combination q*h

/-- Multiplying the corrected profile by the positive denominators
reduces the signed test to a quadratic. -/
theorem successive_signed_quadratic {q α S m n loss : ℝ} (hS : 0 < S) :
    0 < α*q*(m*q+n)/S-loss ↔ 0 < α*q*(m*q+n)-loss*S := by
  rw [sub_pos,lt_div_iff₀ hS,sub_pos]

/-- Exact endpoint decomposition of a quadratic on the first join interval. -/
theorem successive_quadratic_endpoints (a b c q : ℝ) :
    a*q^2+b*q+c=(1-q)*c+q*(a+b+c)-a*q*(1-q) := by ring

/-- With both endpoint prices bounded, an interior win needs strictly
more curvature than the sum of the square roots of both endpoint losses. -/
theorem successive_endpoint_loss_bound {q U V δ : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hb : δ ≤ (Real.sqrt U+Real.sqrt V)^2) :
    -U*(1-q)-V*q+δ*q*(1-q) ≤ 0 := by
  have hq' : 0 ≤ q*(1-q) := mul_nonneg hq.le (sub_nonneg.mpr hq₁.le)
  have h := mul_le_mul_of_nonneg_right hb hq'
  have he : U*(1-q)+V*q-(Real.sqrt U+Real.sqrt V)^2*q*(1-q) =
      ((1-q)*Real.sqrt U-q*Real.sqrt V)^2 := by
    linear_combination (1-q)*(Real.sq_sqrt hU).symm+q*(Real.sq_sqrt hV).symm
  nlinarith only [h,he,sq_nonneg ((1-q)*Real.sqrt U-q*Real.sqrt V)]

/-- Both successive moves assemble to a finite recipe whenever the
two edge permissions hold. -/
theorem finite_successive_edge_joins {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (allows : (E × F) → (E × F) → Prop) (S : Set (E × F))
    (T A B : Recipe E F) (s t : I)
    (hT : Valid P allows S T) (hA : Valid P allows S A) (hB : Valid P allows S B)
    (h₁ : allows (root P T) (root P A))
    (h₂ : allows (chord P (root P T) (root P A) (s : ℝ)) (root P B)) :
    ∃ W, Valid P allows S W ∧
      root P W=chord P (chord P (root P T) (root P A) (s : ℝ)) (root P B) (t : ℝ) :=
  ⟨.join t (.join s T A) B, ⟨⟨hT,hA,h₁⟩,hB,h₂⟩,rfl⟩

/-- Clear the positive denominators in the physical launch test. -/
theorem successive_launch_polynomial (R Y M N X : Plane) {α β q S L : ℝ}
    (hS : 0 < S) (hd : 0 < α+β*q) :
    let H := R-(q/(α+β*q)) • Y+(α*q/S) • (q • M+N)
    let D := S*(α+β*q)
    let V := D • R-(q*S) • Y+(α*q*(α+β*q)) • (q • M+N)
    dot H H < L^2*dot X X ↔ dot V V < D^2*L^2*dot X X := by
  dsimp only
  let H := R-(q/(α+β*q)) • Y+(α*q/S) • (q • M+N)
  let D := S*(α+β*q)
  have hD : 0 < D := mul_pos hS hd
  have hv : D • R-(q*S) • Y+(α*q*(α+β*q)) • (q • M+N)=D • H := by
    have h₁ : D*(q/(α+β*q))=q*S := by
      dsimp [D]
      field_simp
      ring
    have h₂ : D*(α*q/S)=α*q*(α+β*q) := by
      dsimp [D]
      field_simp
      ring
    simp only [H,smul_add,smul_sub,smul_smul]
    rw [h₁,← mul_assoc D (α*q/S) q,h₂]
  change dot H H < _ ↔ dot _ _ < D^2*L^2*dot X X
  rw [hv,show dot (D • H) (D • H)=D^2*dot H H by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring, mul_assoc]
  exact (mul_lt_mul_left (sq_pos_of_pos hD)).symm

/-- In a control with axial anchors the auxiliary correction peaks in
the interior even though the two endpoint corrections vanish. -/
theorem successive_auxiliary_control :
    let f := fun q : ℝ => (1/(2*(1+q))) *
      (-(profile (-q,1)).1-q/2)
    f 0=0 ∧ f 1=0 ∧ f (1/2)=1/20 := by
  norm_num [profile]

/-- A strict signed improvement of an anchor at a radial sample closes
the zero-loss case for a fixed ordered pair. The inverse scaling of
the donor mass preserves the original projected displacement. -/
theorem successive_boundary_loss_of_repair {α s gain Q Q' other cap : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hg : 0 < gain)
    (hscore : Q'=s*Q+gain) (hbalance : (α/s)*Q'+other ≤ cap) :
    0 < (α/s)*gain ∧ (α/s)*gain ≤ cap-(α*Q+other) := by
  have h : (α/s)*Q'=α*Q+(α/s)*gain := by
    rw [hscore, mul_add,← mul_assoc,div_mul_cancel₀ _ hs.ne']
  exact ⟨mul_pos (div_pos hα hs) hg, by linarith only [h,hbalance]⟩

/-- A strict initial price loss excludes sufficiently short fractions
for this fixed ordered pair. -/
theorem successive_short_fraction_blocked {a b c : ℝ} (hc : c < 0) :
    ∃ ε > 0, ∀ q ∈ Set.Ioo (0 : ℝ) ε, a*q^2+b*q+c < 0 := by
  have h₀ : (0 : ℝ) ∈ {q : ℝ | a*q^2+b*q+c < 0} := by simpa using hc
  have hopen : IsOpen {q : ℝ | a*q^2+b*q+c < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 h₀
  refine ⟨ε,hε,fun q hq ↦ hball ?_⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hq.1] using hq.2

/-- A lift above the cap must pass beyond the launch radius by an amount
controlled by its surplus and the deficit of an interior reference. -/
theorem surplus_forces_launch_excess {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : F) {L K r D G : ℝ} (hr : 0 < r) (hKL : K < L)
    (hD : 0 < D) (hG : 0 < G) (hy : ‖y‖ ≤ K*r)
    (hcap : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1-t) • y+t • x‖ ≤ L*r → t*G-(1-t)*D ≤ 0) :
    (L+(L-K)*G/D)*r ≤ ‖x‖ := by
  have hx : L*r < ‖x‖ := by
    by_contra! h
    have hc := hcap 1 ⟨zero_le_one, le_rfl⟩ (by simpa using h)
    have hc' : G ≤ 0 := by simpa using hc
    exact (not_lt_of_ge hc') hG
  have hmargin : 0 < (L-K)*r := mul_pos (sub_pos.mpr hKL) hr
  have hden : 0 < ‖x‖-K*r := by linarith
  let t := (L-K)*r/(‖x‖-K*r)
  have ht : 0 ≤ t := (div_pos hmargin hden).le
  have ht₁ : t ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have heq : t*(‖x‖-K*r) = (L-K)*r := div_mul_cancel₀ _ hden.ne'
  have hlaunch : ‖(1-t) • y+t • x‖ ≤ L*r := by
    calc
      _ ≤ ‖(1-t) • y‖+‖t • x‖ := norm_add_le _ _
      _ ≤ (1-t)*(K*r)+t*‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht₁)) _
      _ = L*r := by linarith only [heq]
  have hscore := hcap t ⟨ht,ht₁⟩ hlaunch
  have hbudget : t*(D+G) ≤ D := by linarith only [hscore]
  have hmul := mul_le_mul_of_nonneg_right hbudget hden.le
  have hprod : (L-K)*r*(D+G) ≤ D*(‖x‖-K*r) := by
    simpa only [mul_right_comm t (D+G), heq] using hmul
  have hdiff : (L-K)*G*r ≤ (‖x‖-L*r)*D := by
    linarith only [hprod]
  have hdiv := (div_le_iff₀ hD).mpr hdiff
  calc
    _ = L*r+((L-K)*G*r)/D := by ring
    _ ≤ ‖x‖ := by linarith only [hdiv]

/-- At a fixed projection the vertical join gives affine interpolation
of the signed surplus. A positive quadratic score forces a strict
failure of the physical launch test. -/
theorem successive_edge_tests_disjoint {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (fiber : Set F) (hconvex : Convex ℝ fiber)
    (score : F →ₗ[ℝ] ℝ) (x y : F) (hx : x ∈ fiber) (hy : y ∈ fiber)
    {L K r D p S cap : ℝ} (hr : 0 < r) (hKL : K < L)
    (hD : 0 < D) (hS : 0 < S) (href : ‖y‖ ≤ K*r)
    (hrefScore : score y-cap = -D) (hscore : score x-cap = p/S)
    (hcap : ∀ z ∈ fiber, ‖z‖ ≤ L*r → score z ≤ cap) :
    p ≤ 0 ∨ L*r < ‖x‖ := by
  by_cases hp : 0 < p
  · right
    have hgap := surplus_forces_launch_excess x y hr hKL hD (div_pos hp hS) href
      (fun t ht htLaunch ↦ by
        have hc := hcap ((1-t) • y+t • x)
          (hconvex hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)) htLaunch
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hc
        calc
          t*(p/S)-(1-t)*D = t*(score x-cap)+(1-t)*(score y-cap) := by
            rw [hrefScore, hscore]
            ring
          _ ≤ 0 := by linarith only [hc])
    exact (by
      have hpos := div_pos (mul_pos (sub_pos.mpr hKL) (div_pos hp hS)) hD
      linarith only [mul_pos hpos hr, hgap])
  · exact Or.inl (le_of_not_gt hp)

#print axioms KKM.SprayInteriorDonorCap.donor_mass_cutoff
#print axioms KKM.SprayInteriorDonorCap.donor_compensation_maximum
#print axioms KKM.SprayInteriorDonorCap.signed_donor_sum
#print axioms KKM.SprayInteriorDonorCap.choose_donor_step
#print axioms KKM.SprayInteriorDonorCap.joined_response
#print axioms KKM.SprayInteriorDonorCap.diagonal_donor_defect
#print axioms KKM.SprayInteriorDonorCap.midpoint_max_strict
#print axioms KKM.SprayInteriorDonorCap.midpoint_price_surplus

#print axioms KKM.SprayInteriorDonorCap.radial_sample
#print axioms KKM.SprayInteriorDonorCap.sampled_midpoint
#print axioms KKM.SprayInteriorDonorCap.radial_ratio_polynomial
#print axioms KKM.SprayInteriorDonorCap.sampled_price_threshold
#print axioms KKM.SprayInteriorDonorCap.spoke_loss_lower
#print axioms KKM.SprayInteriorDonorCap.small_spoke_surplus_nonpos

#print axioms KKM.SprayInteriorDonorCap.equal_spoke_surplus
#print axioms KKM.SprayInteriorDonorCap.relative_fraction_scale
#print axioms KKM.SprayInteriorDonorCap.ratio_root_interval
#print axioms KKM.SprayInteriorDonorCap.nonpositive_discriminant_blocks
#print axioms KKM.SprayInteriorDonorCap.feasible_spoke_scale

#print axioms KKM.SprayInteriorDonorCap.harmonic_midpoint_fraction

#print axioms KKM.SprayInteriorDonorCap.chord_sub_reference
#print axioms KKM.SprayInteriorDonorCap.terminal_spoke_corrected_ratio
#print axioms KKM.SprayInteriorDonorCap.restore_spoke_launch
#print axioms KKM.SprayInteriorDonorCap.terminal_spoke_launch
#print axioms KKM.SprayInteriorDonorCap.terminal_spoke_surplus_nonpos
#print axioms KKM.SprayInteriorDonorCap.terminal_spoke_scale_test_false

#print axioms KKM.SprayInteriorDonorCap.paired_donor_budget
#print axioms KKM.SprayInteriorDonorCap.quartic_edge_remainder
#print axioms KKM.SprayInteriorDonorCap.signed_rotated_quartic
#print axioms KKM.SprayInteriorDonorCap.signed_edge_quadratic_bound
#print axioms KKM.SprayInteriorDonorCap.signed_profile_edge_bound
#print axioms KKM.SprayInteriorDonorCap.signed_actual_profile_edge_bound
#print axioms KKM.SprayInteriorDonorCap.rotated_base_signed_coefficients
#print axioms KKM.SprayInteriorDonorCap.signed_tree_edge_bound
#print axioms KKM.SprayInteriorDonorCap.donor_midpoint_upper

#print axioms KKM.SprayInteriorDonorCap.midpoint_pair_of_strict_donor

#print axioms KKM.SprayInteriorDonorCap.signed_rotated_edge_anisotropy
#print axioms KKM.SprayInteriorDonorCap.signed_edge_gap_matrix
#print axioms KKM.SprayInteriorDonorCap.strict_edge_moment_gap
#print axioms KKM.SprayInteriorDonorCap.candidate_projection_on_ray
#print axioms KKM.SprayInteriorDonorCap.vertex_ray_launch_from_approximation
#print axioms KKM.SprayInteriorDonorCap.relaxed_vertical_increase

#print axioms KKM.SprayInteriorDonorCap.opposite_vertex_cap
#print axioms KKM.SprayInteriorDonorCap.opposite_vertex_relaxed_gain

#print axioms KKM.SprayInteriorDonorCap.opposite_edge_return_surplus

#print axioms KKM.SprayInteriorDonorCap.edge_return_replace_seed
#print axioms KKM.SprayInteriorDonorCap.opposite_fan_response
#print axioms KKM.SprayInteriorDonorCap.opposite_fan_price_test

#print axioms KKM.SprayInteriorDonorCap.fan_abs_sum
#print axioms KKM.SprayInteriorDonorCap.crossed_fan_projections
#print axioms KKM.SprayInteriorDonorCap.fan_append_response_limit
#print axioms KKM.SprayInteriorDonorCap.crossed_fan_ratio_square
#print axioms KKM.SprayInteriorDonorCap.fan_squared_excess_conversion
#print axioms KKM.SprayInteriorDonorCap.crossed_fan_ratio_limit
#print axioms KKM.SprayInteriorDonorCap.crossed_fan_price_bound
#print axioms KKM.SprayInteriorDonorCap.opposite_fan_blocked

#print axioms KKM.SprayInteriorDonorCap.crossed_fan_bend_limit
#print axioms KKM.SprayInteriorDonorCap.centered_seed_fan_nonpos

#print axioms KKM.SprayInteriorDonorCap.fan_foot_corrected_derivative
#print axioms KKM.SprayInteriorDonorCap.fan_foot_corrected_norm
#print axioms KKM.SprayInteriorDonorCap.disk_radial_fan_gain
#print axioms KKM.SprayInteriorDonorCap.reference_deficit_strict
#print axioms KKM.SprayInteriorDonorCap.weighted_edge_donor_budget
#print axioms KKM.SprayInteriorDonorCap.two_spoke_seed_change
#print axioms KKM.SprayInteriorDonorCap.common_edge_return_nonpos

#print axioms KKM.SprayInteriorDonorCap.fan_midpoint_gain_of_limit
#print axioms KKM.SprayInteriorDonorCap.finite_same_edge_midpoint_return

#print axioms KKM.SprayInteriorDonorCap.successive_edge_projection
#print axioms KKM.SprayInteriorDonorCap.successive_edge_response
#print axioms KKM.SprayInteriorDonorCap.successive_cubic_factor
#print axioms KKM.SprayInteriorDonorCap.successive_signed_quadratic
#print axioms KKM.SprayInteriorDonorCap.successive_quadratic_endpoints
#print axioms KKM.SprayInteriorDonorCap.successive_endpoint_loss_bound
#print axioms KKM.SprayInteriorDonorCap.finite_successive_edge_joins

#print axioms KKM.SprayInteriorDonorCap.successive_launch_polynomial
#print axioms KKM.SprayInteriorDonorCap.successive_auxiliary_control

#print axioms KKM.SprayInteriorDonorCap.successive_boundary_loss_of_repair
#print axioms KKM.SprayInteriorDonorCap.successive_short_fraction_blocked

end KKM.SprayInteriorDonorCap

#print axioms KKM.SprayInteriorDonorCap.surplus_forces_launch_excess
#print axioms KKM.SprayInteriorDonorCap.successive_edge_tests_disjoint
