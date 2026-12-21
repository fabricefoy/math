import SymmetricProductRadial
import SymmetricProductTangent
import SymmetricNegativeTrace
import Mathlib.Tactic.FieldSimp

/-! Normal-coordinate metric of the hyperbolic-plane times line tangent
frame. The normal-coordinate parallel-curvature input is explicit. -/
open Set Filter
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductRealization

open GaussLemma InterpolationRauch ParallelJacobi CovariantJacobi
  RadialJacobiIsometry
  KKM.SymmetricProductRadial KKM.SymmetricProductTangent
  KKM.SymmetricProductCurvatureAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Radial Jacobi multiplier for a nonpositive eigenvalue. -/
def modeFactor (l : ℝ) : ℝ :=
  if l = 0 then 1 else Real.sinh (Real.sqrt (-l)) / Real.sqrt (-l)

private theorem jacobi_mode
    (B : E →L[ℝ] E) (l : ℝ) (hl : l ≤ 0) (w : E) (hw : B w = l • w)
    {y dy : ℝ → E}
    (hy : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (dy t) (Icc 0 1) t ∧
      HasDerivWithinAt dy (-(B (y t))) (Icc 0 1) t)
    (h0 : y 0 = 0 ∧ dy 0 = w) :
    y 1 = modeFactor l • w := by
  by_cases hz : l = 0
  · have hw' : B w = 0 := by simpa [hz] using hw
    let z := fun t : ℝ => t • w
    let dz := fun _ : ℝ => w
    have hd (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
        HasDerivWithinAt z (dz t) (Icc 0 1) t ∧
        HasDerivWithinAt dz (-(B (z t))) (Icc 0 1) t := by
      refine ⟨?_,?_⟩
      · simpa only [z,dz,id_eq,one_smul] using
          ((hasDerivAt_id t).smul_const w).hasDerivWithinAt (s := Icc 0 1)
      · simpa only [z,dz,map_smul,hw',smul_zero,neg_zero] using
          (hasDerivAt_const t w).hasDerivWithinAt (s := Icc 0 1)
    have he := jacobi_ivp_compare B hy hd
      (show y 0 = z 0 ∧ dy 0 = dz 0 by simpa [z,dz] using h0)
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    simpa only [z,one_smul,modeFactor,hz,if_true] using he
  · have hpos : 0 < Real.sqrt (-l) := Real.sqrt_pos.2 (neg_pos.mpr (lt_of_le_of_ne hl hz))
    have hw' : B w = -(Real.sqrt (-l)^2) • w := by
      rw [Real.sq_sqrt (neg_nonneg.mpr hl),neg_neg]
      exact hw
    simpa only [modeFactor,hz,if_false] using
      KKM.SymmetricNegativeTrace.jacobi_hyperbolic_mode B (Real.sqrt (-l)) hpos.ne' w hw' hy h0

set_option maxHeartbeats 1800000 in
/-- Metric pairing of two actual radial Jacobi modes in the ambient
normal chart. Neither eigenvector is required to be unit. -/
theorem normal_metric_modes
    (m : MetricConnection E) (hm : m.domain = univ) (hg : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (v w z : E) (l n : ℝ) (hl : l ≤ 0) (hn : n ≤ 0)
    (hw : curvatureOperator m.Γ 0 v w = l • w)
    (hz : curvatureOperator m.Γ 0 v z = n • z) :
    m.g v w z = modeFactor l * modeFactor n * m.g 0 w z := by
  obtain ⟨P,hP,hY⟩ := normal_jacobi_frame m hm hg hr hp v
  have hq (a : E) (μ : ℝ) (hμ : μ ≤ 0)
      (ha : curvatureOperator m.Γ 0 v a = μ • a) :
      P.Q 1 a = modeFactor μ • a := by
    obtain ⟨y,dy,hy,hdy,hd,he⟩ := hY a
    exact he.trans (jacobi_mode (curvatureOperator m.Γ 0 v) μ hμ a ha hd ⟨hy,hdy⟩)
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  calc
    m.g v w z = m.g v (P.P 1 (P.Q 1 w)) (P.P 1 (P.Q 1 z)) := by
      rw [P.PQ 1 h1,P.PQ 1 h1]
    _ = m.g 0 (P.Q 1 w) (P.Q 1 z) := hP _ _
    _ = _ := by rw [hq w l hl hw,hq z n hn hz]; simp only [map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul]; ring

#print axioms normal_metric_modes

open KKM.SymmetricProductTangent.ProductFrame

set_option maxHeartbeats 2400000 in
/-- In the normal chart, the radial horizontal and line directions retain
their lengths, and the horizontal transverse direction has the hyperbolic
Jacobi factor. These three directions span the product plane when
`a²+b² > 0`. -/
theorem normal_product_modes (T : Curvature E) (F : ProductFrame T)
    (m : MetricConnection E) (hm : m.domain = univ) (hg : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hR : ∀ x y, curvatureOperator m.Γ 0 x y = T.R y x x)
    (a b c : ℝ) :
    let v := F.coords (a,b,c)
    let d := F.coords (a,b,0)
    let n := F.coords (b,-a,0)
    m.g v d d = a^2+b^2 ∧
    m.g v n n = (modeFactor (F.μ * (a^2+b^2)))^2 * (a^2+b^2) ∧
    m.g v F.s F.s = 1 ∧
    m.g v d n = 0 ∧ m.g v d F.s = 0 ∧ m.g v n F.s = 0 := by
  let v := F.coords (a,b,c)
  let d := F.coords (a,b,0)
  let n := F.coords (b,-a,0)
  have fs : F.s = F.coords (0,0,1) := by simp [coords_apply]
  have hd : curvatureOperator m.Γ 0 v d = (0:ℝ) • d := by
    rw [hR]
    change T.R (F.coords (a,b,0)) (F.coords (a,b,c)) (F.coords (a,b,c)) = _
    rw [F.curvature_coords]
    have he : a*b-b*a = 0 := by ring
    simp [he]
  have hn : curvatureOperator m.Γ 0 v n = (F.μ * (a^2+b^2)) • n := by
    rw [hR]
    change T.R (F.coords (b,-a,0)) (F.coords (a,b,c)) (F.coords (a,b,c)) = _
    rw [F.curvature_coords]
    dsimp only [n]
    simp only [coords_apply,zero_smul,add_zero]
    module
  have hs : curvatureOperator m.Γ 0 v F.s = (0:ℝ) • F.s := by
    rw [hR,fs,F.curvature_coords]
    simp
  have hl : F.μ * (a^2+b^2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg F.negative.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hdd : m.g 0 d d = a^2+b^2 := by
    rw [h0]
    change ⟪F.coords (a,b,0),F.coords (a,b,0)⟫_ℝ = _
    rw [F.metric_coords]
    ring
  have hnn : m.g 0 n n = a^2+b^2 := by
    rw [h0]
    change ⟪F.coords (b,-a,0),F.coords (b,-a,0)⟫_ℝ = _
    rw [F.metric_coords]
    ring
  have hss : m.g 0 F.s F.s = 1 := by
    rw [h0,fs,F.metric_coords]
    norm_num
  have hdn : m.g 0 d n = 0 := by
    rw [h0]
    change ⟪F.coords (a,b,0),F.coords (b,-a,0)⟫_ℝ = _
    rw [F.metric_coords]
    ring
  have hds : m.g 0 d F.s = 0 := by
    rw [h0,fs]
    change ⟪F.coords (a,b,0),F.coords (0,0,1)⟫_ℝ = _
    rw [F.metric_coords]
    ring
  have hns : m.g 0 n F.s = 0 := by
    rw [h0,fs]
    change ⟪F.coords (b,-a,0),F.coords (0,0,1)⟫_ℝ = _
    rw [F.metric_coords]
    ring
  have hf0 : modeFactor 0 = 1 := by simp [modeFactor]
  change m.g v d d = _ ∧ m.g v n n = _ ∧ m.g v F.s F.s = _ ∧
    m.g v d n = _ ∧ m.g v d F.s = _ ∧ m.g v n F.s = _
  rw [normal_metric_modes m hm hg hr hp v d d 0 0 le_rfl le_rfl hd hd,
    normal_metric_modes m hm hg hr hp v n n _ _ hl hl hn hn,
    normal_metric_modes m hm hg hr hp v F.s F.s 0 0 le_rfl le_rfl hs hs,
    normal_metric_modes m hm hg hr hp v d n _ _ le_rfl hl hd hn,
    normal_metric_modes m hm hg hr hp v d F.s 0 0 le_rfl le_rfl hd hs,
    normal_metric_modes m hm hg hr hp v n F.s _ _ hl le_rfl hn hs,
    hf0,hdd,hnn,hss,hdn,hds,hns]
  simp only [one_mul,mul_one,mul_zero]
  constructor
  · exact True.intro
  constructor
  · ring
  exact ⟨True.intro,True.intro,True.intro,True.intro⟩

#print axioms normal_product_modes

private theorem product_decompose (T : Curvature E) (F : ProductFrame T)
    (a b d e f : ℝ) (hab : a^2+b^2 ≠ 0) :
    F.coords (d,e,f) =
      ((a*d+b*e)/(a^2+b^2)) • F.coords (a,b,0) +
      ((b*d-a*e)/(a^2+b^2)) • F.coords (b,-a,0) + f • F.s := by
  have hs : F.s = F.coords (0,0,1) := by simp [coords_apply]
  have he : (d,e,f) =
      ((a*d+b*e)/(a^2+b^2)) • (a,b,(0:ℝ)) +
      ((b*d-a*e)/(a^2+b^2)) • (b,-a,(0:ℝ)) + f • (0,0,(1:ℝ)) := by
    apply Prod.ext
    · dsimp
      field_simp
      ring
    apply Prod.ext
    · dsimp
      field_simp
      ring
    · dsimp
      ring
  calc
    F.coords (d,e,f) = F.coords (_ + _ + _) := congrArg F.coords he
    _ = _ := by simp only [map_add,map_smul,← hs]

set_option maxHeartbeats 3000000 in
/-- The induced metric in normal coordinates on the product three-plane:
the hyperbolic polar metric in the first two coordinates and the ordinary
line metric in the third. The axis case is stated separately below. -/
theorem normal_product_metric (T : Curvature E) (F : ProductFrame T)
    (m : MetricConnection E) (hm : m.domain = univ) (hg : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hR : ∀ x y, curvatureOperator m.Γ 0 x y = T.R y x x)
    (a b c d e f i j k : ℝ) (hab : a^2+b^2 ≠ 0) :
    m.g (F.coords (a,b,c)) (F.coords (d,e,f)) (F.coords (i,j,k)) =
      ((a*d+b*e)*(a*i+b*j) +
        (modeFactor (F.μ * (a^2+b^2)))^2 * (b*d-a*e)*(b*i-a*j)) /
        (a^2+b^2) + f*k := by
  let v := F.coords (a,b,c)
  let r := F.coords (a,b,0)
  let n := F.coords (b,-a,0)
  have hmodes := normal_product_modes T F m hm hg hr hp h0 hR a b c
  change m.g v r r = _ ∧ m.g v n n = _ ∧ m.g v F.s F.s = _ ∧
    m.g v r n = _ ∧ m.g v r F.s = _ ∧ m.g v n F.s = _ at hmodes
  obtain ⟨hrr,hnn,hss,hrn,hrs,hns⟩ := hmodes
  have hnr : m.g v n r = 0 := (m.symmetric v (by simp [hm]) n r).trans hrn
  have hsr : m.g v F.s r = 0 := (m.symmetric v (by simp [hm]) F.s r).trans hrs
  have hsn : m.g v F.s n = 0 := (m.symmetric v (by simp [hm]) F.s n).trans hns
  rw [product_decompose T F a b d e f hab,product_decompose T F a b i j k hab]
  change m.g v (_ • r + _ • n + _ • F.s) (_ • r + _ • n + _ • F.s) = _
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,hrr,hnn,hss,hrn,hrs,hns,hnr,hsr,hsn,
    mul_zero,add_zero,zero_add,mul_one]
  field_simp
  ring

/-- On the line axis the radial Jacobi operator is zero on the entire
three-plane, so the normal metric there is Euclidean. -/
theorem normal_product_axis (T : Curvature E) (F : ProductFrame T)
    (m : MetricConnection E) (hm : m.domain = univ) (hg : ContDiff ℝ 1 m.Γ)
    (hr : ∀ (t : ℝ) (v : E), m.Γ (t • v) v v = 0)
    (hp : RadialJacobiParallel m)
    (h0 : ∀ x y, m.g 0 x y = ⟪x,y⟫_ℝ)
    (hR : ∀ x y, curvatureOperator m.Γ 0 x y = T.R y x x)
    (c d e f i j k : ℝ) :
    m.g (F.coords (0,0,c)) (F.coords (d,e,f)) (F.coords (i,j,k)) =
      d*i + e*j + f*k := by
  have hz (x y z : ℝ) : curvatureOperator m.Γ 0 (F.coords (0,0,c))
      (F.coords (x,y,z)) = (0:ℝ) • F.coords (x,y,z) := by
    rw [hR,F.curvature_coords]
    simp
  rw [normal_metric_modes m hm hg hr hp _ _ _ 0 0 le_rfl le_rfl
    (hz d e f) (hz i j k)]
  simp only [modeFactor,if_true,one_mul,h0,F.metric_coords]

#print axioms normal_product_modes
#print axioms normal_product_metric
#print axioms normal_product_axis
end KKM.SymmetricProductRealization
