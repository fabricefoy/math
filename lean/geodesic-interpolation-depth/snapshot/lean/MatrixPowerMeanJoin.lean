import MatrixPowerMean2
import ShortChordCones

/-! Covector transport and the signed join condition for the height model
of the two-by-two matrix power means. -/

open Filter Set
open scoped Topology InnerProductSpace

namespace KKM.MatrixPowerMeanJoin

noncomputable section

open ShortChordCones ShortGeodesicChart CovariantJacobi TangentChord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inward covector is transported also to the terminal cone, by
duality of the already checked endpoint inclusion. It may be used at
a singular boundary point. -/
theorem short_chord_inward_transport [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ u v, Γ x u v = Γ x v u) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∃ P : ParallelJacobi.ParallelFrame (fun t => Γ (g.path z t).1 (g.path z t).2),
          ∀ a ∈ Ioo 0 (1 : ℝ), ∀ L : E →L[ℝ] ℝ,
            (∀ v ∈ tangentCone Q (g.path z a).1, 0 ≤ L v) →
            ∀ b ∈ Ioc 0 (1 : ℝ), ∀ v ∈ tangentCone Q (g.path z b).1,
              0 ≤ L (P.P a (P.Q b v)) := by
  filter_upwards [short_chord_cone_geometry g hΓ hsym] with z hz
  refine ⟨hz.1,?_⟩
  intro Q hseg hpath
  obtain ⟨P,hinterior,_,hend,_,_⟩ := hz.2 Q hseg hpath
  refine ⟨P,?_⟩
  intro a ha L hL b hb v hv
  have hb' : b ∈ Icc 0 (1 : ℝ) := ⟨hb.1.le,hb.2⟩
  have hm : P.Q b v ∈ (P.P b) ⁻¹' tangentCone Q (g.path z b).1 := by
    change P.P b (P.Q b v) ∈ tangentCone Q (g.path z b).1
    exact (P.PQ b hb' v).symm ▸ hv
  apply hL
  change P.Q b v ∈ (P.P a) ⁻¹' tangentCone Q (g.path z a).1
  rcases hb.2.eq_or_lt with rfl | hb₁
  · exact hend a ha hm
  · have he : (P.P a) ⁻¹' tangentCone Q (g.path z a).1 =
        (P.P b) ⁻¹' tangentCone Q (g.path z b).1 := hinterior a ha b ⟨hb.1,hb₁⟩
    rw [he]
    exact hm

section HeightModel

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Inward support of the lower graph with slope `ξ`. -/
def inward (ξ : B →L[ℝ] ℝ) (V : B × ℝ) : ℝ := V.2 - ξ V.1

/-- The Jacobi action in the product splitting for a curvature -1 base
and the height equation `h'' = c h |u|²`. -/
def jacobi (c : ℝ) (U V : B × ℝ) : B × ℝ :=
  (-(‖U.1‖^2) • V.1 + ⟪U.1,V.1⟫_ℝ • U.1,
    -c * (‖U.1‖^2 * V.2 - U.2*⟪U.1,V.1⟫_ℝ))

private theorem inward_jacobi (ξ : B →L[ℝ] ℝ) (c : ℝ) (U V : B × ℝ)
    (hU : inward ξ U = 0) (hV : inward ξ V = 0) :
    inward ξ (jacobi c U V) = (1-c)*(‖U.1‖^2*V.2-U.2*⟪U.1,V.1⟫_ℝ) := by
  have hu : ξ U.1 = U.2 := (sub_eq_zero.mp hU).symm
  have hv : ξ V.1 = V.2 := (sub_eq_zero.mp hV).symm
  simp only [inward,jacobi,map_add,map_smul,smul_eq_mul,hu,hv]
  ring

/-- At a lower graph contact the graph tangent plane is two-sided. Its
annihilation against the signed Jacobi action determines the slope. -/
theorem characteristic_slope (ξ : B →L[ℝ] ℝ) {c a : ℝ} {u : B}
    (hc : c < 1) (hu : ‖u‖ = 1) (hU : inward ξ (u,a) = 0)
    (hJ : ∀ w, inward ξ (jacobi c (u,a) (w,ξ w)) = 0) :
    ∀ w, ξ w = a*⟪u,w⟫_ℝ := by
  intro w
  have hw := hJ w
  rw [inward_jacobi ξ c (u,a) (w,ξ w) hU (sub_self _)] at hw
  simp only [hu,one_pow,one_mul] at hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (by linarith))

/-- The increasing characteristic chord cannot meet a transverse older
chord at a singular join. The older chord is tangent to the same line
in the full space, including the height derivative. -/
theorem singular_join_collinear (ξ : B →L[ℝ] ℝ)
    {c a b : ℝ} {u v : B} (hc : c < 1) (ha : 0 < a) (hu : ‖u‖ = 1)
    (hξ : ∀ w, ξ w = a*⟪u,w⟫_ℝ)
    (hV : inward ξ (v,b) = 0)
    (hsigned : 0 ≤ inward ξ (jacobi c (v,b) (-u,-a))) :
    (v,b) = ⟪u,v⟫_ℝ • (u,a) := by
  have huv : ⟪u,u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hb : b = a*⟪u,v⟫_ℝ := (sub_eq_zero.mp hV).trans (hξ v)
  have hn : inward ξ (-u,-a) = 0 := by simp [inward,map_neg,hξ,huv]
  rw [inward_jacobi ξ c (v,b) (-u,-a) hV hn] at hsigned
  have he : 0 ≤ -(1-c)*a * (‖v‖^2 - ⟪u,v⟫_ℝ^2) := by
    simp only [Prod.fst,Prod.snd,inner_neg_right,hb] at hsigned
    rw [real_inner_comm u v] at hsigned
    convert hsigned using 1
    ring
  have hsq : ‖v - ⟪u,v⟫_ℝ • u‖^2 = ‖v‖^2-⟪u,v⟫_ℝ^2 := by
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,real_inner_comm v u,hu,mul_one,Real.norm_eq_abs,
      sq_abs]
    ring
  rw [← hsq] at he
  have hcoef : -(1-c)*a < 0 := mul_neg_of_neg_of_pos (by linarith) ha
  have hzero : ‖v - ⟪u,v⟫_ℝ • u‖^2 = 0 := le_antisymm
    (nonpos_of_mul_nonneg_right he hcoef) (sq_nonneg _)
  have hv : v = ⟪u,v⟫_ℝ • u :=
    sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero hzero))
  exact Prod.ext hv (by simp [hb,smul_eq_mul,mul_comm])

/-- With the curvature of the height model identified at the join, the
checked affine signed theorem applies to the actual older short chord. -/
theorem short_chord_singular_join_collinear [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ : Symbols E} {p : E} (g : ShortExponential (christoffelAcceleration Γ) p)
    (hΓ : ContDiffAt ℝ 2 Γ p) (hsym : ∀ᶠ x in 𝓝 p, ∀ v w, Γ x v w = Γ x w v) :
    ∀ᶠ z in 𝓝 (p, (0 : E)), z ∈ g.source ∧
      ∀ Q : Set E,
        (∀ ab ∈ g.segmentDomain, ab.1 ∈ Q → ab.2 ∈ Q →
          ∀ t ∈ Icc 0 (1 : ℝ), g.segment ab t ∈ Q) →
        (∀ t ∈ Icc 0 (1 : ℝ), (g.path z t).1 ∈ Q) →
        ∀ t ∈ Ioo 0 (1 : ℝ), ∀ (e : E ≃L[ℝ] (B × ℝ))
          (ξ : B →L[ℝ] ℝ) (c a : ℝ) (u : B),
          let q := (g.path z t).1
          let T := (g.path z t).2
          let w := e.symm (-u,-a)
          c < 1 → 0 < a → ‖u‖ = 1 →
          (∀ v, ξ v = a*⟪u,v⟫_ℝ) →
          (∀ v ∈ tangentCone Q q, 0 ≤ inward ξ (e v)) →
          w ∈ tangentCone Q q →
          inward ξ (e T) = 0 →
          e (ParallelJacobi.curvatureOperator Γ q T w) = jacobi c (e T) (-u,-a) →
          e T = ⟪u,(e T).1⟫_ℝ • (u,a) := by
  filter_upwards [short_chord_cone_geometry g hΓ hsym] with z hz
  refine ⟨hz.1, ?_⟩
  intro Q hseg hpath t ht e ξ c a u
  dsimp only
  intro hc ha hu hξ hL hm hT hJ
  obtain ⟨_,_,_,_,hsign,_⟩ := hz.2 Q hseg hpath
  let L := (ContinuousLinearMap.snd ℝ B ℝ - ξ.comp (ContinuousLinearMap.fst ℝ B ℝ)).comp e.toContinuousLinearMap
  have hW : L (e.symm (-u,-a)) = 0 := by
    change inward ξ (e (e.symm (-u,-a))) = 0
    simp [inward,hξ, map_neg, real_inner_self_eq_norm_sq,hu]
  have hs := hsign t ht L hL _ hm hW
  change 0 ≤ inward ξ (e (ParallelJacobi.curvatureOperator Γ (g.path z t).1 (g.path z t).2
    (e.symm (-u,-a)))) at hs
  rw [hJ] at hs
  exact singular_join_collinear ξ hc ha hu hξ hT hs

/-- At the endpoint powers the signed pairing vanishes on the support.
The strict interior-power margin is essential to the join exclusion. -/
theorem endpoint_power_signed_zero (ξ : B →L[ℝ] ℝ) (U V : B × ℝ)
    (hU : inward ξ U = 0) (hV : inward ξ V = 0) :
    inward ξ (jacobi 1 U V) = 0 := by
  rw [inward_jacobi ξ 1 U V hU hV,sub_self,zero_mul]

/-- In the base-parallel frame the characteristic inward support remains
constant on parallel vectors. The coefficient `k` is the base inner
product of the unit chord direction with the parallel horizontal vector. -/
theorem characteristic_support_derivative_zero (a z h : ℝ → ℝ) {c k x : ℝ}
    (ha : HasDerivAt a (c*h x) x) (hz : HasDerivAt z (c*h x*k) x) :
    HasDerivAt (fun t => z t - a t*k) 0 x := by
  simpa using hz.sub (ha.mul_const k)

/-- Rising orientation persists along a chord with nonnegative height
acceleration. This also covers the logarithmic branch with `c = 0`. -/
theorem increasing_slope_persists (a h : ℝ → ℝ) {c l r : ℝ} (hc : 0 ≤ c)
    (hlr : l ≤ r) (hpos : ∀ t ∈ Icc l r, 0 ≤ h t)
    (ha : ∀ t ∈ Icc l r, HasDerivAt a (c*h t) t) (hleft : 0 < a l) :
    ∀ t ∈ Icc l r, 0 < a t := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (𝕜 := ℝ) l r)
    (fun t ht => (ha t ht).continuousAt.continuousWithinAt)
    (fun t ht => (ha t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(ha t (interior_subset ht)).deriv]; exact mul_nonneg hc (hpos t (interior_subset ht)))
  exact fun t ht => hleft.trans_le (hm (left_mem_Icc.mpr hlr) ht ht.1)

end HeightModel

/-- The scalar determinant coefficient stays strictly below the base
coefficient at every interior power. -/
theorem height_coefficient_lt_one {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : s^2 < 1 := by
  nlinarith [mul_pos (show 0 < 1-s by linarith [hs.2]) (show 0 < 1+s by linarith [hs.1])]


section FixedTriple

open Matrix MatrixPowerMean2

def fixedA : Mat₂ := 1
def fixedB : Mat₂ := diagonal ![3,1]
def fixedC : Mat₂ := !![2,1;1,2]

theorem fixedA_posDef : fixedA.PosDef := Matrix.PosDef.one

theorem fixedB_posDef : fixedB.PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem fixedC_posDef : fixedC.PosDef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [fixedC]
  · intro v hv
    have he : dotProduct (star v) (fixedC *ᵥ v) =
        (v 0)^2+(v 1)^2+(v 0+v 1)^2 := by
      simp [fixedC,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      ring
    rw [he]
    by_contra! hn
    have h0 : v 0 = 0 := by
      nlinarith only [hn,sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 0+v 1)]
    have h1 : v 1 = 0 := by
      nlinarith only [hn,sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 0+v 1)]
    apply hv
    funext i
    fin_cases i
    · exact h0
    · exact h1

theorem fixedTriple_determinants :
    fixedA.det = 1 ∧ fixedB.det = 3 ∧ fixedC.det = 3 := by
  norm_num [fixedA,fixedB,fixedC,Matrix.det_fin_two]

/-- Linear independence of the positive lifts excludes a collinear
determinant-one projection in the projective hyperboloid. -/
theorem fixedTriple_projective_independent (x y z : ℝ)
    (h : x • fixedA+y • fixedB+z • fixedC = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h01 := congrArg (fun A : Mat₂ => A 0 1) h
  have h00 := congrArg (fun A : Mat₂ => A 0 0) h
  have h11 := congrArg (fun A : Mat₂ => A 1 1) h
  norm_num [fixedA,fixedB,fixedC,Matrix.one_apply,Matrix.diagonal_apply] at h01 h00 h11
  exact ⟨by linarith,by linarith,h01⟩

end FixedTriple

end
end KKM.MatrixPowerMeanJoin

#print axioms KKM.MatrixPowerMeanJoin.short_chord_inward_transport
#print axioms KKM.MatrixPowerMeanJoin.short_chord_singular_join_collinear
