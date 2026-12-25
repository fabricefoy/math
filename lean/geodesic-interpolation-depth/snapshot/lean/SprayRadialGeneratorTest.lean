import SprayAnchorSlopeLimit

/-! Perturbation of a radial anchor using the three original generators. -/

open scoped unitInterval

namespace KKM.SprayRadialGeneratorTest

open SprayAuxiliaryIntervals (chord)
open SpraySiblingResponse (Recipe Valid root)
open SprayTreeCubic (Plane dot)

noncomputable section

/-- Append three generator joins to an existing finite lift. The displayed
coefficients are the final horizontal weights of the four inputs. -/
theorem append_three_generators
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (allows : (E × F) → (E × F) → Prop) (S : Set (E × F))
    (T : Recipe E F) (hT : Valid P allows S T)
    (A B C : E × F) (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    (t₀ t₁ t₂ : I)
    (j₀ : allows (root P T) A)
    (j₁ : allows (chord P (root P T) A t₀) B)
    (j₂ : allows (chord P (chord P (root P T) A t₀) B t₁) C)
    (m c₀ c₁ c₂ : ℝ)
    (hm : (1-(t₂ : ℝ))*(1-(t₁ : ℝ))*(1-(t₀ : ℝ))=m)
    (hc₀ : (1-(t₂ : ℝ))*(1-(t₁ : ℝ))*(t₀ : ℝ)=c₀)
    (hc₁ : (1-(t₂ : ℝ))*(t₁ : ℝ)=c₁) (hc₂ : (t₂ : ℝ)=c₂) :
    ∃ U, Valid P allows S U ∧
      (root P U).1=m • (root P T).1+c₀ • A.1+c₁ • B.1+c₂ • C.1 ∧
      root P U=chord P (chord P (chord P (root P T) A t₀) B t₁) C t₂ := by
  let U : Recipe E F := .join t₂ (.join t₁ (.join t₀ T (.leaf A)) (.leaf B)) (.leaf C)
  refine ⟨U, ⟨⟨⟨hT,hA,j₀⟩,hB,j₁⟩,hC,j₂⟩,?_,rfl⟩
  change (chord P (chord P (chord P (root P T) A t₀) B t₁) C t₂).1 = _
  simp only [chord, smul_add, smul_smul, ← mul_assoc, add_assoc]
  rw [hm,hc₀,hc₁,hc₂]

/-- Exact one-step first-variation quotient. Along generator joins the
remaining limit uses only continuity of the profile. -/
theorem generator_step_quotient
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (x a : E) (z b : F) (q r : ℝ) :
    (1/r) • ((chord P (x,z) (a,b) q).2-z) =
      (q/r) • (b-z+(1-q) • P (a-x)) := by
  simp only [chord]
  module

/-- Choosing the source radius compensates all horizontal generator
motion and pins the final projection on the original ray. -/
theorem pinned_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u e g : E) {r m τ s : ℝ}
    (hm : m*s=r*(1-τ)) (hg : g=τ • e) :
    u+(m*s) • e+r • g=u+r • e := by
  rw [hm,hg]
  module

/-- An inward direction at a saturated Euclidean slope stays strictly
inside the ball for a small positive step and gains signed score. -/
theorem strict_radial_witness {p v w : Plane} {L ε : ℝ}
    (hp : dot p p=L^2) (hε : 0 < ε)
    (hR : ε*dot v v < -2*dot p v) (hG : 0 < dot w v) :
    dot (p+ε • v) (p+ε • v) < L^2 ∧ dot w p < dot w (p+ε • v) := by
  have h₁ := mul_lt_mul_of_pos_left hR hε
  have h₂ := mul_pos hε hG
  change p.1*p.1+p.2*p.2=L^2 at hp
  change ε*(v.1*v.1+v.2*v.2) < -2*(p.1*v.1+p.2*v.2) at hR
  change ε*(ε*(v.1*v.1+v.2*v.2)) < ε*(-2*(p.1*v.1+p.2*v.2)) at h₁
  change 0 < ε*(w.1*v.1+w.2*v.2) at h₂
  constructor
  · change (p.1+ε*v.1)*(p.1+ε*v.1)+(p.2+ε*v.2)*(p.2+ε*v.2)<L^2
    nlinarith only [hp,h₁]
  · change w.1*p.1+w.2*p.2 < w.1*(p.1+ε*v.1)+w.2*(p.2+ε*v.2)
    nlinarith only [h₂]

/-- An inward reference combined with an outward response gives a
strict witness when the score per outward displacement is larger. -/
theorem combine_strict_responses {R S a b : ℝ}
    (hR : 0 < R) (ha : a < 0) (hgap : 0 < (-a)*S+R*b) :
    ∃ t > 0, R+t*a < 0 ∧ 0 < S+t*b := by
  let t₀ := R/(-a)
  have h₀ : 0 < t₀ := div_pos hR (neg_pos.mpr ha)
  have he : t₀*(-a)=R := div_mul_cancel₀ _ (neg_ne_zero.mpr ha.ne)
  have hg : 0 < S+t₀*b := by
    apply (mul_pos_iff_of_pos_right (neg_pos.mpr ha)).mp
    · nlinarith only [hgap, congrArg (fun x : ℝ => x*b) he]
  let ε := (S+t₀*b)/(2*(|b|+1))
  have hε : 0 < ε := div_pos hg (by positivity)
  have hεprod : ε*(2*(|b|+1))=S+t₀*b := div_mul_cancel₀ _ (by positivity)
  have hεb := mul_le_mul_of_nonneg_left (neg_le_abs b) hε.le
  have hεa := mul_neg_of_pos_of_neg hε ha
  refine ⟨t₀+ε, add_pos h₀ hε, ?_, ?_⟩
  · nlinarith only [he,hεa]
  · nlinarith only [hεprod,hεb,hε,hg]

/-- The two individual edge thresholds have the paired threshold as
their loss-weighted average. Either individual strict test suffices. -/
theorem one_edge_beats_paired {L A₁ A₂ d₁ d₂ μ : ℝ}
    (h : μ*(d₁+d₂)<2*(2*L-A₁-A₂)) :
    μ*d₁ < 2*(L-A₁) ∨ μ*d₂ < 2*(L-A₂) := by
  by_contra! H
  nlinarith only [h,H.1,H.2]


/-- The scaled increment from a single generator converges to the
weight times its initial normal velocity. -/
theorem generator_step_limit {ι E F : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (x : ι → E) (z : ι → F) (a : E) (b z₀ v : F)
    (q r : ι → ℝ) (c : ℝ)
    (hz : Filter.Tendsto z l (nhds z₀))
    (hP : Filter.Tendsto (fun i => P (a-x i)) l (nhds v))
    (hq : Filter.Tendsto q l (nhds 0))
    (hc : Filter.Tendsto (fun i => q i/r i) l (nhds c)) :
    Filter.Tendsto
      (fun i => (1/r i) • ((chord P (x i,z i) (a,b) (q i)).2-z i))
      l (nhds (c • (b-z₀+v))) := by
  simp only [generator_step_quotient]
  have h1 : Filter.Tendsto (fun i => 1-q i) l (nhds (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:= (1:ℝ))).sub hq
  simpa only [one_smul] using hc.smul ((tendsto_const_nhds.sub hz).add (h1.smul hP))

/-- The affine zero-gain control has no favorable generator direction
at its critical price even before screening the radial norm. -/
theorem affine_generator_control {m L x a z s : ℝ}
    (hm : 0 < m) (hs : s=1 ∨ s= -1)
    (hz : z ≤ -m*|a-L*x|) :
    -s*(a-L*x)+z/m ≤ 0 := by
  have h := (div_le_iff₀ hm).mpr (show z ≤ -|a-L*x| * m by linarith only [hz])
  rcases hs with rfl | rfl
  · linarith only [h,neg_le_abs (a-L*x)]
  · linarith only [h,le_abs_self (a-L*x)]

/-- Convert a price comparison on one side into a signed improvement at
the edge reference. The loss uses the lower contact's slope. -/
theorem individual_edge_score {L A μ loss : ℝ} :
    0 < L-A-μ*loss/2 ↔ μ*loss < 2*(L-A) := by
  constructor <;> intro h <;> linarith only [h]

end
end KKM.SprayRadialGeneratorTest

#print axioms KKM.SprayRadialGeneratorTest.append_three_generators
#print axioms KKM.SprayRadialGeneratorTest.generator_step_quotient
#print axioms KKM.SprayRadialGeneratorTest.pinned_projection
#print axioms KKM.SprayRadialGeneratorTest.strict_radial_witness
#print axioms KKM.SprayRadialGeneratorTest.combine_strict_responses
#print axioms KKM.SprayRadialGeneratorTest.one_edge_beats_paired

#print axioms KKM.SprayRadialGeneratorTest.generator_step_limit
#print axioms KKM.SprayRadialGeneratorTest.affine_generator_control
#print axioms KKM.SprayRadialGeneratorTest.individual_edge_score
