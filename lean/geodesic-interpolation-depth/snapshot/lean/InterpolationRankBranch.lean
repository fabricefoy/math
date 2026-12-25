import InterpolationRankDirection

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

namespace Block
open Finset
set_option linter.unusedSectionVars false

end Block
open Block Finset
variable {V E : Type} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Finset V}

open Launch
namespace Graph
variable (A : Graph G E)

/-- Branch targets are the original parent displacements. -/
structure Signal where
  xi : G → Bool → Pt
  K : G → ℝ
  phase : G → ℝ

variable (S : Signal (G := G))
def ext0 (f : G → ℝ) (v : Option G) := v.elim 0 f

def prob (g : G) (a : Bool) :=
  (A.nextLaw (some g)).E fun i => if A.tag g (some i) = a then 1 else 0
def firstVec (g : G) (a : Bool) :=
  ∑ i, A.kernel (some g) i • (if A.tag g (some i) = a then A.delta (some g) i else 0)
def mismatch (g : G) :=
  ∑ a : Bool, size (A.prob g a • S.xi g a - A.firstVec g a)
def diffV (g : G) := S.xi g true - S.xi g false
def tau (g : G) := A.prob g false * A.prob g true
def energyV (g : G) := A.tau g * sqr (diffV S g)
def signalY (g : G) := S.K g * diffV S g true
def phaseErr (g : G) :=
  |S.K g * diffV S g false - (S.phase g - A.step (ext0 S.phase) (some g))|

lemma prob_nn (g : G) (a : Bool) : 0 ≤ A.prob g a :=
  (A.nextLaw _).nnE fun _ => by split <;> norm_num
lemma tau_nn (g : G) : 0 ≤ A.tau g := mul_nonneg (A.prob_nn g _) (A.prob_nn g _)
lemma prob_add (g : G) : A.prob g false + A.prob g true = 1 := by
  rw [prob,prob,← Avg.add]
  apply Eq.trans _ ((A.nextLaw (some g)).scalar 1)
  apply congrArg (A.nextLaw (some g)).E
  funext i
  cases A.tag g (some i) <;> simp

lemma sq_proj (q x : Pt) : quad (outer x) q = (Launch.proj q x)^2 := by
  simp [quad,outer,Launch.proj,Fintype.sum_bool]; ring

lemma proj_quad (q : Pt) (B : Tensor) : quad B q = dot B (outer q) := by
  simp [quad,dot,outer,Fintype.sum_prod_type,Fintype.sum_bool];ring

lemma quad_sum {ι : Type} (q : Pt) (s : Finset ι) (f : ι → Tensor) :
    quad (∑ i ∈ s, f i) q = ∑ i ∈ s, quad (f i) q := by
  simp only [quad,sum_apply,mul_sum,sum_mul]
  simp only [Fintype.sum_bool,sum_add_distrib,add_assoc]

lemma quad_mul (q : Pt) (B : Tensor) (c : ℝ) : quad (c • B) q = c*quad B q := by
  rw [proj_quad,proj_quad,dot_swap,dot_scale,dot_swap]

lemma quad_diff (q : Pt) (B D : Tensor) : quad (B-D) q = quad B q - quad D q := by
  rw [proj_quad,dot_diff,proj_quad,proj_quad]

lemma quad_norm {q : Pt} (hq : sqr q = 1) (B : Tensor) : quad B q ≤ fnorm B := by
  rw [proj_quad]
  apply (dot_le _ _).trans
  rw [outer_size,hq,mul_one]

lemma binary_dom (g : G) (q : Pt) :
    A.tau g * Launch.proj q (diffV S g)^2 ≤ ∑ a, A.prob g a * Launch.proj q (S.xi g a)^2 := by
  have h := A.prob_add g
  have eq : Launch.proj q (diffV S g) = Launch.proj q (S.xi g true) - Launch.proj q (S.xi g false) := by
    simp [diffV,Launch.proj];ring
  rw [eq,Fintype.sum_bool,tau]
  generalize A.prob g false = x at *
  generalize A.prob g true = y at *
  rw [show y = 1-x by linarith]
  nlinarith only [sq_nonneg (x*Launch.proj q (S.xi g false)+(1-x)*Launch.proj q (S.xi g true))]
