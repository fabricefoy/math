import InterpolationGeoTape

open scoped Classical
open InterpolationHeat InterpolationOrderedPair InterpolationReverseFlow Real
noncomputable section
namespace Excursion
set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

open Finset
namespace Witness

open KKM.InterpolationTreeClipping KKM.InterpolationTreeClipping.Oracle
open ReplayFlow JoinInstruction
open scoped unitInterval
variable {N : ℕ} {L : Finset (Fin N)}

namespace Tape
variable {M : Type} [MetricSpace M] {D : Tape N L} {g : Interpolation M} {z : Fin N → M}

def Realizes (D : Tape N L) (g : Interpolation M) (z : Fin N → M) :=
  ∀ i, z i.val = g.interp (z (D.op i).left) (z (D.op i).right) (D.op i).fraction

def chord (D : Tape N L) (z : Fin N → M) (i : ↥L) :=
  dist (z (D.op i).left) (z (D.op i).right)

/-- The frontier carries unexpanded mass and the visit vector also remembers
already expanded gates. All assignments through a repeated register are added. -/
theorem sweep (D : Tape N L) (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (hz : D.Realizes g z) (out : Fin N) (S : Finset ↥L) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ D.atCut out S w ∧
      2*(∑ i ∈ S, w i.val^2*D.tau i*D.chord z i) ≤ pairPotential z (frontier S w) := by
  induction S using Finset.induction_on_max with
  | h0 =>
    refine ⟨fun v => if v = out then 1 else 0,fun v => by dsimp; split <;> norm_num,
      fun v => by simp,?_⟩
    simp [frontier,pairPotential]
  | step i S h ih =>
    obtain ⟨w,hw,hc',hpair⟩ := ih
    have hn : i ∉ S := fun e => lt_irrefl _ (h i e)
    refine ⟨D.push i w, fun v => add_nonneg (hw v) (mul_nonneg (hw _) (D.kernel_nn _ _)),
      D.extend out S w i h hc',?_⟩
    have hnn (v) : 0 ≤ frontier S w v := by unfold frontier; split; exact le_rfl; exact hw _
    have H := pairPotential_pull hc hs (D.pullOne i) z _ hnn
    have hself (x : M) (t : I) : g.interp x x t = x :=
      dist_eq_zero.mp (by rw [(hs x x t).1,dist_self,mul_zero])
    have eqn : (fun k => g.interp (z (D.pullOne i k).left) (z (D.pullOne i k).right)
        (D.pullOne i k).fraction) = z := by
      funext v
      by_cases hv : v=i.val
      · subst v; simpa [pullOne] using (hz i).symm
      simp [pullOne,hv,hself]
    rw [eqn,← D.across S w i h] at H
    have hwg : frontier S w i.val = w i.val := if_neg (by
      rintro ⟨j,hj,hv⟩; exact (ne_of_lt (h j hj)) (Subtype.ext hv))
    rw [sum_eq_single i.val] at H
    · rw [hwg,pullOne,if_pos rfl] at H
      rw [sum_insert hn,D.before w i _ le_rfl]
      have hh : (∑ j ∈ S, D.push i w j.val^2*D.tau j*D.chord z j) =
          ∑ j ∈ S, w j.val^2*D.tau j*D.chord z j :=
        sum_congr rfl fun j hj => by rw [D.before w i j.val (h j hj).le]
      rw [hh]
      unfold splitLength at H
      unfold tau chord at hpair ⊢
      linarith only [H,hpair]
    · intro j _ hj; simp [pullOne,hj,splitLength]
    · simp

theorem expand (D : Tape N L) (hc : LowerSquareComparison g) (hs : EndpointSpeed g)
    (hz : D.Realizes g z) (out : Fin N) (o : M) {B : ℝ}
    (hb : ∀ v, dist (z v) o ≤ B) :
    ∃ w, (∀ v, 0 ≤ w v) ∧ D.Balance out w ∧
      (∑ i : L, w i.val^2*D.tau i*D.chord z i) ≤ B := by
  obtain ⟨w,hw,hbala,hpair⟩ := D.sweep hc hs hz out univ
  let u := frontier (univ : Finset ↥L) w
  have hu (v) : 0 ≤ u v := by unfold u frontier; split; exact le_rfl; exact hw _
  have ht : ∑ v, u v = 1 := by
    have hall : ∀ v, u v = w v-∑ i : L, w i.val*(if i.val = v then 1 else 0) := by
      intro v
      by_cases h : v ∈ L
      · let j : L := ⟨v,h⟩
        have hh (i : L) : i.val = v ↔ i = j := ⟨fun k => Subtype.ext k,fun k => congrArg Subtype.val k⟩
        have he : u v = 0 := if_pos ⟨j,mem_univ _,rfl⟩
        simp [he,hh,j]
      have he : u v = w v := if_neg (by rintro ⟨i,_,rfl⟩; exact h i.property)
      have hi (i : L) : i.val ≠ v := fun e => h (e ▸ i.property)
      simp [he,hi]
    simp_rw [hall]
    rw [sum_sub_distrib,sum_comm]
    have hsum := sum_congr (s₁ := univ) rfl (fun v _ => hbala v)
    rw [sum_add_distrib,sum_comm] at hsum
    have total (i : L) : ∑ v, D.kernel i v = 1 := by
      simp [kernel,mean,Program.mix, sum_add_distrib,←mul_sum]
    simp only [←mul_sum,total,mul_one,sum_ite_eq',mem_univ,ite_true] at hsum ⊢
    change (∑ v, w v) = 1 + ∑ i : L, w i.val at hsum
    simp only [sum_ite_eq,mem_univ,ite_true,mul_one]
    exact sub_eq_iff_eq_add.mpr hsum
  refine ⟨w,hw,hbala,?_⟩
  have hp : pairPotential z u ≤ 2*B := by
    apply le_trans (b := ∑ i, u i * ∑ j, u j * (2*B))
    · apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hu _)
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hu _)
      linarith [dist_triangle_right (z i) (z j) o,hb i,hb j]
    simp [← sum_mul,ht]
  linarith only [hpair,hp]

end Tape
end Witness
end Excursion
