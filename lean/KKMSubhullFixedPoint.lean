import KKMSubhullSimplex
import FoldedAnnulusThreeLabels

/-! The usual finite-simplex KKM lemma from the disk-product universality. -/

open Set
open scoped BigOperators

namespace KKM.Subhull

noncomputable section

open FoldedAnnulus

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private def raw {m : ℕ} (e : Fin m ≃ ι) (z : Fin m → Disk) (i : ι) : ℝ :=
  max 0 (z (e.symm i)).1.re

private def total {m : ℕ} (e : Fin m ≃ ι) (z : Fin m → Disk) : ℝ :=
  ∑ i, raw e z i

private def retract {m : ℕ} (e : Fin m ≃ ι) (z : Fin m → Disk) : stdSimplex ℝ ι :=
  ⟨fun i => (raw e z i + max 0 (1-total e z) / Fintype.card ι) /
    max 1 (total e z), by
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    constructor
    · intro i
      exact div_nonneg (add_nonneg (le_max_left _ _)
        (div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)))
        (zero_le_one.trans (le_max_left _ _))
    · simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show (Fintype.card ι : ℝ) * max 0 (1-total e z) * (Fintype.card ι : ℝ)⁻¹ =
        max 0 (1-total e z) by field_simp]
      change (total e z + max 0 (1-total e z)) * (max 1 (total e z))⁻¹ = 1
      rw [show total e z + max 0 (1-total e z) = max 1 (total e z) by
        rcases le_total (total e z) 1 with h | h
        · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left h]
          ring
        · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right h,add_zero]]
      exact mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))⟩

private theorem continuous_retract {m : ℕ} (e : Fin m ≃ ι) : Continuous (retract e) := by
  have hr (i : ι) : Continuous (fun z : Fin m → Disk => raw e z i) :=
    continuous_const.max (Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply _)))
  have ht : Continuous (total e) := continuous_finset_sum _ fun i _ => hr i
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((hr i).add ((continuous_const.max (continuous_const.sub ht)).div_const _)).div
    (continuous_const.max ht) fun _ => ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))

private def includeDisk {m : ℕ} (e : Fin m ≃ ι) (v : stdSimplex ℝ ι) (i : Fin m) : Disk :=
  ⟨(v.1 (e i) : ℂ), by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (v.2.1 _)]
    exact (Finset.single_le_sum (f := v.1) (fun j _ => v.2.1 j) (Finset.mem_univ (e i))).trans_eq v.2.2⟩

private theorem continuous_includeDisk {m : ℕ} (e : Fin m ≃ ι) : Continuous (includeDisk e) :=
  continuous_pi fun i => (Complex.continuous_ofReal.comp
    ((continuous_apply (e i)).comp continuous_subtype_val)).subtype_mk _

private theorem retract_includeDisk {m : ℕ} (e : Fin m ≃ ι) (v : stdSimplex ℝ ι) :
    retract e (includeDisk e v) = v := by
  have hr (i : ι) : raw e (includeDisk e v) i = v.1 i := by
    simp [raw,includeDisk,max_eq_right (v.2.1 i)]
  have ht : total e (includeDisk e v) = 1 := by simp only [total, hr, v.2.2]
  apply Subtype.ext
  funext i
  change (raw e (includeDisk e v) i + max 0 (1-total e (includeDisk e v)) / _) /
    max 1 (total e (includeDisk e v)) = _
  simp [hr,ht]

/-- Every continuous self-map of a finite nonempty standard simplex has a fixed point. -/
theorem simplex_fixedPoint (h : stdSimplex ℝ ι → stdSimplex ℝ ι) (hh : Continuous h) :
    ∃ x, x = h x := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n+1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : Fin (n+1) ≃ ι := (finCongr hn.symm).trans (Fintype.equivFin ι).symm
  have hU : Ball.IsUniversal (toProductDisk (ι := Fin (n+1)) (fun _ => 2) (fun _ => 1)) := by
    apply (productDisk_universal_iff_residue n _ _ (fun _ => by norm_num)
      (fun _ => by norm_num)).mpr
    simp only [Finset.prod_const_one]
    have htwo : 2 ∣ RelativeCellular.foldingGcd (fun _ : Fin (n+1) => 2) :=
      Finset.dvd_gcd (fun _ _ => dvd_refl 2)
    exact fun h => (by decide : ¬ 2 ∣ (1 : ℕ)) (htwo.trans h)
  have hD := (universal_productDisk_iff (fun _ : Fin (n+1) => 2) (fun _ => 1)).mp hU
  let f (x : ProductSpace (fun _ : Fin (n+1) => 2) (fun _ => 1)) := fun i => toDisk (x i)
  have hf : Continuous f := continuous_pi fun i => (continuous_toDisk _ _).comp (continuous_apply i)
  obtain ⟨x,hx⟩ := hD (includeDisk e ∘ h ∘ retract e ∘ f)
    (continuous_includeDisk e |>.comp (hh.comp (continuous_retract e |>.comp hf)))
  have he : f x = includeDisk e (h (retract e (f x))) := funext hx
  exact ⟨retract e (f x), (congrArg (retract e) he).trans (retract_includeDisk e _)⟩

/-- The finite-simplex KKM lemma for both ambient open and closed covers. -/
theorem simplex_principles :
    Principle (E := stdSimplex ℝ ι) Face IsClosed ∧
    Principle (E := stdSimplex ℝ ι) Face IsOpen := by
  classical
  let F (x : stdSimplex ℝ ι) : KKM.SimplexProduct (fun _ : Unit => ι) := fun _ => x
  have hF : Continuous F := continuous_pi fun _ => continuous_id
  have hU : KKM.IsUniversal F := by
    intro g hg
    obtain ⟨x,hx⟩ := simplex_fixedPoint (fun x => g x ()) ((continuous_apply ()).comp hg)
    exact ⟨x,funext fun i => by cases i; exact hx⟩
  have hs (l : Unit → ι) : (KKM.rectangularHull F {l}).Nonempty := by
    refine ⟨KKM.simplexVertex (l ()), fun i j hn => ?_⟩
    cases i
    have hj : l () ≠ j := fun he => hn ⟨l,Finset.mem_singleton_self _,he⟩
    simp [F,KKM.simplexVertex,hj]
  have hcover {G : ι → Set (stdSimplex ℝ ι)} (hG : Covers Face G) :
      KKM.IsKKMCover F (fun l => G (l ())) := by
    intro A hA x hx
    let B := A.image (fun l : Unit → ι => l ())
    have hface : x ∈ Face B := by
      intro j hj
      exact hx () j (fun ⟨l,hl,he⟩ => hj (Finset.mem_image.mpr ⟨l,hl,he⟩))
    obtain ⟨i,hi,hg⟩ := hG B (hA.image _) hface
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨l,hl,hg⟩
  obtain ⟨hc,ho⟩ := KKM.kkm_iff_universal hF hs
  constructor
  · intro G hg hG A _
    obtain ⟨x,hx⟩ := hc.mpr hU _ (fun l => hg (l ())) (hcover hG)
    exact ⟨x, fun i _ => hx (fun _ => i)⟩
  · intro G hg hG A _
    obtain ⟨x,hx⟩ := ho.mpr hU _ (fun l => hg (l ())) (hcover hG)
    exact ⟨x, fun i _ => hx (fun _ => i)⟩

end

end KKM.Subhull
