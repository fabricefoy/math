import FoldedAnnulusCubicalBoundary
import FoldedAnnulusProductTarget

/-! A frontier extension at every vanishing folded-product residue. -/

open Set Metric
open scoped unitInterval Topology Topology.Homotopy BigOperators

namespace KKM.FoldedAnnulus

open HeightBoundary DisjointLoops

noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
private theorem exists_gcd_coefficients (s : Finset ι) (w : ι → ℕ) :
    ∃ k : ι → ℤ, (∑ i ∈ s, (w i : ℤ) * k i) = (s.gcd w : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    obtain ⟨k, hk⟩ := ih
    let A := Nat.gcdA (w j) (s.gcd w)
    let B := Nat.gcdB (w j) (s.gcd w)
    refine ⟨Function.update (fun i => k i * B) j A, ?_⟩
    rw [Finset.gcd_insert, Finset.sum_insert hj, Function.update_self]
    have hs : (∑ i ∈ s, (w i : ℤ) * Function.update (fun i => k i * B) j A i) =
        ((s.gcd w : ℕ) : ℤ) * B := by
      rw [← hk, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi)), mul_assoc]
    rw [hs]
    exact (Nat.gcd_eq_gcd_ab _ _).symm

private def opposing (v : Punctured (ι → ℂ)) : productDisk ι :=
  ⟨diskCoordinates.symm ((-‖v.1‖⁻¹) • v.1), by
    change diskCoordinates (diskCoordinates.symm _) ∈ closedBall 0 1
    rw [diskCoordinates.apply_symm_apply, mem_closedBall, dist_zero_right]
    change ‖(-‖v.1‖⁻¹ : ℝ) • (v.1 : ι → ℂ)‖ ≤ 1
    rw [norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩

private theorem continuous_opposing : Continuous (@opposing ι _) :=
  (diskCoordinates.symm.continuous.comp
    (((continuous_norm.comp continuous_subtype_val).inv₀
      (fun v => norm_ne_zero_iff.mpr v.2)).neg.smul continuous_subtype_val)).subtype_mk _

private theorem coordinates_opposing (v : Punctured (ι → ℂ)) :
    diskCoordinates (opposing v).1 = (-‖v.1‖⁻¹) • v.1 :=
  diskCoordinates.apply_symm_apply _

private theorem opposing_mem_frontier (v : Punctured (ι → ℂ)) :
    (opposing v).1 ∈ frontier (productDisk ι) := by
  rw [productDisk_frontier_eq]
  change diskCoordinates (opposing v).1 ∈ sphere 0 1
  rw [mem_sphere_zero_iff_norm, coordinates_opposing, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]

private theorem localized_ne_opposing [DecidableEq ι] (k : ι) (y : Boundary ι) (z : ι → Circle)
    (hn : ‖radialVector y z‖ = 1) :
    radialVector y z ≠ (-‖localized k y z‖⁻¹) • localized k y z := by
  intro he
  let q := radialVector y z
  let v := localized k y z
  have hd : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (localized_ne_zero k y z)
  have he' : ‖v‖ • q = -v := by
    change q = (-‖v‖⁻¹) • v at he
    rw [he, smul_smul, mul_neg, mul_inv_cancel₀ hd, neg_smul, one_smul]
  have hv : v = -cornerVector k + bump k q • q := rfl
  have hp : cornerVector k = (bump k q + ‖v‖) • q := by
    rw [add_smul, he', hv]
    abel
  have hn' := congrArg norm hp
  rw [norm_cornerVector, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ bump k q + ‖v‖ from add_nonneg (le_max_left _ _) (norm_nonneg _)), show ‖q‖ = 1 from hn, mul_one] at hn'
  have hq : q = cornerVector k := by
    simpa only [← hn', one_smul] using hp.symm
  have hb : bump k q = 2 := by simp [bump,hq]
  linarith only [hn',hb,norm_nonneg v]

private theorem nonuniversal_of_balance [Nontrivial ι] (a b : ι → ℕ) (c : ι → ℤ)
    (hbal : (∏ i, (b i : ℤ)) + ∑ i, (a i : ℤ) * c i = 0) :
    ¬ Ball.IsUniversal (toProductDisk a b) := by
  classical
  let k : ι := Classical.choice inferInstance
  choose R hR h0 hf hs using (fun i => exists_rotate_bottom i k)
  have hdisj := disjoint_faces a b c k R hR hf hs
  let L := finiteJoin (faces a b c k R hR) hdisj Finset.univ
  have hL : GenLoop.Homotopic GenLoop.const L := faces_nullhomotopic a b c k R hR h0 hdisj hbal
  obtain ⟨V,hV⟩ := extend_by_cone a b L hL (by
    intro y u v h
    apply Subtype.ext
    change (finiteJoin _ hdisj _ u y : ι → ℂ) = (finiteJoin _ hdisj _ v y : ι → ℂ)
    rw [finiteJoin_apply, finiteJoin_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [faces_invariant a b c k R hR hf hs y u v h j])
  intro hU
  obtain ⟨x,hx⟩ := hU (opposing ∘ V) (continuous_opposing.comp V.continuous)
  change toProductDisk a b x = opposing (V x) at hx
  have htop := (toProductDisk_mem_frontier_iff a b x).mp (by
    rw [hx]
    exact opposing_mem_frontier (V x))
  obtain ⟨y,u,rfl⟩ := exists_boundary_lift a b htop
  obtain ⟨j,hj⟩ := htop
  change (1+(1:I).1*y.1 j)/2 = 1 at hj
  have hj' : y.1 j = 1 := by
    change (1+1*y.1 j)/2 = 1 at hj
    linarith only [hj]
  let z (i : ι) := angles u i ^ b i
  have hcoord : diskCoordinates (toProductDisk a b (foldedConeMap a b 1 y u)).1 =
      radialVector y z := by
    change diskCoordinates (diskCoordinates.symm _) = _
    rw [diskCoordinates.apply_symm_apply]
    exact funext (foldedConeMap_toDisk a b y u)
  have hval : (V (foldedConeMap a b 1 y u) : ι → ℂ) = localized k y z := by
    rw [hV]
    exact joined_at_top a b c k R hR hf hs hdisj u hj'
  have he := congrArg (fun t : productDisk ι => diskCoordinates t.1) hx
  change diskCoordinates (toProductDisk a b (foldedConeMap a b 1 y u)).1 =
    diskCoordinates (opposing (V (foldedConeMap a b 1 y u))).1 at he
  rw [hcoord, coordinates_opposing, hval] at he
  apply localized_ne_opposing k y z _ he
  rw [he, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (localized_ne_zero k y z))]

/-- If the bottom-degree gcd divides the product of top degrees, the
original map on the frontier of the disk product extends over the quotient. -/
theorem frontierExtension_of_foldingGcd_dvd (a b : ι → ℕ)
    (hd : RelativeCellular.foldingGcd a ∣ ∏ i, b i) :
    Ball.HasFrontierExtension (toProductDisk a b) := by
  classical
  by_contra hn
  have hu := (toProductDisk_universal_iff a b).mpr hn
  rcases subsingleton_or_nontrivial ι with h | h
  · let i : ι := Classical.choice inferInstance
    letI : Unique ι := ⟨⟨i⟩, fun j => h.elim j i⟩
    have hab : a i ∣ b i := by
      simpa [RelativeCellular.foldingGcd, Finset.univ_unique, i] using hd
    exact nonuniversal_product_of_factor a b i
      (fun hU => (Ball.isUniversal_iff_no_boundaryExtension (continuous_toDisk (a i) (b i))).mp
        hU (single_boundaryExtension_of_dvd (a i) (b i) hab)) hu
  · letI : Nontrivial ι := h
    obtain ⟨m,hm⟩ := hd
    obtain ⟨c,hc⟩ := exists_gcd_coefficients Finset.univ a
    have hz : (∏ i, (b i : ℤ)) = (RelativeCellular.foldingGcd a : ℤ) * (m : ℤ) := by
      exact_mod_cast hm
    exact nonuniversal_of_balance a b (fun i => -(c i * (m : ℤ))) (by
      rw [hz]
      simp_rw [mul_neg, ← mul_assoc, Finset.sum_neg_distrib, ← Finset.sum_mul, hc,
        RelativeCellular.foldingGcd]
      ring) hu

end

end KKM.FoldedAnnulus
