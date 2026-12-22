import SpraySecondStageThicknessCover

open Set Filter MeasureTheory
open scoped Topology

namespace SpraySecondStageThickness

noncomputable def meshCorner (m : ℕ) (j : Fin 3 → Fin (m+1)) : Cube3 :=
  fun i => (j i : ℕ) / (m : ℝ)

theorem meshCorner_mem {m : ℕ} (hm : 0 < m) (j : Fin 3 → Fin (m+1)) :
    meshCorner m j ∈ meshCell m j := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have he (i : Fin 3) : meshCorner m j i * (m : ℝ) = (j i : ℕ) := by
    dsimp [meshCorner]
    field_simp
  constructor
  · intro i _
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hm'.le
    · apply (div_le_one hm').2
      exact_mod_cast (Nat.lt_succ_iff.mp (j i).isLt)
  · intro i
    rw [he]
    exact ⟨le_rfl, by linarith⟩

/-- A piece of an output cell, binned relative to the output at its corner. -/
def translatedPiece {F : Type*} (S : Set ((ℝ × ℝ) × F))
    (c : ℝ × ℝ) (ε : ℝ) (k : ℤ × ℤ) : Set ((ℝ × ℝ) × F) :=
  {z ∈ S | horizontalBin ε (z.1 - c) = k}

theorem translatedPiece_diam {F : Type*} [PseudoMetricSpace F]
    {S : Set ((ℝ × ℝ) × F)} {c : ℝ × ℝ} {ε : ℝ} (he : 0 < ε)
    (hv : ∀ x ∈ S, ∀ y ∈ S, dist x.2 y.2 ≤ ε) (k : ℤ × ℤ) :
    EMetric.diam (translatedPiece S c ε k) ≤ ENNReal.ofReal ε := by
  apply EMetric.diam_le
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h := dist_le_of_same_bin he
    (x := (x.1 - c, x.2)) (y := (y.1 - c, y.2))
    (hx.2.trans hy.2.symm) (hv x hx.1 y hy.1)
  simpa only [Prod.dist_eq, dist_sub_right] using h

theorem translatedPiece_cover {F : Type*} {S : Set ((ℝ × ℝ) × F)}
    {c : ℝ × ℝ} {ε : ℝ} (he : 0 < ε) (N : ℕ)
    (h₁ : ∀ z ∈ S, |z.1.1 - c.1| ≤ (N : ℝ)*ε)
    (h₂ : ∀ z ∈ S, |z.1.2 - c.2| ≤ (N : ℝ)*ε) :
    S ⊆ ⋃ k : ↥((Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N)),
      translatedPiece S c ε k := by
  intro z hz
  have h₁' := floor_bin_mem he (N : ℤ) (by simpa using h₁ z hz)
  have h₂' := floor_bin_mem he (N : ℤ) (by simpa using h₂ z hz)
  have hk : horizontalBin ε (z.1 - c) ∈
      (Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N) :=
    Finset.mem_product.mpr ⟨h₁',h₂'⟩
  exact Set.mem_iUnion.mpr ⟨⟨_,hk⟩, hz, rfl⟩

abbrev BinIndex (N : ℕ) :=
  ↥((Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N))

noncomputable def outputPiece {F : Type*} (f : Cube3 → (ℝ × ℝ) × F)
    (m N : ℕ) (ε : ℝ) (i : (Fin 3 → Fin (m+1)) × BinIndex N) :
    Set ((ℝ × ℝ) × F) :=
  translatedPiece (f '' meshCell m i.1) (f (meshCorner m i.1)).1 ε i.2

theorem binIndex_card (N : ℕ) : Fintype.card (BinIndex N) = (2*N+1)^2 := by
  classical
  change Fintype.card ↥((Finset.Icc (-(N : ℤ)) N).product
    (Finset.Icc (-(N : ℤ)) N)) = _
  rw [Fintype.card_coe, horizontal_bin_count]

/-- Finite output cover with a bound on its cubic cost. -/
theorem anisotropic_mesh {F : Type*} [PseudoMetricSpace F]
    (f : Cube3 → (ℝ × ℝ) × F) {A B : ℝ} (hB : 0 < B) (hA : 0 ≤ A)
    (hh : ∀ x ∈ unitCube, ∀ y ∈ unitCube, dist (f x).1 (f y).1 ≤ A * dist x y)
    (hv : ∀ x ∈ unitCube, ∀ y ∈ unitCube, dist (f x).2 (f y).2 ≤ B * dist x y)
    {m N : ℕ} (hm : 0 < m) (hN : A ≤ (N : ℝ)*B) :
    (f '' unitCube ⊆ ⋃ i, outputPiece f m N (B / m) i) ∧
    (∀ i, EMetric.diam (outputPiece f m N (B / m) i) ≤ ENNReal.ofReal (B / m)) ∧
    (∑ i, (EMetric.diam (outputPiece f m N (B / m) i))^3 ≤
      (((m+1)^3 : ℕ) : ENNReal) * (((2*N+1 : ℕ) : ENNReal)^2) *
        (ENNReal.ofReal (B / m))^3) := by
  classical
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have he : 0 < B / m := div_pos hB hm'
  let S (j : Fin 3 → Fin (m+1)) := f '' meshCell m j
  have hv' (j : Fin 3 → Fin (m+1)) (x : (ℝ × ℝ) × F) (hx : x ∈ S j)
      (y : (ℝ × ℝ) × F) (hy : y ∈ S j) : dist x.2 y.2 ≤ B / m := by
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv',rfl⟩ := hy
    calc
      _ ≤ B * dist u v := hv _ hu.1 _ hv'.1
      _ ≤ B / m := by
        have := mul_le_mul_of_nonneg_left (meshCell_dist_le hm hu hv') hB.le
        simpa [div_eq_mul_inv] using this
  have hh' (j : Fin 3 → Fin (m+1)) (x : (ℝ × ℝ) × F) (hx : x ∈ S j) :
      dist x.1 (f (meshCorner m j)).1 ≤ (N : ℝ) * (B / m) := by
    obtain ⟨u,hu,rfl⟩ := hx
    calc
      _ ≤ A * dist u (meshCorner m j) :=
        hh _ hu.1 _ (meshCorner_mem hm j).1
      _ ≤ A * (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (meshCell_dist_le hm hu (meshCorner_mem hm j)) hA
      _ ≤ (N : ℝ) * (B / m) := by
        simpa only [div_eq_mul_inv, one_mul, mul_assoc] using
          (mul_le_mul_of_nonneg_right hN (inv_nonneg.mpr hm'.le))
  have hc' (j : Fin 3 → Fin (m+1)) : S j ⊆ ⋃ k : BinIndex N,
      translatedPiece (S j) (f (meshCorner m j)).1 (B / m) k := by
    apply translatedPiece_cover he N
    · intro x hx
      have h := (max_le_iff.mp (show max (dist x.1.1 _) (dist x.1.2 _) ≤ _ from hh' j x hx)).1
      simpa only [Real.dist_eq] using h
    · intro x hx
      have h := (max_le_iff.mp (show max (dist x.1.1 _) (dist x.1.2 _) ≤ _ from hh' j x hx)).2
      simpa only [Real.dist_eq] using h
  have hd (i : (Fin 3 → Fin (m+1)) × BinIndex N) :
      EMetric.diam (outputPiece f m N (B / m) i) ≤ ENNReal.ofReal (B / m) :=
    translatedPiece_diam he (hv' i.1) _
  refine ⟨?_, hd, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (mesh_cover hm hx)
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (hc' j ⟨x,hj,rfl⟩)
    exact Set.mem_iUnion.mpr ⟨(j,k), hk⟩
  · calc
      _ ≤ ∑ _i : (Fin 3 → Fin (m+1)) × BinIndex N, (ENNReal.ofReal (B / m))^3 := by
        gcongr with i
        exact hd i
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          mesh_count, binIndex_card, nsmul_eq_mul, Nat.cast_mul]
        push_cast
        ring

/-- The mesh cost is uniformly bounded, independently of the mesh size. -/
theorem anisotropic_cost {A B : ℝ} (hB : 0 < B) (hBA : B ≤ A)
    {m N : ℕ} (hm : 0 < m) (hN : (N : ℝ) ≤ A/B + 2) :
    (((m+1)^3 : ℕ) : ENNReal) * (((2*N+1 : ℕ) : ENNReal)^2) *
      (ENNReal.ofReal (B/m))^3 ≤ ENNReal.ofReal (392*A^2*B) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : 0 < A := hB.trans_le hBA
  have hab : 1 ≤ A/B := (le_div_iff₀ hB).2 (by simpa using hBA)
  have hn : 2*(N : ℝ)+1 ≤ 7*(A/B) := by linarith
  have hc : ((m : ℝ)+1)^3 * (2*(N : ℝ)+1)^2 * (B/m)^3 ≤ 392*A^2*B := by
    calc
      _ ≤ (2*(m : ℝ))^3 * (7*(A/B))^2 * (B/m)^3 := by
        gcongr
        · exact_mod_cast (show m+1 ≤ 2*m by omega)
      _ = _ := by field_simp; ring
  have hh := ENNReal.ofReal_le_ofReal hc
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ ((m : ℝ)+1)^3 * (2*(N : ℝ)+1)^2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ ((m : ℝ)+1)^3),
    ENNReal.ofReal_pow (by positivity : 0 ≤ (m : ℝ)+1),
    ENNReal.ofReal_pow (by positivity : 0 ≤ 2*(N : ℝ)+1),
    ENNReal.ofReal_add (by positivity : 0 ≤ (m : ℝ)) (by positivity : (0 : ℝ) ≤ 1),
    ENNReal.ofReal_add (by positivity : 0 ≤ 2*(N : ℝ)) (by positivity : (0 : ℝ) ≤ 1),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_pow (div_nonneg hB.le hm'.le), ENNReal.ofReal_natCast,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hh

/-- The image of the unit cube under a map with horizontal Lipschitz
constant A and vertical Lipschitz constant B has cubic Hausdorff measure
at most 392 A² B. The target uses the product metric. -/
theorem hausdorffMeasure_anisotropic {F : Type*} [MetricSpace F]
    [MeasurableSpace ((ℝ × ℝ) × F)] [BorelSpace ((ℝ × ℝ) × F)]
    (f : Cube3 → (ℝ × ℝ) × F) {A B : ℝ} (hB : 0 < B) (hBA : B ≤ A)
    (hh : ∀ x ∈ unitCube, ∀ y ∈ unitCube, dist (f x).1 (f y).1 ≤ A * dist x y)
    (hv : ∀ x ∈ unitCube, ∀ y ∈ unitCube, dist (f x).2 (f y).2 ≤ B * dist x y) :
    Measure.hausdorffMeasure 3 (f '' unitCube) ≤ ENNReal.ofReal (392*A^2*B) := by
  let N := ⌈A/B⌉₊ + 1
  have hN : A ≤ (N : ℝ)*B := by
    have h := Nat.le_ceil (A/B)
    dsimp [N]
    push_cast
    have := (div_le_iff₀ hB).mp h
    linarith
  have hN' : (N : ℝ) ≤ A/B + 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg (hB.le.trans hBA) hB.le)
    dsimp [N]
    push_cast
    linarith
  let r : ℕ → ENNReal := fun n => ENNReal.ofReal (B / (n+1 : ℕ))
  have hr : Tendsto r atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => B / ((n : ℝ)+1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using
        (tendsto_const_nhds.mul
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0)))
    simpa only [r, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  let ι (n : ℕ) := (Fin 3 → Fin ((n+1)+1)) × BinIndex N
  let T (n : ℕ) : ι n → Set ((ℝ × ℝ) × F) := outputPiece f (n+1) N (B / (n+1 : ℕ))
  have hc (n : ℕ) : f '' unitCube ⊆ ⋃ i, T n i :=
    (anisotropic_mesh f hB (hB.le.trans hBA) hh hv (Nat.zero_lt_succ n) hN).1
  have hd (n : ℕ) (i : ι n) : EMetric.diam (T n i) ≤ r n :=
    (anisotropic_mesh f hB (hB.le.trans hBA) hh hv (Nat.zero_lt_succ n) hN).2.1 i
  have hb (n : ℕ) : ∑ i, (EMetric.diam (T n i))^3 ≤ ENNReal.ofReal (392*A^2*B) :=
    ((anisotropic_mesh f hB (hB.le.trans hBA) hh hv (Nat.zero_lt_succ n) hN).2.2).trans
      (anisotropic_cost hB hBA (Nat.zero_lt_succ n) hN')
  exact measure_le_of_finite_covers _ ι T r hr hd hc hb

#print axioms meshCorner_mem
#print axioms translatedPiece_diam
#print axioms translatedPiece_cover
#print axioms anisotropic_mesh
#print axioms anisotropic_cost
#print axioms hausdorffMeasure_anisotropic

end SpraySecondStageThickness
