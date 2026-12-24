import FoldedAnnulusGcdExtension
import FoldedAnnulusPowerKKM
import KKMUniversality
import Mathlib.Analysis.Convex.GaugeRescale

/-! Transport between a disk and the three-label simplex. -/

open Set Metric
open scoped BigOperators

namespace KKM.FoldedAnnulus

noncomputable section

private def triangle : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

private theorem triangle_closed : IsClosed triangle := by
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))

private theorem triangle_convex : Convex ℝ triangle := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₁,hx₂,hx₃⟩
  rcases hy with ⟨hy₁,hy₂,hy₃⟩
  change 0 ≤ (a • x+b • y).re ∧ 0 ≤ (a • x+b • y).im ∧
    (a • x+b • y).re+(a • x+b • y).im ≤ 1
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁),
    add_nonneg (mul_nonneg ha hx₂) (mul_nonneg hb hy₂), ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hx₃ ha, mul_le_mul_of_nonneg_left hy₃ hb, hab]

private theorem triangle_interior : (interior triangle).Nonempty := by
  let U : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re+z.im < 1}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hs : U ⊆ triangle := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
  exact ⟨⟨1/3,1/3⟩, interior_maximal hs ho (by norm_num [U])⟩

private theorem triangle_bounded : Bornology.IsBounded triangle := by
  apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 2)).subset
  intro z hz
  rcases hz with ⟨hr,hi,hs⟩
  rw [mem_closedBall, dist_zero_right]
  have h := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
  rw [Complex.re_add_im] at h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    abs_of_nonneg hr, abs_of_nonneg hi] at h
  linarith only [hs,h]

private def triangleFromSimplex (s : stdSimplex ℝ (Fin 3)) : triangle :=
  ⟨⟨s.1 1,s.1 2⟩, by
    change 0 ≤ s.1 1 ∧ 0 ≤ s.1 2 ∧ s.1 1 + s.1 2 ≤ 1
    have hs := s.2.2
    rw [Fin.sum_univ_three] at hs
    exact ⟨s.2.1 _,s.2.1 _,by linarith only [hs,s.2.1 0]⟩⟩

private def triangleToSimplex (z : triangle) : stdSimplex ℝ (Fin 3) :=
  ⟨![1-z.1.re-z.1.im,z.1.re,z.1.im], by
    obtain ⟨hr,hi,hs⟩ := z.2
    constructor
    · intro i
      fin_cases i <;> simp <;> linarith
    · rw [Fin.sum_univ_three]
      simp
      ring⟩

private def triangleHomeomorph : triangle ≃ₜ stdSimplex ℝ (Fin 3) where
  toFun := triangleToSimplex
  invFun := triangleFromSimplex
  left_inv z := Subtype.ext (Complex.ext (by rfl) (by rfl))
  right_inv s := by
    apply Subtype.ext
    funext i
    have hs := s.2.2
    rw [Fin.sum_univ_three] at hs
    fin_cases i <;> simp [triangleToSimplex, triangleFromSimplex] <;> linarith
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : triangle => 1-z.1.re-z.1.im)
      fun_prop
    · change Continuous (fun z : triangle => z.1.re)
      fun_prop
    · change Continuous (fun z : triangle => z.1.im)
      fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    have h (i : Fin 3) : Continuous (fun s : stdSimplex ℝ (Fin 3) => s.1 i) :=
      (continuous_apply i).comp continuous_subtype_val
    change Continuous (fun s : stdSimplex ℝ (Fin 3) => Complex.mk (s.1 1) (s.1 2))
    exact Complex.equivRealProdCLM.symm.continuous.comp ((h 1).prodMk (h 2))

/-- The closed disk supplies exactly the topology of the three-label simplex. -/
def diskSimplexHomeomorph : Disk ≃ₜ stdSimplex ℝ (Fin 3) := by
  let h := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    triangle_convex triangle_interior triangle_bounded
  let e := Classical.choose h
  have he : e '' closure triangle = closedBall 0 1 := (Classical.choose_spec h).2.1
  rw [triangle_closed.closure_eq] at he
  have hd : {z : ℂ | ‖z‖ ≤ 1} = closedBall 0 1 := by
    ext z
    simp [mem_closedBall]
  exact (Homeomorph.setCongr hd).trans
    (((e.image triangle).trans (Homeomorph.setCongr he)).symm.trans triangleHomeomorph)

/-- The rectangular hulls on three labels per factor are induced by the
folded maps followed by a disk-to-simplex homeomorphism. -/
def threeLabelMap {ι : Type} [Fintype ι] (a b : ι → ℕ) (x : ProductSpace a b) :
    KKM.SimplexProduct (fun _ : ι => Fin 3) :=
  fun i => diskSimplexHomeomorph (toDisk (x i))

def threeLabelMapWith {ι : Type} [Fintype ι] (a b : ι → ℕ)
    (chart : ι → Disk ≃ₜ stdSimplex ℝ (Fin 3)) (x : ProductSpace a b) :
    KKM.SimplexProduct (fun _ : ι => Fin 3) :=
  fun i => chart i (toDisk (x i))

/-- The three-label product hulls are compact and increase with the label set. -/
theorem threeLabel_compact_monotone {ι : Type} [Fintype ι] (a b : ι → ℕ)
    (chart : ι → Disk ≃ₜ stdSimplex ℝ (Fin 3)) :
    (∀ A, IsCompact (KKM.rectangularHull (threeLabelMapWith a b chart) A)) ∧
      Monotone (KKM.rectangularHull (threeLabelMapWith a b chart)) := by
  have hc : Continuous (threeLabelMapWith a b chart) := continuous_pi fun i =>
    (chart i).continuous.comp ((continuous_toDisk _ _).comp (continuous_apply i))
  exact ⟨fun A => (KKM.isClosed_rectangularHull hc A).isCompact,
    fun _ _ h x hx i j hn => hx i j (fun ⟨l,hl,he⟩ => hn ⟨l,h hl,he⟩)⟩

theorem threeLabel_kkm_iff_of_homeomorphs {ι : Type} [Fintype ι] (a b : ι → ℕ) (hb : ∀ i, 0 < b i)
    (chart : ι → Disk ≃ₜ stdSimplex ℝ (Fin 3)) :
    (KKM.HasKKMPrinciple ((threeLabelMapWith a b chart)) IsClosed ↔
      Ball.IsUniversal (toProductDisk a b)) ∧
    (KKM.HasKKMPrinciple ((threeLabelMapWith a b chart)) IsOpen ↔
      Ball.IsUniversal (toProductDisk a b)) := by
  let e : (ι → Disk) ≃ₜ (ι → stdSimplex ℝ (Fin 3)) :=
    Homeomorph.piCongrRight chart
  have hhome := Ball.isUniversal_iff_comp_homeomorph (productDiskHomeomorph.trans e)
    (toProductDisk a b)
  have he : (productDiskHomeomorph.trans e) ∘ toProductDisk a b = threeLabelMapWith a b chart := by
    funext x i
    change (chart i) (unpackDisk (toProductDisk a b x) i) = _
    rw [unpack_toProductDisk]
    rfl
  rw [he] at hhome
  obtain ⟨hc,ho⟩ := KKM.product_kkm_iff_universal
    (fun i x => (chart i) (@toDisk (a i) (b i) x))
    (fun i => (chart i).continuous.comp (continuous_toDisk _ _))
    (fun i j => by
      obtain ⟨x,hx⟩ := toDisk_surjective (a i) (b i) (hb i)
        ((chart i).symm (KKM.simplexVertex j))
      exact ⟨x,by
        change (chart i) (toDisk x) = _
        rw [hx,(chart i).apply_symm_apply]⟩)
  exact ⟨hc.trans hhome.symm,ho.trans hhome.symm⟩
theorem threeLabel_kkm_iff {ι : Type} [Fintype ι] (a b : ι → ℕ) (hb : ∀ i, 0 < b i) :
    (KKM.HasKKMPrinciple (threeLabelMap a b) IsClosed ↔
      Ball.IsUniversal (toProductDisk a b)) ∧
    (KKM.HasKKMPrinciple (threeLabelMap a b) IsOpen ↔
      Ball.IsUniversal (toProductDisk a b)) :=
  threeLabel_kkm_iff_of_homeomorphs a b hb (fun _ => diskSimplexHomeomorph)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
theorem productDisk_universal_iff_residue (n : ℕ) (a b : Fin (n+1) → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Ball.IsUniversal (toProductDisk a b) ↔
      ¬ RelativeCellular.foldingGcd a ∣ ∏ i, b i := by
  constructor
  · intro h hd
    exact (toProductDisk_universal_iff a b).mp h (frontierExtension_of_foldingGcd_dvd a b hd)
  · intro h
    obtain ⟨j,u,hu,f,hf⟩ := product_orientationComparison n a b ha hb
    apply universal_of_boundaryClassPullback_ne_zero a b j u hu
    intro hz
    apply h (RelativeCellular.orientationClass_zero_iff a b |>.mp _)
    rw [← hf,hz,LinearMap.map_zero]

theorem threeLabel_kkm_iff_residue_of_homeomorphs (n : ℕ) (a b : Fin (n+1) → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (chart : Fin (n+1) → Disk ≃ₜ stdSimplex ℝ (Fin 3)) :
    (KKM.HasKKMPrinciple (threeLabelMapWith a b chart) IsClosed ↔
      ¬ RelativeCellular.foldingGcd a ∣ ∏ i, b i) ∧
    (KKM.HasKKMPrinciple (threeLabelMapWith a b chart) IsOpen ↔
      ¬ RelativeCellular.foldingGcd a ∣ ∏ i, b i) := by
  obtain ⟨hc,ho⟩ := threeLabel_kkm_iff_of_homeomorphs a b hb chart
  exact ⟨hc.trans (productDisk_universal_iff_residue n a b ha hb),
    ho.trans (productDisk_universal_iff_residue n a b ha hb)⟩

theorem threeLabel_kkm_iff_residue (n : ℕ) (a b : Fin (n+1) → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (KKM.HasKKMPrinciple (threeLabelMap a b) IsClosed ↔
      ¬ RelativeCellular.foldingGcd a ∣ ∏ i, b i) ∧
    (KKM.HasKKMPrinciple (threeLabelMap a b) IsOpen ↔
      ¬ RelativeCellular.foldingGcd a ∣ ∏ i, b i) := by
  obtain ⟨hc,ho⟩ := threeLabel_kkm_iff a b hb
  exact ⟨hc.trans (productDisk_universal_iff_residue n a b ha hb),
    ho.trans (productDisk_universal_iff_residue n a b ha hb)⟩

theorem foldedPower_threeLabelKKM_iff (N n : ℕ) (hn : 0 < n) :
    (KKM.HasKKMPrinciple (threeLabelMap (ι := Fin n) (fun _ => 2^N) (fun _ => 2)) IsClosed ↔ n < N) ∧
    (KKM.HasKKMPrinciple (threeLabelMap (ι := Fin n) (fun _ => 2^N) (fun _ => 2)) IsOpen ↔ n < N) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  obtain ⟨hc,ho⟩ := threeLabel_kkm_iff_residue k (fun _ => 2^N) (fun _ => 2)
    (fun _ => pow_pos (by decide) _) (fun _ => show 0 < (2 : ℕ) from Nat.zero_lt_succ 1)
  have he := RelativeCellular.orientationClass_power_zero_iff 2 N (k+1) (by decide) hn
  rw [RelativeCellular.orientationClass_zero_iff] at he
  exact ⟨hc.trans (by omega),ho.trans (by omega)⟩

end

end KKM.FoldedAnnulus
