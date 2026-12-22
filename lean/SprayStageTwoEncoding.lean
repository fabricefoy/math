import SprayStageTwoParam

open Set Metric Filter
open scoped Topology NNReal

namespace KKM.SprayChordDefect

open ShortGeodesicChart

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev Plane := ℝ × ℝ

private def standard : Fin 3 → Plane := ![(0,0),(1,0),(0,1)]

private theorem norm_standard (i : Fin 3) : ‖standard i‖ ≤ 1 := by
  fin_cases i <;> norm_num [standard, Prod.norm_def]

private theorem std_mem (i j : Fin 3) : (standard i, standard j) ∈ closedBall (0 : Plane × Plane) 1 := by
  simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using
    And.intro (norm_standard i) (norm_standard j)

private theorem std_affine_norm (i j : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖affine (standard i, standard j) t‖ ≤ 1 := by
  have h := affine_nonexpanding (standard i, standard j) (0,0) ht
  simp only [affine, Prod.fst_zero, Prod.snd_zero, sub_self, smul_zero, add_zero,
    dist_zero_right] at h
  exact h.trans (std_mem i j)

private theorem std_len (a b : Plane) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖b-a‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith)

private theorem std_time {z w : Fin 3 → ℝ} {i : Fin 3} (hz : z ∈ Cube) (hw : w ∈ Cube) :
    z i ∈ Icc (0 : ℝ) 1 ∧ w i ∈ Icc (0 : ℝ) 1 ∧ dist (z i) (w i) ≤ dist z w :=
  ⟨⟨hz.1 i,hz.2 i⟩, ⟨hw.1 i,hw.2 i⟩, dist_le_pi_dist z w i⟩

private theorem std_lip (i j k l : Fin 3) {z w : Fin 3 → ℝ} (hz : z ∈ Cube) (hw : w ∈ Cube) :
    dist (twoJoin affine (standard i, standard j) (standard k, standard l) z)
      (twoJoin affine (standard i, standard j) (standard k, standard l) w) ≤ 4*dist z w := by
  let S (x : Fin 3 → ℝ) := (affine (standard i, standard j) (x 0),
    affine (standard k, standard l) (x 1))
  have h (a b : Fin 3) (d : Fin 3) :
      dist (affine (standard a, standard b) (z d)) (affine (standard a, standard b) (w d)) ≤
        2*dist z w := by
    rw [affine_time_dist]
    exact mul_le_mul (std_len _ _ (norm_standard a) (norm_standard b)) (dist_le_pi_dist _ _ _)
      dist_nonneg (by norm_num)
  change dist (affine (S z) (z 2)) (affine (S w) (w 2)) ≤ _
  have ht := std_time (i := 2) hz hw
  refine (dist_triangle _ (affine (S w) (z 2)) _).trans ?_
  refine (add_le_add (affine_nonexpanding _ _ ht.1) (le_of_eq (affine_time_dist _ _ _))).trans ?_
  have hS : dist (S z) (S w) ≤ 2*dist z w := max_le (h i j 0) (h k l 1)
  have hL := std_len (S w).1 (S w).2 (std_affine_norm i j ⟨hw.1 0,hw.2 0⟩)
    (std_affine_norm k l ⟨hw.1 1,hw.2 1⟩)
  linarith only [hS,mul_le_mul hL ht.2.2 dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private def triangleMap (v : Fin 3 → E) (x : Plane) : E :=
  v 0 + x.1 • (v 1-v 0) + x.2 • (v 2-v 0)

omit [CompleteSpace E] in
private theorem triangleMap_standard (v : Fin 3 → E) (i : Fin 3) :
    triangleMap v (standard i) = v i := by
  fin_cases i <;> simp [triangleMap,standard,add_sub_cancel]

omit [CompleteSpace E] in
private theorem triangleMap_affine (v : Fin 3 → E) (a b : Plane) (t : ℝ) :
    triangleMap v (affine (a,b) t) = affine (triangleMap v a, triangleMap v b) t := by
  simp only [triangleMap, affine, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, add_smul, sub_smul, smul_add, smul_sub, smul_smul, smul_eq_mul]
  abel

private def encode {A : E × E → E} (g : ShortExponential A 0)
    (v : Fin 3 → E) (r : ℝ) (i j k l : Fin 3) (z : Fin 3 → ℝ) : Plane × E :=
  (r • twoJoin affine (standard i,standard j) (standard k,standard l) z,
    twoJoin g.segment (v i,v j) (v k,v l) z - twoJoin affine (v i,v j) (v k,v l) z)

omit [CompleteSpace E] in
private def decode (v : Fin 3 → E) (r : ℝ) (w : Plane × E) : E :=
  triangleMap v (r⁻¹ • w.1) + w.2

private theorem decode_encode {A : E × E → E} (g : ShortExponential A 0)
    (v : Fin 3 → E) {r : ℝ} (hr : 0 < r) (i j k l : Fin 3) (z : Fin 3 → ℝ) :
    decode v r (encode g v r i j k l z) = twoJoin g.segment (v i,v j) (v k,v l) z := by
  simp only [decode,encode,inv_smul_smul₀ hr.ne']
  have h : triangleMap v (twoJoin affine (standard i,standard j) (standard k,standard l) z) =
      twoJoin affine (v i,v j) (v k,v l) z := by
    simp only [twoJoin,triangleMap_affine,triangleMap_standard]
  rw [h]
  abel

omit [CompleteSpace E] in
private theorem decode_lipschitz (v : Fin 3 → E) {r : ℝ} (hr : 0 < r)
    (hv : ∀ i, ‖v i‖ ≤ r) : LipschitzWith 5 (decode v r) := by
  have hspan (i : Fin 3) : ‖r⁻¹ • (v i-v 0)‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc
      _ ≤ r⁻¹*(r+r) := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hv i) (hv 0)))
        (inv_nonneg.mpr hr.le)
      _ = _ := by field_simp; ring
  let X := r⁻¹ • (v 1-v 0)
  let Y := r⁻¹ • (v 2-v 0)
  have hdec (z : Plane × E) : decode v r z = v 0 + z.1.1 • X + z.1.2 • Y + z.2 := by
    simp only [decode,triangleMap,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_smul,X,Y]
    rw [mul_comm r⁻¹ z.1.1, mul_comm r⁻¹ z.1.2]
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [hdec,hdec,dist_eq_norm]
  have he : (v 0 + z.1.1 • X + z.1.2 • Y + z.2) - (v 0 + w.1.1 • X + w.1.2 • Y + w.2) =
      (z.1.1-w.1.1) • X + (z.1.2-w.1.2) • Y + (z.2-w.2) := by simp only [sub_smul]; abel
  rw [he]
  have hA : ‖z.1.1-w.1.1‖ ≤ dist z w := by
    rw [← dist_eq_norm, Prod.dist_eq, Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hB : ‖z.1.2-w.1.2‖ ≤ dist z w := by
    rw [← dist_eq_norm, Prod.dist_eq, Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hC : ‖z.2-w.2‖ ≤ dist z w := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_right _ _
  have hx : ‖(z.1.1-w.1.1) • X‖ ≤ dist z w * 2 :=
    (norm_smul _ _).le.trans (mul_le_mul hA (hspan 1) (norm_nonneg _) dist_nonneg)
  have hy : ‖(z.1.2-w.1.2) • Y‖ ≤ dist z w * 2 :=
    (norm_smul _ _).le.trans (mul_le_mul hB (hspan 2) (norm_nonneg _) dist_nonneg)
  calc
    _ ≤ ‖(z.1.1-w.1.1) • X‖ + ‖(z.1.2-w.1.2) • Y‖ + ‖z.2-w.2‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ dist z w * 2 + dist z w * 2 + dist z w := add_le_add (add_le_add hx hy) hC
    _ = _ := by norm_num; ring

/-- The actual second stage is covered by a fixed number of images of
anisotropic cubes. Encoding the flat coefficient pair avoids shape-dependent
inverse matrices, even for degenerate triangles. -/
theorem eventually_stage_two_encoded {A : E × E → E} (g : ShortExponential A 0)
    (hA : A 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) {K B : ℝ≥0}
    (hK : LipschitzOnWith K (spray A) (ball 0 ρ)) (k : ℕ)
    (hB : ∀ s ∈ Ioc 0 ρ,
      LipschitzOnWith (B * (Real.toNNReal s)^k) A (closedBall 0 s)) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : Fin 3 → E,
      (∀ i, ‖v i‖ ≤ r) →
      ∃ Decode : Plane × E → E, LipschitzWith 5 Decode ∧
      ∃ f : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) → (Fin 3 → ℝ) → Plane × E,
        (∀ a, LipschitzOnWith (4 * r.toNNReal) (fun z => (f a z).1) Cube ∧
          LipschitzOnWith (C * r.toNNReal^(k+1)) (fun z => (f a z).2) Cube) ∧
        SprayProjectiveReparametrization.shortStage g (range v) 2 ⊆
          ⋃ a, Decode '' (f a '' Cube) := by
  obtain ⟨L₀,_,h₀⟩ := eventually_chord_defect_le g hA hρ hK k hB (R := 1) zero_le_one
  let R : ℝ := L₀+1
  have hR : 1 ≤ R := by dsimp [R]; linarith [L₀.coe_nonneg]
  obtain ⟨_,C,hdata⟩ := eventually_chord_defect_le g hA hρ hK k hB (R := R) (by linarith)
  let Q : ℝ≥0 := C*(4+2*R.toNNReal+C)+1
  refine ⟨Q, by dsimp [Q]; exact le_add_of_nonneg_left (by positivity), ?_⟩
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [h₀,hdata,self_mem_nhdsWithin,hnear] with r hzero hdata hpos hr' v hv
  have hr : 0 < r := hpos
  have he₀ (a b : Fin 3) : (v a, v b) ∈ closedBall (0 : E × E) (1*r) := by
    simpa only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,one_mul] using
      And.intro (hv a) (hv b)
  have he (a b : Fin 3) : (v a, v b) ∈ closedBall (0 : E × E) (R*r) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hR hr.le) (he₀ a b)
  have hi (a b : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖g.segment (v a,v b) t‖ ≤ R*r :=
    ((hzero _ (he₀ a b)).2.1 t ht).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) hr.le)
  refine ⟨decode v r,decode_lipschitz v hr hv,
    fun a => encode g v r a.1.1 a.1.2 a.2.1 a.2.2, ?_, ?_⟩
  · intro a
    constructor
    · apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      change dist (r • _) (r • _) ≤ ↑(4*r.toNNReal) * dist z w
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr, NNReal.coe_mul, Real.coe_toNNReal _ hr.le]
      exact (mul_le_mul_of_nonneg_left (std_lip a.1.1 a.1.2 a.2.1 a.2.2 hz hw) hr.le).trans_eq (by norm_num; ring)
    · apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      have h := (twoJoin_lipschitz g hr hr' (show 0 ≤ R by linarith) C.coe_nonneg
        (he a.1.1 a.1.2) (he a.2.1 a.2.2)
        (fun _ ht => ⟨hi a.1.1 a.1.2 ht,hi a.2.1 a.2.2 ht⟩)
        (fun d hd => (hdata d hd).1)
        (fun d hd e he' => (hdata d hd).2.2 e he') z hz w hw).2
      refine h.trans ?_
      change _ ≤ (Q * r.toNNReal^(k+1) : ℝ≥0) * dist z w
      simp only [NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal _ hr.le]
      have hQ : (C : ℝ)*(4+2*R+C) ≤ Q := by
        change (C : ℝ)*(4+2*R+C) ≤ ((C*(4+2*R.toNNReal+C)+1 : ℝ≥0) : ℝ)
        simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_one,
          Real.coe_toNNReal _ (show 0 ≤ R by linarith)]
        exact le_add_of_nonneg_right zero_le_one
      gcongr
  · refine (stage_two_subset_twoJoin g v (fun i j => (hdata _ (he i j)).1) ?_).trans ?_
    · intro i j k l s hs t ht
      have hb : (g.segment (v i,v j) s,g.segment (v k,v l) t) ∈ closedBall (0 : E × E) (R*r) := by
        simpa only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] using
          (And.intro (hi i j hs) (hi k l ht))
      exact (hdata _ hb).1
    · intro x hx
      obtain ⟨a,z,hz,rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨a,_,⟨z,hz,rfl⟩,decode_encode g v hr _ _ _ _ z⟩

#print axioms eventually_stage_two_encoded

end

end KKM.SprayChordDefect
