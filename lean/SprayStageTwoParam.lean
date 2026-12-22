import SprayChordDefectBounds
import SprayProjectiveReparametrization

open Set Metric Filter
open scoped Topology NNReal unitInterval

namespace KKM.SprayChordDefect

open ShortGeodesicChart

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Cube := Set.Icc (0 : Fin 3 → ℝ) 1

def twoJoin (join : (E × E) → ℝ → E) (a b : E × E) (z : Fin 3 → ℝ) : E :=
  join (join a (z 0), join b (z 1)) (z 2)

omit [CompleteSpace E] in
private theorem time_mem {z : Fin 3 → ℝ} (hz : z ∈ Cube) (i : Fin 3) :
    z i ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1 i,hz.2 i⟩

omit [CompleteSpace E] in
private theorem time_dist (z w : Fin 3 → ℝ) (i : Fin 3) :
    dist (z i) (w i) ≤ dist z w :=
  dist_le_pi_dist z w i

omit [CompleteSpace E] in
private theorem affine_weight (ab : E × E) (t : ℝ) :
    affine ab t = (1-t) • ab.1 + t • ab.2 := by
  simp only [affine, sub_smul, one_smul, smul_sub]
  abel

omit [CompleteSpace E] in
/-- Affine interpolation is nonexpanding in the pair of endpoints for each
time in the unit interval. -/
theorem affine_nonexpanding (ab cd : E × E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (affine ab t) (affine cd t) ≤ dist ab cd := by
  rw [affine_weight, affine_weight, dist_eq_norm]
  have he : (1-t) • ab.1 + t • ab.2 - ((1-t) • cd.1 + t • cd.2) =
      (1-t) • (ab.1-cd.1) + t • (ab.2-cd.2) := by simp only [smul_sub]; abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  have h₁ : ‖ab.1-cd.1‖ ≤ dist ab cd := by rw [dist_eq_norm]; exact norm_fst_le (ab-cd)
  have h₂ : ‖ab.2-cd.2‖ ≤ dist ab cd := by rw [dist_eq_norm]; exact norm_snd_le (ab-cd)
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h₂ ht.1]

omit [CompleteSpace E] in
theorem affine_time_dist (ab : E × E) (t u : ℝ) :
    dist (affine ab t) (affine ab u) = ‖ab.2-ab.1‖ * dist t u := by
  rw [dist_eq_norm, dist_eq_norm, affine, affine, add_sub_add_left_eq_sub,
    ← sub_smul, norm_smul, mul_comm]

omit [CompleteSpace E] [NormedSpace ℝ E] in
private theorem pair_mem (a b : E) {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    (a,b) ∈ closedBall (0 : E × E) R := by
  simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using And.intro ha hb

omit [CompleteSpace E] [NormedSpace ℝ E] in
private theorem pair_bound {ab : E × E} {R : ℝ} (hab : ab ∈ closedBall (0 : E × E) R) :
    ‖ab.1‖ ≤ R ∧ ‖ab.2‖ ≤ R := by
  simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using hab

omit [CompleteSpace E] [NormedSpace ℝ E] in
private theorem length_bound {ab : E × E} {R : ℝ} (hab : ab ∈ closedBall (0 : E × E) R) :
    ‖ab.2-ab.1‖ ≤ 2*R := (norm_sub_le _ _).trans (by linarith [(pair_bound hab).1,(pair_bound hab).2])

private theorem chord_sub_le {A : E × E → E} {g : ShortExponential A 0}
    (ab cd : E × E) (t u : ℝ) :
    dist (g.segment ab t) (g.segment cd u) ≤
      dist (affine ab t) (affine cd u) + dist (defect g ab t) (defect g cd u) := by
  have he (xy : E × E) (v : ℝ) : g.segment xy v = affine xy v + defect g xy v := by
    simp only [defect]
    abel
  rw [he ab t, he cd u]
  exact dist_add_add_le _ _ _ _

/-- A uniform short-chord estimate gives Lipschitz bounds for each cube of
two-edge joins and for its difference from the flat two-edge interpolation. -/
theorem twoJoin_lipschitz {A : E × E → E} (g : ShortExponential A 0)
    {k : ℕ} {r R C : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hR : 0 ≤ R) (hC : 0 ≤ C)
    {a b : E × E} (ha : a ∈ closedBall (0 : E × E) (R*r))
    (hb : b ∈ closedBall (0 : E × E) (R*r))
    (hinner : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g.segment a t‖ ≤ R*r ∧ ‖g.segment b t‖ ≤ R*r)
    (hdom : ∀ cd ∈ closedBall (0 : E × E) (R*r), cd ∈ g.segmentDomain)
    (hdef : ∀ ab ∈ closedBall (0 : E × E) (R*r), ∀ cd ∈ closedBall (0 : E × E) (R*r),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        dist (defect g ab t) (defect g cd u) ≤ C * (r^k * dist ab cd + r^(k+1) * dist t u)) :
    ∀ z ∈ Cube, ∀ w ∈ Cube,
      dist (twoJoin g.segment a b z) (twoJoin g.segment a b w) ≤
        ((2*R+C)*(1+C)+2*R+C)*r*dist z w ∧
      dist (twoJoin g.segment a b z - twoJoin affine a b z)
        (twoJoin g.segment a b w - twoJoin affine a b w) ≤
        C*(4+2*R+C)*r^(k+1)*dist z w := by
  have hrpow : r^k ≤ 1 := pow_le_one₀ hr.le hr'
  have hrpow' : r^(k+1) ≤ r := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hrpow hr.le
  intro z hz w hw
  let actual (q : Fin 3 → ℝ) := (g.segment a (q 0), g.segment b (q 1))
  let flat (q : Fin 3 → ℝ) := (affine a (q 0), affine b (q 1))
  have ham (q : Fin 3 → ℝ) (hq : q ∈ Cube) : actual q ∈ closedBall (0 : E × E) (R*r) :=
    pair_mem _ _ (hinner _ (time_mem hq 0)).1 (hinner _ (time_mem hq 1)).2
  have he (x : E × E) (hx : x ∈ closedBall (0 : E × E) (R*r)) (i : Fin 3) :
      dist (defect g x (z i)) (defect g x (w i)) ≤ C*r^(k+1)*dist z w := by
    refine (hdef x hx x hx _ (time_mem hz i) _ (time_mem hw i)).trans ?_
    rw [dist_self, mul_zero, zero_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (time_dist z w i) (by positivity)
  have hf (x : E × E) (hx : x ∈ closedBall (0 : E × E) (R*r)) (i : Fin 3) :
      dist (g.segment x (z i)) (g.segment x (w i)) ≤ (2*R+C)*r*dist z w := by
    refine (chord_sub_le x x (z i) (w i)).trans ?_
    rw [affine_time_dist]
    calc
      _ ≤ (2*(R*r))*dist z w + C*r*dist z w :=
        add_le_add (mul_le_mul (length_bound hx) (time_dist z w i) dist_nonneg (by positivity))
          ((he x hx i).trans (by gcongr))
      _ = _ := by ring
  have hactual : dist (actual z) (actual w) ≤ (2*R+C)*r*dist z w :=
    max_le (hf a ha 0) (hf b hb 1)
  have hdlast := hdef _ (ham z hz) _ (ham w hw) _ (time_mem hz 2) _ (time_mem hw 2)
  have hlast := (dist_triangle (affine (actual z) (z 2)) (affine (actual w) (z 2))
    (affine (actual w) (w 2))).trans (add_le_add
      (affine_nonexpanding _ _ (time_mem hz 2)) (le_of_eq (affine_time_dist _ _ _)))
  have hlast' : dist (affine (actual z) (z 2)) (affine (actual w) (w 2)) ≤
      (2*R+C)*r*dist z w + 2*(R*r)*dist z w :=
    hlast.trans (add_le_add hactual (mul_le_mul (length_bound (ham w hw))
      (time_dist z w 2) dist_nonneg (by positivity)))
  have hdlast' : dist (defect g (actual z) (z 2)) (defect g (actual w) (w 2)) ≤
      C*(2*R+C+1)*r^(k+1)*dist z w := by
    calc
      _ ≤ C * (r^k * ((2*R+C)*r*dist z w) + r^(k+1) * dist z w) :=
        hdlast.trans (by gcongr; exact time_dist z w 2)
      _ = _ := by rw [pow_succ]; ring
  constructor
  · change dist (g.segment (actual z) (z 2)) (g.segment (actual w) (w 2)) ≤ _
    refine ((chord_sub_le _ _ _ _).trans (add_le_add hlast' hdlast')).trans ?_
    calc
      _ ≤ (2*R+C)*r*dist z w + 2*(R*r)*dist z w + C*(2*R+C+1)*r*dist z w := by gcongr
      _ = _ := by ring
  · let err (q : Fin 3 → ℝ) := (defect g a (q 0), defect g b (q 1))
    have hlin (q : Fin 3 → ℝ) : twoJoin g.segment a b q - twoJoin affine a b q =
        affine (err q) (q 2) + defect g (actual q) (q 2) := by
      simp only [twoJoin, err, actual, affine, defect, smul_sub]
      abel
    have hl0 (x : E × E) (hx : x ∈ closedBall (0 : E × E) (R*r)) (i : Fin 3) :
        ‖defect g x (w i)‖ ≤ C*r^(k+1) := by
      have h0 : defect g x 0 = 0 := by simp [defect, affine, g.segment_zero (hdom x hx)]
      have h := hdef x hx x hx _ (time_mem hw i) 0 (by norm_num)
      rw [h0, dist_self, mul_zero, zero_add, dist_zero_right, dist_zero_right,
        Real.norm_eq_abs, abs_of_nonneg (time_mem hw i).1, ← mul_assoc] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) (time_mem hw i).2)
    have herr : dist (err z) (err w) ≤ C*r^(k+1)*dist z w :=
      max_le (he a ha 0) (he b hb 1)
    have hlen : ‖(err w).2-(err w).1‖ ≤ 2*(C*r^(k+1)) :=
      (norm_sub_le _ _).trans (by linarith [hl0 a ha 0, hl0 b hb 1])
    have htime : dist (affine (err w) (z 2)) (affine (err w) (w 2)) ≤
        (2*(C*r^(k+1)))*dist z w := by
      rw [affine_time_dist]
      exact mul_le_mul hlen (time_dist z w 2) dist_nonneg (by positivity)
    have hflat := (dist_triangle (affine (err z) (z 2)) (affine (err w) (z 2))
      (affine (err w) (w 2))).trans (add_le_add
        ((affine_nonexpanding _ _ (time_mem hz 2)).trans herr) htime)
    rw [hlin,hlin]
    exact (dist_add_add_le _ _ _ _).trans ((add_le_add hflat hdlast').trans_eq (by ring))

/-- Every second-stage point comes from one of the ordered pairs of generator
edges. Degenerate edges account for the preceding stages. -/
theorem stage_two_subset_twoJoin {A : E × E → E} (g : ShortExponential A 0)
    (v : Fin 3 → E)
    (hedge : ∀ i j, (v i, v j) ∈ g.segmentDomain)
    (hjoin : ∀ i j k l : Fin 3, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (g.segment (v i, v j) s, g.segment (v k, v l) t) ∈ g.segmentDomain) :
    SprayProjectiveReparametrization.shortStage g (range v) 2 ⊆
      ⋃ a : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        twoJoin g.segment (v a.1.1, v a.1.2) (v a.2.1, v a.2.2) '' Cube := by
  classical
  let First := SprayProjectiveReparametrization.shortStage g (range v) 1
  let J := fun x y (t : I) => if (x,y) ∈ g.segmentDomain then g.segment (x,y) t else x
  have hFirst (x : E) (hx : x ∈ First) :
      ∃ i j : Fin 3, ∃ s : I, g.segment (v i, v j) s = x := by
    change x ∈ range v ∪ {x | ∃ a ∈ range v, ∃ b ∈ range v, ∃ t : I, J a b t = x} at hx
    rcases hx with ⟨i,rfl⟩ | ⟨a,⟨i,rfl⟩,b,⟨j,rfl⟩,s,hs⟩
    · exact ⟨i,i,0,g.segment_zero (hedge i i)⟩
    · exact ⟨i,j,s,by simpa only [J,if_pos (hedge i j)] using hs⟩
  have hLast {x y z : E} (hx : x ∈ First) (hy : y ∈ First) (t : I) (ht : J x y t = z) :
      z ∈ ⋃ a : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        twoJoin g.segment (v a.1.1, v a.1.2) (v a.2.1, v a.2.2) '' Cube := by
    obtain ⟨i,j,s,rfl⟩ := hFirst x hx
    obtain ⟨k,l,u,rfl⟩ := hFirst y hy
    have h := hjoin i j k l s s.2 u u.2
    dsimp only [J] at ht
    rw [if_pos h] at ht
    apply mem_iUnion.mpr
    refine ⟨((i,j),(k,l)), ![↑s,↑u,↑t], ⟨?_,?_⟩, ?_⟩
    · intro a
      fin_cases a
      · exact s.2.1
      · exact u.2.1
      · exact t.2.1
    · intro a
      fin_cases a
      · exact s.2.2
      · exact u.2.2
      · exact t.2.2
    · simpa [twoJoin] using ht
  intro x hx
  change x ∈ First ∪ {x | ∃ a ∈ First, ∃ b ∈ First, ∃ t : I, J a b t = x} at hx
  rcases hx with hx | ⟨a,ha,b,hb,t,ht⟩
  · obtain ⟨i,j,s,he⟩ := hFirst x hx
    have hs := hjoin i j i j s s.2 s s.2
    rw [he] at hs
    exact hLast hx hx 0 (by simpa only [J,if_pos hs] using g.segment_zero hs)
  · exact hLast ha hb t ht

#print axioms twoJoin_lipschitz
#print axioms stage_two_subset_twoJoin

end

end KKM.SprayChordDefect
