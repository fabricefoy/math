import ComplexLineHull

/-! Intrinsic plane recognition from homogeneous lifts in complex dimension
three, followed by the ordinary three-point hull classification. -/

open Complex Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization

namespace KKM.ComplexHullBoundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The two-dimensional complex lift of a complex geodesic. -/
def InComplexLine (S : Set V) : Prop :=
  ∃ P : Submodule ℂ V, Module.finrank ℂ P = 2 ∧ S ⊆ P

/-- A totally real plane is represented by a full real form of the
three-dimensional lift space, with real-valued Hermitian form.
Its projective rays are represented up to nonzero complex scaling. -/
def InTotallyRealPlane (h : FirstSlotForm V) (S : Set V) : Prop :=
  ∃ W : Submodule ℝ V, Module.finrank ℝ W = 3 ∧
    Submodule.span ℂ (W : Set V) = ⊤ ∧
    (∀ u ∈ W, ∀ v ∈ W, (h u v).im = 0) ∧
    ∀ u ∈ S, ∃ k : ℂ, k ≠ 0 ∧ k • u ∈ W

noncomputable def gramCycle (h : FirstSlotForm V) (a b c : V) : ℂ :=
  h a b * h b c * h c a

theorem firstSlot_smul (h : FirstSlotForm V) (k : ℂ) (x y : V) :
    h (k • x) y = k * h x y :=
  LinearMap.congr_fun (map_smul h k x) y

theorem secondSlot_smul (h : FirstSlotForm V) (k : ℂ) (x y : V) :
    h x (k • y) = conj k * h x y := by
  rw [map_smulₛₗ, smul_eq_mul]

theorem gramCycle_phase (h : FirstSlotForm V) (a b c : V) (k l m : ℂ) :
    gramCycle h (k • a) (l • b) (m • c) =
      ((normSq k * normSq l * normSq m : ℝ) : ℂ) * gramCycle h a b c := by
  simp only [gramCycle, firstSlot_smul, secondSlot_smul, ofReal_mul, ← mul_conj]
  ring

theorem gramCycle_im_ne_zero_on_triple (h : FirstSlotForm V)
    (hsym : ∀ u v, h v u = conj (h u v)) {x y z : V}
    (hcycle : (gramCycle h x y z).im ≠ 0)
    {a b c : V} (ha : a ∈ ({x,y,z} : Set V)) (hb : b ∈ ({x,y,z} : Set V))
    (hc : c ∈ ({x,y,z} : Set V)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (gramCycle h a b c).im ≠ 0 := by
  have cyclic (u v w : V) : gramCycle h v w u = gramCycle h u v w := by
    unfold gramCycle
    ring
  have flip (u v w : V) : gramCycle h u w v = conj (gramCycle h u v w) := by
    unfold gramCycle
    rw [hsym u w, hsym v u, hsym w v]
    simp only [map_mul, conj_conj]
    ring
  rcases (show a = x ∨ a = y ∨ a = z by simpa using ha) with ea | ea | ea <;>
    rcases (show b = x ∨ b = y ∨ b = z by simpa using hb) with eb | eb | eb <;>
    rcases (show c = x ∨ c = y ∨ c = z by simpa using hc) with ec | ec | ec <;>
    simp only [ea,eb,ec] at hab hac hbc ⊢ <;>
    first | contradiction | exact hcycle |
      (rw [cyclic x y z]; exact hcycle) |
      (rw [cyclic y z x, cyclic x y z]; exact hcycle) |
      (rw [flip x y z, conj_im]; exact neg_ne_zero.mpr hcycle) |
      (rw [flip y z x, cyclic x y z, conj_im]; exact neg_ne_zero.mpr hcycle) |
      (rw [flip z x y, cyclic y z x, cyclic x y z, conj_im]; exact neg_ne_zero.mpr hcycle)

theorem gramCycle_im_eq_zero_of_real_plane (h : FirstSlotForm V) {a b c : V}
    (hR : InTotallyRealPlane h ({a,b,c} : Set V)) :
    (gramCycle h a b c).im = 0 := by
  obtain ⟨W, _, _, hW, hS⟩ := hR
  obtain ⟨k,hk,ha⟩ := hS a (by simp)
  obtain ⟨l,hl,hb⟩ := hS b (by simp)
  obtain ⟨m,hm,hc⟩ := hS c (by simp)
  have e : (gramCycle h (k • a) (l • b) (m • c)).im = 0 := by
    rw [gramCycle,mul_im,mul_im,hW _ ha _ hb,hW _ hb _ hc,hW _ hc _ ha]
    ring
  rw [gramCycle_phase, im_ofReal_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero
    (mul_ne_zero (normSq_pos.mpr hk).ne' (normSq_pos.mpr hl).ne') (normSq_pos.mpr hm).ne')

/-- The normalization to the affine section through the first ray. -/
noncomputable def affineLift (h : FirstSlotForm V) (s : ℝ) (a b : V) : V :=
  (((s : ℂ) * h b a)⁻¹) • b

theorem affineLift_pair_anchor (h : FirstSlotForm V) {s : ℝ} (hs : s ^ 2 = 1)
    {a b : V} (hb : h b a ≠ 0) :
    h (affineLift h s a b) a = (s : ℂ) := by
  have hs' : (s : ℂ)*(s : ℂ) = 1 := by exact_mod_cast (show s*s=1 by simpa only [pow_two] using hs)
  have hn : (s : ℂ) ≠ 0 := by intro e; simp [e] at hs'
  rw [affineLift, firstSlot_smul, mul_inv_rev]
  calc
    _ = (s : ℂ)⁻¹ * ((h b a)⁻¹ * h b a) := by ring
    _ = (s : ℂ) := by rw [inv_mul_cancel₀ hb,mul_one,inv_eq_of_mul_eq_one_right hs']

theorem affineLift_im_eq_zero_iff (h : FirstSlotForm V)
    (hsym : ∀ u v, h v u = conj (h u v)) {s : ℝ} (hs : s ^ 2 = 1)
    {a b c : V} (hb : h b a ≠ 0) (hc : h c a ≠ 0) :
    (h (affineLift h s a b) (affineLift h s a c)).im = 0 ↔
      (gramCycle h a b c).im = 0 := by
  have hs' : (s : ℂ)*(s : ℂ) = 1 := by exact_mod_cast (show s*s=1 by simpa only [pow_two] using hs)
  have hn : (s : ℂ) ≠ 0 := by intro e; simp [e] at hs'
  have he : ((normSq (h b a) * normSq (h c a) : ℝ) : ℂ) *
      h (affineLift h s a b) (affineLift h s a c) = gramCycle h a b c := by
    rw [affineLift, affineLift, firstSlot_smul, secondSlot_smul, map_inv₀, map_mul, conj_ofReal,
      ofReal_mul, ← mul_conj, ← mul_conj, gramCycle, hsym b a]
    have hcn : conj (h c a) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
    calc
      _ = (conj (h b a) * h b c * h c a) * ((s : ℂ)*(s : ℂ))⁻¹ := by
        field_simp [hn,hb,hcn]
        ring
      _ = _ := by rw [hs',inv_one,mul_one]
  have e := congrArg Complex.im he
  rw [im_ofReal_mul] at e
  rw [← e]
  exact ⟨fun hz => by rw [hz,mul_zero], fun hz => (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (normSq_pos.mpr hb).ne' (normSq_pos.mpr hc).ne')⟩

theorem affineDisplacement_im_eq_zero_iff (h : FirstSlotForm V)
    (hsym : ∀ u v, h v u = conj (h u v)) {s : ℝ} (hs : s ^ 2 = 1)
    {a b c : V} (ha : h a a = (s : ℂ)) (hb : h b a ≠ 0) (hc : h c a ≠ 0) :
    (h (affineLift h s a b-a) (affineLift h s a c-a)).im = 0 ↔
      (gramCycle h a b c).im = 0 := by
  have e : h a (affineLift h s a c) = (s : ℂ) := by
    rw [hsym (affineLift h s a c) a, affineLift_pair_anchor h hs hc, conj_ofReal]
  simp only [map_sub, LinearMap.sub_apply, affineLift_pair_anchor h hs hb, e, ha,
    sub_self, sub_zero, sub_im, ofReal_im]
  exact affineLift_im_eq_zero_iff h hsym hs hb hc

theorem span_rebase_triple {a b c b' c' : V} {k l : ℂ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hb : b' = k • b-a) (hc : c' = l • c-a) :
    Submodule.span ℂ ({a,b',c'} : Set V) = Submodule.span ℂ ({a,b,c} : Set V) := by
  let P := Submodule.span ℂ ({a,b,c} : Set V)
  let R := Submodule.span ℂ ({a,b',c'} : Set V)
  have haP : a ∈ P := Submodule.subset_span (by simp)
  have hbP : b ∈ P := Submodule.subset_span (by simp)
  have hcP : c ∈ P := Submodule.subset_span (by simp)
  have haR : a ∈ R := Submodule.subset_span (by simp)
  have hbR : b' ∈ R := Submodule.subset_span (by simp)
  have hcR : c' ∈ R := Submodule.subset_span (by simp)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro w hw
    rcases (show w = a ∨ w = b' ∨ w = c' by simpa using hw) with rfl | rfl | rfl
    · exact haP
    · exact hb ▸ P.sub_mem (P.smul_mem k hbP) haP
    · exact hc ▸ P.sub_mem (P.smul_mem l hcP) haP
  · apply Submodule.span_le.mpr
    intro w hw
    have hb'' := R.smul_mem k⁻¹ (R.add_mem hbR haR)
    have hc'' := R.smul_mem l⁻¹ (R.add_mem hcR haR)
    rw [hb, sub_add_cancel, smul_smul, inv_mul_cancel₀ hk, one_smul] at hb''
    rw [hc, sub_add_cancel, smul_smul, inv_mul_cancel₀ hl, one_smul] at hc''
    rcases (show w = a ∨ w = b ∨ w = c by simpa using hw) with rfl | rfl | rfl
    · exact haR
    · exact hb''
    · exact hc''

theorem span_affineDisplacements (h : FirstSlotForm V) {s : ℝ} (hs : s ≠ 0)
    {a b c : V} (hb : h b a ≠ 0) (hc : h c a ≠ 0) :
    Submodule.span ℂ ({a,affineLift h s a b-a,affineLift h s a c-a} : Set V) =
      Submodule.span ℂ ({a,b,c} : Set V) :=
  span_rebase_triple (inv_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hs) hb))
    (inv_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hs) hc)) rfl rfl

private theorem span_three_phase {a b c : V} {k l : ℂ} (hk : k ≠ 0) (hl : l ≠ 0) :
    Submodule.span ℂ ({a,k • b,l • c} : Set V) = Submodule.span ℂ ({a,b,c} : Set V) := by
  calc
    _ = Submodule.span ℂ ({a,k • b-a,l • c-a} : Set V) :=
      (span_rebase_triple one_ne_zero one_ne_zero (by simp) (by simp)).symm
    _ = _ := span_rebase_triple hk hl rfl rfl

theorem span_eq_top_on_triple {x y z : V}
    (hspan : Submodule.span ℂ ({x,y,z} : Set V) = ⊤)
    {a b c : V} (ha : a ∈ ({x,y,z} : Set V)) (hb : b ∈ ({x,y,z} : Set V))
    (hc : c ∈ ({x,y,z} : Set V)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Submodule.span ℂ ({a,b,c} : Set V) = ⊤ := by
  suffices he : ({a,b,c} : Set V) = {x,y,z} by rw [he,hspan]
  rcases (show a = x ∨ a = y ∨ a = z by simpa using ha) with ea | ea | ea <;>
    rcases (show b = x ∨ b = y ∨ b = z by simpa using hb) with eb | eb | eb <;>
    rcases (show c = x ∨ c = y ∨ c = z by simpa using hc) with ec | ec | ec <;>
    simp only [ea,eb,ec] at hab hac hbc ⊢ <;>
    first | contradiction | (ext u; simp [or_comm,or_left_comm,or_assoc])

theorem inComplexLine_iff_span_ne_top [FiniteDimensional ℂ V]
    (hDim : Module.finrank ℂ V = 3) {S : Set V} (hS : ∃ v ∈ S, v ≠ 0) :
    InComplexLine S ↔ Submodule.span ℂ S ≠ ⊤ := by
  constructor
  · rintro ⟨P,hP,hSP⟩ htop
    have h := Submodule.span_le.mpr hSP
    rw [htop,top_le_iff] at h
    rw [h,finrank_top,hDim] at hP
    omega
  · intro hn
    let P := Submodule.span ℂ S
    have hp : Module.finrank ℂ P < 3 := by
      rw [← hDim]
      exact Submodule.finrank_lt hn
    have hp0 : 0 < Module.finrank ℂ P := by
      obtain ⟨v,hv,hv0⟩ := hS
      have h := finrank_span_singleton (K := ℂ) hv0
      have e : Submodule.span ℂ ({v} : Set V) ≤ P :=
        (Submodule.span_singleton_le_iff_mem v P).mpr (Submodule.subset_span hv)
      have hle := Submodule.finrank_mono e
      omega
    by_cases hp2 : Module.finrank ℂ P = 2
    · exact ⟨P,hp2,Submodule.subset_span⟩
    have hp1 : Module.finrank ℂ P = 1 := by omega
    obtain ⟨u,hu⟩ := P.exists_of_finrank_lt (show Module.finrank ℂ P < Module.finrank ℂ V by omega)
    have hne : u ≠ 0 := by
      intro he
      exact hu 1 one_ne_zero (by simp [he])
    let U := Submodule.span ℂ ({u} : Set V)
    have hd : Disjoint P U := by
      rw [Submodule.disjoint_def]
      intro v hvP hvU
      obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hvU
      by_cases hk : k = 0
      · simp [hk]
      · exact (hu k hk hvP).elim
    refine ⟨P ⊔ U, ?_, Submodule.subset_span.trans (show P ≤ P ⊔ U from le_sup_left)⟩
    have e := Submodule.finrank_sup_add_finrank_inf_eq P U
    rw [hd.eq_bot,finrank_bot,add_zero,hp1,show Module.finrank ℂ U = 1 from finrank_span_singleton (K := ℂ) hne] at e
    exact e

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem range_vec3 (a b c : V) : range (![a,b,c] : Fin 3 → V) = {a,b,c} := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro hv
    rcases (show v = a ∨ v = b ∨ v = c by simpa using hv) with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem linearIndependent_of_span_triple_top (hDim : Module.finrank ℂ V = 3) {a b c : V}
    (hspan : Submodule.span ℂ ({a,b,c} : Set V) = ⊤) :
    LinearIndependent ℂ (![a,b,c] : Fin 3 → V) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [range_vec3]
  change Fintype.card (Fin 3) = Module.finrank ℂ (Submodule.span ℂ ({a,b,c} : Set V))
  rw [hspan,finrank_top,hDim,Fintype.card_fin]

theorem distinct_of_span_triple_top (hDim : Module.finrank ℂ V = 3) {a b c : V}
    (hspan : Submodule.span ℂ ({a,b,c} : Set V) = ⊤) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let f : Fin 3 → V := ![a,b,c]
  have hi : Function.Injective f := (linearIndependent_of_span_triple_top hDim hspan).injective
  exact ⟨fun e => (by decide : (0 : Fin 3) ≠ 1) (hi e),
    fun e => (by decide : (0 : Fin 3) ≠ 2) (hi e),
    fun e => (by decide : (1 : Fin 3) ≠ 2) (hi e)⟩

private theorem real_on_span (h : FirstSlotForm V) {G : Set V}
    (hg : ∀ u ∈ G, ∀ v ∈ G, (h u v).im = 0)
    {a b : V} (ha : a ∈ Submodule.span ℝ G) (hb : b ∈ Submodule.span ℝ G) :
    (h a b).im = 0 := by
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy => exact hg x hx y hy
  | zero_left y hy => simp
  | zero_right x hx => simp
  | add_left x y z hx hy hz h₁ h₂ => simp only [map_add,LinearMap.add_apply,add_im,h₁,h₂,add_zero]
  | add_right x y z hx hy hz h₁ h₂ => simp only [map_add,add_im,h₁,h₂,add_zero]
  | smul_left r x y hx hy hxy =>
    change (h ((r : ℂ) • x) y).im = 0
    rw [firstSlot_smul,im_ofReal_mul,hxy,mul_zero]
  | smul_right r x y hx hy hxy =>
    change (h x ((r : ℂ) • y)).im = 0
    rw [secondSlot_smul,conj_ofReal,im_ofReal_mul,hxy,mul_zero]

private theorem gram_real_of_anchor (h : FirstSlotForm V)
    (hsym : ∀ u v, h v u = conj (h u v)) {s : ℝ} {a b c : V}
    (hdiag : ∀ u, (h u u).im = 0)
    (hb : h b a = (s : ℂ)) (hc : h c a = (s : ℂ))
    (hbc : (h b c).im = 0) :
    ∀ u ∈ ({a,b,c} : Set V), ∀ v ∈ ({a,b,c} : Set V), (h u v).im = 0 := by
  have hab : h a b = (s : ℂ) := by rw [hsym b a,hb,conj_ofReal]
  have hac : h a c = (s : ℂ) := by rw [hsym c a,hc,conj_ofReal]
  have hcb : (h c b).im = 0 := by rw [hsym b c,conj_im,hbc,neg_zero]
  intro u hu v hv
  have hu' : u = a ∨ u = b ∨ u = c := by simpa using hu
  have hv' : v = a ∨ v = b ∨ v = c := by simpa using hv
  rcases hu' with eu | eu | eu <;> rcases hv' with ev | ev | ev <;>
    rw [eu,ev] <;> first | exact hdiag _ | exact hbc | exact hcb |
      simp only [hb,hc,hab,hac,ofReal_im]

theorem realPlane_of_gramCycle_real (h : FirstSlotForm V)
    (hsym : ∀ u v, h v u = conj (h u v))
    (hDim : Module.finrank ℂ V = 3) {s : ℝ} (hs : s^2 = 1)
    {a b c : V} (hb : h b a ≠ 0) (hc : h c a ≠ 0)
    (hspan : Submodule.span ℂ ({a,b,c} : Set V) = ⊤)
    (hcycle : (gramCycle h a b c).im = 0) :
    InTotallyRealPlane h ({a,b,c} : Set V) := by
  let B := affineLift h s a b
  let C := affineLift h s a c
  have hsn : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by intro he; simp [he] at hs)
  let k := ((s : ℂ) * h b a)⁻¹
  let l := ((s : ℂ) * h c a)⁻¹
  have hk : k ≠ 0 := inv_ne_zero (mul_ne_zero hsn hb)
  have hl : l ≠ 0 := inv_ne_zero (mul_ne_zero hsn hc)
  let G := ({a,B,C} : Set V)
  let W := Submodule.span ℝ G
  have hspan' : Submodule.span ℂ G = ⊤ := (span_three_phase hk hl).trans hspan
  have hdim : Module.finrank ℝ W = 3 := by
    have hi := (linearIndependent_of_span_triple_top hDim hspan').restrict_scalars' ℝ
    have e := finrank_span_eq_card hi
    rw [range_vec3 a B C,Fintype.card_fin] at e
    exact e
  have hW : Submodule.span ℂ (W : Set V) = ⊤ := by
    have he : G ⊆ W := Submodule.subset_span
    rw [← top_le_iff,← hspan']
    exact Submodule.span_mono he
  have hdiag (u : V) : (h u u).im = 0 := by
    have e := congrArg Complex.im (hsym u u)
    rw [conj_im] at e
    linarith
  have hG : ∀ u ∈ G, ∀ v ∈ G, (h u v).im = 0 :=
    gram_real_of_anchor h hsym hdiag (affineLift_pair_anchor h hs hb)
      (affineLift_pair_anchor h hs hc) ((affineLift_im_eq_zero_iff h hsym hs hb hc).mpr hcycle)
  refine ⟨W,hdim,hW,(fun _ hu _ hv => real_on_span h hG hu hv),?_⟩
  intro u hu
  rcases (show u = a ∨ u = b ∨ u = c by simpa using hu) with rfl | rfl | rfl
  · exact ⟨1,one_ne_zero,by rw [one_smul]; exact Submodule.subset_span (by simp [G])⟩
  · exact ⟨k,hk,Submodule.subset_span (show B ∈ G by simp [G])⟩
  · exact ⟨l,hl,Submodule.subset_span (show C ∈ G by simp [G])⟩

end KKM.ComplexHullBoundary

namespace KKM.ComplexHyperbolic

open ComplexHullBoundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (Point E) := metricSpace

theorem form_hermitian (u v : Lift E) : form v u = conj (form u v) := pair_conj u v

theorem lift_ne_zero (A : NegativeUnit E) : A.1 ≠ 0 := by
  intro e
  have ha := A.2
  rw [e,pair_zero_left] at ha
  norm_num at ha

noncomputable def alignedLift (A : NegativeUnit E) (p : Point E) : Lift E :=
  A.1 + chartValue A p

theorem alignedLift_eq (A : NegativeUnit E) (p : Point E) :
    alignedLift A p = affineLift form (-1) A.1 (unitRep p).1 := by
  have e := chartRep_eq_add_value A (unitRep p)
  rw [point_unitRep] at e
  rw [alignedLift,← e]
  simp only [chartRep,chartScale,affineLift,ofReal_neg,ofReal_one,neg_one_mul,form_apply]

private theorem alignedLift_anchor (A : NegativeUnit E) (p : Point E) :
    pair (alignedLift A p) A.1 = -1 := by
  rw [alignedLift,pair_add_left,A.2,chartValue_horizontal,add_zero]

/-- An adverse real phase would put a point of the minimizing chord
on the orthogonal hyperplane of a negative lift. -/
theorem alignedLift_pair_neg (A : NegativeUnit E) (p q : Point E)
    (hi : (pair (alignedLift A p) (alignedLift A q)).im = 0) :
    (pair (alignedLift A p) (alignedLift A q)).re < 0 := by
  have hu : RepresentsIn univ (alignedLift A p) := representsIn_affine A (mem_univ _)
  have hv : RepresentsIn univ (alignedLift A q) := representsIn_affine A (mem_univ _)
  let d := (pair (alignedLift A p) (alignedLift A q)).re
  have eq : pair (alignedLift A p) (alignedLift A q) = (d : ℂ) := by
    apply Complex.ext <;> simp [d,hi]
  have hd : d ≠ 0 := by
    obtain ⟨X,k,hk,eX,_⟩ := hu
    obtain ⟨Y,l,hl,eY,_⟩ := hv
    intro hz
    rw [hz,ofReal_zero,eX,eY,pair_smul_left,pair_smul_right] at eq
    exact (mul_ne_zero hk (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hl)
      (pair_ne_zero Y X))) eq
  apply lt_of_not_ge
  intro h
  have hpos : 0 < d := lt_of_le_of_ne h hd.symm
  have hQ : ChordConvex (univ : Set (Point E)) := by
    unfold ChordConvex
    intros
    exact mem_univ _
  obtain ⟨Z,k,hk,hZ,_⟩ := phaseMix_mem univ hQ hu hv hpos (zero_lt_one : (0 : ℝ) < 1)
  have hz : pair (phaseMix (alignedLift A p) (alignedLift A q) d 1) A.1 = 0 := by
    rw [phaseMix,eq,ofReal_one,one_mul,pair_add_left,pair_smul_left,pair_smul_left,
      alignedLift_anchor,alignedLift_anchor]
    ring
  rw [hZ,pair_smul_left] at hz
  exact (mul_ne_zero hk (pair_ne_zero A Z)) hz

private theorem aligned_pair_real_iff (A : NegativeUnit E) (p q : Point E) :
    (pair (alignedLift A p) (alignedLift A q)).im = 0 ↔
      (gramCycle form A.1 (unitRep p).1 (unitRep q).1).im = 0 := by
  rw [alignedLift_eq,alignedLift_eq]
  exact affineLift_im_eq_zero_iff (V := Lift E) form form_hermitian (s := -1) (by norm_num)
    (a := A.1) (b := (unitRep p).1) (c := (unitRep q).1)
    (pair_ne_zero A (unitRep p)) (pair_ne_zero A (unitRep q))

private theorem chart_displacement (A : NegativeUnit E) (p : Point E) :
    chartValue A p = affineLift form (-1) A.1 (unitRep p).1 - A.1 := by
  rw [← alignedLift_eq A p,alignedLift,add_sub_cancel_left]

theorem chart_pair_real_iff (A : NegativeUnit E) (p q : Point E) :
    (pair (chartValue A p) (chartValue A q)).im = 0 ↔
      (gramCycle form A.1 (unitRep p).1 (unitRep q).1).im = 0 := by
  rw [chart_displacement,chart_displacement]
  exact affineDisplacement_im_eq_zero_iff (V := Lift E) form form_hermitian
    (s := -1) (by norm_num) (a := A.1) (b := (unitRep p).1) (c := (unitRep q).1)
    (by simpa only [ofReal_neg,ofReal_one,form_apply] using A.2)
    (pair_ne_zero A (unitRep p)) (pair_ne_zero A (unitRep q))

theorem chart_span_eq (A : NegativeUnit E) (p q : Point E) :
    Submodule.span ℂ ({A.1,chartValue A p,chartValue A q} : Set (Lift E)) =
      Submodule.span ℂ ({A.1,(unitRep p).1,(unitRep q).1} : Set (Lift E)) := by
  rw [chart_displacement,chart_displacement]
  exact span_affineDisplacements (V := Lift E) form (s := -1) (by norm_num)
    (a := A.1) (b := (unitRep p).1) (c := (unitRep q).1)
    (pair_ne_zero A (unitRep p)) (pair_ne_zero A (unitRep q))

/-- Construct the two affine lifts at the first ray with the signed
real Gram matrix required by the real-triangle theorem. -/
theorem aligned_real_lifts_of_gramCycle_real (x y z : Point E)
    (hcycle : (gramCycle form (unitRep x).1 (unitRep y).1 (unitRep z).1).im = 0) :
    let A := unitRep x
    ∃ (B C : Lift E), RepresentsIn {y} B ∧ RepresentsIn {z} C ∧
      (∀ u ∈ ({A.1,B,C} : Set (Lift E)), -pair u A.1 = 1) ∧
      ∀ u ∈ ({A.1,B,C} : Set (Lift E)), ∀ v ∈ ({A.1,B,C} : Set (Lift E)),
        (pair u v).im = 0 ∧ (pair u v).re < 0 := by
  intro A
  let B := alignedLift A y
  let C := alignedLift A z
  let f := alignedLift A
  have hAx : f x = A.1 := by
    change A.1+chartValue A x = A.1
    rw [← (show point A = x from point_unitRep x),chartValue_self,add_zero]
  have hB : pair B A.1 = -1 := alignedLift_anchor A y
  have hC : pair C A.1 = -1 := alignedLift_anchor A z
  have hi : (pair B C).im = 0 := (aligned_pair_real_iff A y z).mpr hcycle
  have hg : ∀ u ∈ ({A.1,B,C} : Set (Lift E)), ∀ v ∈ ({A.1,B,C} : Set (Lift E)), (form u v).im = 0 :=
    gram_real_of_anchor form form_hermitian (s := -1) (a := A.1) (b := B) (c := C)
      (fun u => by change (pair u u).im = 0; rw [pair_self,ofReal_im])
      (by simpa only [ofReal_neg,ofReal_one,form_apply] using hB)
      (by simpa only [ofReal_neg,ofReal_one,form_apply] using hC) hi
  have hG : f '' ({x,y,z} : Set (Point E)) = {A.1,B,C} := by
    rw [image_insert_eq,image_insert_eq,image_singleton,hAx]
  refine ⟨B,C,representsIn_affine A (by simp),representsIn_affine A (by simp),?_,?_⟩
  · intro u hu
    rw [← hG] at hu
    obtain ⟨p,_,rfl⟩ := hu
    change -pair (alignedLift A p) A.1 = 1
    rw [alignedLift_anchor,neg_neg]
  · intro u hu v hv
    have hm : (pair u v).im = 0 := hg u hu v hv
    rw [← hG] at hu hv
    obtain ⟨p,_,rfl⟩ := hu
    obtain ⟨q,_,rfl⟩ := hv
    exact ⟨hm,alignedLift_pair_neg A p q hm⟩

open Classical in
private theorem closed_and_fans_of_gramCycle_real [FiniteDimensional ℂ E] (x y z : Point E)
    (hcycle : (gramCycle form (unitRep x).1 (unitRep y).1 (unitRep z).1).im = 0) :
    IsClosed (ordinaryGeodesicHull {x,y,z}) ∧
      ordinaryGeodesicHull {x,y,z} = fans chordFraction {x,y,z} := by
  let A := unitRep x
  obtain ⟨B,C,hB,hC,hd,hG⟩ := aligned_real_lifts_of_gramCycle_real x y z hcycle
  let f := fun u : Lift E => if hu : (pair u u).re < 0 then point (normalizeNegative u hu) else point A
  have rep (u : Lift E) (p : Point E) (hu : RepresentsIn {p} u) (hn : (pair u u).re < 0) :
      f u = p := by
    obtain ⟨U,l,_,he,hp⟩ := hu
    have hpoint : point U = p := hp
    rw [← hpoint]
    change (if hu : (pair u u).re < 0 then point (normalizeNegative u hu) else point A) = point U
    rw [dif_pos hn,← Subtype.val_inj]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨((Real.sqrt (-(pair u u).re) : ℂ)⁻¹)*l,?_⟩
    rw [← smul_smul,← he,normalizeNegative_val]
  have fA := rep A.1 x (representsIn_unit A (by simp [A])) (hG A.1 (by simp [A]) A.1 (by simp [A])).2
  have fB := rep B y hB (hG B (by simp) B (by simp)).2
  have fC := rep C z hC (hG C (by simp) C (by simp)).2
  have hc := (real_lift_hull_isCompact_with_fans A A.1 B C hd hG).2
  change IsCompact (ordinaryGeodesicHull {f A.1,f B,f C}) ∧
    ordinaryGeodesicHull {f A.1,f B,f C} = fans chordFraction {f A.1,f B,f C} at hc
  rw [fA,fB,fC] at hc
  exact ⟨hc.1.isClosed,hc.2⟩

/-- A complex two-plane meeting the negative cone has a signed
orthonormal frame based at any one of its negative rays. -/
private theorem line_direction [FiniteDimensional ℂ E]
    (P : Submodule ℂ (Lift E)) (hdim : Module.finrank ℂ P = 2)
    (A : NegativeUnit E) (ha : A.1 ∈ P) :
    ∃ B : Lift E, pair B B = 1 ∧ pair B A.1 = 0 ∧
      ∀ v ∈ P, pair v A.1 = 0 → v ∈ Submodule.span ℂ ({B} : Set (Lift E)) := by
  let D : P →ₗ[ℂ] ℂ := (form.flip A.1).comp P.subtype
  have hD (v : P) : D v = pair v.1 A.1 := rfl
  have hsur : Function.Surjective D := by
    intro k
    refine ⟨(-k) • (⟨A.1,ha⟩ : P),?_⟩
    rw [map_smul,hD]
    change (-k)*pair A.1 A.1 = k
    rw [A.2]
    ring
  have hker := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,Module.finrank_self,hdim] at hker
  have hk : Module.finrank ℂ (LinearMap.ker D) = 1 := by omega
  obtain ⟨U,hU,hU0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker D ≠ ⊥ from by
      intro he; rw [he,finrank_bot] at hk; omega)
  have hu : pair U.1 A.1 = 0 := hU
  have hUn : (U : Lift E) ≠ 0 := fun e => hU0 (Subtype.ext e)
  have hpos := horizontal_pos (x := A.1) (v := U.1)
    (by rw [A.2,neg_re,one_re]; norm_num) hu hUn
  let r := Real.sqrt (pair U.1 U.1).re
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  let b : P := ((r : ℂ)⁻¹) • U
  let B : Lift E := b.1
  have hB : B = ((r : ℂ)⁻¹) • U.1 := rfl
  have hn : b ≠ 0 := smul_ne_zero (inv_ne_zero hrC) hU0
  have hbker : b ∈ LinearMap.ker D := (LinearMap.ker D).smul_mem _ hU
  have hspan : Submodule.span ℂ ({b} : Set P) = LinearMap.ker D :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem b (LinearMap.ker D)).mpr hbker)
      (by rw [hk,finrank_span_singleton (K := ℂ) hn])
  refine ⟨B,?_,hbker,?_⟩
  · have e : pair U.1 U.1 = (r^2 : ℝ) := by
      apply Complex.ext
      · rw [ofReal_re]; exact (Real.sq_sqrt hpos.le).symm
      · rw [pair_self,ofReal_im,ofReal_im]
    rw [hB,pair_smul_left,pair_smul_right,map_inv₀,conj_ofReal,e,ofReal_pow]
    field_simp [hrC]
    ring
  · intro v hv he
    have hvk : (⟨v,hv⟩ : P) ∈ LinearMap.ker D := he
    rw [← hspan] at hvk
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hvk
    exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩

private theorem closed_and_fans_of_complex_line [FiniteDimensional ℂ E] (x y z : Point E)
    (hline : InComplexLine ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E))) :
    IsClosed (ordinaryGeodesicHull {x,y,z}) ∧
      ordinaryGeodesicHull {x,y,z} = fans chordFraction {x,y,z} := by
  obtain ⟨P,hP,hgen⟩ := hline
  let A := unitRep x
  have ha : A.1 ∈ P := hgen (by simp [A])
  obtain ⟨B,hB,ho,hspan⟩ := line_direction P hP A ha
  have hfit : ∀ p ∈ ({x,y,z} : Set (Point E)),
      chartValue A p ∈ Submodule.span ℂ ({B} : Set (Lift E)) := by
    intro p hp
    have hPp : (unitRep p).1 ∈ P := hgen (by
      rcases (show p = x ∨ p = y ∨ p = z from by simpa using hp) with rfl | rfl | rfl <;> simp)
    apply hspan _ _ (chartValue_horizontal A p)
    have e := chartRep_eq_add_value A (unitRep p)
    rw [point_unitRep] at e
    have h := P.sub_mem (P.smul_mem (chartScale A.1 (unitRep p).1)⁻¹ hPp) ha
    change chartRep A.1 (unitRep p).1-A.1 ∈ P at h
    rwa [e,add_sub_cancel_left] at h
  have h := complex_line_hull_isCompact_with_fans A B hB ho x y z hfit
  exact ⟨h.1.isClosed,h.2⟩

set_option maxHeartbeats 800000 in
/-- The nonreal Gram and complex spanning conditions persist at every ordering. -/
theorem fan_data_of_gramCycle [FiniteDimensional ℂ E] (x y z : Point E)
    (hspan : Submodule.span ℂ ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) = ⊤)
    (hn : (gramCycle form (unitRep x).1 (unitRep y).1 (unitRep z).1).im ≠ 0)
    (u : Point E) (hu : u ∈ ({x,y,z} : Set (Point E)))
    (v : Point E) (hv : v ∈ ({x,y,z} : Set (Point E)))
    (w : Point E) (hw : w ∈ ({x,y,z} : Set (Point E)))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (pair (chartValue (unitRep u) v) (chartValue (unitRep u) w)).im ≠ 0 ∧
      Submodule.span ℂ ({(unitRep u).1,chartValue (unitRep u) v,chartValue (unitRep u) w} :
        Set (Lift E)) = ⊤ := by
  let a := (unitRep x).1
  let b := (unitRep y).1
  let c := (unitRep z).1
  let A : NegativeUnit E := unitRep u
  have rayInject : Function.Injective (fun p : Point E => (unitRep p).1) := by
    intro p q e
    have h := congrArg point (Subtype.ext e : unitRep p = unitRep q)
    simpa only [point_unitRep] using h
  have gen (p : Point E) (hp : p ∈ ({x,y,z} : Set (Point E))) :
      (unitRep p).1 ∈ ({a,b,c} : Set (Lift E)) := by
    rcases (show p = x ∨ p = y ∨ p = z by simpa using hp) with rfl | rfl | rfl <;>
      simp [a,b,c]
  have hu₀ := gen u hu
  have hv₀ := gen v hv
  have hw₀ := gen w hw
  have e₁ := rayInject.ne huv
  have e₂ := rayInject.ne huw
  have e₃ := rayInject.ne hvw
  have hn₀ := gramCycle_im_ne_zero_on_triple (V := Lift E) form form_hermitian
    (x := a) (y := b) (z := c) hn hu₀ hv₀ hw₀ e₁ e₂ e₃
  have hs := span_eq_top_on_triple (V := Lift E) (x := a) (y := b) (z := c)
    hspan hu₀ hv₀ hw₀ e₁ e₂ e₃
  change (pair (chartValue A v) (chartValue A w)).im ≠ 0 ∧
    Submodule.span ℂ ({A.1,chartValue A v,chartValue A w} : Set (Lift E)) = ⊤
  exact ⟨fun e => hn₀ ((chart_pair_real_iff A v w).mp e),(chart_span_eq A v w).trans hs⟩

set_option maxHeartbeats 800000 in
/-- Each exceptional planar hull is already the union of the generator fans. -/
theorem closed_and_fans_of_planar [FiniteDimensional ℂ E] (x y z : Point E)
    (hplane : InComplexLine ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) ∨
      InTotallyRealPlane form ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E))) :
    IsClosed (ordinaryGeodesicHull {x,y,z}) ∧
      ordinaryGeodesicHull {x,y,z} = fans chordFraction {x,y,z} := by
  rcases hplane with hl | hr
  · exact closed_and_fans_of_complex_line x y z hl
  · exact closed_and_fans_of_gramCycle_real x y z
      (gramCycle_im_eq_zero_of_real_plane (V := Lift E) form
        (a := (unitRep x).1) (b := (unitRep y).1) (c := (unitRep z).1) hr)

set_option maxHeartbeats 1700000 in
/-- The global CH² classification for arbitrary triples. -/
theorem three_point_hull_isClosed_iff [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) (x y z : Point E) :
    IsClosed (ordinaryGeodesicHull {x,y,z}) ↔
      InComplexLine ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) ∨
      InTotallyRealPlane form ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) := by
  let a := (unitRep x).1
  let b := (unitRep y).1
  let c := (unitRep z).1
  have hd : Module.finrank ℂ (Lift E) = 3 := by
    rw [Module.finrank_prod,Module.finrank_self,hDim]
  constructor
  · intro hclosed
    by_cases hl : InComplexLine ({a,b,c} : Set (Lift E))
    · exact Or.inl hl
    have hspan : Submodule.span ℂ ({a,b,c} : Set (Lift E)) = ⊤ := by
      by_contra h
      exact hl ((inComplexLine_iff_span_ne_top hd ⟨a,by simp,lift_ne_zero (unitRep x)⟩).mpr h)
    have hcycle : (gramCycle form a b c).im = 0 := by
      by_contra hn
      obtain ⟨hab,hac,hbc⟩ := distinct_of_span_triple_top hd hspan
      have hxy : x ≠ y := fun e => hab (congrArg (fun p => (unitRep p).1) e)
      have hxz : x ≠ z := fun e => hac (congrArg (fun p => (unitRep p).1) e)
      have hyz : y ≠ z := fun e => hbc (congrArg (fun p => (unitRep p).1) e)
      refine nonclosed_three_point_hull hDim x y z hxy hxz hyz (fan_data_of_gramCycle x y z hspan hn) hclosed

    exact Or.inr (realPlane_of_gramCycle_real form form_hermitian hd (s := -1) (by norm_num)
      (pair_ne_zero (unitRep x) (unitRep y)) (pair_ne_zero (unitRep x) (unitRep z)) hspan hcycle)
  · exact fun h => (closed_and_fans_of_planar x y z h).1

/-- The closedness and compactness criteria agree for the global hull. -/
theorem three_point_hull_isCompact_iff [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 2) (x y z : Point E) :
    IsCompact (ordinaryGeodesicHull {x,y,z}) ↔
      InComplexLine ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) ∨
      InTotallyRealPlane form ({(unitRep x).1,(unitRep y).1,(unitRep z).1} : Set (Lift E)) := by
  rw [← three_point_hull_isClosed_iff hDim x y z]
  exact ⟨IsCompact.isClosed, fun h => h.closure_eq ▸ ordinaryHull_closure_isCompact (by simp)⟩

#print axioms aligned_real_lifts_of_gramCycle_real
#print axioms three_point_hull_isClosed_iff
#print axioms three_point_hull_isCompact_iff

end KKM.ComplexHyperbolic

namespace KKM.FubiniStudy

open ComplexHullBoundary HullStageDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : MetricSpace (ℙ ℂ E) := metricSpace

theorem form_hermitian (u v : E) : firstSlotForm v u = conj (firstSlotForm u v) :=
  (inner_conj_symm (𝕜 := ℂ) u v).symm

theorem short_inner_ne_zero {p q : ℙ ℂ E} (hpq : fsDist p q < Real.pi/2) :
    ⟪(unitRep p : E),(unitRep q : E)⟫_ℂ ≠ 0 :=
  (ray_mem_chartDomain_iff (unitRep p) (unitRep q)).mp (by simpa only [chartDomain,mem_setOf_eq,ray_unitRep])

noncomputable def alignedLift (A : UnitLift E) (p : ℙ ℂ E) : E :=
  (A : E) + affineValue A p

theorem alignedLift_eq (A : UnitLift E) (p : ℙ ℂ E) :
    alignedLift A p = affineLift firstSlotForm 1 (A : E) (unitRep p : E) := by
  have e : (A : E) + affineValue A p = affineRep (A : E) (unitRep p) := by
    unfold affineValue
    abel
  rw [alignedLift,e]
  simp only [affineRep,affineLift,ofReal_one,one_mul]
  rfl

private theorem alignedLift_anchor (A : UnitLift E) {p : ℙ ℂ E} (hp : p ∈ chartDomain A) :
    ⟪(A : E),alignedLift A p⟫_ℂ = 1 := by
  rw [alignedLift,inner_add_right,unit_inner_self,affineValue_horizontal A hp,add_zero]

/-- An adverse real phase would make the short edge meet the polar
hyperplane of the first vertex, contradicting the diameter bound. -/
theorem alignedLift_pair_pos (A : UnitLift E) {Q : Set (ℙ ℂ E)}
    (hQ : ShortConvex Q) (hchart : Q ⊆ chartDomain A)
    {p q : ℙ ℂ E} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : fsDist p q < Real.pi/2)
    (hi : (⟪alignedLift A q,alignedLift A p⟫_ℂ).im = 0) :
    0 < (⟪alignedLift A q,alignedLift A p⟫_ℂ).re := by
  let B := alignedLift A p
  let C := alignedLift A q
  obtain ⟨hB,hBr⟩ := affineRep_inRays A (hchart hp) (show p ∈ ({p} : Set (ℙ ℂ E)) by simp)
  obtain ⟨hC,hCr⟩ := affineRep_inRays A (hchart hq) (show q ∈ ({q} : Set (ℙ ℂ E)) by simp)
  have hBp : Projectivization.mk ℂ B hB = p := hBr
  have hCq : Projectivization.mk ℂ C hC = q := hCr
  by_cases he : p = q
  · change 0 < (⟪alignedLift A q,alignedLift A p⟫_ℂ).re
    rw [← he]
    exact re_inner_self_pos (𝕜 := ℂ) |>.mpr hB
  have hinner : ⟪B,C⟫_ℂ ≠ 0 := by
    have eB := alignedLift_eq A p
    have eC := alignedLift_eq A q
    change B = _ at eB
    change C = _ at eC
    rw [eB,eC,affineLift,affineLift,ofReal_one,one_mul,one_mul,inner_smul_left,inner_smul_right]
    exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (inv_ne_zero ((ray_mem_chartDomain_iff A
      (unitRep p)).mp ((ray_unitRep p).symm ▸ hchart hp)))) (mul_ne_zero
      (inv_ne_zero ((ray_mem_chartDomain_iff A (unitRep q)).mp ((ray_unitRep q).symm ▸ hchart hq)))
      (short_inner_ne_zero hpq))
  let d := (⟪C,B⟫_ℂ).re
  have eq : ⟪C,B⟫_ℂ = (d : ℂ) := by
    apply Complex.ext
    · simp [d]
    · exact hi
  have hc : star ⟪B,C⟫_ℂ = (d : ℂ) := (inner_conj_symm (𝕜 := ℂ) C B).trans eq
  have hn : d ≠ 0 := by
    intro h
    rw [h,ofReal_zero] at hc
    exact ((map_ne_zero (starRingEnd ℂ)).mpr hinner) hc
  apply lt_of_not_ge
  intro h
  have hneg : 0 < -d := neg_pos.mpr (lt_of_le_of_ne h hn)
  let W := ((-d : ℝ) : ℂ) • B + star ⟪B,C⟫_ℂ • C
  have hneq : Projectivization.mk ℂ B hB ≠ Projectivization.mk ℂ C hC := by
    rwa [hBp,hCq]
  have hmix : InRays Q W := raw_mix_inRays hQ hB hC (hBp.symm ▸ hp) (hCq.symm ▸ hq)
    hneq hinner hneg
  obtain ⟨hW,hw⟩ := hmix
  let Z := normalizeLift W hW
  have hZ : ray Z ∈ Q := by rw [show ray Z = Projectivization.mk ℂ W hW from normalizeLift_ray _ _]; exact hw
  have hz : ⟪(A : E), W⟫_ℂ = 0 := by
    change ⟪(A : E),((-d : ℝ) : ℂ) • alignedLift A p +
      star ⟪B,C⟫_ℂ • alignedLift A q⟫_ℂ = 0
    rw [hc,inner_add_right,inner_smul_right,inner_smul_right,alignedLift_anchor A (hchart hp),
      alignedLift_anchor A (hchart hq),mul_one,mul_one,ofReal_neg,neg_add_cancel]
  have hz' : ⟪(A : E),(Z : E)⟫_ℂ = 0 := by
    change ⟪(A : E),((‖W‖⁻¹ : ℝ) : ℂ) • W⟫_ℂ = 0
    rw [inner_smul_right,hz,mul_zero]
  exact ((ray_mem_chartDomain_iff A Z).mp (hchart hZ)) hz'

/-- Construct affine real lifts in a short-convex set of diameter
strictly below the cut distance. -/
theorem aligned_real_lifts_of_gramCycle_real (x y z : ℙ ℂ E) {Q : Set (ℙ ℂ E)}
    (hQ : ShortConvex Q) (hGQ : ({x,y,z} : Set (ℙ ℂ E)) ⊆ Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    (hcycle : (gramCycle firstSlotForm (unitRep x : E) (unitRep y : E) (unitRep z : E)).im = 0) :
    let A := unitRep x
    ∃ (B C : E), InRays {y} B ∧ InRays {z} C ∧
      (∀ u ∈ ({(A : E),B,C} : Set E), ⟪(A : E),u⟫_ℂ = 1) ∧
      ∀ u ∈ ({(A : E),B,C} : Set E), ∀ v ∈ ({(A : E),B,C} : Set E),
        (⟪v,u⟫_ℂ).im = 0 ∧ 0 < (⟪v,u⟫_ℂ).re := by
  intro A
  let B := alignedLift A y
  let C := alignedLift A z
  let f := alignedLift A
  have ax : ray A = x := ray_unitRep x
  have hx : x ∈ Q := hGQ (by simp)
  have hy : y ∈ Q := hGQ (by simp)
  have hz : z ∈ Q := hGQ (by simp)
  have hchart : Q ⊆ chartDomain A := by
    intro p hp
    change fsDist (ray A) p < Real.pi/2
    rw [ax]
    exact hshort x hx p hp
  have hAx : f x = (A : E) := by
    change (A : E)+affineValue A x = (A : E)
    rw [← ax,affineValue_self,add_zero]
  have hB : firstSlotForm B (A : E) = (1 : ℂ) := alignedLift_anchor A (hchart hy)
  have hC : firstSlotForm C (A : E) = (1 : ℂ) := alignedLift_anchor A (hchart hz)
  have hi : (firstSlotForm B C).im = 0 := by
    change (firstSlotForm (alignedLift A y) (alignedLift A z)).im = 0
    rw [alignedLift_eq,alignedLift_eq]
    exact (affineLift_im_eq_zero_iff firstSlotForm form_hermitian (s := 1) (by norm_num)
      (short_inner_ne_zero (hshort _ hx _ hy)) (short_inner_ne_zero (hshort _ hx _ hz))).mpr hcycle
  have hg : ∀ u ∈ ({(A : E),B,C} : Set E), ∀ v ∈ ({(A : E),B,C} : Set E),
      (firstSlotForm u v).im = 0 :=
    gram_real_of_anchor firstSlotForm form_hermitian (_root_.inner_self_im (𝕜 := ℂ))
      (by simpa only [ofReal_one] using hB) (by simpa only [ofReal_one] using hC) hi
  have hG : f '' ({x,y,z} : Set (ℙ ℂ E)) = {(A : E),B,C} := by
    rw [image_insert_eq,image_insert_eq,image_singleton,hAx]
  refine ⟨B,C,affineRep_inRays A (hchart hy) (by simp),affineRep_inRays A (hchart hz) (by simp),?_,?_⟩
  · intro u hu
    rw [← hG] at hu
    obtain ⟨p,hp,rfl⟩ := hu
    exact alignedLift_anchor A (hchart (hGQ hp))
  · intro u hu v hv
    have hm : (⟪v,u⟫_ℂ).im = 0 := hg u hu v hv
    rw [← hG] at hu hv
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨q,hq,rfl⟩ := hv
    exact ⟨hm,alignedLift_pair_pos A hQ hchart (hGQ hp) (hGQ hq)
      (hshort _ (hGQ hp) _ (hGQ hq)) hm⟩

open Classical in
private theorem closed_and_fans_of_gramCycle_real [FiniteDimensional ℂ E] (x y z : ℙ ℂ E)
    {Q : Set (ℙ ℂ E)} (hQ : ShortConvex Q) (hGQ : ({x,y,z} : Set (ℙ ℂ E)) ⊆ Q)
    (hshort : ∀ p ∈ Q, ∀ q ∈ Q, fsDist p q < Real.pi/2)
    (hcycle : (gramCycle firstSlotForm (unitRep x : E) (unitRep y : E) (unitRep z : E)).im = 0) :
    IsClosed (hull chordInterp {x,y,z}) ∧
      hull chordInterp {x,y,z} = fans chordInterp {x,y,z} := by
  let A := unitRep x
  obtain ⟨B,C,hB,hC,hd,hG⟩ := aligned_real_lifts_of_gramCycle_real x y z hQ hGQ hshort hcycle
  let f := fun u : E => if hu : u ≠ 0 then Projectivization.mk ℂ u hu else ray A
  have rep (u : E) (p : ℙ ℂ E) (hu : InRays {p} u) : f u = p := by
    obtain ⟨hn,hp⟩ := hu
    change (if hu : u ≠ 0 then Projectivization.mk ℂ u hu else ray A) = p
    rw [dif_pos hn]
    exact hp
  have fA := rep (A : E) x ((inRays_unit A).mpr (by simp [A]))
  have fB := rep B y hB
  have fC := rep C z hC
  have hc := (real_lift_hull_isCompact_with_fans A (A : E) B C hd hG).2
  change IsCompact (hull chordInterp {f (A : E),f B,f C}) ∧
    hull chordInterp {f (A : E),f B,f C} = fans chordInterp {f (A : E),f B,f C} at hc
  rw [fA,fB,fC] at hc
  exact ⟨hc.1.isClosed,hc.2⟩

set_option maxHeartbeats 800000 in
/-- The nonreal Gram and complex spanning conditions persist at every ordering. -/
theorem fan_data_of_gramCycle [FiniteDimensional ℂ E] (x y z : ℙ ℂ E)
    (hshort : ∀ p ∈ ({x,y,z} : Set (ℙ ℂ E)), ∀ q ∈ ({x,y,z} : Set (ℙ ℂ E)), fsDist p q < Real.pi/2)
    (hspan : Submodule.span ℂ ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) = ⊤)
    (hn : (gramCycle firstSlotForm (unitRep x : E) (unitRep y : E) (unitRep z : E)).im ≠ 0) :
    ∀ u ∈ ({x,y,z} : Set (ℙ ℂ E)), ∀ v ∈ ({x,y,z} : Set (ℙ ℂ E)),
      ∀ w ∈ ({x,y,z} : Set (ℙ ℂ E)), u ≠ v → u ≠ w → v ≠ w →
      let A := unitRep u
      (⟪affineValue A w,affineValue A v⟫_ℂ).im ≠ 0 ∧
      Submodule.span ℂ ({(A : E),affineValue A v,affineValue A w} : Set E) = ⊤ := by
  let a := (unitRep x : E)
  let b := (unitRep y : E)
  let c := (unitRep z : E)
  intro u hu v hv w hw huv huw hvw
  let A := unitRep u
  let B := unitRep v
  let C := unitRep w
  have rayInject : Function.Injective (fun p : ℙ ℂ E => (unitRep p : E)) := by
    intro p q e
    have h := congrArg ray (Subtype.ext e : unitRep p = unitRep q)
    simpa only [ray_unitRep] using h
  have gen (p : ℙ ℂ E) (hp : p ∈ ({x,y,z} : Set (ℙ ℂ E))) :
      (unitRep p : E) ∈ ({a,b,c} : Set E) := by
    rcases (show p = x ∨ p = y ∨ p = z by simpa using hp) with rfl | rfl | rfl <;>
      simp [a,b,c]
  have hu₀ := gen u hu
  have hv₀ := gen v hv
  have hw₀ := gen w hw
  have e₁ := rayInject.ne huv
  have e₂ := rayInject.ne huw
  have e₃ := rayInject.ne hvw
  have hn₀ := gramCycle_im_ne_zero_on_triple firstSlotForm form_hermitian hn hu₀ hv₀ hw₀ e₁ e₂ e₃
  have hvn := short_inner_ne_zero (hshort _ hu _ hv)
  have hwn := short_inner_ne_zero (hshort _ hu _ hw)
  have ev : affineValue A v = affineLift firstSlotForm 1 (A : E) B - (A : E) := by
    rw [← alignedLift_eq A v,alignedLift,add_sub_cancel_left]
  have ew : affineValue A w = affineLift firstSlotForm 1 (A : E) C - (A : E) := by
    rw [← alignedLift_eq A w,alignedLift,add_sub_cancel_left]
  change (⟪affineValue A w,affineValue A v⟫_ℂ).im ≠ 0 ∧
    Submodule.span ℂ ({(A : E),affineValue A v,affineValue A w} : Set E) = ⊤
  rw [ev,ew]
  refine ⟨fun e => hn₀ ((affineDisplacement_im_eq_zero_iff firstSlotForm form_hermitian
    (s := 1) (by norm_num) (by simpa only [ofReal_one] using unit_inner_self A)
    hvn hwn).mp e),?_⟩
  exact (span_affineDisplacements firstSlotForm (s := 1) (by norm_num)
    (a := A.1) (b := B.1) (c := C.1) hvn hwn).trans
      (span_eq_top_on_triple hspan hu₀ hv₀ hw₀ e₁ e₂ e₃)

set_option maxHeartbeats 800000 in
/-- Each exceptional planar hull is already the union of the generator fans. -/
theorem closed_and_fans_of_planar [FiniteDimensional ℂ E] (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r})
    (hplane : InComplexLine ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) ∨
      InTotallyRealPlane firstSlotForm ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E)) :
    IsClosed (hull chordInterp {x,y,z}) ∧
      hull chordInterp {x,y,z} = fans chordInterp {x,y,z} := by
  rcases hplane with ⟨P,hP,hmem⟩ | hre
  · have hgen (p : ℙ ℂ E) (hp : p ∈ ({x,y,z} : Set (ℙ ℂ E))) : (unitRep p : E) ∈ P :=
      hmem (by rcases (show p = x ∨ p = y ∨ p = z by simpa using hp) with rfl | rfl | rfl <;> simp)
    have h := complex_line_hull_isCompact_in_ambient_ball_with_fans P hP x y z (unitRep o) hr
      (by simpa only [ray_unitRep] using hball) (by simpa only [ray_unitRep] using hG) hgen
    exact ⟨h.1.isClosed,h.2⟩
  · have hshort (p) (hp : fsDist o p ≤ r) (q) (hq : fsDist o q ≤ r) :
        fsDist p q < Real.pi/2 := by
      have h := fsDist_triangle p o q
      rw [fsDist_comm p o] at h
      linarith
    exact closed_and_fans_of_gramCycle_real x y z hball hG hshort
      (gramCycle_im_eq_zero_of_real_plane firstSlotForm hre)

set_option maxHeartbeats 1700000 in
/-- The CP² classification in a strongly convex trapping ball of
radius less than π/4 in the Fubini–Study normalization. -/
theorem three_point_hull_isClosed_iff [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 3) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r}) :
    IsClosed (hull chordInterp {x,y,z}) ↔
      InComplexLine ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) ∨
      InTotallyRealPlane firstSlotForm ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) := by
  let a := (unitRep x : E)
  let b := (unitRep y : E)
  let c := (unitRep z : E)
  let Q := {p | fsDist o p ≤ r}
  have hshort (p) (hp : p ∈ Q) (q) (hq : q ∈ Q) : fsDist p q < Real.pi/2 := by
    have e := fsDist_triangle p o q
    rw [fsDist_comm p o] at e
    have hp' : fsDist o p ≤ r := hp
    have hq' : fsDist o q ≤ r := hq
    linarith
  have hx : x ∈ Q := hG (by simp)
  have hy : y ∈ Q := hG (by simp)
  have hz : z ∈ Q := hG (by simp)
  constructor
  · intro hclosed
    by_cases hl : InComplexLine ({a,b,c} : Set E)
    · exact Or.inl hl
    have hspan : Submodule.span ℂ ({a,b,c} : Set E) = ⊤ := by
      by_contra h
      exact hl ((inComplexLine_iff_span_ne_top hDim ⟨a,by simp,lift_ne_zero (unitRep x)⟩).mpr h)
    have hcycle : (gramCycle firstSlotForm a b c).im = 0 := by
      by_contra hn
      obtain ⟨hab,hac,hbc⟩ := distinct_of_span_triple_top hDim hspan
      have hxy : x ≠ y := fun e => hab (congrArg (fun p => (unitRep p : E)) e)
      have hxz : x ≠ z := fun e => hac (congrArg (fun p => (unitRep p : E)) e)
      have hyz : y ≠ z := fun e => hbc (congrArg (fun p => (unitRep p : E)) e)
      refine nonclosed_three_point_hull hDim x y z o (by linarith) hball hG hxy hxz hyz (fan_data_of_gramCycle x y z (fun p hp q hq => hshort p (hG hp) q (hG hq)) hspan hn) hclosed

    exact Or.inr (realPlane_of_gramCycle_real firstSlotForm form_hermitian hDim (s := 1) (by norm_num)
      (short_inner_ne_zero (hshort _ hx _ hy)) (short_inner_ne_zero (hshort _ hx _ hz)) hspan hcycle)
  · exact fun h => (closed_and_fans_of_planar x y z o hr hball hG h).1

/-- Compactness and closedness agree in the Fubini–Study projective model. -/
theorem three_point_hull_isCompact_iff [FiniteDimensional ℂ E]
    (hDim : Module.finrank ℂ E = 3) (x y z o : ℙ ℂ E) {r : ℝ}
    (hr : r < Real.pi/4) (hball : ShortConvex {p | fsDist o p ≤ r})
    (hG : ({x,y,z} : Set (ℙ ℂ E)) ⊆ {p | fsDist o p ≤ r}) :
    IsCompact (hull chordInterp {x,y,z}) ↔
      InComplexLine ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) ∨
      InTotallyRealPlane firstSlotForm ({(unitRep x : E),(unitRep y : E),(unitRep z : E)} : Set E) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [← three_point_hull_isClosed_iff hDim x y z o hr hball hG]
  exact ⟨IsCompact.isClosed, fun h => (projective_isCompact (E := E)).of_isClosed_subset h (subset_univ _)⟩

#print axioms aligned_real_lifts_of_gramCycle_real
#print axioms three_point_hull_isClosed_iff
#print axioms three_point_hull_isCompact_iff

end KKM.FubiniStudy
