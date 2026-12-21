import ChenTeoJunction

open Set Filter Metric
open scoped Topology
namespace ChenTeo.FivePair
abbrev Z := ChenTeo.Junction.Z

def pair (a b k l m : Z → ℝ) (z v w : Z) : ℝ :=
  a z * (v 0*w 0+v 1*w 1) + b z * (v 2*w 2+v 3*w 3) +
    k z * ChenTeo.Junction.angular₁ z v * ChenTeo.Junction.angular₁ z w +
    l z * ChenTeo.Junction.angular₂ z v * ChenTeo.Junction.angular₂ z w +
    m z * (ChenTeo.Junction.angular₁ z v * ChenTeo.Junction.angular₂ z w +
      ChenTeo.Junction.angular₂ z v * ChenTeo.Junction.angular₁ z w)

theorem symmetric (a b k l m : Z → ℝ) (z v w : Z) :
    pair a b k l m z v w = pair a b k l m z w v := by
  unfold pair
  ring

theorem add_left (a b k l m : Z → ℝ) (z u v w : Z) :
    pair a b k l m z (u+v) w = pair a b k l m z u w + pair a b k l m z v w := by
  unfold pair ChenTeo.Junction.angular₁ ChenTeo.Junction.angular₂
  simp only [Pi.add_apply]
  ring

theorem smul_left (a b k l m : Z → ℝ) (z v w : Z) (r : ℝ) :
    pair a b k l m z (r • v) w = r * pair a b k l m z v w := by
  unfold pair ChenTeo.Junction.angular₁ ChenTeo.Junction.angular₂
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem scale (a b k l m : Z → ℝ) (z v : Z) (r : ℝ) :
    pair a b k l m z (r • v) (r • v) = r^2 * pair a b k l m z v v := by
  unfold pair ChenTeo.Junction.angular₁ ChenTeo.Junction.angular₂
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 4000000 in
theorem positive_near (a b k l m : Z → ℝ)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hk : ContinuousAt k 0) (hl : ContinuousAt l 0) (hm : ContinuousAt m 0)
    (ha0 : 0 < a 0) (hb0 : 0 < b 0) :
    ∀ᶠ z in 𝓝 (0 : Z), ∀ v, v ≠ 0 → 0 < pair a b k l m z v v := by
  have hsph : ∀ᶠ z in 𝓝 (0 : Z), ∀ v ∈ sphere (0 : Z) 1, 0 < pair a b k l m z v v := by
    apply (isCompact_sphere (0 : Z) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv' : v ≠ 0 := by
      intro he
      simpa [he] using hv
    have hp : 0 < pair a b k l m 0 v v := by
      have h := ChenTeo.Junction.doublePair_origin_pos
        (fun _ => a 0) (fun _ => b 0) (fun _ _ _ => 0) ha0 hb0 v hv'
      simpa [pair, ChenTeo.Junction.doublePair, ChenTeo.Junction.angular₁,
        ChenTeo.Junction.angular₂] using h
    have hf : ContinuousAt (fun p : Z × Z => pair a b k l m p.1 p.2 p.2) (0,v) := by
      have h1 := ha.comp_of_eq (continuousAt_fst : ContinuousAt (fun p : Z × Z => p.1) (0,v)) rfl
      have h2 := hb.comp_of_eq (continuousAt_fst : ContinuousAt (fun p : Z × Z => p.1) (0,v)) rfl
      have h3 := hk.comp_of_eq (continuousAt_fst : ContinuousAt (fun p : Z × Z => p.1) (0,v)) rfl
      have h4 := hl.comp_of_eq (continuousAt_fst : ContinuousAt (fun p : Z × Z => p.1) (0,v)) rfl
      have h5 := hm.comp_of_eq (continuousAt_fst : ContinuousAt (fun p : Z × Z => p.1) (0,v)) rfl
      unfold pair ChenTeo.Junction.angular₁ ChenTeo.Junction.angular₂
      fun_prop
    exact hf.eventually (lt_mem_nhds hp)
  filter_upwards [hsph] with z hz v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hv' : ‖v‖⁻¹ • v ∈ sphere (0 : Z) 1 := by simp [norm_smul, hn]
  have hp := hz _ hv'
  rw [scale] at hp
  exact (mul_pos_iff.mp hp).resolve_right (by
    intro h
    exact (not_lt_of_ge (sq_nonneg _)) h.1) |>.2

#print axioms scale
#print axioms symmetric
#print axioms add_left
#print axioms smul_left
#print axioms positive_near
end ChenTeo.FivePair
