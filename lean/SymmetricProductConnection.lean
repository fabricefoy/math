import SymmetricProductRealization
import Mathlib.Analysis.InnerProductSpace.Projection

/-! The coordinate Koszul step for a totally geodesic linear slice. -/
open Filter Set
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace KKM.SymmetricProductConnection

open GaussLemma
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

private theorem koszul (m : MetricConnection E) {x : E} (hx : x ∈ m.domain)
    (u v w : E) :
    m.g x (m.Γ x u v) w =
      (m.dg x u v w + m.dg x v u w - m.dg x w u v) / 2 := by
  rw [m.compatible x hx u v w,m.compatible x hx v u w,m.compatible x hx w u v,
    m.torsion_free x hx v u,m.torsion_free x hx w u,m.torsion_free x hx w v,
    m.symmetric x hx (m.Γ x u w) v]
  ring

private theorem tangent_derivative_zero (m : MetricConnection E)
    (hm : m.domain = univ) (W : Submodule ℝ E)
    (hc : ∀ x ∈ W, ∀ u ∈ W, ∀ n ∈ Wᗮ, m.g x u n = 0)
    {x u v n : E} (hx : x ∈ W) (hu : u ∈ W) (hv : v ∈ W) (hn : n ∈ Wᗮ) :
    m.dg x u v n = 0 := by
  have hp : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id 0).smul_const u)
  have hg : HasDerivAt (fun t : ℝ => m.g (x + t • u)) (m.dg x u) 0 := by
    have h0 : HasFDerivAt m.g (m.dg x) (x + (0:ℝ) • u) := by
      simpa using m.deriv x (by simp [hm])
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (f := fun t : ℝ => x + t • u)
      (l := m.g) 0 h0 hp
  have hd : HasDerivAt (fun t : ℝ => m.g (x + t • u) v n) (m.dg x u v n) 0 := by
    have h := (hg.clm_apply (hasDerivAt_const (0:ℝ) v)).clm_apply
      (hasDerivAt_const (0:ℝ) n)
    simpa only [Function.comp_apply,add_zero,ContinuousLinearMap.zero_apply,
      map_zero,smul_zero] using h
  have he : (fun t : ℝ => m.g (x + t • u) v n) = fun _ => 0 := by
    funext t
    exact hc _ (W.add_mem hx (W.smul_mem t hu)) v hv n hn
  rw [he] at hd
  exact hd.unique (hasDerivAt_const (0:ℝ) 0)

/-- A metric-orthogonal slice whose tangent metric has zero normal
derivative is preserved by the actual Levi-Civita symbols. The derivative
condition is explicit; it is not implied by metric restriction alone. -/
theorem connection_preserves_slice (m : MetricConnection E) (hm : m.domain = univ)
    (W : Submodule ℝ E)
    (hpos : ∀ x ∈ m.domain, ∀ v ≠ 0, 0 < m.g x v v)
    (hc : ∀ x ∈ W, ∀ u ∈ W, ∀ n ∈ Wᗮ, m.g x u n = 0)
    (hd : ∀ x ∈ W, ∀ n ∈ Wᗮ, ∀ u ∈ W, ∀ v ∈ W, m.dg x n u v = 0)
    {x u v : E} (hx : x ∈ W) (hu : u ∈ W) (hv : v ∈ W) :
    m.Γ x u v ∈ W := by
  have hz (n : E) (hn : n ∈ Wᗮ) : m.g x (m.Γ x u v) n = 0 := by
    rw [koszul m (by simp [hm]) u v n,
      tangent_derivative_zero m hm W hc hx hu hv hn,
      tangent_derivative_zero m hm W hc hx hv hu hn,hd x hx n hn u hu v hv]
    ring
  obtain ⟨y,hy,z,hz',he⟩ := W.exists_add_mem_mem_orthogonal (m.Γ x u v)
  have hzz : m.g x z z = 0 := by
    have hh := hz z hz'
    rw [he,map_add,ContinuousLinearMap.add_apply,hc x hx y hy z hz',zero_add] at hh
    exact hh
  have h0 : z = 0 := by
    by_contra hn
    have hh := hpos x (by simp [hm]) z hn
    rw [hzz] at hh
    exact (lt_irrefl _) hh
  rw [he,h0,add_zero]
  exact hy

#print axioms connection_preserves_slice
end KKM.SymmetricProductConnection
