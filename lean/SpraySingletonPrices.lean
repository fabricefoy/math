import SprayEdgePrices

/-! Finite central donors and the prices that can still block selection
at a singleton upper fiber. -/

open scoped unitInterval Topology

namespace KKM.SpraySingletonPrices

open Filter Set
open SprayTreeCubic (Plane dot)
open SpraySiblingResponse (Recipe Valid root)

noncomputable section

/-- Send a finite central seed to a prescribed point along the join to a
generator edge. The same rule and the same leaf set are used. -/
theorem transport_center_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → Plane) (u e : E) (hP : ∀ k : ℝ, P (k • e)=k^2 • P e)
    (allows : (E × Plane) → (E × Plane) → Prop) (S : Set (E × Plane))
    {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hdr : d ≤ r)
    {T A : Recipe E Plane} (hT : Valid P allows S T) (hA : Valid P allows S A)
    (hJ : allows (root P T) (root P A))
    (ht : (root P T).1=u) (ha : (root P A).1=u+r • e) :
    ∃ U, Valid P allows S U ∧ (root P U).1=u+d • e ∧
      (root P U).2+d^2 • P e =
        (1-d/r) • (root P T).2+(d/r) • ((root P A).2+r^2 • P e) := by
  let t : I := ⟨d/r,div_nonneg hd hr.le,(div_le_one hr).mpr hdr⟩
  have h₀ : (root P T).1=u+(0:ℝ) • e := by simpa using ht
  obtain ⟨U,hU,hx,hz⟩ := SprayEdgePrices.append_edge P u e hP allows S
    hT hA hJ h₀ ha t
  have hpos : (1-d/r)*0+(d/r)*r=d := by simp [div_mul_cancel₀ _ hr.ne']
  dsimp [t] at hx hz
  rw [hpos] at hx hz
  refine ⟨U,hU,hx,?_⟩
  simpa using hz

/-- A central pair with a strict price margin yields a witness after
transport. The allowance is uniform over prices in a bounded interval. -/
theorem central_price_witness {ξ η X H p q μ M e K d : ℝ}
    (hμ : 0 ≤ μ) (hm : μ ≤ M) (hη : 0 ≤ η) (hp : 0 ≤ p)
    (he : 0 ≤ e) (hk : 0 ≤ K*d)
    (hX : X ≤ ξ+2*K*d+e) (hH : H ≤ η+2*K*d+e)
    (hmargin : ξ+M*η+2*K*d+e+M*(2*K*d+e)<q) :
    X+μ*(H-p)<q := by
  have ha := mul_le_mul_of_nonneg_left (show H-p ≤ η+(2*K*d+e) by linarith only [hH,hp]) hμ
  have hb := mul_le_mul_of_nonneg_right hm (show 0 ≤ η+(2*K*d+e) by linarith only [hη,he,hk])
  nlinarith only [ha,hb,hX,hmargin]

/-- The two orders of the same central donor give the two signs in the
common supporting cone. This includes zero scalar deficit. -/
theorem central_cone {D loss μ err : ℝ}
    (hl : 0 ≤ D+μ*loss/2+err) (hr : 0 ≤ -D+μ*loss/2+err) :
    |D| ≤ μ*loss/2+err := by
  apply abs_le.mpr
  constructor <;> linarith only [hl,hr]

/-- A bounded limiting blocked price supports both tilts of the same upper
lift, after the edge transport errors vanish. -/
theorem limiting_central_cone {F : Filter ℕ} [F.NeBot]
    {D μ : ℝ} {Dk μk err : ℕ → ℝ} {loss : ℝ}
    (hD : Tendsto Dk F (𝓝 D)) (hμ : Tendsto μk F (𝓝 μ))
    (he : Tendsto err F (𝓝 0))
    (hl : ∀ᶠ k in F, 0 ≤ Dk k+μk k*loss/2+err k)
    (hr : ∀ᶠ k in F, 0 ≤ -Dk k+μk k*loss/2+err k) :
    |D| ≤ μ*loss/2 := by
  have h := ((hμ.mul_const loss).div_const 2).add he
  have h' : Tendsto (fun k => μk k*loss/2+err k) F (𝓝 (μ*loss/2)) := by simpa using h
  apply le_of_tendsto_of_tendsto hD.abs h'
  filter_upwards [hl,hr] with k h1 h2
  exact central_cone h1 h2

/-- Transfer a central tilted support into a bound on its auxiliary
displacement. The coefficient is explicit in the normal inclination. -/
theorem auxiliary_cone {s b μ x η : ℝ}
    (hs : 0 < s) (hη : 0 ≤ η) (hcone : |s*x-b*η| ≤ μ*η/2) :
    |x| ≤ ((μ/2+|b|)/s)*η := by
  have hh : s*|x| ≤ μ*η/2+|b| * η := by
    have H := abs_add_le (s*x-b*η) (b*η)
    rw [sub_add_cancel,abs_mul,abs_of_pos hs] at H
    rw [abs_mul,abs_of_nonneg hη] at H
    linarith only [H,hcone]
  apply le_of_mul_le_mul_right _ hs
  have he := div_mul_cancel₀ (μ/2+|b|) hs.ne'
  nlinarith only [hh,congrArg (fun x : ℝ => x*η) he]

/-- A tilted fan witness gives a lower bound on the central price aperture.
Only the scalar loss and the auxiliary displacement of its root are used. -/
theorem fan_price_aperture {t η x b k s s₀ M : ℝ}
    (ht : 0 < t) (hη : 0 < η) (hs : s₀ ≤ s) (hAb : |b| ≤ k)
    (hfan : η ≤ t*|x|) (hM : M/2 < s₀/t-k) (hs₀ : 0 ≤ s₀) :
    M*η/2 < |s*x-b*η| := by
  have hs' : 0 ≤ s := hs₀.trans hs
  have H := abs_add_le (s*x-b*η) (b*η)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg hs'] at H
  rw [abs_mul,abs_of_pos hη] at H
  have ha := (div_le_iff₀ ht).mpr (by linarith only [hfan] : η ≤ |x| * t)
  have hb := mul_le_mul_of_nonneg_left ha hs₀
  have hc := mul_le_mul_of_nonneg_right hs (abs_nonneg x)
  have hK := mul_le_mul_of_nonneg_right hAb hη.le
  have hm := mul_lt_mul_of_pos_right hM hη
  have hb' : (s₀/t)*η ≤ s₀*|x| := by
    calc
      _ = s₀*(η/t) := by ring
      _ ≤ _ := hb
  have hm' : M*η/2 < (s₀/t)*η-k*η := by nlinarith only [hm]
  linarith only [H,hb',hc,hK,hm']

/-- A single strict donor margin covers the whole bounded price range.
The two orders of the central donor and upper seed have the same mean loss. -/
theorem finite_donor_witness {D loss M μ K d e p q X H : ℝ}
    (hμ : 0 ≤ μ) (hμM : μ ≤ M) (hloss : 0 ≤ loss) (hp : 0 ≤ p)
    (he : 0 ≤ e) (hk : 0 ≤ K*d)
    (hX : X ≤ -|D|+2*K*d+e) (hH : H ≤ loss/2+2*K*d+e)
    (hgap : M*loss/2+(1+M)*(2*K*d+e) < |D|+q) :
    X+μ*(H-p)<q :=
  central_price_witness hμ hμM (by positivity) hp he hk hX hH
    (by nlinarith only [hgap])

/-- A failed price at separation d gives an exact upper bound on the
central slice width after comparison with the near-upper reference. -/
theorem width_excess {s w b ℓ K d μ E p q : ℝ}
    (hbudget : μ*p ≤ E) (hp : 0 < p)
    (hD : 0 ≤ ℓ+2*K*d-p)
    (hblocked : q ≤ -s*w+|b| * ℓ+2*K*d+μ*(ℓ+2*K*d-p)) :
    p*(q+s*w-|b| * ℓ-2*K*d) ≤ E*(ℓ+2*K*d-p) := by
  have a := mul_le_mul_of_nonneg_left
    (show q+s*w-|b| * ℓ-2*K*d ≤ μ*(ℓ+2*K*d-p) by linarith only [hblocked]) hp.le
  have c := mul_le_mul_of_nonneg_right hbudget hD
  nlinarith only [a,c]

/-- Keep the signed edge velocity when comparing the original and
exchanged pairs. A blocked price must pay for this exact average. -/
theorem sharp_exchange_bound {d L A Δ μ η p : ℝ}
    (hd : 0 < d) (hη : η ≤ p) (hμ : 0 ≤ μ)
    (hblocked : 2*L*d ≤ d*A+μ*(η+d*Δ/2-p)) :
    2*(2*L-A) ≤ μ*Δ := by
  have h := mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hη)
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [h,hblocked]

end
end KKM.SpraySingletonPrices

#print axioms KKM.SpraySingletonPrices.transport_center_finite
#print axioms KKM.SpraySingletonPrices.central_price_witness
#print axioms KKM.SpraySingletonPrices.finite_donor_witness
#print axioms KKM.SpraySingletonPrices.limiting_central_cone
#print axioms KKM.SpraySingletonPrices.auxiliary_cone
#print axioms KKM.SpraySingletonPrices.width_excess
#print axioms KKM.SpraySingletonPrices.sharp_exchange_bound
#print axioms KKM.SpraySingletonPrices.fan_price_aperture
