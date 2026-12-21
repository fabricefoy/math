import ChenTeoPolarExtension

namespace ChenTeo.CornerAngular
noncomputable section
open ChenTeo.PolarExtension (F G H L Y n a₁ a₃)

def poly (x y : ℝ) : ℝ :=
  (1022497 / 390625 : ℝ)*x^7*y^6 + (97558916 / 9765625 : ℝ)*x^7*y^5 + (98488189 / 976562500 : ℝ)*x^7*y^4 + (-4430265387633 / 195312500000 : ℝ)*x^7*y^3 + (-270220194621 / 24414062500 : ℝ)*x^7*y^2 + (-62811926307 / 39062500000 : ℝ)*x^7*y^1 + (20820969 / 39062500 : ℝ)*x^7 + (-1203699 / 390625 : ℝ)*x^6*y^7 + (564716033 / 703125000 : ℝ)*x^6*y^6 + (49727009053 / 703125000 : ℝ)*x^6*y^5 + (7225865411393 / 70312500000 : ℝ)*x^6*y^4 + (-144314574573 / 12207031250 : ℝ)*x^6*y^3 + (-819870155793 / 195312500000 : ℝ)*x^6*y^2 + (136493019 / 39062500 : ℝ)*x^6*y^1 + (14419677753 / 7812500000 : ℝ)*x^6 + (-69416921 / 4687500 : ℝ)*x^5*y^7 + (-50989624589 / 703125000 : ℝ)*x^5*y^6 + (20674714261 / 625000000 : ℝ)*x^5*y^5 + (741817079653 / 3515625000 : ℝ)*x^5*y^4 + (-789896566589 / 78125000000 : ℝ)*x^5*y^3 + (-1300924989 / 78125000 : ℝ)*x^5*y^2 + (149449059747 / 39062500000 : ℝ)*x^5*y^1 + (2015007111 / 976562500 : ℝ)*x^5 + (-6591939517 / 506250000 : ℝ)*x^4*y^7 + (-4049077918151 / 25312500000 : ℝ)*x^4*y^6 + (-643227480727 / 4218750000 : ℝ)*x^4*y^5 + (349136184527 / 1875000000 : ℝ)*x^4*y^4 + (986297013 / 78125000 : ℝ)*x^4*y^3 + (-304949481369 / 15625000000 : ℝ)*x^4*y^2 + (2015007111 / 976562500 : ℝ)*x^4*y^1 + (1172914587 / 1562500000 : ℝ)*x^4 + (2556485198431 / 145800000000 : ℝ)*x^3*y^7 + (-46337481757177 / 455625000000 : ℝ)*x^3*y^6 + (-277968165503093 / 1215000000000 : ℝ)*x^3*y^5 + (176192809 / 9000000 : ℝ)*x^3*y^4 + (-3754943231 / 125000000 : ℝ)*x^3*y^3 + (-24876631 / 625000 : ℝ)*x^3*y^2 + (-14480427 / 2500000 : ℝ)*x^3*y^1 + (602269809011 / 18225000000 : ℝ)*x^2*y^7 + (110413154289607 / 3645000000000 : ℝ)*x^2*y^6 + (-87767953 / 3000000 : ℝ)*x^2*y^5 + (5915471750149 / 81000000000 : ℝ)*x^2*y^4 + (174136417 / 3125000 : ℝ)*x^2*y^3 + (43441281 / 5000000 : ℝ)*x^2*y^2 + (3778269287 / 388800000 : ℝ)*x^1*y^7 + (2770417 / 360000 : ℝ)*x^1*y^6 + (-7174808552951 / 243000000000 : ℝ)*x^1*y^5 + (-48932333177 / 2025000000 : ℝ)*x^1*y^4 + (-14480427 / 2500000 : ℝ)*x^1*y^3 + (28561 / 14400 : ℝ)*y^7 + (178020713 / 25920000 : ℝ)*y^6 + (24876631 / 3240000 : ℝ)*y^5 + (4826809 / 1728000 : ℝ)*y^4

set_option maxHeartbeats 8000000 in
theorem angular_cancellation (x y : ℝ) :
    poly x y * ChenTeo.PolarExtension.F x y = (x-y)*((x-y)^2*(ChenTeo.PolarExtension.G x y)^2 - (ChenTeo.PolarExtension.H x y)^2*((x+1)*ChenTeo.PolarExtension.L x)*ChenTeo.PolarExtension.Y y) := by
  unfold poly ChenTeo.PolarExtension.F ChenTeo.PolarExtension.G ChenTeo.PolarExtension.H
    ChenTeo.PolarExtension.L ChenTeo.PolarExtension.Y ChenTeo.PolarExtension.n
    ChenTeo.PolarExtension.a₁ ChenTeo.PolarExtension.a₃ ChenTeo.PolarExtension.M
  ring

#print axioms angular_cancellation

set_option maxHeartbeats 8000000 in
theorem angular_extension (x y α β : ℝ)
    (hf : ChenTeo.PolarExtension.F x y ≠ 0)
    (hh : ChenTeo.PolarExtension.H x y ≠ 0) (hd : x-y ≠ 0) :
    ChenTeo.PolarExtension.fiber x y *
        (α + ChenTeo.PolarExtension.G x y / ChenTeo.PolarExtension.F x y * β)^2 +
      (x+1)*ChenTeo.PolarExtension.transverseFactor x y * β^2 =
    ( (x-y)^3 * (α^2 * ChenTeo.PolarExtension.F x y +
        2*α*β*ChenTeo.PolarExtension.G x y) + β^2 * poly x y ) /
      (ChenTeo.PolarExtension.H x y * (x-y)^4) := by
  have he := angular_cancellation x y
  have hp : poly x y = (x-y)*((x-y)^2*(ChenTeo.PolarExtension.G x y)^2 -
      (ChenTeo.PolarExtension.H x y)^2*((x+1)*ChenTeo.PolarExtension.L x)*ChenTeo.PolarExtension.Y y) /
      ChenTeo.PolarExtension.F x y := (eq_div_iff hf).2 he
  rw [hp]
  unfold ChenTeo.PolarExtension.fiber ChenTeo.PolarExtension.transverseFactor
  field_simp [hf, hh, hd]
  <;> ring

#print axioms angular_extension
end
end ChenTeo.CornerAngular
