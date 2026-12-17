import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The two crossing estimates in Section 4

All parameters are real. The geometric inputs are the two endpoint
estimates for a chord. The arguments retain both signs of its slope
coefficient when reducing the first estimate to a quadratic.
-/

namespace SupportChords

theorem firstQuadratic (h B c x : ℝ)
    (hh : 128 ≤ h) (hB : 3 ≤ B) (hBh : B ≤ h + 1)
    (hc : 7/9 ≤ c) (hc' : c ≤ 1) :
    ((1+c)*B - x)*x ≤ c * (B-1)*(h+B) := by
  have hscale : (1+c)^2 ≤ 256/63*c := by
    linarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 9/7-c by linarith)]
  have hshape : 64/63*B^2 ≤ (B-1)*(h+B) := by
    have p := mul_nonneg (show 0 ≤ B by linarith) (sub_nonneg.mpr hBh)
    have q := mul_nonneg (show 0 ≤ 62*h-64 by linarith) (sub_nonneg.mpr hB)
    linarith
  have u := mul_le_mul_of_nonneg_right hscale (sq_nonneg B)
  have v := mul_le_mul_of_nonneg_left hshape (show 0 ≤ c by linarith)
  linarith only [u, v, sq_nonneg ((1+c)*B-2*x)]

/-- Bound the joint numerator, allowing for the discrepancy e in the
number of distinct pairs at the first contact. -/
theorem firstNumerator (h c d e x X E : ℝ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hx : 0 ≤ x)
    (hX : (2*h+2*d+x)*X ≤ d*x-(2*h+x)*e)
    (hE : (2*h+2*d+x)*E ≤ (d-x)*x-(4*h+2*d+4*x)*e) :
    (2*h+2*d+x)*(c*X+E) ≤ ((1+c)*d-x)*x - 2*(1+c)*e*x := by
  have p := mul_le_mul_of_nonneg_left hX hc
  have q := mul_nonneg (sub_nonneg.mpr hc') (mul_nonneg he hx)
  have r := mul_nonneg hc (mul_nonneg hh he)
  linarith only [p, q, r, hE, mul_nonneg hh he, mul_nonneg hd he, mul_nonneg he hx]

theorem firstCrossing (h B c d e x X E : ℝ)
    (hh : 128 ≤ h) (hB : 3 ≤ B) (hBh : B ≤ h+1)
    (hc : 7/9 ≤ c) (hc' : c ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hx : 0 ≤ x)
    (hmatch : d ≤ B+2*e)
    (hX : (2*h+2*d+x)*X ≤ d*x-(2*h+x)*e)
    (hE : (2*h+2*d+x)*E ≤ (d-x)*x-(4*h+2*d+4*x)*e) :
    c*X+E ≤ c*(B-1)/2 := by
  have hc0 : 0 ≤ c := by linarith
  have hn := firstNumerator h c d e x X E (by linarith) hc0 hc' hd he hx hX hE
  have hD : 0 < 2*h+2*d+x := by linarith
  have hy := mul_nonneg hc0 (show 0 ≤ B-1 by linarith)
  apply le_of_mul_le_mul_left _ hD
  rcases le_total ((1+c)*x) (c*(B-1)) with hl | hr
  · have bottom := mul_nonneg hy (show 0 ≤ h+x/2 by linarith)
    have nonneg := mul_nonneg (show 0 ≤ 1+c by linarith) (mul_nonneg he hx)
    linarith only [hn, bottom, nonneg, sq_nonneg x, mul_le_mul_of_nonneg_right hl hd]
  · have comp := mul_le_mul_of_nonneg_left hmatch (sub_nonneg.mpr hr)
    have bound := firstQuadratic h B c x hh hB hBh hc hc'
    linarith only [hn, comp, bound, mul_nonneg hy he, mul_nonneg hy hx]

/-- At B=1 the bound follows irrespective of d once x is at least two. -/
theorem firstEdge (h c d e x X E : ℝ)
    (hh : 128 ≤ h) (hc : 7/9 ≤ c) (hc' : c ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hx : 2 ≤ x)
    (hmatch : d ≤ 1+2*e)
    (hX : (2*h+2*d+x)*X ≤ d*x-(2*h+x)*e)
    (hE : (2*h+2*d+x)*E ≤ (d-x)*x-(4*h+2*d+4*x)*e) :
    c*X+E ≤ 0 := by
  have hx' : 0 ≤ x := by linarith
  have hn := firstNumerator h c d e x X E (by linarith) (by linarith) hc' hd he hx' hX hE
  have comp := mul_le_mul_of_nonneg_right hmatch (mul_nonneg (show 0 ≤ 1+c by linarith) hx')
  have hD : 0 < 2*h+2*d+x := by linarith
  apply le_of_mul_le_mul_left _ hD
  linarith only [hn, comp, mul_nonneg (show 0 ≤ x-1-c by linarith) hx']

/-- An exact lower bound for the second comparison after eliminating
the unknown slope. -/
theorem secondQuadratic (h c u d : ℝ)
    (hh : 128 ≤ h) (hc : 7/9 ≤ c) (hu : 0 ≤ u) (hud : 2*u ≤ h) (hd : 0 ≤ d) :
    0 ≤ c*d*(h+2*d+1) + c*u*(h-u-1) + (c-4)*u*d - 2*u := by
  have h0 : 0 ≤ c := by linarith
  have hrest : 0 ≤ u * (h-2*u + 167/392*u - 25/7) := by
    apply mul_nonneg hu
    linarith
  have hsq : 0 ≤ u^2 - 15/7*u*d + 2*d^2 + u*(h-2*u) - 25/7*u :=
    by linarith only [hrest, sq_nonneg (d-15/28*u)]
  have hdu := mul_nonneg (mul_nonneg h0 hd) (sub_nonneg.mpr hud)
  have h1 := mul_nonneg (show 0 ≤ 36/7*c-4 by linarith) (mul_nonneg hu hd)
  have h2 := mul_nonneg (show 0 ≤ 18/7*c-2 by linarith) hu
  linarith only [mul_nonneg h0 hsq, hdu, h1, h2, mul_nonneg h0 hd]

/-- Taking a nonnegative combination of the two supporting lines
eliminates the unknown slope without an auxiliary optimization step. -/
theorem secondCrossing (h c u d w E slope : ℝ)
    (hh : 128 ≤ h) (hc : 7/9 ≤ c) (hu : 0 ≤ u) (hud : 2*u ≤ h) (hd : 0 ≤ d)
    (hL : u - (2*u+2*d+1)*slope ≤ w)
    (hR : (h+u)*slope - u ≤ w)
    (hE : E ≤ u-2*u*slope-w) :
    E ≤ c*(w+d) := by
  have h0 : 0 ≤ c := by linarith
  have hn : 0 < h+3*u+2*d+1 := by linarith
  have ha : 0 ≤ 2*u+(1+c)*(h+u) := by
    linarith [mul_nonneg h0 (show 0 ≤ h+u by linarith)]
  have hb : 0 ≤ (1+c)*(2*u+2*d+1)-2*u := by
    linarith [mul_nonneg h0 (show 0 ≤ 2*u+2*d+1 by linarith)]
  have bound := secondQuadratic h c u d hh hc hu hud hd
  apply le_of_mul_le_mul_left _ hn
  linarith only [bound, mul_le_mul_of_nonneg_left hL ha, mul_le_mul_of_nonneg_left hR hb,
    mul_le_mul_of_nonneg_left hE hn.le]

/-- The positive integral offset of the second crossing. -/
theorem positiveOffset (m c u w E slope : ℝ)
    (hm : 1 ≤ m) (hmu : m ≤ u) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hs : 0 ≤ slope) (hs' : 2*slope ≤ 1)
    (hL : u - (2*u-2*m+1)*slope ≤ w)
    (hE : E ≤ u-2*u*slope-w) :
    E ≤ c*(w-m) := by
  have hwm : -slope ≤ w-m := by
    linarith [mul_nonneg (sub_nonneg.mpr hmu) (sub_nonneg.mpr hs')]
  have hE' : E ≤ -slope := by
    linarith [mul_nonneg (sub_nonneg.mpr hm) hs]
  linarith [mul_le_mul_of_nonneg_left hwm hc, mul_nonneg (sub_nonneg.mpr hc') hs]

end SupportChords

#print axioms SupportChords.secondQuadratic
#print axioms SupportChords.secondCrossing
#print axioms SupportChords.positiveOffset

#print axioms SupportChords.firstQuadratic
#print axioms SupportChords.firstNumerator
#print axioms SupportChords.firstCrossing
#print axioms SupportChords.firstEdge
