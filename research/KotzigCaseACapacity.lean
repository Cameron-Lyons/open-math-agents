import research.KotzigCaseAFinishingFinite

/-! # Colour capacity with the one-vertex leaf-deletion correction -/
namespace KotzigCaseACapacity

/-- Any main palette density between (1-eta)e and e has sufficient surplus
capacity; exact equality with (1-eta)e is unnecessary. -/
theorem capacity (P e η r : ℝ) (p1 : P ≤ 1) (e0 : 0 < e) (ep : e ≤ P/2)
    (η0 : 0 ≤ η) (ηp : η ≤ P/4096) (lo : (1-η)*e ≤ r) (hi : r ≤ e) :
    0 < r ∧ r < 1 ∧ r/2 < P ∧ e ≤ r+(P-r/2)*r/256 := by
  have pos : 0 < P := by linarith only [e0,ep]
  have half : e/2 ≤ r := by
    have h := mul_nonneg (show 0 ≤ 1/2-η by linarith only [ηp,p1]) e0.le
    nlinarith only [lo,h]
  have gap : P/2 ≤ P-r/2 := by linarith only [hi,ep,pos]
  have prod := mul_le_mul gap half (show 0 ≤ e/2 by positivity) (by linarith only [gap,pos] : 0 ≤ P-r/2)
  refine ⟨by linarith only [half,e0],by linarith only [hi,ep,p1],by linarith only [hi,ep,pos],?_⟩
  have h := mul_le_mul_of_nonneg_right ηp e0.le
  nlinarith only [lo,prod,h,mul_nonneg pos.le e0.le]

/-- For m deleted leaves the near-embedding misses m-1 vertices relative
to n. Halving the loss parameter compensates for that exact discrepancy. -/
theorem corrected_density (n m η : ℝ) (n0 : 0 < n) (m1 : 1 ≤ m)
    (η0 : 0 ≤ η) (η1 : η ≤ 1) (rounding : 1 ≤ η*m/2) :
    (1-η)*(m/n) ≤ (1-η/2)*((m-1)/n) ∧
    (1-η/2)*((m-1)/n) ≤ m/n := by
  simp only [← mul_div_assoc]
  constructor
  · apply (div_le_div_iff_of_pos_right n0).mpr
    nlinarith only [rounding,η0]
  · apply (div_le_div_iff_of_pos_right n0).mpr
    have h := mul_nonneg η0 (sub_nonneg.mpr m1)
    nlinarith only [h]

end KotzigCaseACapacity
