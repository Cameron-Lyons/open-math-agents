import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reference-amount estimates in Section 11

The first calculation uses the product bound for similarly ordered
entries. The other two show why the putative large head deficits in
the even and odd cases contradict the displayed strict inequality.
-/

namespace SupportExcess

/-- The square-root-free bound used to evaluate all six columns in the
first estimate. Here y is the positive part of L-1, M is the sum of
minima and E is the reference amount before truncation. -/
theorem reference (h n b k M S y E : ℝ) (hh : 128 ≤ h) (hn : h-8 ≤ n)
    (hk : 0 ≤ k) (hM : 0 ≤ M) (he : 1 < E)
    (hs : S ≤ b + 1 + y) (hcheb : y^2 ≤ 4*h*M)
    (hE : (E-1+2*M)*n < k*S) :
    E < 1 + k*(b+1)/120 + k^2/225 := by
  have h1 := mul_le_mul_of_nonneg_left hs hk
  have h2 := mul_nonneg (show 0 ≤ 16*n-15*h by linarith) hM
  have h3 := mul_nonneg (show 0 ≤ n-120 by linarith) (sub_nonneg.mpr he.le)
  linarith only [hcheb, hE, h1, h2, h3, sq_nonneg (15*y-16*k)]

/-- The coefficient can be replaced by an upper bound from the table. -/
theorem increase (b k K : ℝ) (hb : 0 ≤ b) (hk : 0 ≤ k) (hK : k ≤ K) :
    k*(b+1)/120 + k^2/225 ≤ K*(b+1)/120 + K^2/225 := by
  have p := sub_nonneg.mpr hK
  linarith [mul_nonneg p (show 0 ≤ b+1 by linarith), mul_nonneg p (show 0 ≤ K+k by linarith)]

theorem table :
    (4:ℝ)*3/120 + 4^2/225 ≤ 0.172 ∧
    (3:ℝ)*4/120 + 3^2/225 ≤ 0.140 ∧
    (3:ℝ)*5/120 + 3^2/225 ≤ 0.165 ∧
    (2:ℝ)*6/120 + 2^2/225 ≤ 0.118 ∧
    (2:ℝ)*7/120 + 2^2/225 ≤ 0.135 ∧
    (1:ℝ)*8/120 + 1^2/225 ≤ 0.072 := by
  norm_num

/-- Difference of the two sides of the proposed strict inequality.
The parameter e is 1 for even b and 0 for odd b. -/
noncomputable def difference (h F b e : ℝ) : ℝ :=
  ((h-4)*F/5-b-2/9)*((h-4)*F/5-2/9) -
    2*h*(2/9 + (1-(b-e)/5)*F)

theorem increaseCount (h F b b₀ e : ℝ)
    (hh : 128 ≤ h) (hf : 0 ≤ F) (hb : b₀ ≤ b) :
    difference h F b₀ e ≤ difference h F b e := by
  have pos : 0 ≤ (h+4)*F/5 + 2/9 := by
    linarith [mul_nonneg (show 0 ≤ h+4 by linarith) hf]
  unfold difference
  linarith only [mul_nonneg (sub_nonneg.mpr hb) pos]

/-- A common lower bound in terms of the product h F. -/
theorem reduceProduct (h F b e : ℝ) (hh : 128 ≤ h) (hf : 0 ≤ F)
    (hpos : b ≤ (31/160)*(h*F) - 2/9) (hb : 0 ≤ b) :
    ((31/160)*(h*F)-b-2/9)*((31/160)*(h*F)-2/9) -
    2*h*(2/9 + (1-(b-e)/5)*F) ≤ difference h F b e := by
  have hu : (31/160)*(h*F)-2/9 ≤ (h-4)*F/5-2/9 := by
    linarith [mul_nonneg (sub_nonneg.mpr hh) hf]
  have hm := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ (h-4)*F/5-2/9 + (31/160)*(h*F)-2/9 - b by linarith)
  unfold difference
  linarith only [hm]

theorem evenCap (h F b : ℝ) (hh : 128 ≤ h) (hb : 2 ≤ b)
    (hcontra : difference h F b 1 < 0) : F < 3/5 := by
  by_contra! hf
  have hf0 : 0 ≤ F := by linarith
  have mh := mul_le_mul_of_nonneg_left hf (show 0 ≤ h by linarith)
  have ml : 384/5 ≤ h*F := by linarith
  have hfirst := increaseCount h F b 2 1 hh hf0 hb
  have hsecond := reduceProduct h F 2 1 hh hf0 (by linarith) (by norm_num)
  linarith only [hcontra, hfirst, hsecond, mh, ml, sq_nonneg (h*F-384/5)]

theorem oddCap (h F b : ℝ) (hh : 128 ≤ h) (hb : 3 ≤ b)
    (hcontra : difference h F b 0 < 0) : F < 1/2 := by
  by_contra! hf
  have hf0 : 0 ≤ F := by linarith
  have mh := mul_le_mul_of_nonneg_left hf (show 0 ≤ h by linarith)
  have ml : 64 ≤ h*F := by linarith
  have hfirst := increaseCount h F b 3 0 hh hf0 hb
  have hsecond := reduceProduct h F 3 0 hh hf0 (by linarith) (by norm_num)
  linarith only [hcontra, hfirst, hsecond, mh, ml, sq_nonneg (h*F-64)]

end SupportExcess

#print axioms SupportExcess.reference
#print axioms SupportExcess.increase
#print axioms SupportExcess.table
#print axioms SupportExcess.increaseCount
#print axioms SupportExcess.reduceProduct
#print axioms SupportExcess.evenCap
#print axioms SupportExcess.oddCap
