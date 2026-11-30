import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-! Clearing the individual denominators of a raw zeta partial sum cannot
produce small integer linear forms: the scaled tail grows at least linearly. -/
namespace OddZetaTail
open Finset Filter
open scoped BigOperators Topology

noncomputable def series (s : ℕ) := ∑' k : ℕ, 1 / (k : ℝ)^s
noncomputable def partialSum (s m : ℕ) := ∑ k ∈ range (m+1), 1 / (k : ℝ)^s

theorem zeta_eq_series (s : ℕ) (hs : 1 < s) : riemannZeta s = (series s : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hs,series,Complex.ofReal_tsum]
  simp

theorem scaled_tail_lower (s m D : ℕ) (hs : 1 < s) (hm : 0 < m) (hD : m^s ≤ D) :
    (m : ℝ)/2^s ≤ D * (series s - partialSum s m) := by
  let f (k : ℕ) := 1/(k : ℝ)^s
  have sum : Summable f := Real.summable_one_div_nat_pow.mpr hs
  have tail : series s - partialSum s m = ∑' k, f (k + (m+1)) := by
    have H := sum.sum_add_tsum_nat_add (m+1)
    change (∑' k, f k) - (∑ k ∈ range (m+1), f k) = _
    linarith
  have lower : (m:ℝ) * (1/(2*m:ℝ)^s) ≤ ∑' k, f (k + (m+1)) := by
    calc
      _ = ∑ _k ∈ range m, 1/(2*m:ℝ)^s := by simp
      _ ≤ ∑ k ∈ range m, f (k + (m+1)) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        apply one_div_le_one_div_of_le
        · positivity
        · apply pow_le_pow_left₀ (by positivity)
          norm_cast
          omega
      _ ≤ _ := ((summable_nat_add_iff (m+1)).mpr sum).sum_le_tsum _ (by intros; dsimp [f]; positivity)
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [tail]
  calc
    (m:ℝ)/2^s = (m:ℝ)^s * ((m:ℝ) * (1/(2*m:ℝ)^s)) := by rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul (by exact_mod_cast hD) lower (by positivity) (by positivity)

theorem common_denominator_obstruction (s m D : ℕ) (hs : 1 < s) (hm : 0 < m) (hD : 0 < D)
    (common : ∀ k : ℕ, 1 ≤ k → k ≤ m → k^s ∣ D) :
    (m:ℝ)/2^s ≤ D * (series s - partialSum s m) :=
  scaled_tail_lower s m D hs hm (Nat.le_of_dvd hD (common m hm le_rfl))

#print axioms zeta_eq_series
#print axioms common_denominator_obstruction
end OddZetaTail
