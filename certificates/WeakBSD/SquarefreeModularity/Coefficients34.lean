import MatchingGerms

/-! The initial Dirichlet coefficients in the E₃₄ central Mellin enclosure. -/
namespace Coefficients34
open Polynomial TunnellEtaLattice TunnellGaussian Finset BSDTwistBaseCoefficients BSDTwistCuspFamily
open BSDTwistPointTrace

def box (n : ℕ) : Finset (ℕ × ℤ) :=
  ((range 6) ×ˢ (Icc (-5:ℤ) 5)).filter fun p => (2*(p.1:ℤ)+1)^2 + 4*p.2^2 = n

theorem trim (n : ℕ) (hn : n ≤ 128) : indices n = box n := by
  ext ⟨k,j⟩
  rw [indices_iff]
  simp only [box,mem_filter,mem_product,mem_range,mem_Icc]
  refine ⟨fun h => ⟨⟨?_,?_,?_⟩,h⟩,And.right⟩
  · by_contra! h'
    have h'' : 6 ≤ (k:ℤ) := by exact_mod_cast h'
    have := mul_nonneg (show 0 ≤ (k:ℤ)-6 by omega) (show 0 ≤ (k:ℤ)+7 by positivity)
    have hN : (n:ℤ) ≤ 128 := by exact_mod_cast hn
    nlinarith [sq_nonneg j]
  · by_contra! hj
    have := mul_nonneg (show 0 ≤ -j-6 by omega) (show 0 ≤ -j+6 by omega)
    have hN : (n:ℤ) ≤ 128 := by exact_mod_cast hn
    nlinarith [sq_nonneg (2*(k:ℤ)+1)]
  · by_contra! hj
    have := mul_nonneg (show 0 ≤ j-6 by omega) (show 0 ≤ j+6 by omega)
    have hN : (n:ℤ) ≤ 128 := by exact_mod_cast hn
    nlinarith [sq_nonneg (2*(k:ℤ)+1)]

def small (n : ℕ) : ℤ :=
  ∑ p ∈ box n, (if ((p.1:ℤ)+p.2)%2=0 then 2*(p.1:ℤ)+1 else -(2*(p.1:ℤ)+1))

set_option maxHeartbeats 1000000 in
theorem exact_sum (n : ℕ) (hn : n ≤ 128) :
    (curve (34:ℚ)).LFunction n = jacobiSym 34 n * small n := by
  rw [show (34:ℚ) = ((34:ℕ):ℚ) by norm_num,CongruentDyadic.all_lfunction_coeff_twist 34 (by decide +kernel)]
  congr 1
  change base n = small n
  rw [← base_coeff]
  change (Polynomial.X * ∏ k ∈ Icc 1 n, ((1-(Polynomial.X:ℤ[X])^(4*k))^2 * (1-Polynomial.X^(8*k))^2)).coeff n = _
  rw [TunnellArithmetic.eta_eq_mass
    (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X^8) N))
    (TunnellTruncated.theta_congruence (fun d N => TunnellBalanced.balanced (TunnellTruncated.trunc d (Polynomial.X^4)) N)),mass_eq_lattice,trim n hn]
  apply Finset.sum_congr rfl
  intro p _
  rcases weight_cases p.1 p.2 with ⟨h,he⟩|⟨h,he⟩ <;> simp [h,he]

def table : List ℤ := [0, 1, 0, 0, 0, -2, 0, 0, 0, -3, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -10, 0, 0, 0, 6, 0, 0, 0, -7, 0, 0, 0, -14, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 14, 0, 0, 0, 18, 0, 0, 0, -11, 0, 0, 0, 12, 0, 0, 0]

private def characters : List ℤ := [1, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, 0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem characters_correct (n : ℕ) (hn : n ≤ 128) : jacobiSym 34 n = characters.getD n 0 := by
  interval_cases n <;> norm_num [characters,List.getD]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 8000000 in
private theorem integer_rows : ∀ n : Fin 129,
    characters.getD n.val 0 * small n.val = table.getD n.val 0 := by decide +kernel

/-- The complete sequence a₀,...,a₁₂₈ used in the central Mellin certificate,
checked against the actual Hasse–Weil arithmetic function in the kernel. -/
theorem all_coefficients (n : ℕ) (hn : n ≤ 128) :
    (curve (34:ℚ)).LFunction n = table.getD n 0 := by
  rw [exact_sum n hn,characters_correct n hn]
  exact integer_rows ⟨n,by omega⟩

#print axioms all_coefficients

#print axioms exact_sum
end Coefficients34
