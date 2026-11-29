import Coefficients34

/-! A uniform majorant for the unsummed part of the E₃₄ Mellin integral. -/
namespace Coefficients34
open Finset TunnellEtaLattice

def signedIndex (p : ℕ × ℤ) : ℕ × Bool := (p.1, decide (0 ≤ p.2))

theorem signedIndex_injective (n : ℕ) : Set.InjOn signedIndex (indices n : Set (ℕ × ℤ)) := by
  rintro ⟨k,j⟩ hj ⟨l,t⟩ ht h
  have hk : k=l := congrArg Prod.fst h
  subst l
  have hsign : decide (0≤j) = decide (0≤t) := congrArg Prod.snd h
  have h1 := (indices_iff n k j).mp hj
  have h2 := (indices_iff n k t).mp ht
  have hh : j^2=t^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
  · simp [he]
  · by_cases z : 0≤j <;> by_cases w : 0≤t <;> simp [z,w] at hsign <;> congr 1 <;> omega

theorem k_lt_sqrt (n : ℕ) {k : ℕ} {j : ℤ} (h : (k,j) ∈ indices n) : k < n.sqrt := by
  have eqn := (indices_iff n k j).mp h
  have hs : (2*(k:ℤ)+1)^2 ≤ (n:ℤ) := by nlinarith [sq_nonneg j]
  have hn : (2*k+1)^2 ≤ n := by exact_mod_cast hs
  have := Nat.le_sqrt'.mpr hn
  omega

theorem odd_sum (m : ℕ) : ∑ k ∈ range m, (2*(k:ℤ)+1) = (m:ℤ)^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; push_cast; ring

open Polynomial TunnellGaussian BSDTwistCuspFamily BSDTwistBaseCoefficients BSDTwistPointTrace

theorem all_twist_bound (q n : ℕ) (hq : Squarefree q) :
    |(curve (q:ℚ)).LFunction n| ≤ 2*(n:ℤ) := by
  let f (p : ℕ × Bool) : ℤ := 2*p.1+1
  let rect := (range n.sqrt) ×ˢ (univ : Finset Bool)
  have habs (k : ℕ) (j : ℤ) : |weight k j| = 2*(k:ℤ)+1 := by
    rcases weight_cases k j with ⟨h,_⟩ | ⟨h,_⟩ <;> simp only [h,abs_neg,abs_of_nonneg (show 0≤2*(k:ℤ)+1 by positivity)]
  have hs : (indices n).image signedIndex ⊆ rect := by
    intro p h
    obtain ⟨⟨k,j⟩,hm,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_range.mpr (k_lt_sqrt n hm),mem_univ _⟩
  have sumRect : ∑ p ∈ rect, f p = 2*(n.sqrt:ℤ)^2 := by
    rw [sum_product]
    simp only [f,Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]
    rw [←Finset.mul_sum,odd_sum]
    norm_num
  have upper : |(mass n).re| ≤ 2*(n:ℤ) := by
    rw [mass_eq_lattice]
    calc
      _ ≤ ∑ p ∈ indices n, |weight p.1 p.2| := abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ (indices n).image signedIndex, f p := by
        rw [sum_image (signedIndex_injective n)]
        exact sum_congr rfl (fun p _ => habs p.1 p.2)
      _ ≤ ∑ p ∈ rect, f p := sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by dsimp [f]; positivity)
      _ ≤ 2*(n:ℤ) := by
        rw [sumRect]
        have hh : (n.sqrt:ℤ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
        linarith
  rw [CongruentDyadic.all_lfunction_coeff_twist q hq]
  change |jacobiSym q n * base n| ≤ _
  rw [←base_coeff]
  change |jacobiSym q n * (Polynomial.X * ∏ k ∈ Icc 1 n, ((1-(Polynomial.X:ℤ[X])^(4*k))^2 * (1-Polynomial.X^(8*k))^2)).coeff n| ≤ _
  rw [TunnellArithmetic.eta_eq_mass
    (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X^8) N))
    (TunnellTruncated.theta_congruence (fun d N => TunnellBalanced.balanced (TunnellTruncated.trunc d (Polynomial.X^4)) N))]
  rcases jacobiSym.trichotomy (q:ℤ) n with h|h|h <;> simp [h,upper]

#print axioms all_twist_bound

#print axioms signedIndex_injective
#print axioms k_lt_sqrt
#print axioms odd_sum
end Coefficients34
