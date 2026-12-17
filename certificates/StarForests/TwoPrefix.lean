import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Dyadic coefficients in the two-prefix comparison

For more odd than even positions, Section 2 reduces the cut inequality
to nonnegativity of a weighted sum with coefficients 'coeff' below.
This proof covers arbitrary exponents p and both counts a,b.
-/

namespace SupportPrefixes

def shifted (a b t : ℕ) : ℕ := (2*a-1-t) + (2*b+1-t)
def required (a b t : ℕ) : ℕ := (a+b-t) + (a-t) + (b-t)
def coeff (a b t : ℕ) : ℤ :=
  (shifted a b t : ℤ) + shifted a b (2*t) - 2 * (required a b t : ℤ)

/-- A negative term has size one and its dyadic location lies in a
single interval depending on the smaller count. -/
theorem negativeLocation (a b t : ℕ) (h : b < a) (ht : 0 < t)
    (hneg : coeff a b t < 0) :
    coeff a b t = -1 ∧ b < t ∧ t ≤ 2*b+1 ∧ t < a := by
  unfold coeff shifted required at *
  omega

/-- The first dyadic threshold reaching the larger count supplies
a compensating positive coefficient. -/
theorem positiveLocation (a b s : ℕ) (hb : b < s) (ha : s < a) (ht : a ≤ 2*s) :
    1 ≤ coeff a b (2*s) := by
  unfold coeff shifted required
  omega

theorem power_separation (i j : ℕ) (hij : i < j) :
    2 * (2:ℕ)^i ≤ 2^j := by
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hij

theorem uniqueNegative (a b i j : ℕ) (hab : b < a)
    (hi : coeff a b (2^i) < 0) (hj : coeff a b (2^j) < 0) : i = j := by
  obtain ⟨_, hi1, hi2, _⟩ := negativeLocation a b (2^i) hab (by positivity) hi
  obtain ⟨_, hj1, hj2, _⟩ := negativeLocation a b (2^j) hab (by positivity) hj
  rcases lt_trichotomy i j with h|h|h
  · have := power_separation i j h
    omega
  · exact h
  · have := power_separation j i h
    omega

theorem compensatingIndex (a b i p : ℕ) (hab : b < a) (hp : 0 < p)
    (hs : a ≤ 2^(p-1)) (hi : coeff a b (2^i) < 0) :
    ∃ j, i < j ∧ j < p ∧ 1 ≤ coeff a b (2^j) := by
  obtain ⟨_, hi1, _, hi3⟩ := negativeLocation a b (2^i) hab (by positivity) hi
  have ex : ∃ j : ℕ, a ≤ 2^j := ⟨p-1, hs⟩
  let j := Nat.find ex
  have hj : a ≤ 2^j := Nat.find_spec ex
  have hjp : j ≤ p-1 := Nat.find_min' ex hs
  have hij : i < j := by
    by_contra! hji
    have hpow : (2:ℕ)^j ≤ 2^i := Nat.pow_le_pow_right (by decide) hji
    omega
  have hjm : ¬a ≤ 2^(j-1) := Nat.find_min ex (show j-1 < j by omega)
  have hpow : (2:ℕ)^i ≤ 2^(j-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow2 : (2:ℕ)^j = 2*2^(j-1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
  refine ⟨j, hij, by omega, ?_⟩
  rw [hpow2]
  exact positiveLocation a b (2^(j-1)) (by omega) (by omega) (by omega)

/-- An arbitrary nondecreasing sequence of nonnegative integer weights
works on the first p powers of two. -/
theorem weighted (a b p : ℕ) (w : ℕ → ℤ)
    (hab : b < a) (hp : 0 < p) (hs : a ≤ 2^(p-1))
    (wn : ∀ i, 0 ≤ w i) (wm : ∀ i j, i < j → j < p → w i ≤ w j) :
    0 ≤ ∑ i ∈ Finset.range p, w i * coeff a b (2^i) := by
  by_cases bad : ∃ i ∈ Finset.range p, coeff a b (2^i) < 0
  · obtain ⟨i, hip, hneg⟩ := bad
    obtain ⟨j, hij, hjp, hj⟩ := compensatingIndex a b i p hab hp hs hneg
    have hi := (negativeLocation a b (2^i) hab (by positivity) hneg).1
    have pay : 0 ≤ ∑ k ∈ Finset.range p,
        ((if k = j then w j else 0) - (if k = i then w i else 0)) := by
      have hjm := Finset.mem_range.mpr hjp
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', if_pos hip, if_pos hjm]
      exact sub_nonneg.mpr (wm i j hij hjp)
    refine le_trans pay (Finset.sum_le_sum ?_)
    intro k hk
    by_cases hki : k = i
    · subst k
      simp [hi, hij.ne]
    by_cases hkj : k = j
    · subst k
      simpa [hki] using mul_le_mul_of_nonneg_left hj (wn j)
    have hn : 0 ≤ coeff a b (2^k) := by
      by_contra! h
      exact hki (uniqueNegative a b k i hab h hneg)
    simpa [hki, hkj] using mul_nonneg (wn k) hn
  · apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg (wn i)
    by_contra! h
    exact bad ⟨i, hi, h⟩

/-- The increasing range of the binomial weights used here. -/
theorem binomialIncrease (p i j : ℕ) (hij : i ≤ j) (hjp : j < p) :
    Nat.choose (2*p-1) i ≤ Nat.choose (2*p-1) j := by
  induction hij with
  | refl => exact le_rfl
  | @step k hik ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- The coefficient sum in the odd-index comparison of Section 2,
before division by the positive common normalization. -/
theorem twoPrefixCoefficients (a b p : ℕ) (hab : b < a) (hp : 0 < p)
    (hs : a ≤ 2^(p-1)) :
    0 ≤ ∑ i ∈ Finset.range p, (Nat.choose (2*p-1) i : ℤ) * coeff a b (2^i) := by
  apply weighted a b p _ hab hp hs
  · intro i
    exact Int.natCast_nonneg _
  · intro i j hij hjp
    exact Int.ofNat_le.mpr (binomialIncrease p i j hij.le hjp)

def width (a t : ℕ) : ℤ := (min a t : ℕ)
def layer (a t : ℕ) : ℤ := width a t + width a (2*t)
def weight (p i : ℕ) : ℤ := (Nat.choose (2*p-1) i : ℤ)
def normalizer (p : ℕ) : ℤ := weight p p
def gRank (p k : ℕ) : ℤ := ∑ i ∈ Finset.range p, weight p i * width k (2^i)
def hRank (p k : ℕ) : ℤ :=
  normalizer p * k + ∑ i ∈ Finset.range p, weight p i * layer k (2^i)

theorem oddTerm (a b t : ℕ) (hab : b < a) :
    coeff a b t = 2*(width a t + width b t + width (a+b) t) -
    layer (2*a-1) t - layer (2*b+1) t := by
  unfold coeff shifted required layer width
  omega

theorem evenTerm (a b t : ℕ) :
    0 ≤ 2*(width a t + width b t + width (a+b) t) -
    layer (2*a) t - layer (2*b) t := by
  unfold layer width
  omega

theorem collectTerms (p a b s t : ℕ) (h : s+t = 2*(a+b)) :
    (∑ i ∈ Finset.range p, weight p i *
      (2*(width a (2^i) + width b (2^i) + width (a+b) (2^i)) -
        layer s (2^i) - layer t (2^i))) =
    2*(gRank p a + gRank p b + gRank p (a+b) + normalizer p * (a+b : ℕ)) -
      hRank p s - hRank p t := by
  have he : (s:ℤ) + t = 2*((a:ℤ)+b) := by omega
  have he' := congrArg (fun n : ℤ => normalizer p * n) he
  simp only [gRank, hRank, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Nat.cast_add]
  simp_rw [show ∀ x y : ℤ, x*(2*y)=2*(x*y) from fun x y => by ring,
    ← Finset.mul_sum]
  linarith only [he']

/-- The full rank inequality of Section 2, in integer units. The two
indices used on the left have opposite shifts exactly when a>b. -/
theorem twoPrefixes (p a b : ℕ) (hp : 0 < p) (ha : a ≤ 2^(p-1)) :
    hRank p (if b < a then 2*a-1 else 2*a) +
    hRank p (if b < a then 2*b+1 else 2*b) ≤
    2*(gRank p a + gRank p b + gRank p (a+b) + normalizer p * (a+b : ℕ)) := by
  by_cases h : b < a
  · rw [if_pos h, if_pos h]
    have hs := twoPrefixCoefficients a b p h hp ha
    change 0 ≤ ∑ i ∈ Finset.range p, weight p i * coeff a b (2^i) at hs
    simp_rw [fun t => oddTerm a b t h] at hs
    rw [collectTerms p a b (2*a-1) (2*b+1) (by omega)] at hs
    linarith only [hs]
  · rw [if_neg h, if_neg h]
    have hs : 0 ≤ ∑ i ∈ Finset.range p, weight p i *
        (2*(width a (2^i)+width b (2^i)+width (a+b) (2^i)) -
          layer (2*a) (2^i) - layer (2*b) (2^i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (evenTerm a b (2^i))
    rw [collectTerms p a b (2*a) (2*b) (by omega)] at hs
    linarith only [hs]

end SupportPrefixes

#print axioms SupportPrefixes.twoPrefixes

#print axioms SupportPrefixes.weighted
#print axioms SupportPrefixes.binomialIncrease
#print axioms SupportPrefixes.twoPrefixCoefficients

#print axioms SupportPrefixes.negativeLocation
#print axioms SupportPrefixes.positiveLocation
#print axioms SupportPrefixes.uniqueNegative
#print axioms SupportPrefixes.compensatingIndex
