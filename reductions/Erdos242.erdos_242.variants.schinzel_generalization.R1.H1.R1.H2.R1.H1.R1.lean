import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1

/-!
# The two neighboring factorizations for numerator five

The proper divisors of p+1 rule out the class 181 modulo 420 and force every
prime dividing (p+1)/2 to be 1 modulo 5. If (p+4)/5 has a factor 3 modulo 4,
the greedy denominator works: the remainder 4/(p*x) splits explicitly.
The three remaining arithmetic progressions can therefore be studied with
both prime-factor restrictions.
-/

open Filter

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1

/-- The proper-divisor exclusion in the registered numerator-five step. -/
private def Avoid (p : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (5 ∣ q + 1)

private lemma residues {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (hm : (i*j) % 5 = 1) (hi2 : i ≠ 2) (hi4 : i ≠ 4) (hj2 : j ≠ 2) :
    i = 1 := by
  interval_cases i <;> interval_cases j <;> norm_num at *

private lemma all_divisors {p N : ℕ} (hN : p+1 = 2*N) (hp : p % 5 = 1)
    (avoid : Avoid p) : ∀ d : ℕ, d ∣ N → d % 5 = 1 := by
  have hmod : N % 5 = 1 := by omega
  have no4 (q : ℕ) (hq : q ∣ 2*N) : q % 5 ≠ 4 := by
    intro hr
    rw [← hN] at hq
    have := Nat.le_of_dvd (by omega : 0 < p+1) hq
    exact avoid q (by omega) (by omega) hq (by omega)
  have no2 (q : ℕ) (hq : q ∣ N) : q % 5 ≠ 2 := by
    have := no4 (2*q) (Nat.mul_dvd_mul_left 2 hq)
    omega
  intro d hd
  obtain ⟨e, he⟩ := hd
  have hd : d ∣ N := ⟨e, he⟩
  have he' : e ∣ N := ⟨d, he.trans (Nat.mul_comm _ _)⟩
  have hm : ((d % 5)*(e % 5)) % 5 = 1 := by
    rw [← Nat.mul_mod, ← he, hmod]
  exact residues (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hm
    (no2 _ hd) (no4 _ (hd.trans (dvd_mul_left _ _))) (no2 _ he')


/-- If a factor of the greedy denominator is 3 modulo 4, the remainder
4/(p*x) splits into two unit fractions, both with denominator larger than x. -/
private lemma greedy_split {p x r : ℕ} (hp : 5 ≤ p) (hx : 5*x = p+4)
    (hr : r % 4 = 3) (hd : r ∣ x) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
      (5 / p : ℚ) = 1 / a + 1 / b + 1 / c := by
  obtain ⟨d, rfl⟩ := hd
  let t := (r+1)/4
  have ht : 4*t = r+1 := by dsimp [t]; omega
  have ht0 : 0 < t := by omega
  have hr0 : 1 < r := by omega
  have hrd : 0 < r*d := by omega
  have hd0 := Nat.pos_of_mul_pos_left hrd
  have hrp : r < p := calc
    r = r*1 := (Nat.mul_one _).symm
    _ ≤ r*d := Nat.mul_le_mul_left _ hd0
    _ < p := by omega
  have hpt : r < p*t := hrp.trans_le (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p ht0)
  have hxy : r*d < p*d*t := by
    calc r*d < p*t*d := Nat.mul_lt_mul_of_pos_right hpt hd0
         _ = _ := by ac_rfl
  have hy0 : 0 < p*d*t := by omega
  have hyz : p*d*t < r*(p*d*t) := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hr0 hy0
  refine ⟨r*d, p*d*t, r*(p*d*t), hrd, hxy, hyz, ?_⟩
  have hxq : 5*((r:ℚ)*d) = p+4 := by exact_mod_cast hx
  have htq : 4*(t:ℚ) = r+1 := by exact_mod_cast ht
  have hpq : (p:ℚ) ≠ 0 := by positivity
  have hrq : (r:ℚ) ≠ 0 := by positivity
  have hdq : (d:ℚ) ≠ 0 := by positivity
  have htq0 : (t:ℚ) ≠ 0 := by positivity
  push_cast
  calc
    (5:ℚ)/p = (1/(r*d)) + 4/(p*(r*d)) := by
      field_simp; linarith
    _ = _ := by
      rw [add_assoc]
      congr 1
      field_simp
      linear_combination htq

def H1 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → p % 420 = 1 →
    (∀ r : ℕ, r.Prime → r ∣ (p+1)/2 → r % 5 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ (p+4)/5 → r % 4 = 1) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → p % 420 = 121 →
    (∀ r : ℕ, r.Prime → r ∣ (p+1)/2 → r % 5 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ (p+4)/5 → r % 4 = 1) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / p : ℚ) = 1 / x + 1 / y + 1 / z

def H3 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → p % 420 = 361 →
    (∀ r : ℕ, r.Prime → r ∣ (p+1)/2 → r % 5 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ (p+4)/5 → r % 4 = 1) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → H3 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3
  filter_upwards [h1, h2, h3, eventually_ge_atTop (5 : ℕ)] with p h1 h2 h3 hp hprime hr hq
  by_contra no
  have hN : p+1 = 2*((p+1)/2) := by rcases hr with h|h|h|h <;> omega
  have hp5 : p % 5 = 1 := by rcases hr with h|h|h|h <;> omega
  have hx : 5*((p+4)/5) = p+4 := by omega
  have hx4 : ((p+4)/5) % 4 = 1 := by rcases hr with h|h|h|h <;> omega
  have hA (r : ℕ) (_ : r.Prime) (hd : r ∣ (p+1)/2) : r % 5 = 1 :=
    all_divisors hN hp5 hq r hd
  have hB (r : ℕ) (_ : r.Prime) (hd : r ∣ (p+4)/5) : r % 4 = 1 := by
    have hodd : ¬2 ∣ r := fun h => (show ¬2 ∣ (p+4)/5 by omega) (h.trans hd)
    have h3' : r % 4 ≠ 3 := fun h => no (greedy_split hp hx h hd)
    omega
  rcases hr with h|h|h|h
  · exact no (h1 hprime h hA hB)
  · exact no (h2 hprime h hA hB)
  · exact hq 14 (by decide) (by omega) (by omega) (by decide)
  · exact no (h3 hprime h hA hB)

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1
