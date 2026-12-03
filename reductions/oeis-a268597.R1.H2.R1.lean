import OMAReductions.R_oeis_a268597_R1
import Mathlib

/-!
# Reducing the totient-remainder problem to exceptional even sums

For distinct primes `5 ≤ p < q` with `p + q = 2k + 2`, the witnesses
`pq` and `2pq` give the remainders `2k` and `4k + 1`.
Doubling an even witness for `n` gives an even witness for `2n + 1`.
Together these constructions cover the dyadic descendants of each odd seed.

The product constructions were observed by @goncalomsdias (desk note 685524),
and @nixhound described scaling by primes already dividing the witness.
The bounded computations below certify the initial seeds independently.
Source: https://oeis.org/A268597 (Christina Steffan).
-/

namespace TotientRemainder

theorem primePair {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 5 ≤ p) (lt : p < q) (sum : p + q = 2*k + 2) :
    (∃ x : ℕ, 0 < x ∧ (x-1) % x.totient = 2*k) ∧
    (∃ x : ℕ, 0 < x ∧ Even x ∧ (x-1) % x.totient = 4*k+1) := by
  have φ := Nat.totient_mul ((Nat.coprime_primes hp hq).mpr lt.ne)
  rw [Nat.totient_prime hp, Nat.totient_prime hq] at φ
  have prod_odd := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  have pos := Nat.mul_pos hp.pos hq.pos
  have identities : p*q = (p*q).totient + (2*k+1) ∧ 4*k+1 < (p*q).totient := by
    rw [φ]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le lo
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ q)
    rw [ha, hb] at sum ⊢
    simp only [show ∀ z : ℕ, 5+z-1 = 4+z by omega,
      show ∀ z : ℕ, 6+z-1 = 5+z by omega]
    constructor <;> nlinarith [Nat.zero_le (a*b)]
  obtain ⟨eq, bound⟩ := identities
  constructor
  · refine ⟨p*q, pos, ?_⟩
    rw [show p*q-1 = 2*k + (p*q).totient by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · refine ⟨2*(p*q), by omega, ⟨p*q, by omega⟩, ?_⟩
    rw [Nat.totient_two_mul_of_odd prod_odd,
      show 2*(p*q)-1 = (4*k+1) + 2*(p*q).totient by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bound]

theorem doubleWitness {n x : ℕ} (pos : 0 < x) (even : Even x)
    (res : (x-1) % x.totient = n) :
    ∃ y : ℕ, 0 < y ∧ Even y ∧ (y-1) % y.totient = 2*n+1 := by
  have bound := Nat.mod_lt (x-1) (Nat.totient_pos.mpr pos)
  rw [res] at bound
  have split := Nat.mod_add_div (x-1) x.totient
  rw [res] at split
  refine ⟨2*x, by omega, ⟨x, by omega⟩, ?_⟩
  have h : 2*x-1 = (2*n+1)+(2*x.totient)*((x-1)/x.totient) := by
    calc
      2*x-1 = 2*(x-1)+1 := by omega
      _ = 2*(n+x.totient*((x-1)/x.totient))+1 := by rw [split]
      _ = _ := by ring
  rw [Nat.totient_two_mul_of_even even, h, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

/-- The 2-adic scaling construction gives an infinite family from each even witness. -/
theorem dyadic {n x : ℕ} (pos : 0 < x) (even : Even x)
    (res : (x-1) % x.totient = n) (j : ℕ) :
    ∃ y : ℕ, 0 < y ∧ Even y ∧ (y-1) % y.totient = 2^j*(n+1)-1 := by
  induction j with
  | zero => exact ⟨x,pos,even,by simpa using res⟩
  | succ j ih =>
    obtain ⟨y,hy,ey,ry⟩ := ih
    have hp : 0 < 2^j*(n+1) := by positivity
    have step : 2*(2^j*(n+1)-1)+1 = 2^(j+1)*(n+1)-1 := by
      rw [pow_succ, Nat.mul_right_comm (2^j) 2 (n+1)]
      omega
    simpa only [step] using doubleWitness hy ey ry

/-- A positive odd remainder forces its witness to be even. -/
theorem evenOfOdd {k x : ℕ} (res : (x-1) % x.totient = 4*k+1) : Even x := by
  by_cases small : x ≤ 2
  · have := Nat.mod_le (x-1) x.totient
    have hx : x = 2 := by omega
    exact hx ▸ even_two
  have dv := even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < x))
  have modTwo := Nat.mod_mod_of_dvd (x-1) dv
  rw [res] at modTwo
  exact Nat.even_iff.mpr (by omega)

private theorem smallSeeds (k : ℕ) (hk : k < 7) :
    (∃ x : ℕ, 0 < x ∧ (x-1) % x.totient = 2*k) ∧
    (∃ x : ℕ, 0 < x ∧ Even x ∧ (x-1) % x.totient = 4*k+1) := by
  interval_cases k
  · exact ⟨⟨1, by decide +kernel⟩, ⟨4, by decide +kernel⟩⟩
  · exact ⟨⟨9, by decide +kernel⟩, ⟨18, by decide +kernel⟩⟩
  · exact ⟨⟨25, by decide +kernel⟩, ⟨50, by decide +kernel⟩⟩
  · exact ⟨⟨15, by decide +kernel⟩, ⟨98, by decide +kernel⟩⟩
  · exact ⟨⟨21, by decide +kernel⟩, ⟨54, by decide +kernel⟩⟩
  · exact ⟨⟨35, by decide +kernel⟩, ⟨70, by decide +kernel⟩⟩
  · exact ⟨⟨33, by decide +kernel⟩, ⟨338, by decide +kernel⟩⟩

-- Below 321², a number larger than 320 is prime iff it is coprime to 320!.
private theorem primeLarge {n : ℕ} (lo : 320 < n) (hi : n < 103041)
    (g : n.gcd (Nat.factorial 320) = 1) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm hs hd
  have root : n.sqrt < 321 := Nat.sqrt_lt.mpr hi
  have dv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 320))
  rw [g, Nat.dvd_one] at dv
  omega


-- For each k it suffices to try the small odd primes up through 293.
-- Test the predicates themselves so the kernel supplies both primality proofs.
private theorem block {start len : ℕ} (h : (List.range len).all (fun i =>
    [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
     67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
     139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any (fun p : ℕ =>
      let k := start+i
      let q := 2*k+2-p
      decide (5 ≤ p ∧ p < q ∧ p+q = 2*k+2 ∧ p.minFac = p ∧ q < 103041) &&
        (if q ≤ 320 then decide (q.minFac = q) else decide (q.gcd (Nat.factorial 320) = 1)))) = true) :
    ∀ k, start ≤ k → k < start+len →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ p < q ∧ p+q = 2*k+2 := by
  intro k lo hi
  have found := List.all_eq_true.mp h (k-start) (List.mem_range.mpr (by omega))
  dsimp only at found
  rw [show start+(k-start)=k by omega] at found
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp found
  let q := 2*k+2-p
  change (decide (5 ≤ p ∧ p < q ∧ p+q = 2*k+2 ∧ p.minFac = p ∧ q < 103041) &&
    (if q ≤ 320 then decide (q.minFac = q) else decide (q.gcd (Nat.factorial 320) = 1))) = true at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨low,lt,total,fp,cap⟩,test⟩ := hp
  refine ⟨p,q,Nat.prime_def_minFac.mpr ⟨by omega,fp⟩,?_,low,lt,total⟩
  split at test
  · exact Nat.prime_def_minFac.mpr ⟨by omega,of_decide_eq_true test⟩
  · exact primeLarge (by omega) cap (of_decide_eq_true test)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem finiteSeeds (k : ℕ) (lim : k ≤ 50000) :
    (∃ x : ℕ, 0 < x ∧ (x-1) % x.totient = 2*k) ∧
    (∃ x : ℕ, 0 < x ∧ Even x ∧ (x-1) % x.totient = 4*k+1) := by
  by_cases low : k < 7
  · exact smallSeeds k low
  have cover (i : ℕ) (hi : i < 400) : ∀ m : ℕ,
      7+125*i ≤ m → m < 7+125*i+125 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ p < q ∧ p+q = 2*m+2 := by
    interval_cases i <;> apply block (len := 125) <;> decide +kernel
  obtain ⟨p,q,pp,qq,lo,lt,eq⟩ := cover ((k-7)/125) (by omega) k (by omega) (by omega)
  exact primePair pp qq lo lt eq


/-- Odd remainders descend to a seed congruent to one modulo four. -/
theorem oddDescent (n : ℕ) (odd : n % 2 = 1)
    (seeds : ∀ k : ℕ, 4*k+1 ≤ n →
      ∃ x : ℕ, 0 < x ∧ Even x ∧ (x-1) % x.totient = 4*k+1) :
    ∃ x : ℕ, 0 < x ∧ Even x ∧ (x-1) % x.totient = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases seed : n % 4 = 1
    · simpa only [show 4*(n/4)+1 = n by omega] using seeds (n/4) (by omega)
    · obtain ⟨x,pos,even,res⟩ := ih (n/2) (by omega) (by omega)
        (fun k hk => seeds k (by omega))
      simpa only [show 2*(n/2)+1 = n by omega] using doubleWitness pos even res

/-- Every input through 100000, and every odd input through 200001, is attained. -/
theorem boundedCoverage (n : ℕ) (bound : n ≤ 100000 ∨ n % 2 = 1 ∧ n ≤ 200001) :
    ∃ x : ℕ, 0 < x ∧ (x-1) % x.totient = n := by
  by_cases odd : n % 2 = 1
  · obtain ⟨x,pos,_,res⟩ := oddDescent n odd
      (fun k hk => (finiteSeeds k (by omega)).2)
    exact ⟨x,pos,res⟩
  · simpa only [show 2*(n/2) = n by omega] using
      (finiteSeeds (n/2) (by omega)).1

end TotientRemainder

namespace OMA.R_oeis_a268597_R1_H2_R1

/-- The even remainders at indices beyond the verified range for which
the restricted prime-pair construction is unavailable. -/
def H1 : Prop := ∀ k : ℕ, 50000 < k →
  (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ p < q ∧ p+q = 2*k+2) →
  ∃ x : ℕ, 0 < x ∧ (x-1) % x.totient = 2*k

/-- The odd seeds at the same exceptional indices. Every witness is even
and hence supplies the entire chain of odd descendants. -/
def H2 : Prop := ∀ k : ℕ, 50000 < k →
  (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ p < q ∧ p+q = 2*k+2) →
  ∃ x : ℕ, 0 < x ∧ (x-1) % x.totient = 4*k+1

theorem seeds (h₁ : H1) (h₂ : H2) (k : ℕ) :
    (∃ x : ℕ, 0 < x ∧ (x-1) % x.totient = 2*k) ∧
    (∃ x : ℕ, 0 < x ∧ Even x ∧ (x-1) % x.totient = 4*k+1) := by
  by_cases small : k ≤ 50000
  · exact TotientRemainder.finiteSeeds k small
  by_cases hp : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ p < q ∧ p+q = 2*k+2
  · obtain ⟨p,q,pp,qq,lo,lt,s⟩ := hp
    exact TotientRemainder.primePair pp qq lo lt s
  · obtain ⟨x,pos,res⟩ := h₂ k (by omega) hp
    exact ⟨h₁ k (by omega) hp, x, pos, TotientRemainder.evenOfOdd res, res⟩

theorem main : H1 → H2 → OMA.R_oeis_a268597_R1.H2 := by
  intro h₁ h₂
  intro n _
  by_cases h : n % 2 = 1
  · obtain ⟨x,pos,_,res⟩ :=
      TotientRemainder.oddDescent n h (fun k _ => (seeds h₁ h₂ k).2)
    exact ⟨x,pos,res⟩
  · simpa only [show 2*(n/2) = n by omega] using (seeds h₁ h₂ (n/2)).1

/-- Both remaining hypotheses are restrictions of the original tail problem. -/
theorem residuals_iff : (H1 ∧ H2) ↔ OMA.R_oeis_a268597_R1.H2 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂
  · intro h
    constructor
    · intro k hk _
      exact h (2*k) (by omega)
    · intro k hk _
      exact h (4*k+1) (by omega)

end OMA.R_oeis_a268597_R1_H2_R1
