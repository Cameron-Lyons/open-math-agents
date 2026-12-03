import OMAReductions.R_oeis_a308641_R1

-- Credit: @Cameron-Lyons
/-! Certifies the finite part of Sun's first A308641 conjecture (https://oeis.org/A308641).
A set bit records a represented integer. Shifting once for each pentagonal
summand combines both signs of the pentagonal indices with the permitted squares. -/

namespace PentagonalRepresentations
open OMA.S_oeis_a308641

private def pent (z : ℤ) : ℤ := z * (3*z+1) / 2

private theorem pent_bounds (z : ℤ) : z ≤ pent z ∧ -z ≤ pent z := by
  dsimp [pent]
  have hh : 0 ≤ z*(z+1) := by
    by_cases h : 0 ≤ z
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have ht : 0 ≤ z*(z-1) := by
    by_cases h : 1 ≤ z
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hu : 2*z ≤ z*(3*z+1) := by nlinarith [sq_nonneg z]
  have hv : 2*(-z) ≤ z*(3*z+1) := by nlinarith
  omega

private theorem count_pos {n A B : ℕ} {C D : ℤ} (h : P n A B C D) : 0 < a n := by
  unfold a
  apply (Set.ncard_pos ?_).mpr ⟨(A,B,C,D),h⟩
  apply (Set.Finite.prod (Set.finite_Iic n) ((Set.finite_Iic n).prod
    ((Set.finite_Icc (-(n:ℤ)) (n:ℤ)).prod (Set.finite_Icc (-(n:ℤ)) (n:ℤ))))).subset
  rintro ⟨i,j,c,d⟩ ⟨he,_⟩
  change (((2 ^ i * 5 ^ j : ℕ) : ℤ)^2 + pent c + pent d) = n at he
  obtain ⟨hc,hc'⟩ := pent_bounds c
  obtain ⟨hd,hd'⟩ := pent_bounds d
  have hc0 : 0 ≤ pent c := by omega
  have hd0 : 0 ≤ pent d := by omega
  have hs : (2^i * 5^j : ℕ)^2 ≤ n := by exact_mod_cast (show ((2^i*5^j : ℕ):ℤ)^2 ≤ n by omega)
  have hpow : 2^i * 5^j ≤ n := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (2^i*5^j)]
  have hi := Nat.le_mul_of_pos_right (2^i) (pow_pos (by decide : 0 < (5:ℕ)) j)
  have hj := Nat.le_mul_of_pos_left (5^j) (pow_pos (by decide : 0 < (2:ℕ)) i)
  have hii := i.lt_two_pow_self
  have hjj := j.lt_pow_self (by decide : 1 < 5)
  change i ≤ n ∧ j ≤ n ∧ (-(n:ℤ) ≤ c ∧ c ≤ n) ∧ (-(n:ℤ) ≤ d ∧ d ≤ n)
  have hz := sq_nonneg ((2^i*5^j : ℕ):ℤ)
  omega

private def shifts {α : Type} (value : α → ℕ) (word : ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (word <<< value x) ||| shifts value word xs

private theorem shifts_sound {α : Type} {value : α → ℕ} {word n : ℕ} {xs : List α}
    (h : (shifts value word xs).testBit n = true) :
    ∃ x : α, ∃ m : ℕ, n = value x + m ∧ word.testBit m = true := by
  induction xs with
  | nil => simp [shifts] at h
  | cons x xs ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · have ⟨hle,hbit⟩ : value x ≤ n ∧ word.testBit (n-value x) = true := by simpa using h
      exact ⟨x,n-value x,by omega,hbit⟩
    · exact ih h

private def square (e : ℕ × ℕ) : ℕ := (2^e.1 * 5^e.2)^2
private def exponents : List (ℕ × ℕ) :=
  ((List.range 7).flatMap fun i => (List.range 3).map fun j => (i,j)).filter
    fun e => square e ≤ 10000
private def signedIndex (k : ℕ) : ℤ := (k:ℤ)-82
private def offset (k : ℕ) : ℕ := (pent (signedIndex k)).toNat
private def seeds := shifts square 1 exponents
private def onePent := shifts offset seeds (List.range 165)
private def covered := shifts offset onePent (List.range 165)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem certificate : (covered >>> 1) % 2^10000 = 2^10000-1 := by decide +kernel

private theorem exists_rep {n : ℕ} (hn : 0 < n) (hb : n ≤ 10000) :
    ∃ i j : ℕ, ∃ c d : ℤ, P n i j c d := by
  have i0 : n-1 < 10000 := by omega
  have hh := congrArg (fun x : ℕ => x.testBit (n-1)) certificate
  have hbit : covered.testBit n = true := by
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      i0, decide_true, Bool.true_and, show n-1+1=n by omega, show 1+(n-1)=n by omega] using hh
  obtain ⟨c,v,hc,hv⟩ := shifts_sound (value:=offset) (word:=onePent) (xs:=List.range 165) hbit
  obtain ⟨d,t,hd,ht⟩ := shifts_sound (value:=offset) (word:=seeds) (xs:=List.range 165) hv
  obtain ⟨⟨i,j⟩,u,hs,hu⟩ := shifts_sound (value:=square) (word:=1) (xs:=exponents) ht
  have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hu
  have cast_offset (k : ℕ) : (offset k : ℤ) = pent (signedIndex k) := by
    obtain ⟨h1,h2⟩ := pent_bounds (signedIndex k)
    exact Int.toNat_of_nonneg (by omega)
  have eqn : ((2^i * 5^j : ℕ):ℤ)^2 + pent (signedIndex c) + pent (signedIndex d) = n := by
    have hn' : n = offset c + (offset d + (2^i * 5^j)^2) := by
      subst u
      simp [hc, hd, hs, square]
    rw [hn', Nat.cast_add, Nat.cast_add, Nat.cast_pow, cast_offset, cast_offset]
    ring
  by_cases ord : pent (signedIndex c) ≤ pent (signedIndex d)
  · exact ⟨i,j,signedIndex c,signedIndex d,eqn,ord⟩
  · refine ⟨i,j,signedIndex d,signedIndex c,?_,le_of_not_ge ord⟩
    change _ + pent (signedIndex d) + pent (signedIndex c) = n
    linarith

end PentagonalRepresentations

theorem OMA.solution : OMA.R_oeis_a308641_R1.H1 := by
  intro n hn hb
  obtain ⟨i,j,c,d,h⟩ := PentagonalRepresentations.exists_rep hn hb
  exact PentagonalRepresentations.count_pos h
