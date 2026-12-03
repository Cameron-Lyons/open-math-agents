import OMAReductions.R_oeis_a205649_R1

/-!
# Proof of Step H1 of `oeis-a205649.R1`

For every `B ≤ 28`, the single twin prime pair `(24159191039, 24159191041)`
has binary Hamming distance `29 > B`. We certify primality of both members via
kernel-verified Pocklington chains from base primes `{2, 67, 2647}` and compute
`hammingDist2 24159191039 24159191041 = 29` in the kernel.
-/

namespace OMA.ProofOeisA205649R1H1

open OMA.S_oeis_a205649

private def powModAux (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | _ + 1, 0 => 1 % n
  | fuel + 1, e + 1 =>
    let half := powModAux a n fuel ((e + 1) / 2)
    let sq := (half * half) % n
    if (e + 1) % 2 = 1 then (sq * (a % n)) % n else sq

private lemma powModAux_eq (a n : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → powModAux a n fuel e = (a ^ e) % n
  | 0, e, he => by
    have : e = 0 := by omega
    subst this; simp [powModAux]
  | _ + 1, 0, _ => by simp [powModAux]
  | fuel + 1, e + 1, he => by
    have hlt : (e + 1) / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    have ih := powModAux_eq a n fuel ((e + 1) / 2) hlt
    simp only [powModAux, ih]
    have split_e : e + 1 = ((e + 1) / 2) * 2 + (e + 1) % 2 := by omega
    by_cases hodd : (e + 1) % 2 = 1
    · rw [if_pos hodd]
      conv_rhs => rw [split_e, hodd, pow_add, pow_mul, pow_two, pow_one]
      simp [Nat.mul_mod]
    · rw [if_neg hodd]
      have heven : (e + 1) % 2 = 0 := by omega
      conv_rhs => rw [split_e, heven, add_zero, pow_mul, pow_two]
      simp [Nat.mul_mod]

private def powMod (a e n : ℕ) : ℕ := powModAux a n 64 e

private lemma powMod_eq (a e n : ℕ) (he : e < 2 ^ 64) : powMod a e n = (a ^ e) % n :=
  powModAux_eq a n 64 e he

private lemma prime_pow_dvd_of_dvd_mul {r d : ℕ} (hr : r.Prime) :
    ∀ k m : ℕ, d ∣ r ^ (k + 1) * m → ¬ (d ∣ r ^ k * m) → r ^ (k + 1) ∣ d
  | 0, m, hd, hnd => by
    by_cases hrd : r ∣ d
    · simpa using hrd
    · have hcop : Nat.Coprime d r := (hr.coprime_iff_not_dvd.mpr hrd).symm
      rw [pow_one, mul_comm] at hd
      rw [pow_zero, one_mul] at hnd
      exact (hnd (hcop.dvd_of_dvd_mul_right hd)).elim
  | k + 1, m, hd, hnd => by
    by_cases hrd : r ∣ d
    · obtain ⟨d', rfl⟩ := hrd
      have hd' : d' ∣ r ^ (k + 1) * m := by
        have hmul : r * d' ∣ r * (r ^ (k + 1) * m) := by
          simpa [pow_succ', mul_assoc] using hd
        exact Nat.dvd_of_mul_dvd_mul_left hr.pos hmul
      have hnd' : ¬ (d' ∣ r ^ k * m) := by
        intro h
        apply hnd
        have := Nat.mul_dvd_mul_left r h
        simpa [pow_succ', mul_assoc] using this
      have ih := prime_pow_dvd_of_dvd_mul hr k m hd' hnd'
      have := Nat.mul_dvd_mul_left r ih
      simpa [pow_succ', mul_assoc] using this
    · have hcop : Nat.Coprime d (r ^ (k + 2)) :=
        ((hr.coprime_iff_not_dvd.mpr hrd).symm).pow_right (k + 2)
      rw [mul_comm] at hd
      have hdm : d ∣ m := hcop.dvd_of_dvd_mul_right hd
      exact (hnd (dvd_mul_of_dvd_right hdm _)).elim

private lemma pock_step {N p r k a : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hr : r.Prime)
    (hk : 0 < k) (hNpos : 0 < N) (hN : N < 2 ^ 64) (hrk : (N - 1) % (r ^ k) = 0)
    (ha1 : powMod a (N - 1) N = 1)
    (hax : 2 ≤ powMod a ((N - 1) / r) N ∧ Nat.gcd (powMod a ((N - 1) / r) N - 1) N = 1) :
    r ^ k ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hN2 : 2 ≤ N := le_trans hp.two_le (Nat.le_of_dvd hNpos hpN)
  have he1 : N - 1 < 2 ^ 64 := by omega
  have he2 : (N - 1) / r < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) he1
  rw [powMod_eq _ _ _ he1] at ha1
  rw [powMod_eq _ _ _ he2] at hax
  have hpZ : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  have hpow1 : (a : ZMod p) ^ (N - 1) = 1 := by
    have hdiv := (Nat.div_add_mod (a ^ (N - 1)) N).symm
    rw [ha1] at hdiv
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) hdiv
    push_cast [hpZ] at hcast
    simpa using hcast
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hpow1
    exact zero_ne_one hpow1
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hd_p : orderOf (a : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hd_N : orderOf (a : ZMod p) ∣ N - 1 := orderOf_dvd_of_pow_eq_one hpow1
  have hnd : ¬ (orderOf (a : ZMod p) ∣ (N - 1) / r) := by
    intro hd_div
    have hpow_r : (a : ZMod p) ^ ((N - 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_div
    let rem := a ^ ((N - 1) / r) % N
    have hremZ : (rem : ZMod p) = 1 := by
      have hdiv := (Nat.div_add_mod (a ^ ((N - 1) / r)) N).symm
      have hcast := congrArg (Nat.cast : ℕ → ZMod p) hdiv
      push_cast [hpZ] at hcast
      simpa [rem] using hcast.symm.trans hpow_r
    have hsubZ : ((rem - 1 : ℕ) : ZMod p) = 0 := by
      have hge : 1 ≤ rem := by dsimp [rem]; omega
      rw [Nat.cast_sub hge, hremZ, Nat.cast_one, sub_self]
    have hp_sub : p ∣ rem - 1 := (ZMod.natCast_eq_zero_iff (rem - 1) p).mp hsubZ
    have hpg : p ∣ Nat.gcd (rem - 1) N := Nat.dvd_gcd hp_sub hpN
    change p ∣ Nat.gcd (a ^ ((N - 1) / r) % N - 1) N at hpg
    rw [hax.2] at hpg
    exact hp.ne_one (Nat.dvd_one.mp hpg)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hdvd_rk : r ^ (k' + 1) ∣ N - 1 := Nat.dvd_of_mod_eq_zero hrk
  obtain ⟨m, hm⟩ := hdvd_rk
  have hdiv_eq : (N - 1) / r = r ^ k' * m := by
    have : N - 1 = r * (r ^ k' * m) := by rw [hm, pow_succ', mul_assoc]
    rw [this, Nat.mul_div_right _ hr.pos]
  rw [hm] at hd_N
  rw [hdiv_eq] at hnd
  exact dvd_trans (prime_pow_dvd_of_dvd_mul hr k' m hd_N hnd) hd_p

private def pockFactor (steps : List (ℕ × ℕ × ℕ)) (N : ℕ) : ℕ :=
  match steps with
  | [] => 1
  | (r, k, a) :: rest =>
    let F := pockFactor rest N
    if 0 < F && decide (0 < k) && decide ((N - 1) % (r ^ k) = 0) &&
       decide (powMod a (N - 1) N = 1) && decide (2 ≤ powMod a ((N - 1) / r) N) &&
       decide (Nat.gcd (powMod a ((N - 1) / r) N - 1) N = 1) &&
       decide (Nat.gcd (r ^ k) F = 1)
    then r ^ k * F else 0

private lemma pockFactor_dvd {N p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hNpos : 0 < N) (hN : N < 2 ^ 64) :
    ∀ steps : List (ℕ × ℕ × ℕ),
      (∀ s ∈ steps, s.1.Prime) → 0 < pockFactor steps N → pockFactor steps N ∣ p - 1
  | [], _, _ => one_dvd _
  | (r, k, a) :: rest, hall, hpos => by
    unfold pockFactor at hpos ⊢
    dsimp only at hpos ⊢
    split_ifs at hpos ⊢ with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨hF, hk⟩, hrk⟩, ha1⟩, hax1⟩, hax2⟩, hcop⟩
      have hrP : r.Prime := hall (r, k, a) (by simp)
      have hd1 : r ^ k ∣ p - 1 :=
        pock_step hp hpN hrP hk hNpos hN hrk ha1 ⟨hax1, hax2⟩
      have hd2 : pockFactor rest N ∣ p - 1 :=
        pockFactor_dvd hp hpN hNpos hN rest (fun s hs => hall s (by simp [hs])) hF
      exact (Nat.coprime_iff_gcd_eq_one.mpr hcop).mul_dvd_of_dvd_of_dvd hd1 hd2
    · omega

private def checkPock (steps : List (ℕ × ℕ × ℕ)) (N : ℕ) : Bool :=
  let F := pockFactor steps N
  decide (3 ≤ N ∧ N < 2 ^ 64 ∧ 0 < F ∧ N < (F + 1) ^ 2)

private lemma checkPock_sound {steps : List (ℕ × ℕ × ℕ)} {N : ℕ}
    (hall : ∀ s ∈ steps, s.1.Prime) (h : checkPock steps N = true) : N.Prime := by
  unfold checkPock at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  rcases h with ⟨hN3, hN64, hFpos, hFsq⟩
  by_contra hnp
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hpN : N.minFac ∣ N := Nat.minFac_dvd N
  have hpsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  have hF_dvd : pockFactor steps N ∣ N.minFac - 1 :=
    pockFactor_dvd hp hpN (by omega) hN64 steps hall hFpos
  have hp2 : 2 ≤ N.minFac := hp.two_le
  have hFle : pockFactor steps N ≤ N.minFac - 1 :=
    Nat.le_of_dvd (by omega) hF_dvd
  have hFle1 : pockFactor steps N + 1 ≤ N.minFac := by omega
  nlinarith

private lemma prime_35115103 : Nat.Prime 35115103 := by
  apply checkPock_sound (steps := [(2647, 1, 2), (67, 1, 2)])
  · intro s hs
    simp at hs
    rcases hs with rfl | rfl <;> norm_num
  · decide +kernel

private lemma prime_140460413 : Nat.Prime 140460413 := by
  apply checkPock_sound (steps := [(35115103, 1, 2)])
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact prime_35115103
  · decide +kernel

private lemma prime_12079595519 : Nat.Prime 12079595519 := by
  apply checkPock_sound (steps := [(140460413, 1, 2)])
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact prime_140460413
  · decide +kernel

private lemma prime_24159191039 : Nat.Prime 24159191039 := by
  apply checkPock_sound (steps := [(12079595519, 1, 2)])
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact prime_12079595519
  · decide +kernel

private lemma prime_24159191041 : Nat.Prime 24159191041 := by
  apply checkPock_sound (steps := [(2, 29, 7)])
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    norm_num
  · decide +kernel

private lemma hamming_24159191039 :
    hammingDist2 24159191039 24159191041 = 29 := by
  decide +kernel

theorem prove_h1 : OMA.R_oeis_a205649_R1.H1 := by
  intro B hB
  refine ⟨24159191039, prime_24159191039, prime_24159191041, ?_⟩
  rw [hamming_24159191039]
  omega

end OMA.ProofOeisA205649R1H1

theorem OMA.solution : OMA.R_oeis_a205649_R1.H1 :=
  OMA.ProofOeisA205649R1H1.prove_h1
