import OMAReductions.R_oeis_a379441_R1

-- Step oeis-a379441.R1.H1: hypothesis H1 of reduction oeis-a379441.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k

namespace OeisA379441H1Proof

open OMA.S_oeis_a379441

private lemma le_foldr_max : ∀ (L : List ℕ) (x : ℕ), x ∈ L → x ≤ L.foldr max 0
  | [], _, hx => by cases hx
  | y :: t, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Nat.le_max_left x (t.foldr max 0)
    · exact le_trans (le_foldr_max t x hxt) (Nat.le_max_right y (t.foldr max 0))

private lemma exists_admissible (L : List ℕ) (hh : 1 < L.headD 0) :
    {m : ℕ | m ∉ L ∧ Adm (L.headD 0) m}.Nonempty := by
  let h := L.headD 0
  have hh0 : h ≠ 0 := by omega
  let rad : ℕ := ∏ p ∈ h.primeFactors, p
  have hrad_pos : 0 < rad :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  let B : ℕ := L.foldr max 0 + h + 2
  obtain ⟨q, hqB, hqPrime⟩ := Nat.exists_infinite_primes (B + 1)
  let m : ℕ := h * rad * q
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro hmL
    have hle := le_foldr_max L m hmL
    have h1 : 1 ≤ h * rad := Nat.mul_pos (by omega) hrad_pos
    have hqm : q ≤ m := by
      dsimp only [m]
      exact Nat.le_mul_of_pos_left q h1
    omega
  · dsimp only [m]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hrad_pos) hqPrime.pos
  · have hdvd : h ∣ m := ⟨rad * q, by dsimp only [m]; ring⟩
    rw [Nat.gcd_comm, Nat.gcd_eq_left hdvd]
    omega
  · intro p hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hph : p ∣ h := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ h := Nat.le_of_dvd (by omega) hph
    have hpq : p ≠ q := by omega
    have hrad_fac : rad.factorization p = 1 := by
      dsimp only [rad]
      rw [Nat.factorization_prod (fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero),
        Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single p]
      · rw [hpPrime.factorization, Finsupp.single_eq_same]
      · intro r hr hrp
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_eq_of_ne hrp.symm]
      · intro hp'
        exact (hp' hp).elim
    have hq_fac : q.factorization p = 0 := by
      rw [hqPrime.factorization, Finsupp.single_eq_of_ne hpq]
    have hm_fac : m.factorization p = h.factorization p + 1 := by
      dsimp only [m]
      rw [Nat.factorization_mul (mul_ne_zero hh0 hrad_pos.ne') hqPrime.ne_zero,
        Nat.factorization_mul hh0 hrad_pos.ne', Finsupp.add_apply, Finsupp.add_apply,
        hrad_fac, hq_fac, add_zero]
    rw [hm_fac]
    push_cast
    have : ((h.factorization p : ℤ) + 1 - (h.factorization p : ℤ)) = 1 := by ring
    rw [this]
    rfl

private lemma next_spec (L : List ℕ) (hh : 1 < L.headD 0) :
    0 < next L ∧ next L ∉ L := by
  have hmem := Nat.sInf_mem (exists_admissible L hh)
  exact ⟨hmem.2.1, hmem.1⟩

private lemma terms_inv : ∀ k : ℕ, 1 < (terms k).headD 0 ∧ 1 ∈ terms k
  | 0 => by
    refine ⟨?_, ?_⟩
    · decide
    · simp [terms]
  | k + 1 => by
    obtain ⟨hh, h1⟩ := terms_inv k
    obtain ⟨hpos, hnot⟩ := next_spec (terms k) hh
    have hne1 : next (terms k) ≠ 1 := fun he => hnot (he ▸ h1)
    refine ⟨?_, ?_⟩
    · change 1 < next (terms k)
      omega
    · exact List.mem_cons_of_mem _ h1

end OeisA379441H1Proof

theorem OMA.solution : OMA.R_oeis_a379441_R1.H1 := by
  intro k
  exact OeisA379441H1Proof.next_spec (OMA.S_oeis_a379441.terms k)
    (OeisA379441H1Proof.terms_inv k).1
