import OMAReductions.R_oeis_a086469_R1_H1_R1

/-! Amarnath Murthy's conjecture is recorded at https://oeis.org/A086469 .
The parent reduction already proves the three-prime conclusion in
Murthy.single_three. We also identify the least integer satisfying all of
the branch's prime-factor hypotheses. -/

namespace Murthy

private def Candidate (n : ℕ) : Prop := 1 < n ∧ n.factorization n.minFac = 1 ∧
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*p ∣ n ∧ q*q ∣ n

private theorem ordered_lower {n p q : ℕ} (hn : 1 < n) (hs : n.factorization n.minFac = 1)
    (hp : p.Prime) (hq : q.Prime) (order : p < q) (dp : p^2 ∣ n) (dq : q^2 ∣ n) :
    450 ≤ n := by
  have h0 : n ≠ 0 := by omega
  have hr : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans dp
  have hmin : n.minFac < p := by
    have left := Nat.minFac_le_of_dvd hp.two_le hpn
    have ex := (hp.pow_dvd_iff_le_factorization h0).mp dp
    by_contra! h
    have e : n.minFac = p := by omega
    rw [← e, hs] at ex
    omega
  have C : (p^2).Coprime (q^2) :=
    (((Nat.coprime_primes hp hq).mpr order.ne).pow_left 2).pow_right 2
  have D : n.minFac.Coprime (p^2*q^2) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨((Nat.coprime_primes hr hp).mpr hmin.ne).pow_right 2,
       ((Nat.coprime_primes hr hq).mpr (hmin.trans order).ne).pow_right 2⟩
  have dvd := D.mul_dvd_of_dvd_of_dvd (Nat.minFac_dvd n) (C.mul_dvd_of_dvd_of_dvd dp dq)
  have bound := Nat.le_of_dvd (show 0<n by omega) dvd
  have r2 := hr.two_le
  have p3 : 3 ≤ p := by omega
  have q5 : 5 ≤ q := by
    by_contra! contra
    have eq : q = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (eq ▸ hq)
  calc 450 = 2*(3^2*5^2) := by decide
       _ ≤ n.minFac*(p^2*q^2) := by gcongr
       _ ≤ n := bound

theorem least_single_two_squares : IsLeast {n : ℕ | Candidate n} 450 := by
  constructor
  · exact ⟨by decide, by decide +kernel, 3, 5, by decide, by decide, by decide, by decide, by decide⟩
  · rintro n ⟨hn,hs,p,q,hp,hq,hpq,dp,dq⟩
    rw [← pow_two] at dp dq
    rcases lt_or_gt_of_ne hpq with lt | gt
    · exact ordered_lower hn hs hp hq lt dp dq
    · exact ordered_lower hn hs hq hp gt dq dp

end Murthy

theorem OMA.solution : OMA.R_oeis_a086469_R1_H1_R1.H2 := by
  exact Murthy.single_three
