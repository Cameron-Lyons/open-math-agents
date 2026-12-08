import OMAReductions.R_oeis_a122707_R1
import Mathlib

/-!
# Proof of `oeis-a122707.R1.H1`: Witnesses for `2 < n ≤ 16` in OEIS A122707

For each `n ∈ {3, ..., 16}`, exhibits an explicit block of 8 consecutive primes
`q₀ < q₁ < ... < q₇` and a prime `p` such that `∑ i, qᵢ² = 2^n * p`.

Primality of all 126 witness primes (and their recursive factors) is kernel-certified via
Lucas/Pratt certificates using modular exponentiation `powMod`. Every integer strictly
between consecutive primes in each block is certified composite by an explicit proper
divisor, giving `Nat.nth Nat.Prime (Nat.count Nat.Prime q₀ + i) = qᵢ` without counting
primes below `q₀`.
-/

namespace OMA_A122707_H1

open OMA.S_oeis_a122707

/-- Fuel-bounded binary modular exponentiation (`base^exp % mod`). -/
private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e == 0 then acc
    else powModAux fuel ((b * b) % m) (e / 2) m (if e % 2 == 1 then (acc * b) % m else acc)

private def powMod (b e m : ℕ) : ℕ := powModAux 32 (b % m) e m (1 % m)

private lemma powModAux_spec : ∀ fuel b e m acc, e < 2 ^ fuel →
    powModAux fuel b e m acc % m = (acc * b ^ e) % m
  | 0, b, e, m, acc, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powModAux]
  | fuel + 1, b, e, m, acc, he => by
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0; simp
    · rw [if_neg (by simp [he0])]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModAux_spec fuel _ (e / 2) m _ hdiv_lt]
      have hpow_mod : ((b * b) % m) ^ (e / 2) % m = (b ^ (2 * (e / 2))) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases hodd : e % 2 = 1
      · rw [if_pos (by simp [hodd])]
        calc ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m
            = ((acc * b) % m % m * (((b * b) % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod]
          _ = ((acc * b) % m * (b ^ (2 * (e / 2)) % m)) % m := by rw [Nat.mod_mod, hpow_mod]
          _ = (acc * b * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by
              congr 1; rw [mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      · rw [if_neg (by simp [hodd])]
        calc (acc * ((b * b) % m) ^ (e / 2)) % m
            = (acc % m * (((b * b) % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod]
          _ = (acc % m * (b ^ (2 * (e / 2)) % m)) % m := by rw [hpow_mod]
          _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by
              congr 1; congr 1; congr 1; omega

private lemma powMod_eq {b e m : ℕ} (hm : 1 < m) (he : e < 2 ^ 32) :
    powMod b e m = b ^ e % m := by
  unfold powMod
  have hlt : powModAux 32 (b % m) e m (1 % m) < m := by
    have haux : ∀ fuel x y acc, acc < m → powModAux fuel x y m acc < m := by
      intro fuel
      induction fuel with
      | zero => intro x y acc hacc; simpa [powModAux] using hacc
      | succ fuel ih =>
        intro x y acc hacc
        unfold powModAux
        split_ifs with h1 h2
        · exact hacc
        · exact ih _ _ _ (Nat.mod_lt _ (by omega))
        · exact ih _ _ _ hacc
    exact haux 32 (b % m) e (1 % m) (Nat.mod_lt _ (by omega))
  rw [← Nat.mod_eq_of_lt hlt, powModAux_spec 32 (b % m) e m (1 % m) he]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

/-- Lucas/Pratt primality test: if `a^(p-1) ≡ 1 (mod p)` and `a^((p-1)/q) ≢ 1 (mod p)` for
every prime factor `q` of `p - 1` (witnessed by `fs.prod = p - 1`), then `p.Prime`. -/
private lemma lucas_prime {p a : ℕ} {fs : List (ℕ × ℕ)} (hp2 : 2 ≤ p) (hp32 : p < 2 ^ 32)
    (hfac : (fs.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hprimes : ∀ x ∈ fs, x.1.Prime)
    (hpow1 : powMod a (p - 1) p = 1)
    (hpowq : ∀ x ∈ fs, powMod a ((p - 1) / x.1) p ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hpow1_mod : a ^ (p - 1) % p = 1 := (powMod_eq (by omega) (by omega)).symm.trans hpow1
  have hpow1_z : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm, ZMod.natCast_eq_natCast_iff']
    simpa [Nat.mod_eq_of_lt (show 1 < p by omega)] using hpow1_mod
  have ha_unit : IsUnit (a : ZMod p) :=
    isUnit_iff_exists_inv.mpr ⟨(a : ZMod p) ^ (p - 2), by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hpow1_z]⟩
  obtain ⟨u, hu⟩ := ha_unit
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext
    simpa [hu] using hpow1_z
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    obtain ⟨m, hm⟩ := hord_dvd
    by_cases hm1 : m = 1
    · rw [hm1, mul_one] at hm; exact hm.symm
    · exfalso
      have hm_pos : 0 < m := by by_contra h0; simp [show m = 0 by omega] at hm; omega
      have hqP : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hqm : m.minFac ∣ m := Nat.minFac_dvd m
      have hqp : m.minFac ∣ (fs.map (fun x => x.1 ^ x.2)).prod := by
        rw [hfac, hm]; exact dvd_mul_of_dvd_right hqm _
      have hmem : ∃ x ∈ fs, m.minFac = x.1 := by
        have haux : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1.Prime) →
            m.minFac ∣ (l.map (fun x => x.1 ^ x.2)).prod → ∃ x ∈ l, m.minFac = x.1 := by
          intro l
          induction l with
          | nil => intro _ hd; exact absurd (Nat.eq_one_of_dvd_one hd) hqP.ne_one
          | cons x xs ih =>
            intro hpr hd
            rw [List.map_cons, List.prod_cons] at hd
            rcases hqP.dvd_mul.mp hd with h1 | h2
            · have hq1 := hqP.dvd_of_dvd_pow h1
              have hxP := hpr x List.mem_cons_self
              exact ⟨x, List.mem_cons_self, (hxP.eq_one_or_self_of_dvd _ hq1).resolve_left hqP.ne_one⟩
            · obtain ⟨y, hy, hyq⟩ := ih (fun z hz => hpr z (List.mem_cons_of_mem x hz)) h2
              exact ⟨y, List.mem_cons_of_mem x hy, hyq⟩
        exact haux fs hprimes hqp
      obtain ⟨x, hxfs, hxq⟩ := hmem
      have hord_div : orderOf u ∣ (p - 1) / x.1 := by
        obtain ⟨r, hr⟩ := hqm
        refine ⟨r, ?_⟩
        have h1 : p - 1 = orderOf u * r * x.1 := by rw [hm, hr, ← hxq]; ring
        rw [h1, Nat.mul_div_cancel _ (hprimes x hxfs).pos]
      have hpowq_z : (a : ZMod p) ^ ((p - 1) / x.1) = 1 := by
        rw [← hu, ← Units.val_pow_eq_pow_val, orderOf_dvd_iff_pow_eq_one.mp hord_div, Units.val_one]
      have hpowq_mod : a ^ ((p - 1) / x.1) % p = 1 := by
        rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm, ZMod.natCast_eq_natCast_iff'] at hpowq_z
        simpa [Nat.mod_eq_of_lt (show 1 < p by omega)] using hpowq_z
      have hdiv_lt : (p - 1) / x.1 < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      exact hpowq x hxfs ((powMod_eq (by omega) hdiv_lt).trans hpowq_mod)
  have hcard_le : p - 1 ≤ Fintype.card (ZMod p)ˣ := by
    rw [← hord_eq]
    exact Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
  rw [ZMod.card_units_eq_totient] at hcard_le
  have hsub : (Finset.range p).filter p.Coprime ⊆ Finset.Ico 1 p := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    rw [Finset.mem_Ico]
    refine ⟨?_, hd.1⟩
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.coprime_zero_right] at hd
    omega
  have heq : (Finset.range p).filter p.Coprime = Finset.Ico 1 p :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Ico, ← Nat.totient]; exact hcard_le)
  by_contra hnp
  have hd := Nat.minFac_dvd p
  have hd_prime := Nat.minFac_prime (show p ≠ 1 by omega)
  have hd_lt : p.minFac < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) (fun h => hnp (h ▸ hd_prime))
  have hmem : p.minFac ∈ (Finset.range p).filter p.Coprime := by
    rw [heq, Finset.mem_Ico]; exact ⟨hd_prime.pos, hd_lt⟩
  have hcop : p.Coprime p.minFac := (Finset.mem_filter.mp hmem).2
  have hd1 : p.minFac ∣ 1 := by
    have := Nat.dvd_gcd hd (dvd_refl p.minFac)
    rwa [hcop.gcd_eq_one] at this
  exact hd_prime.ne_one (Nat.eq_one_of_dvd_one hd1)

private lemma not_prime_of_dvd {m d : ℕ} (hd1 : 1 < d) (hdm : d < m) (hmod : m % d = 0) : ¬ m.Prime := by
  intro hp
  have h := (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)).resolve_left (by omega)
  omega

/-- If `qs` is a strictly increasing list of 8 primes with all intermediate integers composite,
then `blockSum (Nat.count Nat.Prime (qs 0)) = ∑ i : Fin 8, (qs i) ^ 2`. -/
private lemma exists_k_of_consec_block (qs : Fin 8 → ℕ)
    (hp : ∀ i : Fin 8, (qs i).Prime)
    (hlt : ∀ i : Fin 7, qs ⟨i.val, by omega⟩ < qs ⟨i.val + 1, by omega⟩)
    (hgap : ∀ i : Fin 7, ∀ m, qs ⟨i.val, by omega⟩ < m → m < qs ⟨i.val + 1, by omega⟩ → ¬ m.Prime) :
    ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
  let k := Nat.count Nat.Prime (qs 0)
  have hcnt : ∀ t : ℕ, (ht : t < 8) → Nat.count Nat.Prime (qs ⟨t, ht⟩) = k + t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hlt_t := hlt ⟨t, by omega⟩
      have hfilt : (Finset.range (qs ⟨t + 1, ht⟩)).filter Nat.Prime =
          insert (qs ⟨t, by omega⟩) ((Finset.range (qs ⟨t, by omega⟩)).filter Nat.Prime) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hmlt, hmP⟩
          by_cases h1 : m < qs ⟨t, by omega⟩
          · exact Or.inr ⟨h1, hmP⟩
          · by_cases h2 : m = qs ⟨t, by omega⟩
            · exact Or.inl h2
            · exact absurd hmP (hgap ⟨t, by omega⟩ m (show qs ⟨t, by omega⟩ < m by omega) hmlt)
        · rintro (rfl | ⟨hmlt, hmP⟩)
          · exact ⟨hlt_t, hp ⟨t, by omega⟩⟩
          · exact ⟨lt_trans hmlt hlt_t, hmP⟩
      have hnm : qs ⟨t, by omega⟩ ∉ (Finset.range (qs ⟨t, by omega⟩)).filter Nat.Prime := by simp
      rw [Nat.count_eq_card_filter_range, hfilt, Finset.card_insert_of_notMem hnm,
        ← Nat.count_eq_card_filter_range, hprev]
      omega
  refine ⟨k, ?_⟩
  unfold blockSum
  have hnth : ∀ i : Fin 8, Nat.nth Nat.Prime (k + i.val) = qs i := fun i => by
    have hc := hcnt i.val i.isLt
    simpa [hc] using Nat.nth_count (hp i)
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (Nat.nth Nat.Prime (k + i)) ^ 2) 8]
  exact Finset.sum_congr rfl (fun i _ => by rw [hnth i])

private lemma p_2 : (2 : ℕ).Prime := Nat.prime_two
private lemma p_3 : (3 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact p_2
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; decide
private lemma p_5 : (5 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact p_2
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; decide
private lemma p_7 : (7 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_3
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_11 : (11 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (5, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_5
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_13 : (13 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_3
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_17 : (17 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 4)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact p_2
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; decide
private lemma p_19 : (19 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_3
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_23 : (23 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (11, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_11
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_29 : (29 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (7, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_31 : (31 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (5, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_37 : (37 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_3
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_41 : (41 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 3), (5, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_5
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_43 : (43 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (7, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_47 : (47 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (23, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_23
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_53 : (53 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (13, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_13
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_59 : (59 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (29, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_29
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_61 : (61 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 1), (5, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_67 : (67 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 1), (11, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_11
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_71 : (71 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 1), (5, 1), (7, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_73 : (73 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 3), (3, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_3
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_97 : (97 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 5), (3, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_3
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_113 : (113 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 4), (7, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_163 : (163 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 4)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_3
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_83 : (83 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (41, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_41
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_167 : (167 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (83, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_83
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_173 : (173 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (43, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_43
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_89 : (89 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (11, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_11
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_179 : (179 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (89, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_89
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_181 : (181 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 2), (5, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_191 : (191 : ℕ).Prime := by
  refine lucas_prime (a := 19) (fs := [(2, 1), (5, 1), (19, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_19
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_193 : (193 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 6), (3, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_3
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_197 : (197 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (7, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_131 : (131 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (5, 1), (13, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_13
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_263 : (263 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (131, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_131
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_269 : (269 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (67, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_67
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_271 : (271 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 1), (3, 3), (5, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_277 : (277 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 2), (3, 1), (23, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_23
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_281 : (281 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (5, 1), (7, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_283 : (283 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (47, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_47
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_293 : (293 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (73, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_73
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_307 : (307 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (3, 2), (17, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_17
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_311 : (311 : ℕ).Prime := by
  refine lucas_prime (a := 17) (fs := [(2, 1), (5, 1), (31, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_31
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_313 : (313 : ℕ).Prime := by
  refine lucas_prime (a := 10) (fs := [(2, 3), (3, 1), (13, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_79 : (79 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (13, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_317 : (317 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (79, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_79
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_331 : (331 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (11, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_11
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_337 : (337 : ℕ).Prime := by
  refine lucas_prime (a := 10) (fs := [(2, 4), (3, 1), (7, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_347 : (347 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (173, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_173
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_1531 : (1531 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (17, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_17
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_3079 : (3079 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 1), (3, 4), (19, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_19
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_3083 : (3083 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (23, 1), (67, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_23
    · exact p_67
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_3089 : (3089 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 4), (193, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_193
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_3109 : (3109 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 2), (3, 1), (7, 1), (37, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
    · exact p_37
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_1559 : (1559 : ℕ).Prime := by
  refine lucas_prime (a := 19) (fs := [(2, 1), (19, 1), (41, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_19
    · exact p_41
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_3119 : (3119 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 1), (1559, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_1559
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_3121 : (3121 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 4), (3, 1), (5, 1), (13, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_13
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_3137 : (3137 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 6), (7, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_3163 : (3163 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (17, 1), (31, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_17
    · exact p_31
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_6397 : (6397 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 1), (13, 1), (41, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
    · exact p_41
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_8179 : (8179 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 1), (29, 1), (47, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_29
    · exact p_47
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_9029 : (9029 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (37, 1), (61, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_37
    · exact p_61
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_9041 : (9041 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 4), (5, 1), (113, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_113
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_137 : (137 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (17, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_17
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_9043 : (9043 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (137, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_11
    · exact p_137
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_9049 : (9049 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 3), (3, 1), (13, 1), (29, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
    · exact p_29
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_647 : (647 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (17, 1), (19, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_17
    · exact p_19
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_9059 : (9059 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (7, 1), (647, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_647
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_151 : (151 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 1), (3, 1), (5, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_1511 : (1511 : ℕ).Prime := by
  refine lucas_prime (a := 11) (fs := [(2, 1), (5, 1), (151, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_151
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_9067 : (9067 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (1511, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_1511
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_101 : (101 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (5, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_5
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_9091 : (9091 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (101, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_101
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_9103 : (9103 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 1), (3, 1), (37, 1), (41, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_37
    · exact p_41
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_9857 : (9857 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 7), (7, 1), (11, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_11
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_127 : (127 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 2), (7, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_31751 : (31751 : ℕ).Prime := by
  refine lucas_prime (a := 11) (fs := [(2, 1), (5, 3), (127, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_127
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_31769 : (31769 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 3), (11, 1), (19, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_11
    · exact p_19
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_353 : (353 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 5), (11, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_11
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_31771 : (31771 : ℕ).Prime := by
  refine lucas_prime (a := 10) (fs := [(2, 1), (3, 2), (5, 1), (353, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_353
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_1987 : (1987 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 1), (331, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_331
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_31793 : (31793 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 4), (1987, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_1987
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_1223 : (1223 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (13, 1), (47, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_13
    · exact p_47
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_31799 : (31799 : ℕ).Prime := by
  refine lucas_prime (a := 11) (fs := [(2, 1), (13, 1), (1223, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_13
    · exact p_1223
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_31817 : (31817 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (41, 1), (97, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_41
    · exact p_97
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_419 : (419 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (11, 1), (19, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_11
    · exact p_19
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_15923 : (15923 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (19, 1), (419, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_19
    · exact p_419
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_31847 : (31847 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (15923, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_15923
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_1327 : (1327 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (13, 1), (17, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
    · exact p_17
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_31849 : (31849 : ℕ).Prime := by
  refine lucas_prime (a := 14) (fs := [(2, 3), (3, 1), (1327, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_1327
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_78101 : (78101 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (5, 2), (11, 1), (71, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_11
    · exact p_71
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_78121 : (78121 : ℕ).Prime := by
  refine lucas_prime (a := 11) (fs := [(2, 3), (3, 2), (5, 1), (7, 1), (31, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_7
    · exact p_31
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
private lemma p_257 : (257 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 8)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact p_2
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; decide
private lemma p_9767 : (9767 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (19, 1), (257, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_19
    · exact p_257
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_78137 : (78137 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (9767, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_9767
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_241 : (241 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 4), (3, 1), (5, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_1447 : (1447 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (241, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_241
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_78139 : (78139 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 3), (1447, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_1447
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_78157 : (78157 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 2), (3, 2), (13, 1), (167, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
    · exact p_167
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_1861 : (1861 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (31, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_31
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_78163 : (78163 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (1861, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
    · exact p_1861
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_78167 : (78167 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (11, 2), (17, 1), (19, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_11
    · exact p_17
    · exact p_19
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_3257 : (3257 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (11, 1), (37, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_11
    · exact p_37
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_19543 : (19543 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (3257, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_3257
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_78173 : (78173 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (19543, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_19543
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_107 : (107 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (53, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_53
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_643 : (643 : ℕ).Prime := by
  refine lucas_prime (a := 11) (fs := [(2, 1), (3, 1), (107, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_107
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_83591 : (83591 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 1), (5, 1), (13, 1), (643, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_13
    · exact p_643
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_20899 : (20899 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 5), (43, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_43
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_83597 : (83597 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (20899, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_20899
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_373 : (373 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 1), (31, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_31
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_1493 : (1493 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (373, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_373
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_83609 : (83609 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (7, 1), (1493, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_1493
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_83617 : (83617 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 5), (3, 1), (13, 1), (67, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
    · exact p_67
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_83621 : (83621 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (5, 1), (37, 1), (113, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_37
    · exact p_113
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_83639 : (83639 : ℕ).Prime := by
  refine lucas_prime (a := 19) (fs := [(2, 1), (19, 1), (31, 1), (71, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_19
    · exact p_31
    · exact p_71
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_83641 : (83641 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 3), (3, 1), (5, 1), (17, 1), (41, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_17
    · exact p_41
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
private lemma p_6971 : (6971 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (5, 1), (17, 1), (41, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_17
    · exact p_41
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_83653 : (83653 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 2), (3, 1), (6971, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_6971
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_114649 : (114649 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 3), (3, 1), (17, 1), (281, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_17
    · exact p_281
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_199 : (199 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 2), (11, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_11
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_3583 : (3583 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 2), (199, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_199
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_57329 : (57329 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 4), (3583, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_3583
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_114659 : (114659 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (57329, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_57329
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_114661 : (114661 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 2), (5, 1), (7, 2), (13, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_7
    · exact p_13
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
private lemma p_11467 : (11467 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (3, 2), (7, 2), (13, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
    · exact p_13
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_114671 : (114671 : ℕ).Prime := by
  refine lucas_prime (a := 13) (fs := [(2, 1), (5, 1), (11467, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_11467
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_114679 : (114679 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 1), (3, 2), (23, 1), (277, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_23
    · exact p_277
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_114689 : (114689 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 14), (7, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_3823 : (3823 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (7, 2), (13, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
    · exact p_13
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_114691 : (114691 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (3823, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_3823
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_1103 : (1103 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (19, 1), (29, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_19
    · exact p_29
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_114713 : (114713 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (13, 1), (1103, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_13
    · exact p_1103
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_151381 : (151381 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 2), (3, 2), (5, 1), (29, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_29
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_547 : (547 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (13, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
    · exact p_13
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_5471 : (5471 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 1), (5, 1), (547, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_547
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_273551 : (273551 : ℕ).Prime := by
  refine lucas_prime (a := 11) (fs := [(2, 1), (5, 2), (5471, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_5471
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_103 : (103 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (3, 1), (17, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_17
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_273569 : (273569 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 5), (83, 1), (103, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_83
    · exact p_103
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_273601 : (273601 : ℕ).Prime := by
  refine lucas_prime (a := 17) (fs := [(2, 6), (3, 2), (5, 2), (19, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_19
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_273613 : (273613 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 1), (151, 2)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_151
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_349 : (349 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 1), (29, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_29
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_273617 : (273617 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 4), (7, 2), (349, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_349
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_1021 : (1021 : ℕ).Prime := by
  refine lucas_prime (a := 10) (fs := [(2, 2), (3, 1), (5, 1), (17, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_17
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_273629 : (273629 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (67, 1), (1021, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_67
    · exact p_1021
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_6841 : (6841 : ℕ).Prime := by
  refine lucas_prime (a := 22) (fs := [(2, 3), (3, 2), (5, 1), (19, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_19
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_273641 : (273641 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (5, 1), (6841, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_6841
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_773 : (773 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (193, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_193
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_273643 : (273643 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (59, 1), (773, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_59
    · exact p_773
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_4111 : (4111 : ℕ).Prime := by
  refine lucas_prime (a := 12) (fs := [(2, 1), (3, 1), (5, 1), (137, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_137
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_320659 : (320659 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 1), (13, 1), (4111, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_13
    · exact p_4111
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_720257 : (720257 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 7), (17, 1), (331, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_17
    · exact p_331
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_409 : (409 : ℕ).Prime := by
  refine lucas_prime (a := 21) (fs := [(2, 3), (3, 1), (17, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_17
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_1637 : (1637 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (409, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_409
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_720281 : (720281 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 3), (5, 1), (11, 1), (1637, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_11
    · exact p_1637
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_120047 : (120047 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 1), (193, 1), (311, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_193
    · exact p_311
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_720283 : (720283 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 1), (120047, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_120047
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_720289 : (720289 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 5), (3, 2), (41, 1), (61, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_41
    · exact p_61
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_139 : (139 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (3, 1), (23, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_23
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_2591 : (2591 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (37, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_7
    · exact p_37
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_720299 : (720299 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (139, 1), (2591, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_139
    · exact p_2591
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_720301 : (720301 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (3, 1), (5, 2), (7, 4)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_72031 : (72031 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (7, 4)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_7
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_720311 : (720311 : ℕ).Prime := by
  refine lucas_prime (a := 7) (fs := [(2, 1), (5, 1), (72031, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_72031
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_443 : (443 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (13, 1), (17, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_13
    · exact p_17
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_720319 : (720319 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (271, 1), (443, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_271
    · exact p_443
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_1999 : (1999 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 3), (37, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_37
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_3414293 : (3414293 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (7, 1), (61, 1), (1999, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_61
    · exact p_1999
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_41413 : (41413 : ℕ).Prime := by
  refine lucas_prime (a := 6) (fs := [(2, 2), (3, 1), (7, 1), (17, 1), (29, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_7
    · exact p_17
    · exact p_29
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
private lemma p_993913 : (993913 : ℕ).Prime := by
  refine lucas_prime (a := 11) (fs := [(2, 3), (3, 1), (41413, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_41413
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_5963479 : (5963479 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 1), (993913, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_993913
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_8513 : (8513 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 6), (7, 1), (19, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_19
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_987509 : (987509 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 2), (29, 1), (8513, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_29
    · exact p_8513
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_7900073 : (7900073 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 3), (987509, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_987509
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_326369 : (326369 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 5), (7, 1), (31, 1), (47, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_31
    · exact p_47
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_652739 : (652739 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (326369, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2
    · exact p_326369
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
private lemma p_9138347 : (9138347 : ℕ).Prime := by
  refine lucas_prime (a := 2) (fs := [(2, 1), (7, 1), (652739, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_7
    · exact p_652739
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_25684961 : (25684961 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 5), (5, 1), (7, 1), (17, 1), (19, 1), (71, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_5
    · exact p_7
    · exact p_17
    · exact p_19
    · exact p_71
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private lemma p_1777 : (1777 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 4), (3, 1), (37, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_37
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
private lemma p_159931 : (159931 : ℕ).Prime := by
  refine lucas_prime (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (1777, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_5
    · exact p_1777
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
private lemma p_126665353 : (126665353 : ℕ).Prime := by
  refine lucas_prime (a := 5) (fs := [(2, 3), (3, 2), (11, 1), (159931, 1)]) (by decide) (by decide) (by rfl) ?_ (by rfl) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2
    · exact p_3
    · exact p_11
    · exact p_159931
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

private def checkDivs (a : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (1 < d ∧ d < a ∧ a % d = 0) && checkDivs (a + 1) ds

private lemma gap_from_divs : ∀ (a : ℕ) (ds : List ℕ),
    checkDivs a ds = true → ∀ m, a ≤ m → m < a + ds.length → ¬ m.Prime
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | a, d :: ds, h, m, h1, h2 => by
    rw [checkDivs, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hm : m = a
    · subst hm; exact not_prime_of_dvd h.1.1 h.1.2.1 h.1.2.2
    · exact gap_from_divs (a + 1) ds h.2 m (by omega) (by simp at h2; omega)

private lemma case_3 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 3 * p := by
  let qs : Fin 8 → ℕ := ![23, 29, 31, 37, 41, 43, 47, 53]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_23
      · exact p_29
      · exact p_31
      · exact p_37
      · exact p_41
      · exact p_43
      · exact p_47
      · exact p_53
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 23 < m at hm1; change m < 29 at hm2
        have hchk : checkDivs 24 [2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 24 [2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 29 < m at hm1; change m < 31 at hm2
        have hchk : checkDivs 30 [2] = true := by rfl
        exact gap_from_divs 30 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 31 < m at hm1; change m < 37 at hm2
        have hchk : checkDivs 32 [2, 3, 2, 5, 2] = true := by rfl
        exact gap_from_divs 32 [2, 3, 2, 5, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 37 < m at hm1; change m < 41 at hm2
        have hchk : checkDivs 38 [2, 3, 2] = true := by rfl
        exact gap_from_divs 38 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 41 < m at hm1; change m < 43 at hm2
        have hchk : checkDivs 42 [2] = true := by rfl
        exact gap_from_divs 42 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 43 < m at hm1; change m < 47 at hm2
        have hchk : checkDivs 44 [2, 3, 2] = true := by rfl
        exact gap_from_divs 44 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 47 < m at hm1; change m < 53 at hm2
        have hchk : checkDivs 48 [2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 48 [2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 1531, p_1531, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_4 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 4 * p := by
  let qs : Fin 8 → ℕ := ![3, 5, 7, 11, 13, 17, 19, 23]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_3
      · exact p_5
      · exact p_7
      · exact p_11
      · exact p_13
      · exact p_17
      · exact p_19
      · exact p_23
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 3 < m at hm1; change m < 5 at hm2
        have hchk : checkDivs 4 [2] = true := by rfl
        exact gap_from_divs 4 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 5 < m at hm1; change m < 7 at hm2
        have hchk : checkDivs 6 [2] = true := by rfl
        exact gap_from_divs 6 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 7 < m at hm1; change m < 11 at hm2
        have hchk : checkDivs 8 [2, 3, 2] = true := by rfl
        exact gap_from_divs 8 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 11 < m at hm1; change m < 13 at hm2
        have hchk : checkDivs 12 [2] = true := by rfl
        exact gap_from_divs 12 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 13 < m at hm1; change m < 17 at hm2
        have hchk : checkDivs 14 [2, 3, 2] = true := by rfl
        exact gap_from_divs 14 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 17 < m at hm1; change m < 19 at hm2
        have hchk : checkDivs 18 [2] = true := by rfl
        exact gap_from_divs 18 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 19 < m at hm1; change m < 23 at hm2
        have hchk : checkDivs 20 [2, 3, 2] = true := by rfl
        exact gap_from_divs 20 [2, 3, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 97, p_97, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_5 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 5 * p := by
  let qs : Fin 8 → ℕ := ![163, 167, 173, 179, 181, 191, 193, 197]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_163
      · exact p_167
      · exact p_173
      · exact p_179
      · exact p_181
      · exact p_191
      · exact p_193
      · exact p_197
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 163 < m at hm1; change m < 167 at hm2
        have hchk : checkDivs 164 [2, 3, 2] = true := by rfl
        exact gap_from_divs 164 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 167 < m at hm1; change m < 173 at hm2
        have hchk : checkDivs 168 [2, 13, 2, 3, 2] = true := by rfl
        exact gap_from_divs 168 [2, 13, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 173 < m at hm1; change m < 179 at hm2
        have hchk : checkDivs 174 [2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 174 [2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 179 < m at hm1; change m < 181 at hm2
        have hchk : checkDivs 180 [2] = true := by rfl
        exact gap_from_divs 180 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 181 < m at hm1; change m < 191 at hm2
        have hchk : checkDivs 182 [2, 3, 2, 5, 2, 11, 2, 3, 2] = true := by rfl
        exact gap_from_divs 182 [2, 3, 2, 5, 2, 11, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 191 < m at hm1; change m < 193 at hm2
        have hchk : checkDivs 192 [2] = true := by rfl
        exact gap_from_divs 192 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 193 < m at hm1; change m < 197 at hm2
        have hchk : checkDivs 194 [2, 3, 2] = true := by rfl
        exact gap_from_divs 194 [2, 3, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 8179, p_8179, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_6 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 6 * p := by
  let qs : Fin 8 → ℕ := ![263, 269, 271, 277, 281, 283, 293, 307]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_263
      · exact p_269
      · exact p_271
      · exact p_277
      · exact p_281
      · exact p_283
      · exact p_293
      · exact p_307
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 263 < m at hm1; change m < 269 at hm2
        have hchk : checkDivs 264 [2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 264 [2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 269 < m at hm1; change m < 271 at hm2
        have hchk : checkDivs 270 [2] = true := by rfl
        exact gap_from_divs 270 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 271 < m at hm1; change m < 277 at hm2
        have hchk : checkDivs 272 [2, 3, 2, 5, 2] = true := by rfl
        exact gap_from_divs 272 [2, 3, 2, 5, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 277 < m at hm1; change m < 281 at hm2
        have hchk : checkDivs 278 [2, 3, 2] = true := by rfl
        exact gap_from_divs 278 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 281 < m at hm1; change m < 283 at hm2
        have hchk : checkDivs 282 [2] = true := by rfl
        exact gap_from_divs 282 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 283 < m at hm1; change m < 293 at hm2
        have hchk : checkDivs 284 [2, 3, 2, 7, 2, 17, 2, 3, 2] = true := by rfl
        exact gap_from_divs 284 [2, 3, 2, 7, 2, 17, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 293 < m at hm1; change m < 307 at hm2
        have hchk : checkDivs 294 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] = true := by rfl
        exact gap_from_divs 294 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 9857, p_9857, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_7 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 7 * p := by
  let qs : Fin 8 → ℕ := ![293, 307, 311, 313, 317, 331, 337, 347]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_293
      · exact p_307
      · exact p_311
      · exact p_313
      · exact p_317
      · exact p_331
      · exact p_337
      · exact p_347
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 293 < m at hm1; change m < 307 at hm2
        have hchk : checkDivs 294 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] = true := by rfl
        exact gap_from_divs 294 [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 307 < m at hm1; change m < 311 at hm2
        have hchk : checkDivs 308 [2, 3, 2] = true := by rfl
        exact gap_from_divs 308 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 311 < m at hm1; change m < 313 at hm2
        have hchk : checkDivs 312 [2] = true := by rfl
        exact gap_from_divs 312 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 313 < m at hm1; change m < 317 at hm2
        have hchk : checkDivs 314 [2, 3, 2] = true := by rfl
        exact gap_from_divs 314 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 317 < m at hm1; change m < 331 at hm2
        have hchk : checkDivs 318 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] = true := by rfl
        exact gap_from_divs 318 [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 331 < m at hm1; change m < 337 at hm2
        have hchk : checkDivs 332 [2, 3, 2, 5, 2] = true := by rfl
        exact gap_from_divs 332 [2, 3, 2, 5, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 337 < m at hm1; change m < 347 at hm2
        have hchk : checkDivs 338 [2, 3, 2, 11, 2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 338 [2, 3, 2, 11, 2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 6397, p_6397, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_8 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 8 * p := by
  let qs : Fin 8 → ℕ := ![43, 47, 53, 59, 61, 67, 71, 73]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_43
      · exact p_47
      · exact p_53
      · exact p_59
      · exact p_61
      · exact p_67
      · exact p_71
      · exact p_73
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 43 < m at hm1; change m < 47 at hm2
        have hchk : checkDivs 44 [2, 3, 2] = true := by rfl
        exact gap_from_divs 44 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 47 < m at hm1; change m < 53 at hm2
        have hchk : checkDivs 48 [2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 48 [2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 53 < m at hm1; change m < 59 at hm2
        have hchk : checkDivs 54 [2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 54 [2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 59 < m at hm1; change m < 61 at hm2
        have hchk : checkDivs 60 [2] = true := by rfl
        exact gap_from_divs 60 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 61 < m at hm1; change m < 67 at hm2
        have hchk : checkDivs 62 [2, 3, 2, 5, 2] = true := by rfl
        exact gap_from_divs 62 [2, 3, 2, 5, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 67 < m at hm1; change m < 71 at hm2
        have hchk : checkDivs 68 [2, 3, 2] = true := by rfl
        exact gap_from_divs 68 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 71 < m at hm1; change m < 73 at hm2
        have hchk : checkDivs 72 [2] = true := by rfl
        exact gap_from_divs 72 [2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 113, p_113, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_9 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 9 * p := by
  let qs : Fin 8 → ℕ := ![3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_3079
      · exact p_3083
      · exact p_3089
      · exact p_3109
      · exact p_3119
      · exact p_3121
      · exact p_3137
      · exact p_3163
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 3079 < m at hm1; change m < 3083 at hm2
        have hchk : checkDivs 3080 [2, 3, 2] = true := by rfl
        exact gap_from_divs 3080 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 3083 < m at hm1; change m < 3089 at hm2
        have hchk : checkDivs 3084 [2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 3084 [2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 3089 < m at hm1; change m < 3109 at hm2
        have hchk : checkDivs 3090 [2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2] = true := by rfl
        exact gap_from_divs 3090 [2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 3109 < m at hm1; change m < 3119 at hm2
        have hchk : checkDivs 3110 [2, 3, 2, 11, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 3110 [2, 3, 2, 11, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 3119 < m at hm1; change m < 3121 at hm2
        have hchk : checkDivs 3120 [2] = true := by rfl
        exact gap_from_divs 3120 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 3121 < m at hm1; change m < 3137 at hm2
        have hchk : checkDivs 3122 [2, 3, 2, 5, 2, 53, 2, 3, 2, 31, 2, 13, 2, 3, 2] = true := by rfl
        exact gap_from_divs 3122 [2, 3, 2, 5, 2, 53, 2, 3, 2, 31, 2, 13, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 3137 < m at hm1; change m < 3163 at hm2
        have hchk : checkDivs 3138 [2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2] = true := by rfl
        exact gap_from_divs 3138 [2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 151381, p_151381, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_10 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 10 * p := by
  let qs : Fin 8 → ℕ := ![31751, 31769, 31771, 31793, 31799, 31817, 31847, 31849]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_31751
      · exact p_31769
      · exact p_31771
      · exact p_31793
      · exact p_31799
      · exact p_31817
      · exact p_31847
      · exact p_31849
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 31751 < m at hm1; change m < 31769 at hm2
        have hchk : checkDivs 31752 [2, 113, 2, 3, 2, 11, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 31752 [2, 113, 2, 3, 2, 11, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 31769 < m at hm1; change m < 31771 at hm2
        have hchk : checkDivs 31770 [2] = true := by rfl
        exact gap_from_divs 31770 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 31771 < m at hm1; change m < 31793 at hm2
        have hchk : checkDivs 31772 [2, 3, 2, 5, 2, 43, 2, 3, 2, 61, 2, 37, 2, 3, 2, 7, 2, 83, 2, 3, 2] = true := by rfl
        exact gap_from_divs 31772 [2, 3, 2, 5, 2, 43, 2, 3, 2, 61, 2, 37, 2, 3, 2, 7, 2, 83, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 31793 < m at hm1; change m < 31799 at hm2
        have hchk : checkDivs 31794 [2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 31794 [2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 31799 < m at hm1; change m < 31817 at hm2
        have hchk : checkDivs 31800 [2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 29, 2, 3, 2] = true := by rfl
        exact gap_from_divs 31800 [2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 29, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 31817 < m at hm1; change m < 31847 at hm2
        have hchk : checkDivs 31818 [2, 47, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 139, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 31818 [2, 47, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 139, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 31847 < m at hm1; change m < 31849 at hm2
        have hchk : checkDivs 31848 [2] = true := by rfl
        exact gap_from_divs 31848 [2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 7900073, p_7900073, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_11 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 11 * p := by
  let qs : Fin 8 → ℕ := ![9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_9029
      · exact p_9041
      · exact p_9043
      · exact p_9049
      · exact p_9059
      · exact p_9067
      · exact p_9091
      · exact p_9103
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 9029 < m at hm1; change m < 9041 at hm2
        have hchk : checkDivs 9030 [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 9030 [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 9041 < m at hm1; change m < 9043 at hm2
        have hchk : checkDivs 9042 [2] = true := by rfl
        exact gap_from_divs 9042 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 9043 < m at hm1; change m < 9049 at hm2
        have hchk : checkDivs 9044 [2, 3, 2, 83, 2] = true := by rfl
        exact gap_from_divs 9044 [2, 3, 2, 83, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 9049 < m at hm1; change m < 9059 at hm2
        have hchk : checkDivs 9050 [2, 3, 2, 11, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 9050 [2, 3, 2, 11, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 9059 < m at hm1; change m < 9067 at hm2
        have hchk : checkDivs 9060 [2, 13, 2, 3, 2, 5, 2] = true := by rfl
        exact gap_from_divs 9060 [2, 13, 2, 3, 2, 5, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 9067 < m at hm1; change m < 9091 at hm2
        have hchk : checkDivs 9068 [2, 3, 2, 47, 2, 43, 2, 3, 2, 29, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 61, 2] = true := by rfl
        exact gap_from_divs 9068 [2, 3, 2, 47, 2, 43, 2, 3, 2, 29, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 61, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 9091 < m at hm1; change m < 9103 at hm2
        have hchk : checkDivs 9092 [2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2] = true := by rfl
        exact gap_from_divs 9092 [2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 320659, p_320659, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_12 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 12 * p := by
  let qs : Fin 8 → ℕ := ![114649, 114659, 114661, 114671, 114679, 114689, 114691, 114713]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_114649
      · exact p_114659
      · exact p_114661
      · exact p_114671
      · exact p_114679
      · exact p_114689
      · exact p_114691
      · exact p_114713
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 114649 < m at hm1; change m < 114659 at hm2
        have hchk : checkDivs 114650 [2, 3, 2, 7, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 114650 [2, 3, 2, 7, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 114659 < m at hm1; change m < 114661 at hm2
        have hchk : checkDivs 114660 [2] = true := by rfl
        exact gap_from_divs 114660 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 114661 < m at hm1; change m < 114671 at hm2
        have hchk : checkDivs 114662 [2, 3, 2, 5, 2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 114662 [2, 3, 2, 5, 2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 114671 < m at hm1; change m < 114679 at hm2
        have hchk : checkDivs 114672 [2, 13, 2, 3, 2, 41, 2] = true := by rfl
        exact gap_from_divs 114672 [2, 13, 2, 3, 2, 41, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 114679 < m at hm1; change m < 114689 at hm2
        have hchk : checkDivs 114680 [2, 3, 2, 73, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 114680 [2, 3, 2, 73, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 114689 < m at hm1; change m < 114691 at hm2
        have hchk : checkDivs 114690 [2] = true := by rfl
        exact gap_from_divs 114690 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 114691 < m at hm1; change m < 114713 at hm2
        have hchk : checkDivs 114692 [2, 3, 2, 5, 2, 11, 2, 3, 2, 23, 2, 19, 2, 3, 2, 251, 2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 114692 [2, 3, 2, 5, 2, 11, 2, 3, 2, 23, 2, 19, 2, 3, 2, 251, 2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 25684961, p_25684961, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_13 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 13 * p := by
  let qs : Fin 8 → ℕ := ![78101, 78121, 78137, 78139, 78157, 78163, 78167, 78173]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_78101
      · exact p_78121
      · exact p_78137
      · exact p_78139
      · exact p_78157
      · exact p_78163
      · exact p_78167
      · exact p_78173
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 78101 < m at hm1; change m < 78121 at hm2
        have hchk : checkDivs 78102 [2, 83, 2, 3, 2, 37, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 191, 2] = true := by rfl
        exact gap_from_divs 78102 [2, 83, 2, 3, 2, 37, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 191, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 78121 < m at hm1; change m < 78137 at hm2
        have hchk : checkDivs 78122 [2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2] = true := by rfl
        exact gap_from_divs 78122 [2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 78137 < m at hm1; change m < 78139 at hm2
        have hchk : checkDivs 78138 [2] = true := by rfl
        exact gap_from_divs 78138 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 78139 < m at hm1; change m < 78157 at hm2
        have hchk : checkDivs 78140 [2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 31, 2, 3, 2, 5, 2] = true := by rfl
        exact gap_from_divs 78140 [2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 31, 2, 3, 2, 5, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 78157 < m at hm1; change m < 78163 at hm2
        have hchk : checkDivs 78158 [2, 3, 2, 47, 2] = true := by rfl
        exact gap_from_divs 78158 [2, 3, 2, 47, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 78163 < m at hm1; change m < 78167 at hm2
        have hchk : checkDivs 78164 [2, 3, 2] = true := by rfl
        exact gap_from_divs 78164 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 78167 < m at hm1; change m < 78173 at hm2
        have hchk : checkDivs 78168 [2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 78168 [2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 5963479, p_5963479, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_14 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 14 * p := by
  let qs : Fin 8 → ℕ := ![83591, 83597, 83609, 83617, 83621, 83639, 83641, 83653]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_83591
      · exact p_83597
      · exact p_83609
      · exact p_83617
      · exact p_83621
      · exact p_83639
      · exact p_83641
      · exact p_83653
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 83591 < m at hm1; change m < 83597 at hm2
        have hchk : checkDivs 83592 [2, 179, 2, 3, 2] = true := by rfl
        exact gap_from_divs 83592 [2, 179, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 83597 < m at hm1; change m < 83609 at hm2
        have hchk : checkDivs 83598 [2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 83598 [2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 83609 < m at hm1; change m < 83617 at hm2
        have hchk : checkDivs 83610 [2, 11, 2, 3, 2, 5, 2] = true := by rfl
        exact gap_from_divs 83610 [2, 11, 2, 3, 2, 5, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 83617 < m at hm1; change m < 83621 at hm2
        have hchk : checkDivs 83618 [2, 3, 2] = true := by rfl
        exact gap_from_divs 83618 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 83621 < m at hm1; change m < 83639 at hm2
        have hchk : checkDivs 83622 [2, 17, 2, 3, 2, 241, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 83622 [2, 17, 2, 3, 2, 241, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 83639 < m at hm1; change m < 83641 at hm2
        have hchk : checkDivs 83640 [2] = true := by rfl
        exact gap_from_divs 83640 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 83641 < m at hm1; change m < 83653 at hm2
        have hchk : checkDivs 83642 [2, 3, 2, 5, 2, 233, 2, 3, 2, 23, 2] = true := by rfl
        exact gap_from_divs 83642 [2, 3, 2, 5, 2, 233, 2, 3, 2, 23, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 3414293, p_3414293, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_15 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 15 * p := by
  let qs : Fin 8 → ℕ := ![720257, 720281, 720283, 720289, 720299, 720301, 720311, 720319]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_720257
      · exact p_720281
      · exact p_720283
      · exact p_720289
      · exact p_720299
      · exact p_720301
      · exact p_720311
      · exact p_720319
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 720257 < m at hm1; change m < 720281 at hm2
        have hchk : checkDivs 720258 [2, 653, 2, 3, 2, 373, 2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 89, 2, 3, 2] = true := by rfl
        exact gap_from_divs 720258 [2, 653, 2, 3, 2, 373, 2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 89, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 720281 < m at hm1; change m < 720283 at hm2
        have hchk : checkDivs 720282 [2] = true := by rfl
        exact gap_from_divs 720282 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 720283 < m at hm1; change m < 720289 at hm2
        have hchk : checkDivs 720284 [2, 3, 2, 659, 2] = true := by rfl
        exact gap_from_divs 720284 [2, 3, 2, 659, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 720289 < m at hm1; change m < 720299 at hm2
        have hchk : checkDivs 720290 [2, 3, 2, 7, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 720290 [2, 3, 2, 7, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 720299 < m at hm1; change m < 720301 at hm2
        have hchk : checkDivs 720300 [2] = true := by rfl
        exact gap_from_divs 720300 [2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 720301 < m at hm1; change m < 720311 at hm2
        have hchk : checkDivs 720302 [2, 3, 2, 5, 2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 720302 [2, 3, 2, 5, 2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 720311 < m at hm1; change m < 720319 at hm2
        have hchk : checkDivs 720312 [2, 11, 2, 3, 2, 13, 2] = true := by rfl
        exact gap_from_divs 720312 [2, 11, 2, 3, 2, 13, 2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 126665353, p_126665353, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma case_16 : ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ 16 * p := by
  let qs : Fin 8 → ℕ := ![273551, 273569, 273601, 273613, 273617, 273629, 273641, 273643]
  have hblock : ∃ k : ℕ, blockSum k = ∑ i : Fin 8, (qs i) ^ 2 := by
    apply exists_k_of_consec_block qs
    · intro i; fin_cases i
      · exact p_273551
      · exact p_273569
      · exact p_273601
      · exact p_273613
      · exact p_273617
      · exact p_273629
      · exact p_273641
      · exact p_273643
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · intro m hm1 hm2; change 273551 < m at hm1; change m < 273569 at hm2
        have hchk : checkDivs 273552 [2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 71, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 273552 [2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 71, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 273569 < m at hm1; change m < 273601 at hm2
        have hchk : checkDivs 273570 [2, 317, 2, 3, 2, 5, 2, 79, 2, 3, 2, 7, 2, 59, 2, 3, 2, 47, 2, 137, 2, 3, 2, 41, 2, 5, 2, 3, 2, 107, 2] = true := by rfl
        exact gap_from_divs 273570 [2, 317, 2, 3, 2, 5, 2, 79, 2, 3, 2, 7, 2, 59, 2, 3, 2, 47, 2, 137, 2, 3, 2, 41, 2, 5, 2, 3, 2, 107, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 273601 < m at hm1; change m < 273613 at hm2
        have hchk : checkDivs 273602 [2, 3, 2, 5, 2, 419, 2, 3, 2, 13, 2] = true := by rfl
        exact gap_from_divs 273602 [2, 3, 2, 5, 2, 419, 2, 3, 2, 13, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 273613 < m at hm1; change m < 273617 at hm2
        have hchk : checkDivs 273614 [2, 3, 2] = true := by rfl
        exact gap_from_divs 273614 [2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 273617 < m at hm1; change m < 273629 at hm2
        have hchk : checkDivs 273618 [2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2] = true := by rfl
        exact gap_from_divs 273618 [2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 273629 < m at hm1; change m < 273641 at hm2
        have hchk : checkDivs 273630 [2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2] = true := by rfl
        exact gap_from_divs 273630 [2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2] hchk m (by omega) (by simp; omega)
      · intro m hm1 hm2; change 273641 < m at hm1; change m < 273643 at hm2
        have hchk : checkDivs 273642 [2] = true := by rfl
        exact gap_from_divs 273642 [2] hchk m (by omega) (by simp; omega)
  obtain ⟨k, hk⟩ := hblock
  refine ⟨k, 9138347, p_9138347, ?_⟩
  rw [hk]; simp only [qs, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

lemma main_H1 : OMA.R_oeis_a122707_R1.H1 := by
  intro n hn1 hn2
  interval_cases n
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16

end OMA_A122707_H1

theorem OMA.solution : OMA.R_oeis_a122707_R1.H1 := OMA_A122707_H1.main_H1
