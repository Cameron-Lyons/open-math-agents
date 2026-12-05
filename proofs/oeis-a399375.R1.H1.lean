import OMAReductions.R_oeis_a399375_R1

/-!
# Prime shifts and orbit invariants for OEIS A399375

We prove hypothesis `H1` of reduction `oeis-a399375.R1`: for every `k > 0`,
1. `A348717 k = 2 ↔ k.Prime`,
2. `A348717 (A163511 k) = 2 ↔ ∃ p, mersenne p = k`,
3. `A348717 (A163511 k) = A348717 k` holds iff `k` and `A163511 k` lie in the same `A003961`-orbit,
4. any such collision has `¬ IsSquare k` and `k.primeFactorsList.length = k.bits.count false + 1`.

For (4), we show by strong induction on `k > 0` that whenever every odd prime divides `A163511 k`
to an even power, `k % 3 = 2` if `v₂(A163511 k)` is even and `k % 3 = 1` if `v₂(A163511 k)` is odd;
hence `IsSquare (A163511 k)` forces `k % 3 = 2`, which is impossible when `IsSquare k`.
-/

namespace OMA.Proof_oeis_a399375_R1_H1

open OMA.S_oeis_a399375

private lemma nextPrime_nth (i : ℕ) :
    nextPrime (Nat.nth Nat.Prime i) = Nat.nth Nat.Prime (i + 1) := by
  unfold nextPrime
  rw [Nat.find_eq_iff]
  refine ⟨⟨?_, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)⟩, ?_⟩
  · have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    omega
  · intro m hm hcond
    rcases hcond with ⟨hge, hmp⟩
    have hcount := Nat.nth_count hmp
    set j := Nat.count Nat.Prime m
    have h1 : i < j := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      (show Nat.nth Nat.Prime i < Nat.nth Nat.Prime j by rw [hcount]; omega)
    have h2 : j < i + 1 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      (show Nat.nth Nat.Prime j < Nat.nth Nat.Prime (i + 1) by rw [hcount]; omega)
    omega

private lemma nextPrime_eq_nth {p : ℕ} (hp : p.Prime) :
    nextPrime p = Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by
  conv_lhs => rw [← Nat.nth_count hp]
  exact nextPrime_nth _

private lemma nextPrime_prime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

private lemma nextPrime_gt (p : ℕ) : p < nextPrime p := by
  unfold nextPrime
  have := (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1
  omega

private lemma nextPrime_strictMono_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    nextPrime p < nextPrime q := by
  rw [nextPrime_eq_nth hp, nextPrime_eq_nth hq]
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : Nat.count Nat.Prime p < Nat.count Nat.Prime q := by
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    rw [Nat.nth_count hp, Nat.nth_count hq]
    exact h
  omega

private lemma nextPrime_inj_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : nextPrime p = nextPrime q) : p = q := by
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact absurd h (nextPrime_strictMono_prime hp hq hlt).ne
  · rfl
  · exact absurd h.symm (nextPrime_strictMono_prime hq hp hgt).ne

private lemma A003961_pos (n : ℕ) : 0 < A003961 n := by
  unfold A003961
  apply List.prod_pos
  intro q hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact (nextPrime_prime p).pos

private lemma A003961_iterate_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < A003961^[i] n := by
  cases i with
  | zero => exact hn
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact A003961_pos _

private lemma primeFactorsList_A003961 (n : ℕ) :
    (A003961 n).primeFactorsList = n.primeFactorsList.map nextPrime := by
  have hperm : (A003961 n).primeFactorsList.Perm (n.primeFactorsList.map nextPrime) := by
    apply List.Perm.symm
    apply Nat.primeFactorsList_unique (n := A003961 n) (l := n.primeFactorsList.map nextPrime)
    · rfl
    · intro q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact nextPrime_prime p
  have hsorted1 : (A003961 n).primeFactorsList.Pairwise (· ≤ ·) :=
    (Nat.primeFactorsList_sorted _).pairwise
  have hsorted2 : (n.primeFactorsList.map nextPrime).Pairwise (· ≤ ·) := by
    have hgen : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (∀ p ∈ l, p.Prime) →
        (l.map nextPrime).Pairwise (· ≤ ·) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a l ih =>
        intro hbase hmem
        rw [List.pairwise_cons] at hbase
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih hbase.2 (fun p hp => hmem p (List.mem_cons_of_mem a hp))⟩
        intro y hy
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        have ha : a.Prime := hmem a (List.mem_cons_self ..)
        have hbp : b.Prime := hmem b (List.mem_cons_of_mem a hb)
        rcases eq_or_lt_of_le (hbase.1 b hb) with rfl | hlt
        · exact le_rfl
        · exact (nextPrime_strictMono_prime ha hbp hlt).le
    exact hgen _ (Nat.primeFactorsList_sorted n).pairwise
      (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
  exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hsorted1 hsorted2

private lemma length_primeFactorsList_A003961 (n : ℕ) :
    (A003961 n).primeFactorsList.length = n.primeFactorsList.length := by
  rw [primeFactorsList_A003961, List.length_map]

private lemma length_primeFactorsList_A003961_iterate (n i : ℕ) :
    (A003961^[i] n).primeFactorsList.length = n.primeFactorsList.length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', length_primeFactorsList_A003961, ih]

private lemma A003961_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    A003961 (a * b) = A003961 a * A003961 b := by
  unfold A003961
  have hperm := Nat.perm_primeFactorsList_mul ha.ne' hb.ne'
  rw [(hperm.map nextPrime).prod_eq, List.map_append, List.prod_append]

private lemma A003961_injective {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : A003961 a = A003961 b) : a = b := by
  have hlist : a.primeFactorsList.map nextPrime = b.primeFactorsList.map nextPrime := by
    rw [← primeFactorsList_A003961 a, ← primeFactorsList_A003961 b, h]
  have heq : a.primeFactorsList = b.primeFactorsList := by
    have hgen : ∀ l₁ l₂ : List ℕ, (∀ p ∈ l₁, p.Prime) → (∀ p ∈ l₂, p.Prime) →
        l₁.map nextPrime = l₂.map nextPrime → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ hm
        cases l₂ with
        | nil => rfl
        | cons _ _ => simp at hm
      | cons x l₁ ih =>
        intro l₂ h₁ h₂ hm
        cases l₂ with
        | nil => simp at hm
        | cons y l₂ =>
          simp only [List.map_cons, List.cons.injEq] at hm
          have hxy := nextPrime_inj_prime (h₁ x (List.mem_cons_self ..))
            (h₂ y (List.mem_cons_self ..)) hm.1
          rw [hxy, ih l₂ (fun p hp => h₁ p (List.mem_cons_of_mem _ hp))
            (fun p hp => h₂ p (List.mem_cons_of_mem _ hp)) hm.2]
    exact hgen _ _ (fun _ h => Nat.prime_of_mem_primeFactorsList h)
      (fun _ h => Nat.prime_of_mem_primeFactorsList h) hlist
  rw [← Nat.prod_primeFactorsList ha.ne', ← Nat.prod_primeFactorsList hb.ne', heq]

private lemma le_A003961 {n : ℕ} (hn : 0 < n) : n ≤ A003961 n := by
  unfold A003961
  conv_lhs => rw [← Nat.prod_primeFactorsList hn.ne']
  have hgen : ∀ l : List ℕ, l.prod ≤ (l.map nextPrime).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.prod_cons, List.map_cons]
      exact Nat.mul_le_mul (nextPrime_gt a).le ih
  exact hgen _

private lemma not_two_dvd_A003961 (n : ℕ) : ¬ 2 ∣ A003961 n := by
  intro h2
  have hmem : 2 ∈ (A003961 n).primeFactorsList :=
    (Nat.mem_primeFactorsList (A003961_pos n).ne').mpr ⟨Nat.prime_two, h2⟩
  rw [primeFactorsList_A003961] at hmem
  obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
  have hpgt : 2 ≤ p := (Nat.prime_of_mem_primeFactorsList hp).two_le
  have hlt := nextPrime_gt p
  omega

private lemma primeFactorsList_of_prime {p : ℕ} (hp : p.Prime) : p.primeFactorsList = [p] := by
  have hperm : p.primeFactorsList.Perm [p] :=
    (Nat.primeFactorsList_unique (n := p) (l := [p]) (by simp) (by simpa using hp)).symm
  exact List.perm_singleton.mp hperm

private lemma A003961_iterate_two (i : ℕ) : A003961^[i] 2 = Nat.nth Nat.Prime i := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold A003961
    rw [primeFactorsList_of_prime (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i)]
    simp [nextPrime_nth]

private lemma A348717_spec {n : ℕ} (hn : 0 < n) :
    0 < A348717 n ∧ ∃ i : ℕ, A003961^[i] (A348717 n) = n := by
  have hne : {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n}.Nonempty :=
    ⟨n, hn, 0, rfl⟩
  exact Nat.sInf_mem hne

private lemma A348717_le {n k : ℕ} (hk : 0 < k) (i : ℕ) (h : A003961^[i] k = n) :
    A348717 n ≤ k :=
  Nat.sInf_le ⟨hk, i, h⟩

private lemma A348717_A003961 {n : ℕ} (hn : 0 < n) : A348717 (A003961 n) = A348717 n := by
  apply le_antisymm
  · obtain ⟨hm_pos, i, hi⟩ := A348717_spec hn
    exact A348717_le hm_pos (i + 1) (by rw [Function.iterate_succ_apply', hi])
  · obtain ⟨hm_pos, i, hi⟩ := A348717_spec (A003961_pos n)
    cases i with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hi
      have hle1 : A348717 n ≤ n := A348717_le hn 0 rfl
      have hle2 : n ≤ A003961 n := le_A003961 hn
      omega
    | succ i =>
      rw [Function.iterate_succ_apply'] at hi
      have heq := A003961_injective (A003961_iterate_pos hm_pos i) hn hi
      exact A348717_le hm_pos i heq

private lemma A348717_iterate {n : ℕ} (hn : 0 < n) (i : ℕ) :
    A348717 (A003961^[i] n) = A348717 n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', A348717_A003961 (A003961_iterate_pos hn i), ih]

private lemma A348717_eq_self_of_two_dvd {m : ℕ} (hm : 0 < m) (h2 : 2 ∣ m) : A348717 m = m := by
  obtain ⟨hpos, i, hi⟩ := A348717_spec hm
  cases i with
  | zero => exact hi
  | succ i =>
    rw [Function.iterate_succ_apply'] at hi
    exact absurd (hi ▸ h2) (not_two_dvd_A003961 _)

private lemma A348717_eq_two_iff {k : ℕ} (hk : 0 < k) : A348717 k = 2 ↔ k.Prime := by
  constructor
  · intro h
    obtain ⟨_, i, hi⟩ := A348717_spec hk
    rw [h, A003961_iterate_two] at hi
    rw [← hi]
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  · intro hp
    have heq : A003961^[Nat.count Nat.Prime k] 2 = k := by
      rw [A003961_iterate_two, Nat.nth_count hp]
    rw [← heq, A348717_iterate (by decide : 0 < 2), A348717_eq_self_of_two_dvd (by decide) dvd_rfl]

private lemma A348717_eq_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    A348717 a = A348717 b ↔ (∃ i, A003961^[i] a = b) ∨ ∃ i, A003961^[i] b = a := by
  constructor
  · intro heq
    obtain ⟨_, i, hi⟩ := A348717_spec ha
    obtain ⟨_, j, hj⟩ := A348717_spec hb
    rw [← heq] at hj
    rcases le_total i j with hij | hji
    · left
      refine ⟨j - i, ?_⟩
      rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hj]
    · right
      refine ⟨i - j, ?_⟩
      rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hji, hi]
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (A348717_iterate ha i).symm
    · exact A348717_iterate hb i

private lemma A163511_pos (k : ℕ) : 0 < A163511 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [A163511]
    split_ifs with h1 h2
    · omega
    · have := ih (k / 2) (by omega)
      omega
    · exact A003961_pos _

private lemma A163511_even {m : ℕ} (hm : 1 ≤ m) :
    A163511 (2 * m) = 2 * A163511 m := by
  rw [A163511]
  have h1 : ¬ 2 * m ≤ 1 := by omega
  have h2 : (2 * m) % 2 = 0 := by omega
  have h3 : (2 * m) / 2 = m := by omega
  simp [h1, h2, h3]

private lemma A163511_odd {m : ℕ} (hm : 1 ≤ m) :
    A163511 (2 * m + 1) = A003961 (A163511 m) := by
  rw [A163511]
  have h1 : ¬ 2 * m + 1 ≤ 1 := by omega
  have h3 : (2 * m + 1) / 2 = m := by omega
  simp [h1, h3]

private lemma A163511_length {k : ℕ} (hk : 0 < k) :
    (A163511 k).primeFactorsList.length = k.bits.count false + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : A163511 1 = 2 := by rw [A163511]; simp
      rw [h1, primeFactorsList_of_prime Nat.prime_two]
      decide
    have hk2 : 2 ≤ k := by omega
    set m := k / 2
    have hm : 1 ≤ m := by omega
    have hmlt : m < k := by omega
    have hih := ih m hmlt (by omega)
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hrm : r = m := by omega
      subst hrm
      have hk_eq : k = 2 * m := by omega
      rw [hk_eq, A163511_even hm]
      have hperm := Nat.perm_primeFactorsList_mul (by decide : (2 : ℕ) ≠ 0) (A163511_pos m).ne'
      rw [hperm.length_eq, List.length_append, primeFactorsList_of_prime Nat.prime_two]
      have hbits : (2 * m).bits = false :: m.bits := by
        have hbm := Nat.bits_append_bit m false (by omega)
        simpa [Nat.bit] using hbm
      rw [hbits, List.count_cons_self, hih]
      simp; omega
    · have hrm : r = m := by omega
      subst hrm
      have hk_eq : k = 2 * m + 1 := by omega
      rw [hk_eq, A163511_odd hm, length_primeFactorsList_A003961, hih]
      have hbits : (2 * m + 1).bits = true :: m.bits := by simp
      rw [hbits, List.count_cons_of_ne (by decide)]

private lemma bits_count_false_eq_zero_iff {k : ℕ} (hk : 0 < k) :
    k.bits.count false = 0 ↔ ∃ p : ℕ, mersenne p = k := by
  constructor
  · intro hcount
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        exact ⟨1, rfl⟩
      set m := k / 2
      have hm : 1 ≤ m := by omega
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · exfalso
        have hk_eq : k = 2 * m := by omega
        rw [hk_eq] at hcount
        have hbits : (2 * m).bits = false :: m.bits := by
          simpa [Nat.bit] using Nat.bits_append_bit m false (by omega)
        rw [hbits, List.count_cons_self] at hcount
        omega
      · have hk_eq : k = 2 * m + 1 := by omega
        rw [hk_eq] at hcount
        have hbits : (2 * m + 1).bits = true :: m.bits := by simp
        rw [hbits, List.count_cons_of_ne (by decide)] at hcount
        obtain ⟨p, hp⟩ := ih m (by omega) (by omega) hcount
        refine ⟨p + 1, ?_⟩
        rw [mersenne] at hp ⊢
        have hpos : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ']
        omega
  · rintro ⟨p, rfl⟩
    induction p with
    | zero => simp [mersenne] at hk
    | succ p ih =>
      cases p with
      | zero => decide
      | succ p =>
        have hpos : 0 < mersenne (p + 1) := by
          rw [mersenne]
          have : 2 ≤ 2 ^ (p + 1) := by
            rw [pow_succ']
            have := Nat.one_le_pow p 2 (by decide)
            omega
          omega
        have hrec : mersenne (p + 2) = 2 * mersenne (p + 1) + 1 := by
          simp only [mersenne]
          have h1 : 1 ≤ 2 ^ (p + 1) := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ']
          omega
        rw [hrec]
        have hbits : (2 * mersenne (p + 1) + 1).bits = true :: (mersenne (p + 1)).bits := by simp
        rw [hbits, List.count_cons_of_ne (by decide)]
        exact ih hpos

private lemma prime_iff_length_primeFactorsList_eq_one {n : ℕ} (hn : 0 < n) :
    n.Prime ↔ n.primeFactorsList.length = 1 := by
  constructor
  · intro hp; rw [primeFactorsList_of_prime hp]; rfl
  · intro hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨p, hp⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
    have hnp : n = p := by
      rw [← Nat.prod_primeFactorsList hn.ne', hp, List.prod_singleton]
    rwa [hnp]

private lemma factorization_list_prod_primes {l : List ℕ} (hl : ∀ q ∈ l, q.Prime) (p : ℕ) :
    l.prod.factorization p = l.count p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    have hl' : ∀ q ∈ l, q.Prime := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hprod_ne : l.prod ≠ 0 := (List.prod_pos (fun q hq => (hl' q hq).pos)).ne'
    rw [List.prod_cons, Nat.factorization_mul ha.ne_zero hprod_ne, Finsupp.add_apply,
      ih hl', Nat.Prime.factorization ha, Finsupp.single_apply, List.count_cons]
    by_cases h : a = p
    · subst h; simp; omega
    · simp [h, beq_iff_eq]

private lemma factorization_A003961_nextPrime {n p : ℕ} (hp : p.Prime) :
    (A003961 n).factorization (nextPrime p) = n.factorization p := by
  by_cases hn : n = 0
  · subst hn; simp [A003961]
  have h1 : (A003961 n).factorization (nextPrime p) = (n.primeFactorsList.map nextPrime).count (nextPrime p) := by
    unfold A003961
    exact factorization_list_prod_primes
      (fun q hq => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq; exact nextPrime_prime r)
      (nextPrime p)
  have h2 : n.factorization p = n.primeFactorsList.count p := by
    conv_lhs => rw [← Nat.prod_primeFactorsList hn]
    exact factorization_list_prod_primes (fun q hq => Nat.prime_of_mem_primeFactorsList hq) p
  rw [h1, h2]
  have hgen : ∀ l : List ℕ, (∀ q ∈ l, q.Prime) →
      (l.map nextPrime).count (nextPrime p) = l.count p := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      have ha := hl a (List.mem_cons_self ..)
      simp only [List.map_cons, List.count_cons, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
      by_cases h : a = p
      · subst h; simp
      · have hne : nextPrime a ≠ nextPrime p := fun he => h (nextPrime_inj_prime ha hp he)
        simp [h, hne]
  exact hgen _ (fun q hq => Nat.prime_of_mem_primeFactorsList hq)

private lemma isSquare_iff_even_factorization {n : ℕ} (hn : 0 < n) :
    IsSquare n ↔ ∀ p : ℕ, p.Prime → Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p _
    have hr : r ≠ 0 := fun h => by subst h; simp at hn
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
    exact ⟨r.factorization p, rfl⟩
  · intro heven
    let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
    refine ⟨r, ?_⟩
    have hprod := Nat.prod_primeFactors_pow_factorization hn.ne'
    conv_lhs => rw [hprod]
    dsimp only [r]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨t, ht⟩ := heven p hpp
    rw [← pow_add, ht]
    congr 1
    omega

private lemma isSquare_A003961_iff {n : ℕ} (hn : 0 < n) :
    IsSquare (A003961 n) ↔ IsSquare n := by
  constructor
  · intro hsq
    rw [isSquare_iff_even_factorization hn]
    intro p hp
    rw [← factorization_A003961_nextPrime hp]
    exact (isSquare_iff_even_factorization (A003961_pos n)).mp hsq (nextPrime p) (nextPrime_prime p)
  · rintro ⟨r, rfl⟩
    have hr : 0 < r := by
      by_contra h
      have : r = 0 := by omega
      subst this; simp at hn
    exact ⟨A003961 r, A003961_mul hr hr⟩

private lemma isSquare_A003961_iterate_iff {n : ℕ} (hn : 0 < n) (i : ℕ) :
    IsSquare (A003961^[i] n) ↔ IsSquare n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', isSquare_A003961_iff (A003961_iterate_pos hn i), ih]

private lemma A163511_mod_three_of_oddPrimeEven {k : ℕ} (hk : 0 < k)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → Even ((A163511 k).factorization p)) :
    (Even ((A163511 k).factorization 2) → k % 3 = 2) ∧
    (Odd ((A163511 k).factorization 2) → k % 3 = 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have hv2 : (A163511 1).factorization 2 = 1 := by
        have h1 : A163511 1 = 2 := by rw [A163511]; simp
        rw [h1, Nat.Prime.factorization_self Nat.prime_two]
      rw [hv2]
      refine ⟨fun he => absurd he (by decide), fun _ => rfl⟩
    set m := k / 2
    have hm : 1 ≤ m := by omega
    have hmlt : m < k := by omega
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hk_eq : k = 2 * m := by omega
      rw [hk_eq] at hodd ⊢
      rw [A163511_even hm] at hodd ⊢
      have hfm : ∀ p : ℕ, p.Prime → p ≠ 2 → Even ((A163511 m).factorization p) := by
        intro p hp hp2
        have := hodd p hp hp2
        rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (A163511_pos m).ne',
          Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two,
          Finsupp.single_eq_of_ne hp2, zero_add] at this
        exact this
      have hih := ih m hmlt (by omega) hfm
      have hv2 : (2 * A163511 m).factorization 2 = (A163511 m).factorization 2 + 1 := by
        rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (A163511_pos m).ne',
          Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
        omega
      rw [hv2]
      constructor
      · intro he
        have ho : Odd ((A163511 m).factorization 2) := by
          obtain ⟨t, ht⟩ := he; exact ⟨t - 1, by omega⟩
        have := hih.2 ho
        omega
      · intro ho
        have he : Even ((A163511 m).factorization 2) := by
          obtain ⟨t, ht⟩ := ho; exact ⟨t, by omega⟩
        have := hih.1 he
        omega
    · have hk_eq : k = 2 * m + 1 := by omega
      rw [hk_eq] at hodd ⊢
      rw [A163511_odd hm] at hodd ⊢
      have hall : ∀ p : ℕ, p.Prime → Even ((A163511 m).factorization p) := by
        intro p hp
        rw [← factorization_A003961_nextPrime hp]
        have hgt : 2 < nextPrime p := lt_of_le_of_lt hp.two_le (nextPrime_gt p)
        exact hodd (nextPrime p) (nextPrime_prime p) (by omega)
      have hih := ih m hmlt (by omega) (fun p hp _ => hall p hp)
      have hm2 : m % 3 = 2 := hih.1 (hall 2 Nat.prime_two)
      have hv0 : (A003961 (A163511 m)).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_A003961 _)
      rw [hv0]
      exact ⟨fun _ => by omega, fun ho => absurd ho (by decide)⟩

private lemma not_isSquare_of_mod_three_eq_two {k : ℕ} (h : k % 3 = 2) : ¬ IsSquare k := by
  rintro ⟨r, rfl⟩
  have hmod : (r * r) % 3 = ((r % 3) * (r % 3)) % 3 := Nat.mul_mod r r 3
  rw [hmod] at h
  have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases this with hr | hr | hr <;> rw [hr] at h <;> norm_num at h

end OMA.Proof_oeis_a399375_R1_H1

theorem OMA.solution : OMA.R_oeis_a399375_R1.H1 := by
  intro k hk
  have hApos : 0 < OMA.S_oeis_a399375.A163511 k :=
    OMA.Proof_oeis_a399375_R1_H1.A163511_pos k
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.Proof_oeis_a399375_R1_H1.A348717_eq_two_iff hk
  · rw [OMA.Proof_oeis_a399375_R1_H1.A348717_eq_two_iff hApos,
      OMA.Proof_oeis_a399375_R1_H1.prime_iff_length_primeFactorsList_eq_one hApos,
      OMA.Proof_oeis_a399375_R1_H1.A163511_length hk,
      ← OMA.Proof_oeis_a399375_R1_H1.bits_count_false_eq_zero_iff hk]
    omega
  · rw [OMA.Proof_oeis_a399375_R1_H1.A348717_eq_iff hApos hk]
    exact or_comm
  · intro heq
    have horbit := (OMA.Proof_oeis_a399375_R1_H1.A348717_eq_iff hApos hk).mp heq
    constructor
    · intro hsq
      have hAsq : IsSquare (OMA.S_oeis_a399375.A163511 k) := by
        rcases horbit with ⟨i, hi⟩ | ⟨i, hi⟩
        · rw [← OMA.Proof_oeis_a399375_R1_H1.isSquare_A003961_iterate_iff hApos i, hi]
          exact hsq
        · rw [← hi, OMA.Proof_oeis_a399375_R1_H1.isSquare_A003961_iterate_iff hk i]
          exact hsq
      have hall := (OMA.Proof_oeis_a399375_R1_H1.isSquare_iff_even_factorization hApos).mp hAsq
      have hmod := (OMA.Proof_oeis_a399375_R1_H1.A163511_mod_three_of_oddPrimeEven hk
        (fun p hp _ => hall p hp)).1 (hall 2 Nat.prime_two)
      exact OMA.Proof_oeis_a399375_R1_H1.not_isSquare_of_mod_three_eq_two hmod hsq
    · rcases horbit with ⟨i, hi⟩ | ⟨i, hi⟩
      · conv_lhs => rw [← hi]
        rw [OMA.Proof_oeis_a399375_R1_H1.length_primeFactorsList_A003961_iterate,
          OMA.Proof_oeis_a399375_R1_H1.A163511_length hk]
      · rw [← OMA.Proof_oeis_a399375_R1_H1.length_primeFactorsList_A003961_iterate k i, hi,
          OMA.Proof_oeis_a399375_R1_H1.A163511_length hk]
