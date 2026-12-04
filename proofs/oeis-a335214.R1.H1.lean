import OMAReductions.R_oeis_a335214_R1

/-!
# Existence of a valid sequence for OEIS A335214 (step R1.H1)

We construct an explicit strictly increasing positive sequence `seq`:
`seq 0 = 10`, `seq 1 = 21`, `seq 2 = 42`, and `seq (k + 3) = seq (k + 2) + seq (k + 1)` for `k ≥ 0`.
Its adjacent remainders are `21 % 10 = 1`, `42 % 21 = 0` (whose decimal digits concatenate to `[1, 0]`,
the decimal digits of `seq 0 = 10`), and `seq (k + 3) % seq (k + 2) = seq (k + 1)` for all `k ≥ 0`.
Hence `digitStr (rem seq) (K + 2) = digitStr seq (K + 1)` for every `K`, so every pair of finite
digit-string prefixes is comparable under `<+:`.
-/

namespace A335214Existence

open OMA.S_oeis_a335214

private def fib21 : ℕ → ℕ
  | 0 => 21
  | 1 => 42
  | k + 2 => fib21 (k + 1) + fib21 k

private def seq : ℕ → ℕ
  | 0 => 10
  | k + 1 => fib21 k

private lemma fib21_bounds (k : ℕ) : 21 ≤ fib21 k ∧ fib21 k < fib21 (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [fib21]
    omega

private lemma seq_pos (i : ℕ) : 0 < seq i := by
  cases i with
  | zero => decide
  | succ k =>
    have := (fib21_bounds k).1
    simp only [seq]
    omega

private lemma seq_lt_succ (i : ℕ) : seq i < seq (i + 1) := by
  cases i with
  | zero => decide
  | succ k => exact (fib21_bounds k).2

private lemma seq_strictMono : StrictMono seq :=
  strictMono_nat_of_lt_succ seq_lt_succ

private lemma rem_seq_eq_mod (i : ℕ) : rem seq i = seq (i + 1) % seq i := by
  have hle : seq i ≤ seq (i + 1) := (seq_lt_succ i).le
  simp only [rem, max_eq_right hle, min_eq_left hle]

private lemma rem_seq_add_two (k : ℕ) : rem seq (k + 2) = seq (k + 1) := by
  rw [rem_seq_eq_mod]
  change (fib21 (k + 1) + fib21 k) % fib21 (k + 1) = fib21 k
  rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (fib21_bounds k).2]

private lemma digitStr_succ (g : ℕ → ℕ) (n : ℕ) :
    digitStr g (n + 1) = digitStr g n ++ dig (g n) := by
  simp [digitStr, List.range_succ]

private lemma digitStr_prefix_of_le (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    digitStr g a <+: digitStr g b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact List.prefix_rfl
  | succ b ih =>
    rcases Nat.of_le_succ h with hab | rfl
    · rw [digitStr_succ]
      exact (ih hab).trans (List.prefix_append _ _)
    · exact List.prefix_rfl

private lemma digitStr_rem_add_two (K : ℕ) :
    digitStr (rem seq) (K + 2) = digitStr seq (K + 1) := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [show K + 1 + 2 = (K + 2) + 1 by omega, digitStr_succ, ih, rem_seq_add_two K,
      ← digitStr_succ]

private theorem seq_valid : Valid seq := by
  refine ⟨seq_pos, seq_strictMono.injective, ?_⟩
  intro N M
  match M with
  | 0 =>
    right
    change [] <+: digitStr seq N
    exact List.nil_prefix
  | 1 =>
    cases N with
    | zero =>
      left
      change [] <+: digitStr (rem seq) 1
      exact List.nil_prefix
    | succ n =>
      right
      have h1 : digitStr (rem seq) 1 <+: digitStr seq 1 := by decide
      exact h1.trans (digitStr_prefix_of_le seq (by omega : 1 ≤ n + 1))
  | K + 2 =>
    rw [digitStr_rem_add_two K]
    rcases le_total N (K + 1) with hle | hge
    · exact Or.inl (digitStr_prefix_of_le seq hle)
    · exact Or.inr (digitStr_prefix_of_le seq hge)

end A335214Existence

theorem OMA.solution : OMA.R_oeis_a335214_R1.H1 :=
  ⟨A335214Existence.seq, A335214Existence.seq_valid⟩
