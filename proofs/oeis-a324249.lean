import OMAStatements.S_oeis_a324249

/- Source: https://oeis.org/A324249 (Wolfdieter Lang). Credit: @Cameron-Lyons. -/

open OMA.S_oeis_a324249 Function

private lemma fuel (n : ℕ) : ∀ a b : ℕ, n ≤ a → n ≤ b → strip a n = strip b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ha hb
    cases a <;> cases b <;> simp only [strip]
    all_goals split_ifs <;> first | rfl | solve | omega | apply ih <;> omega

private lemma partEq (n : ℕ) :
    oddPart n = if 0 < n ∧ n % 2 = 0 then oddPart (n / 2) else n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [oddPart,strip]
    split_ifs <;> first | rfl | apply fuel <;> omega

private lemma partSpec (n : ℕ) (hn : 0 < n) :
    Odd (oddPart n) ∧ ∃ k : ℕ, collatz^[k] n = oddPart n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [partEq]
    split_ifs with h
    · obtain ⟨ho, k, hk⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨ho, k+1, by simpa [iterate_succ_apply, collatz, h.2] using hk⟩
    · exact ⟨Nat.odd_iff.mpr (by omega), 0, rfl⟩

private lemma pullback {k n : ℕ} (hn : 0 < n) (h : collatz^[k] n = 1) :
    ∃ j : ℕ, step^[j] (oddPart n) = 1 := by
  induction k generalizing n with
  | zero =>
    simp at h
    exact ⟨0, by subst n; simp [partEq 1]⟩
  | succ k ih =>
    rw [iterate_succ_apply] at h
    by_cases e : n % 2 = 0
    · rw [partEq, if_pos ⟨hn,e⟩]
      apply ih (n := n / 2) (by omega)
      simpa [collatz, e] using h
    · obtain ⟨j,hj⟩ := ih (n := 3*n+1) (by omega) (by simpa [collatz, e] using h)
      exact ⟨j+1, by simpa [iterate_succ_apply, partEq n, e, step] using hj⟩

private lemma embedOrbit (k n : ℕ) (hn : Odd n) :
    Odd (step^[k] n) ∧ ∃ j : ℕ, collatz^[j] n = step^[k] n := by
  induction k with
  | zero => exact ⟨hn, 0, rfl⟩
  | succ k ih =>
    obtain ⟨ho,i,hi⟩ := ih
    obtain ⟨ho',j,hj⟩ := partSpec (3 * step^[k] n + 1) (by omega)
    rw [iterate_succ_apply']
    refine ⟨ho', j + (1 + i), ?_⟩
    rw [iterate_add_apply, iterate_add_apply, hi, iterate_one]
    simpa [collatz, Nat.odd_iff.mp ho, step] using hj


private def trace (n : ℕ) : ℕ → List ℕ → Bool
  | x, [] => decide (x < n)
  | x, y :: ys => decide (n ≤ x ∧ step x = y) && trace n y ys

private lemma checked {n x : ℕ} {ys : List ℕ} (h : trace n x ys) :
    step^[ys.length] x < n ∧ ∀ i : Fin ys.length, n ≤ step^[(i : ℕ)] x := by
  induction ys generalizing x with
  | nil => exact ⟨of_decide_eq_true h, fun i => i.elim0⟩
  | cons y ys ih =>
    obtain ⟨⟨hx, hy⟩, hw⟩ : (n ≤ x ∧ step x = y) ∧ trace n y ys := by simpa [trace] using h
    obtain ⟨hd, hn⟩ := ih hw
    refine ⟨by simpa [iterate_succ_apply, hy] using hd, ?_⟩
    intro i
    refine Fin.cases hx (fun j => ?_) i
    simpa [iterate_succ_apply, hy] using hn j

theorem OMA.solution : type_of% @OMA.S_oeis_a324249.main := by
  refine ⟨⟨?_, ?_⟩, by decide, ?_, ?_⟩
  · intro h n hn ho h5
    obtain ⟨k, hk⟩ := h n (by omega)
    obtain ⟨j, hj⟩ := pullback (by omega) hk
    rw [partEq n, if_neg (by have := Nat.odd_iff.mp ho; omega)] at hj
    have hd : ∃ i, step^[i] n < n := ⟨j, hj ▸ hn⟩
    let t := Nat.find hd
    have ht : DropsAt n t := ⟨Nat.find_spec hd, fun i => Nat.le_of_not_gt (Nat.find_min hd i.isLt)⟩
    refine ⟨t, ⟨?_,ht⟩, fun u hu => ?_⟩
    · by_contra! e
      exact ht.1.not_ge (h5 ⟨t, by omega⟩)
    · apply le_antisymm _ (Nat.find_min' hd hu.2.1)
      by_contra! e
      exact ht.1.not_ge (hu.2.2 ⟨t,e⟩)
  · intro h n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases e : n = 1
      · exact ⟨0,e⟩
      by_cases even : n % 2 = 0
      · obtain ⟨j,hj⟩ := ih (n/2) (by omega) (by omega)
        exact ⟨j+1, by simpa [iterate_succ_apply, collatz, even] using hj⟩
      have ho : Odd n := Nat.odd_iff.mpr (by omega)
      obtain ⟨i,hi⟩ : ∃ i, step^[i] n < n := by
        by_cases h5 : ∀ i : Fin 6, n ≤ step^[(i : ℕ)] n
        · obtain ⟨i,⟨_,hi⟩,_⟩ := h n (by omega) ho h5
          exact ⟨i,hi.1⟩
        · push Not at h5
          obtain ⟨i,hi⟩ := h5
          exact ⟨i,hi⟩
      obtain ⟨ho',j,hj⟩ := embedOrbit i n ho
      obtain ⟨l,hl⟩ := ih _ hi (by obtain ⟨_,he⟩ := ho'; omega)
      exact ⟨l+j, by rwa [iterate_add_apply,hj]⟩
  · exact checked (ys := [41, 31, 47, 71, 107, 161, 121, 91, 137, 103, 155, 233, 175, 263, 395, 593, 445, 167, 251, 377, 283, 425, 319, 479, 719, 1079, 1619, 2429, 911, 1367, 2051, 3077, 577, 433, 325, 61, 23]) (by decide +kernel)
  · exact checked (ys := [425, 319, 479, 719, 1079, 1619, 2429, 911, 1367, 2051, 3077, 577, 433, 325, 61]) (by decide +kernel)
