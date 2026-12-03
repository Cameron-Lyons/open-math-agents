import OMAReductions.R_oeis_a033502_R1

/-! Bound the contribution of proper powers in the three linear factors of
Chernick's construction. Below 256 T^5, a power with exponent at least five
has base below 4 T. Its exponent is eventually below T/32. Each pair of
base and exponent gives at most one index in each progression. -/

open Finset Filter

private lemma exponent_cutoff :
    ∃ M : ℕ, ∀ s ≥ M, 256 * 64^5 * s^5 < 2^s := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / (256 * 64 ^ 5)))
  refine ⟨M, fun s hs => ?_⟩
  have h := hM s hs
  change (s : ℝ)^5 / 2^s < 1 / (256 * 64^5) at h
  have hh := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp h
  rw [one_mul, mul_comm] at hh
  exact_mod_cast hh

theorem OMA.solution : OMA.R_oeis_a033502_R1.H2 := by
  classical
  obtain ⟨M, hM⟩ := exponent_cutoff
  refine ⟨32 * (M + 1), ?_⟩
  intro T hT
  let s := T / 32
  have hs : M ≤ s := by dsimp [s]; omega
  have hTs : T ≤ 64 * s := by dsimp [s]; omega
  have small : 256 * T^5 < 2^s := by
    calc
      256 * T^5 ≤ 256 * (64*s)^5 := by gcongr
      _ = 256 * 64^5 * s^5 := by ring
      _ < 2^s := hM s hs
  let pairs := (range (4*T)) ×ˢ (range s)
  let values (a b : ℕ) := pairs.image fun u : ℕ × ℕ => (u.1 ^ u.2 - b) / a
  have cover : ((range (T^5)).filter fun n => ∃ p e : ℕ, 2 ≤ p ∧ 5 ≤ e ∧
        (p^e = 6 * (14*n+13)+1 ∨ p^e = 12 * (14*n+13)+1 ∨ p^e = 18 * (14*n+13)+1)) ⊆
      (values 84 79 ∪ values 168 157) ∪ values 252 235 := by
    intro n hn
    obtain ⟨hN, p, e, hp, he, eqn⟩ := mem_filter.mp hn
    have hnT := mem_range.mp hN
    have hx : p^e < 256 * T^5 := by rcases eqn with h|h|h <;> omega
    have hpT : p < 4*T := by
      by_contra! h
      have hpow : (4*T)^5 ≤ p^e :=
        (Nat.pow_le_pow_left h 5).trans (Nat.pow_le_pow_right (by omega) he)
      rw [mul_pow] at hpow
      norm_num at hpow
      omega
    have hes : e < s := by
      by_contra! h
      have := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_le_pow_left hp e)
      omega
    have hpe : (p,e) ∈ pairs := mem_product.mpr ⟨mem_range.mpr hpT, mem_range.mpr hes⟩
    have place (a b : ℕ) (h : (p^e - b) / a = n) : n ∈ values a b :=
      mem_image.mpr ⟨(p,e), hpe, h⟩
    simp only [mem_union]
    rcases eqn with h|h|h
    · exact Or.inl (Or.inl (place 84 79 (by omega)))
    · exact Or.inl (Or.inr (place 168 157 (by omega)))
    · exact Or.inr (place 252 235 (by omega))
  have size (a b : ℕ) : (values a b).card ≤ 4*T*s := by
    calc
      _ ≤ pairs.card := card_image_le
      _ = _ := by simp [pairs]
  have total := card_le_card cover
  have h₁ := card_union_le (values 84 79) (values 168 157)
  have h₂ := card_union_le (values 84 79 ∪ values 168 157) (values 252 235)
  have h₃ := size 84 79
  have h₄ := size 168 157
  have h₅ := size 252 235
  have hcap : 24 * s ≤ T := by dsimp [s]; omega
  calc
    _ ≤ 6 * (4*T*s) := by omega
    _ = T * (24*s) := by ring
    _ ≤ T * T := Nat.mul_le_mul_left _ hcap
    _ = T^2 := by ring
