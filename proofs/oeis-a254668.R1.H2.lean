import OMAReductions.R_oeis_a254668_R1

-- Step oeis-a254668.R1.H2: hypothesis H2 of reduction oeis-a254668.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ n : ℕ,   n ∈ ({0, 5, 13, 14, 20, 112, 125} : Finset ℕ) → a n = 1

namespace OeisA254668H2Proof

open OMA.S_oeis_a254668

private lemma a_eq_one_of_unique {n x₀ y₀ z₀ : ℕ} (hn : n ≤ 125)
    (hx₀ : x₀ ≤ n) (hy₀ : y₀ ≤ n) (hz₀ : z₀ ≤ n)
    (hval : x₀ ^ 2 + y₀ * (3 * y₀ + 1) / 2 + z₀ * (2 * z₀ - 1) = n)
    (huniq : ∀ (x : Fin 12) (y : Fin 10) (z : Fin 9),
      x.val ^ 2 + y.val * (3 * y.val + 1) / 2 + z.val * (2 * z.val - 1) = n →
      x.val = x₀ ∧ y.val = y₀ ∧ z.val = z₀) :
    a n = 1 := by
  unfold a
  suffices h : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun t =>
      t.1 ^ 2 + t.2.1 * (3 * t.2.1 + 1) / 2 + t.2.2 * (2 * t.2.2 - 1) = n) = {(x₀, y₀, z₀)} by
    rw [h, Finset.card_singleton]
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, hEq⟩
    have hx : x < 12 := by
      have hx2 : x ^ 2 ≤ 125 := by omega
      nlinarith
    have hy : y < 10 := by
      by_contra h
      have hy10 : 10 ≤ y := by omega
      have h310 : 310 ≤ y * (3 * y + 1) := by nlinarith
      omega
    have hz : z < 9 := by
      by_contra h
      have hz9 : 9 ≤ z := by omega
      have h17 : 17 ≤ 2 * z - 1 := by omega
      have h153 : 153 ≤ z * (2 * z - 1) := by nlinarith
      omega
    exact huniq ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hEq
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨⟨by omega, by omega, by omega⟩, hval⟩

private lemma uniq_0 : ∀ (x : Fin 12) (y : Fin 10) (z : Fin 9),
    x.val ^ 2 + y.val * (3 * y.val + 1) / 2 + z.val * (2 * z.val - 1) = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by decide +kernel

private lemma uniq_5 : ∀ (x : Fin 12) (y : Fin 10) (z : Fin 9),
    x.val ^ 2 + y.val * (3 * y.val + 1) / 2 + z.val * (2 * z.val - 1) = 5 →
    x.val = 2 ∧ y.val = 0 ∧ z.val = 1 := by decide +kernel

private lemma uniq_13 : ∀ (x : Fin 12) (y : Fin 10) (z : Fin 9),
    x.val ^ 2 + y.val * (3 * y.val + 1) / 2 + z.val * (2 * z.val - 1) = 13 →
    x.val = 0 ∧ y.val = 2 ∧ z.val = 2 := by decide +kernel

private lemma uniq_14 : ∀ (x : Fin 12) (y : Fin 10) (z : Fin 9),
    x.val ^ 2 + y.val * (3 * y.val + 1) / 2 + z.val * (2 * z.val - 1) = 14 →
    x.val = 1 ∧ y.val = 2 ∧ z.val = 2 := by decide +kernel

private lemma uniq_20 : ∀ (x : Fin 12) (y : Fin 10) (z : Fin 9),
    x.val ^ 2 + y.val * (3 * y.val + 1) / 2 + z.val * (2 * z.val - 1) = 20 →
    x.val = 2 ∧ y.val = 3 ∧ z.val = 1 := by decide +kernel

private lemma uniq_112 : ∀ (x : Fin 12) (y : Fin 10) (z : Fin 9),
    x.val ^ 2 + y.val * (3 * y.val + 1) / 2 + z.val * (2 * z.val - 1) = 112 →
    x.val = 7 ∧ y.val = 6 ∧ z.val = 2 := by decide +kernel

private lemma uniq_125 : ∀ (x : Fin 12) (y : Fin 10) (z : Fin 9),
    x.val ^ 2 + y.val * (3 * y.val + 1) / 2 + z.val * (2 * z.val - 1) = 125 →
    x.val = 5 ∧ y.val = 8 ∧ z.val = 0 := by decide +kernel

end OeisA254668H2Proof

theorem OMA.solution : OMA.R_oeis_a254668_R1.H2 := by
  intro n hn
  open OeisA254668H2Proof in
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a_eq_one_of_unique (by decide) (by decide) (by decide) (by decide) (by decide) uniq_0
  · exact a_eq_one_of_unique (by decide) (by decide) (by decide) (by decide) (by decide) uniq_5
  · exact a_eq_one_of_unique (by decide) (by decide) (by decide) (by decide) (by decide) uniq_13
  · exact a_eq_one_of_unique (by decide) (by decide) (by decide) (by decide) (by decide) uniq_14
  · exact a_eq_one_of_unique (by decide) (by decide) (by decide) (by decide) (by decide) uniq_20
  · exact a_eq_one_of_unique (by decide) (by decide) (by decide) (by decide) (by decide) uniq_112
  · exact a_eq_one_of_unique (by decide) (by decide) (by decide) (by decide) (by decide) uniq_125
