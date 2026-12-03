import OMAStatements.S_mo_492338
import Mathlib

/-!
Source: https://mathoverflow.net/questions/492338

With fewer than m edges, every left set of size at least m contains a vertex
of global degree zero. Take this singleton on the left, and discard one
vertex on the right. This violates the strict lower density inequality.
In the independent model there are n² potential edges and the expected edge
count is n²p = t². Double counting outcomes with at least m = t³ edges gives
the stated bound.
-/

open OMA.S_mo_492338

private theorem few_edges {n m : ℕ} {eps : ℝ} {G : Finset (Cell n)}
    (hm : 2 ≤ m) (he : eps < 1) (hf : G.card < m) : StrongFailure eps m G := by
  intro A B ha hab _ regular
  have hrows : (G.image Prod.fst).card < A.card :=
    lt_of_le_of_lt Finset.card_image_le (lt_of_lt_of_le hf ha)
  obtain ⟨i, hi, hnone⟩ := Finset.exists_mem_notMem_of_card_lt_card hrows
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have hnull : G ∩ ({i} ×ˢ B.erase j) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨k, l⟩ hkl
    obtain ⟨hg, hp⟩ := Finset.mem_inter.mp hkl
    have hk : k = i := by simpa using (Finset.mem_product.mp hp).1
    exact hnone (hk ▸ Finset.mem_image_of_mem Prod.fst hg)
  have hd : density G {i} (B.erase j) = 0 := by
    unfold density
    rw [hnull]
    simp
  have hcard := Finset.card_erase_of_mem hj
  have w := (regular {i} (Finset.singleton_subset_iff.mpr hi) (B.erase j)
    (Finset.erase_subset _ _) (by simp) (by simp; omega) (by simp; omega)).1
  rw [hd] at w
  exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr he.le) (by unfold density; positivity))) w

private theorem one_cell {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} (hq : 0 < q) (e : I) :
    q * (∑ w : I → Fin q, if (w e).val = 0 then 1 else 0) = Fintype.card (I → Fin q) := by
  classical
  let S := {j : I // j ≠ e} → Fin q
  let f := Equiv.funSplitAt e (Fin q)
  let z : Fin q := ⟨0, hq⟩
  have coord (v : Fin q) : v.val = 0 ↔ v = z := ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
  have split : (∑ w : I → Fin q, if (w e).val = 0 then 1 else 0) =
      ∑ a : Fin q × S, if a.1 = z then 1 else 0 := by
    apply Fintype.sum_equiv f
    intro w
    change (if (w e).val = 0 then 1 else 0) = if w e = z then 1 else 0
    simp [coord]
  rw [split, Fintype.sum_prod_type, Fintype.card_congr f]
  change q * (∑ a : Fin q, ∑ _ : S, if a = z then 1 else 0) = Fintype.card (Fin q × S)
  simp

private theorem total_edges (t : ℕ) (ht : 2 ≤ t) :
    t^6 * (∑ w : World t, (edges w).card) = t^8 * Fintype.card (World t) := by
  classical
  have cardw (w : World t) : (edges w).card = ∑ e, if (w e).val = 0 then 1 else 0 := by
    simp [edges]
  simp_rw [cardw]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [one_cell (show 0 < t^6 by positivity)]
  simp [Cell]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_492338.main := by
  intro eps _ he t ht
  classical
  let W := World t
  let bad := (Finset.univ : Finset W).filter fun w => t^3 ≤ (edges w).card
  let few := (Finset.univ : Finset W).filter fun w => ¬ t^3 ≤ (edges w).card
  let failure := (Finset.univ : Finset W).filter fun w => StrongFailure eps (t^3) (edges w)
  have markov : t^3 * bad.card ≤ ∑ w : W, (edges w).card := by
    calc
      t^3 * bad.card = ∑ _w ∈ bad, t^3 := by simp [mul_comm]
      _ ≤ ∑ w ∈ bad, (edges w).card := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w : W, (edges w).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have count : t * bad.card ≤ Fintype.card W := by
    apply (Nat.mul_le_mul_left_iff (show 0 < t^8 by positivity)).mp
    calc
      t^8 * (t * bad.card) = t^6 * (t^3 * bad.card) := by ring
      _ ≤ t^6 * (∑ w : W, (edges w).card) := Nat.mul_le_mul_left _ markov
      _ = _ := total_edges t ht
  have inside : few ⊆ failure := by
    intro w hw
    apply Finset.mem_filter.mpr
    have hpow : 2 ≤ t^3 := (show 2 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left ht _)
    exact ⟨Finset.mem_univ _, few_edges hpow he (Nat.lt_of_not_ge (Finset.mem_filter.mp hw).2)⟩
  have split : bad.card + few.card = Fintype.card W :=
    Finset.card_filter_add_card_filter_not _
  have hsub := Finset.card_le_card inside
  let _ : Nonempty (Fin (t^6)) := ⟨⟨0, by positivity⟩⟩
  have hW : 0 < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht' : 0 < (t : ℝ) := by positivity
  change 1 - 1 / (t : ℝ) ≤ (failure.card : ℝ) / Fintype.card W
  apply (le_div_iff₀ hW).mpr
  apply (le_of_mul_le_mul_left · ht')
  calc
    (t : ℝ) * ((1 - 1 / t) * Fintype.card W) =
      t * Fintype.card W - Fintype.card W := by field_simp
    _ ≤ t * failure.card := by
      have h₁ : (t : ℝ) * bad.card ≤ Fintype.card W := by exact_mod_cast count
      have h₂ : (bad.card : ℝ) + few.card = Fintype.card W := by exact_mod_cast split
      have h₃ : (t : ℝ) * few.card ≤ t * failure.card := by exact_mod_cast Nat.mul_le_mul_left t hsub
      nlinarith [congrArg (fun x : ℝ => t * x) h₂]
