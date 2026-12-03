import OMAStatements.S_mo_246789
import Mathlib

/-!
For the upper bound, both endpoints of a diameter are at distance at most the
row maximum from the chosen center. For the lower bound run an arbitrary exact
decision tree on the metric with all off-diagonal weights one. If an unordered
pair has escaped inspection, raising just that edge to two leaves every answer
on the decision path unchanged, but increases the diameter.

Source: https://mathoverflow.net/questions/246789
-/

open OMA.S_mo_246789

private theorem scan_length {n : ℕ} (w : Weights n) (i : Fin n)
    (js : List (Fin n)) (acc : ℕ) : (queries w (scan i js acc)).length = js.length := by
  induction js generalizing acc with
  | nil => rfl
  | cons j js ih => simp [scan, queries, ih]

private theorem scan_value {n : ℕ} (w : Weights n) (i : Fin n)
    (js : List (Fin n)) (acc : ℕ) :
    result w (scan i js acc) = max acc (js.toFinset.sup (w i)) := by
  induction js generalizing acc with
  | nil => simp [scan, result]
  | cons j js ih => simp [scan, result, ih, Finset.sup_insert, max_assoc]

private theorem agree_on_queries {n : ℕ} (A : Algorithm n) (w v : Weights n)
    (h : ∀ i j, edge i j ∈ queries w A → w i j = v i j) : result w A = result v A := by
  induction A with
  | output => rfl
  | read i j next ih =>
    have hread := h i j (by simp [queries])
    change result w (next (w i j)) = result v (next (v i j))
    rw [← hread]
    apply ih (w i j)
    intro a b hab
    exact h a b (List.mem_cons_of_mem _ hab)

private theorem metric_of_bounds {n : ℕ} (w : Weights n)
    (diag : ∀ i, w i i = 0) (symm : ∀ i j, w i j = w j i)
    (lower : ∀ i j, i ≠ j → 0 < w i j) (upper : ∀ i j, w i j ≤ 2) : IsMetric w := by
  refine ⟨diag, symm, lower, ?_⟩
  intro i j k
  by_cases hij : i = j
  · subst j; simp [diag]
  by_cases hjk : j = k
  · subst k; simp [diag]
  have := lower i j hij
  have := lower j k hjk
  have := upper i k
  omega

private def raised {n : ℕ} (a b : Fin n) : Weights n := fun i j =>
  if i = j then 0 else if edge i j = edge a b then 2 else 1

private theorem raised_metric {n : ℕ} (a b : Fin n) : IsMetric (raised a b) := by
  apply metric_of_bounds
  · simp [raised]
  · intro i j
    simp only [raised]
    rw [show edge i j = edge j i by simp [edge, min_comm, max_comm]]
    by_cases hij : i = j
    · subst j; rfl
    · simp [hij, Ne.symm hij]
  · intro i j hij
    simp only [raised, if_neg hij]
    split <;> decide
  · intro i j
    simp only [raised]
    split_ifs <;> decide

private theorem unit_metric (n : ℕ) : IsMetric (unitWeights n) := by
  apply metric_of_bounds
  · simp [unitWeights]
  · intro i j
    simp [unitWeights, eq_comm]
  · intro i j hij
    simp [unitWeights, hij]
  · intro i j
    simp only [unitWeights]
    split <;> decide

private theorem weight_le_diameter {n : ℕ} (w : Weights n) (i j : Fin n) :
    w i j ≤ diameter w :=
  le_trans (Finset.le_sup (f := w i) (Finset.mem_univ j))
    (Finset.le_sup (f := fun v => Finset.univ.sup (w v)) (Finset.mem_univ i))

private theorem exact_reads_edge {n : ℕ} (A : Algorithm n)
    (hA : ∀ w : Weights n, IsMetric w → result w A = diameter w)
    (a b : Fin n) (hab : a < b) : (a,b) ∈ queries (unitWeights n) A := by
  have he : edge a b = (a,b) := by simp [edge, min_eq_left hab.le, max_eq_right hab.le]
  by_contra hmiss
  have same : result (unitWeights n) A = result (raised a b) A := by
    apply agree_on_queries
    intro i j hij
    have hne : edge i j ≠ edge a b := by
      intro h
      exact hmiss (by simpa [h, he] using hij)
    simp [unitWeights, raised, hne]
  have small : diameter (unitWeights n) ≤ 1 := by
    apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro j _
    simp only [unitWeights]
    split <;> decide
  have big := weight_le_diameter (raised a b) a b
  simp only [raised, if_neg hab.ne, if_true] at big
  rw [hA _ (unit_metric _), hA _ (raised_metric a b)] at same
  omega

theorem OMA.solution : type_of% @OMA.S_mo_246789.main := by
  intro n center
  constructor
  · intro w hw
    have hv : result w (oneRow center) = Finset.univ.sup (w center) := by
      simp [oneRow, scan_value]
    refine ⟨by simp [oneRow, scan_length], ?_, ?_⟩
    · rw [hv]
      exact Finset.le_sup (f := fun v => Finset.univ.sup (w v)) (Finset.mem_univ center)
    · rw [hv]
      apply Finset.sup_le
      intro i _
      apply Finset.sup_le
      intro j _
      have hi := Finset.le_sup (f := w center) (Finset.mem_univ i)
      have hj := Finset.le_sup (f := w center) (Finset.mem_univ j)
      have ht := hw.triangle i center j
      rw [hw.symm i center] at ht
      omega
  · intro A hA
    let s := (Finset.univ : Finset (Fin n))
    have hsub : (s ×ˢ s).filter (fun p => p.1 < p.2) ⊆
        (queries (unitWeights n) A).toFinset := by
      rintro ⟨a,b⟩ h
      exact List.mem_toFinset.mpr (exact_reads_edge A hA a b (Finset.mem_filter.mp h).2)
    have hc := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    simpa only [Finset.card_product_filter_lt, s, Finset.card_univ, Fintype.card_fin] using hc
