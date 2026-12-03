import OMAStatements.S_mo_488789
import Mathlib

/-!
Source: https://mathoverflow.net/questions/488789

For three signs on a triangle, four times the monochromatic indicator equals
one plus the three products of adjacent signs. Summing these products at a
vertex gives the square of its signed degree minus its ordinary degree.
At even order every signed degree is odd. The two matchings construction
balances all contributions from other vertex pairs, leaving just the sign of
the edge to a vertex's partner.
-/

open OMA.S_mo_488789

private def distinctTerm {m : ℕ} (i j k : Vertex m) : ℤ :=
  if i = j then 0 else 1 - (if k = i then 1 else 0) - (if k = j then 1 else 0)

private def corner {m : ℕ} (c : Edges m) (i j k : Vertex m) : ℤ :=
  if j = k then 0 else c i j * c i k

private theorem triangle_identity {m : ℕ} {c : Edges m} (h : Coloring c) (i j k : Vertex m) :
    4 * triangle c i j k =
      distinctTerm i j k + corner c i j k + corner c j k i + corner c k i j := by
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k <;> simp [triangle, distinctTerm, corner, h.diag, hik, eq_comm]
  by_cases hjk : j = k
  · subst k
    simp [triangle, distinctTerm, corner, h.diag, hij, Ne.symm hij]
  by_cases hki : k = i
  · subst k
    simp [triangle, distinctTerm, corner, h.diag, hij, Ne.symm hij]
  have ji := h.symm j i
  have kj := h.symm k j
  have ik := h.symm i k
  rcases h.sign i j hij with ha | ha <;>
    rcases h.sign j k hjk with hb | hb <;>
    rcases h.sign k i hki with hc | hc <;>
    norm_num [triangle, distinctTerm, corner, hij, hjk, hki, Ne.symm hjk, ji, kj, ik, ha, hb, hc]

private theorem rotate_sum {V : Type} [Fintype V] (f : V → V → V → ℤ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

private theorem count_distinct (m : ℕ) :
    (∑ i : Vertex m, ∑ j, ∑ k, distinctTerm i j k) =
      (2 * m : ℤ) * (2 * m - 1) * (2 * m - 2) := by
  let n : ℤ := 2 * m
  have inner (i j : Vertex m) : (∑ k, distinctTerm i j k) =
      (n - 2) - (if j = i then n - 2 else 0) := by
    by_cases hij : i = j
    · subst j; simp [distinctTerm]
    · simp [distinctTerm, hij, Ne.symm hij, Finset.sum_sub_distrib, n]
      ring
  simp only [inner, Finset.sum_sub_distrib]
  simp [n]
  ring

private theorem squares {m : ℕ} {c : Edges m} (h : Coloring c) (i : Vertex m) :
    (∑ j, (c i j)^2) = 2 * m - 1 := by
  have sq (j : Vertex m) : (c i j)^2 = 1 - if j = i then 1 else 0 := by
    by_cases hij : i = j
    · subst j; simp [h.diag]
    · rcases h.sign i j hij with h' | h' <;> norm_num [h', Ne.symm hij]
  simp [sq, Finset.sum_sub_distrib, mul_comm]

private theorem corners {m : ℕ} {c : Edges m} (h : Coloring c) (i : Vertex m) :
    (∑ j, ∑ k, corner c i j k) = (∑ j, c i j)^2 - (2 * m - 1) := by
  have coeff (j k : Vertex m) : corner c i j k =
      c i j * c i k - if k = j then (c i j)^2 else 0 := by
    by_cases hjk : j = k
    · subst k; simp [corner, pow_two]
    · simp [corner, hjk, Ne.symm hjk]
  simp only [coeff, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [squares h, pow_two]

private theorem goodman {m : ℕ} {c : Edges m} (h : Coloring c) :
    4 * orderedMono c = (2 * m : ℤ) * (2 * m - 1) * (2 * m - 5) +
      3 * ∑ i, (∑ j, c i j)^2 := by
  have rot := rotate_sum (corner c)
  have rot' := rotate_sum (fun i j k => corner c j k i)
  change 4 * (∑ i, ∑ j, ∑ k, triangle c i j k) = _
  conv_lhs => simp only [Finset.mul_sum, triangle_identity h, Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, ∑ k, corner c k i j) = ∑ i, ∑ j, ∑ k, corner c i j k from rot'.trans rot,
    rot, count_distinct]
  simp_rw [corners h]
  simp [Finset.sum_sub_distrib]
  ring

private theorem signed_odd {m : ℕ} {c : Edges m} (h : Coloring c) (i : Vertex m) :
    1 ≤ (∑ j, c i j)^2 := by
  have enc (j : Vertex m) : c i j = 2 * (if c i j = 1 then 1 else 0) - 1 +
      (if j = i then 1 else 0) := by
    by_cases hij : i = j
    · subst j; simp [h.diag]
    · rcases h.sign i j hij with h' | h' <;> norm_num [h', Ne.symm hij]
  have hr := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => enc j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hr
  simp at hr
  have hn : (∑ j, c i j) ≠ 0 := by
    rw [hr]
    omega
  have := sq_pos_of_ne_zero hn
  omega

private def fiberSign {m : ℕ} (bits : Fin m → Fin m → Bool) (x y : Vertex m) : ℤ :=
  let s : ℤ := if bits (min x.1 y.1) (max x.1 y.1) then 1 else -1
  if x.2 = y.2 then s else -s

private theorem random_coloring {m : ℕ} (bits : Fin m → Fin m → Bool) :
    Coloring (coinColor bits) := by
  constructor
  · intro i; simp [coinColor]
  · intro i j
    simp only [coinColor]
    simp only [min_comm i.1 j.1, max_comm i.1 j.1, eq_comm (a := i) (b := j),
      eq_comm (a := i.2) (b := j.2)]
  · intro i j hij
    simp only [coinColor, if_neg hij]
    split_ifs <;> norm_num

private theorem random_squares {m : ℕ} (bits : Fin m → Fin m → Bool) (i : Vertex m) :
    (∑ j, coinColor bits i j)^2 = 1 := by
  have balanced : (∑ j, fiberSign bits i j) = 0 := by
    obtain ⟨v,r⟩ := i
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro w _
    fin_cases r <;> simp [fiberSign, Fin.sum_univ_two]
  have entry (j : Vertex m) : coinColor bits i j =
      fiberSign bits i j - if j = i then fiberSign bits i i else 0 := by
    by_cases hij : i = j
    · subst j; simp [coinColor]
    · simp [coinColor, fiberSign, hij, Ne.symm hij]
  simp only [entry, Finset.sum_sub_distrib, balanced]
  simp [fiberSign]

theorem OMA.solution : type_of% @OMA.S_mo_488789.main := by
  intro m
  dsimp only
  constructor
  · intro c h
    rw [goodman h]
    have hl : (∑ _i : Vertex m, (1 : ℤ)) ≤ ∑ i, (∑ j, c i j)^2 :=
      Finset.sum_le_sum fun i _ => signed_odd h i
    simp at hl
    nlinarith
  · intro bits
    have h := random_coloring bits
    refine ⟨h, ?_⟩
    rw [goodman h]
    simp [random_squares]
    ring
