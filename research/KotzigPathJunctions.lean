import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Distinct path junctions between prescribed endpoints -/
namespace KotzigPathJunctions
open Finset

theorem choose {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (u v : V) (uv : u ≠ v) (X : Finset V)
    (room : X.card+2+m ≤ Fintype.card V) :
    ∃ a : Fin (m+1+1) ↪ V, a 0=u ∧ a (Fin.last (m+1))=v ∧
      (∀ i : Fin m, a i.castSucc.succ ∉ X) ∧
      (∀ i, a i=u ∨ a i=v ∨ a i ∉ X) := by
  let B := insert u (insert v X)
  have cap : m ≤ (univ \ B).card := by
    have h₁ := card_insert_le u (insert v X)
    have h₂ := card_insert_le v X
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    dsimp only [B] at *
    omega
  obtain ⟨S,subset,size⟩ := exists_subset_card_eq cap
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let f : Fin m → V := fun i => e i
  have fi : Function.Injective f := Subtype.val_injective.comp e.injective
  have out (i : Fin m) : f i ≠ u ∧ f i ≠ v ∧ f i ∉ X := by
    have h := (mem_sdiff.mp (subset (e i).property)).2
    simpa only [B,mem_insert,not_or] using h
  let a : Fin (m+1+1) → V := Fin.cons u (Fin.snoc f v)
  have ai : Function.Injective a := by
    apply Fin.cons_injective_of_injective
    · simp only [Fin.range_snoc,Set.mem_insert_iff,Set.mem_range,not_or,not_exists]
      exact ⟨uv,fun i eq => (out i).1 eq⟩
    · apply Fin.snoc_injective_of_injective fi
      rintro ⟨i,eq⟩
      exact (out i).2.1 eq
  have first : a 0=u := rfl
  have last : a (Fin.last (m+1))=v := by simp [a]
  refine ⟨⟨a,ai⟩,first,last,?_,?_⟩
  · intro i
    simpa [a] using (out i).2.2
  · intro i
    induction i using Fin.cases with
    | zero => exact Or.inl first
    | succ i =>
      induction i using Fin.lastCases with
      | last => exact Or.inr (Or.inl last)
      | cast i => exact Or.inr (Or.inr (by simpa [a] using (out i).2.2))

end KotzigPathJunctions
