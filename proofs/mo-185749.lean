import OMAStatements.S_mo_185749

namespace OMA.S_mo_185749

open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private theorem le_signature (d : E → Finset V) (p : Finset E × Finset E) (s : Finset V) :
    p ≤ signature d s ↔ p.1.biUnion d ⊆ s ∧ s ⊆ (p.2.biUnion d)ᶜ := by
  rw [Finset.subset_compl_comm]
  simp [signature, Prod.le_def, Finset.subset_iff]
  grind

private theorem interval_count (lo hi : Finset V) (a : ℕ) :
    ((univ.powersetCard a).filter (fun S : Finset V ↦ lo ⊆ S ∧ S ⊆ hi)).card =
    (if lo ⊆ hi ∧ lo.card ≤ a then (hi.card - lo.card).choose (a - lo.card) else 0) := by
  have eq : (univ.powersetCard a).filter (fun S : Finset V ↦ lo ⊆ S ∧ S ⊆ hi) =
      (hi.powersetCard a).filter (lo ⊆ ·) := by ext; simp [and_comm, and_left_comm]
  rw [eq]
  split_ifs with h
  · exact card_filter_powersetCard_subset lo hi a h.1 h.2
  · apply card_eq_zero.mpr <| filter_eq_empty_iff.mpr ?_
    intro S hS hl
    obtain ⟨hh, rfl⟩ := mem_powersetCard.mp hS
    exact h ⟨hl.trans hh, card_le_card hl⟩

private theorem count (d : E → Finset V) (a : ℕ) (t : Finset (Finset E × Finset E)) :
    (((univ.powersetCard a).filter fun s ↦ signature d s ∈ t).card : ℤ) =
      ∑ p ∈ t, ∑ q ∈ Ici p, IncidenceAlgebra.mu ℤ p q * completions d a q := by
  let sets := (univ : Finset V).powersetCard a
  let f := fun p : Finset E × Finset E ↦ ((sets.filter fun s ↦ signature d s = p).card : ℤ)
  have fibers (u : Finset (Finset E × Finset E)) :
      ∑ p ∈ u, f p = ((sets.filter fun s ↦ signature d s ∈ u).card : ℤ) := by
    dsimp only [f]
    exact_mod_cast sum_card_fiberwise_eq_card_filter sets u (signature d)
  have h (p : Finset E × Finset E) : (completions d a p : ℤ) = ∑ q ∈ Ici p, f q := by
    rw [fibers]
    simp only [mem_Ici, le_signature, sets]
    exact_mod_cast (interval_count _ _ _).symm
  rw [← fibers]
  exact sum_congr rfl fun p _ ↦ IncidenceAlgebra.moebius_inversion_top _ _ h p

end OMA.S_mo_185749

theorem OMA.solution : type_of% @OMA.S_mo_185749.main := by
  classical
  intro n k a b
  simpa using OMA.S_mo_185749.count (OMA.S_mo_185749.ends n k) a
    (Finset.univ.filter (OMA.S_mo_185749.qualifies b))
