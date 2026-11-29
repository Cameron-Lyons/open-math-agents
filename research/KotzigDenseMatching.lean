import research.KotzigNibbleProfile

/-! # Near-perfect matchings in dense bounded-codegree hypergraphs

For fixed positive degree density, three-uniform hypergraphs with bounded
codegree have a matching covering almost all specified sources, provided
the source degrees are close to the global maximum. No lower degree bound
is needed on the other two vertex classes. Only the existence conclusion
of the nibble is needed for MPS Lemma 3.19.
-/
namespace KotzigDenseMatching
open Finset Filter KotzigHypergraphRound KotzigNibbleIteration
universe u v

/-- Degree density and loss tolerance are relative to the full vertex count.
The tolerance γ and the size threshold are uniform in the hypergraph. -/
theorem near_perfect (k : ℕ) (c ε : ℝ) (c0 : 0 < c) (ep : 0 < ε) :
    ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ γ < c ∧
      ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I],
      let N := Fintype.card V
      N₀ ≤ N → ∀ (E : Finset I) (ends : I → Finset V) (X : Finset V),
      (∀ i ∈ E, (ends i).card = 3) →
      (∀ v, (incident E ends v).card ≤ ⌈(c+γ)*N⌉₊) →
      (∀ x v, x ≠ v → (incident E ends x ∩ incident E ends v).card ≤ k) →
      (∀ x ∈ X, ⌊(c-γ)*N⌋₊ ≤ (incident E ends x).card) →
      ∃ M ⊆ E, (M : Set I).PairwiseDisjoint ends ∧ ((X \ M.biUnion ends).card:ℝ) ≤ ε*N := by
  obtain ⟨γ,g0,gc,when⟩ := KotzigNibbleProfile.profile k c ε c0 ep
  obtain ⟨N₀,go⟩ := eventually_atTop.mp when
  refine ⟨γ,N₀,g0,gc,?_⟩
  intro V I _ _ _ _ N large E ends X three cap codeg minD
  obtain ⟨m,st,r,valid,upper,lower,start,finish⟩ := go N large
  obtain ⟨M,sub,match',loss⟩ := iterate ends k st r m valid E X three
    (fun v => (upper ▸ cap v)) codeg (fun x hx => lower ▸ minD x hx)
    (by rw [start]; exact_mod_cast X.card_le_univ)
  exact ⟨M,sub,match',loss.trans finish⟩

end KotzigDenseMatching
