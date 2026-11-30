import research.KotzigNibblePolynomialProfile

/-! # A quantitative near-perfect matching theorem
The degree tolerance and host-size condition are explicit polynomials. -/
namespace KotzigDenseMatchingFinite
open Finset KotzigHypergraphRound KotzigNibbleIteration KotzigNibblePolynomialMargin
universe u v

theorem near_perfect (k : ℕ) (c ε : ℝ) (c0 : 0 < c) (c1 : c ≤ 1)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    {V : Type u} {I : Type v} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (large : 72*((k:ℝ)+4)^4 ≤ (tolerance c ε)^3*Fintype.card V)
    (E : Finset I) (ends : I → Finset V) (X : Finset V)
    (three : ∀ i ∈ E, (ends i).card = 3)
    (cap : ∀ v, (incident E ends v).card ≤ ⌈(c+tolerance c ε)*Fintype.card V⌉₊)
    (codeg : ∀ x v, x ≠ v → (incident E ends x ∩ incident E ends v).card ≤ k)
    (minD : ∀ x ∈ X, ⌊(c-tolerance c ε)*Fintype.card V⌋₊ ≤ (incident E ends x).card) :
    ∃ M ⊆ E, (M : Set I).PairwiseDisjoint ends ∧
      ((X \ M.biUnion ends).card:ℝ) ≤ ε*Fintype.card V := by
  obtain ⟨_,_,m,st,r,valid,upper,lower,start,finish⟩ :=
    KotzigNibblePolynomialProfile.profile (Fintype.card V) k c ε c0 c1 ε0 ε1 large
  obtain ⟨M,sub,match',loss⟩ := iterate ends k st r m valid E X three
    (fun v => upper ▸ cap v) codeg (fun x hx => lower ▸ minD x hx)
    (by rw [start]; exact_mod_cast X.card_le_univ)
  exact ⟨M,sub,match',loss.trans finish⟩

end KotzigDenseMatchingFinite
