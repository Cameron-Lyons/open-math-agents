import research.KotzigDenseMatchingFinite
import research.KotzigRainbowNibble

/-! # Rainbow matchings with an explicit polynomial size condition -/
namespace KotzigRainbowNibbleFinite
open Finset KotzigDistributive KotzigHypergraphRound KotzigRainbowNibble KotzigNibblePolynomialMargin
universe u v

theorem near_perfect (k : ℕ) (k1 : 1 ≤ k) (p ε : ℝ)
    (p0 : 0 < p) (p1 : p ≤ 1) (ep : 0 < ε) (e1 : ε ≤ 1)
    {V : Type u} {K : Type v} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (large : 72*((k:ℝ)+4)^4 ≤ (tolerance p ε)^3*(2*Fintype.card V+Fintype.card K))
    (c : V → V → K) (E : Finset (V × V)) (X : Finset V)
    (left : ∀ x d, (E.filter (fun e => x = e.1 ∧ d = c e.1 e.2)).card ≤ k)
    (right : ∀ y d, (E.filter (fun e => y = e.2 ∧ d = c e.1 e.2)).card ≤ k)
    (src : ∀ x, (E.filter (fun e => x = e.1)).card ≤ ⌈(p+tolerance p ε)*(2*Fintype.card V+Fintype.card K)⌉₊)
    (tgt : ∀ y, (E.filter (fun e => y = e.2)).card ≤ ⌈(p+tolerance p ε)*(2*Fintype.card V+Fintype.card K)⌉₊)
    (clr : ∀ d, (E.filter (fun e => d = c e.1 e.2)).card ≤ ⌈(p+tolerance p ε)*(2*Fintype.card V+Fintype.card K)⌉₊)
    (low : ∀ x ∈ X, ⌊(p-tolerance p ε)*(2*Fintype.card V+Fintype.card K)⌋₊ ≤ (E.filter (fun e => x = e.1)).card) :
    ∃ M ⊆ E, Covers c M (M.image Prod.fst) (M.image Prod.snd) (M.image (fun e => c e.1 e.2)) ∧
      ((X \ M.image Prod.fst).card:ℝ) ≤ ε*(2*Fintype.card V+Fintype.card K) := by
  classical
  let N := 2*Fintype.card V+Fintype.card K
  let L : V ↪ Node V K := Function.Embedding.inl
  have size : Fintype.card (Node V K) = N := by simp [Node,N]; omega
  obtain ⟨M,sub,match',loss⟩ := KotzigDenseMatchingFinite.near_perfect k p ε p0 p1 ep e1 (V:=Node V K) (I:=V × V) (by simpa [size,N] using large) E (ends c) (X.map L)
    (fun i _ => by simp [ends]) (by
      rintro (x|y|d)
      · simpa [incident,size,N] using src x
      · simpa [incident,size,N] using tgt y
      · simpa [incident,size,N] using clr d) (thin E c k k1 left right) (by
      intro v hv; obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      simpa [L,incident,size,N] using low x hx)
  have unique {e f : V × V} (he : e ∈ M) (hf : f ∈ M) {a : Node V K}
      (ee : a ∈ ends c e) (ff : a ∈ ends c f) : e = f := by
    by_contra ne
    exact disjoint_left.mp (match' he hf ne) ee ff
  have cov : Covers c M (M.image Prod.fst) (M.image Prod.snd) (M.image (fun e => c e.1 e.2)) := by
    refine ⟨rfl,Subset.rfl,rfl,?_,?_,?_⟩
    · intro e he f hf eq
      exact unique he hf (a:=.inl e.1) (by simp) (by simpa using eq)
    · intro e he f hf eq
      exact unique he hf (a:=.inr (.inl e.2)) (by simp) (by simpa using eq)
    · intro e he f hf eq
      exact unique he hf (a:=.inr (.inr (c e.1 e.2))) (by simp) (by simpa using eq)
  have eq : (X \ M.image Prod.fst).map L = X.map L \ M.biUnion (ends c) := by
    ext v
    rcases v with x|y|d
    · simp [L,mem_map,mem_image,eq_comm]
    · simp [L,mem_map]
    · simp [L,mem_map]
  rw [← eq,card_map,size] at loss
  exact ⟨M,sub,cov,by simpa [N] using loss⟩

end KotzigRainbowNibbleFinite
