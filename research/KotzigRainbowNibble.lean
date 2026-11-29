import research.KotzigDenseMatching

/-! # Nearly spanning rainbow matchings from a bounded-colour bipartite graph

The source, target and colour of every edge are the three vertices of its
hyperedge. The matching theorem below is the existence input for MPS 3.19.
It is uniform in the host and allows the graph and palette to be chosen
after the preceding regularization. No edge-marginal conclusion is asserted.
-/
namespace KotzigRainbowNibble
open Finset KotzigDistributive KotzigHypergraphRound
universe u v
variable {V : Type u} {K : Type v} [DecidableEq V] [DecidableEq K]

abbrev Node (V K : Type*) := V ⊕ (V ⊕ K)

def ends (c : V → V → K) (e : V × V) : Finset (Node V K) :=
  {.inl e.1,.inr (.inl e.2),.inr (.inr (c e.1 e.2))}

@[simp] private theorem left_mem (c : V → V → K) (e : V × V) (x : V) :
    Sum.inl x ∈ ends c e ↔ x = e.1 := by simp [ends]

@[simp] private theorem right_mem (c : V → V → K) (e : V × V) (x : V) :
    Sum.inr (Sum.inl x) ∈ ends c e ↔ x = e.2 := by simp [ends]

@[simp] private theorem colour_mem (c : V → V → K) (e : V × V) (d : K) :
    Sum.inr (Sum.inr d) ∈ ends c e ↔ d = c e.1 e.2 := by simp [ends]

private theorem thin (E : Finset (V × V)) (c : V → V → K) (k : ℕ) (k1 : 1 ≤ k)
    (left : ∀ x d, (E.filter (fun e => x = e.1 ∧ d = c e.1 e.2)).card ≤ k)
    (right : ∀ y d, (E.filter (fun e => y = e.2 ∧ d = c e.1 e.2)).card ≤ k)
    (a b : Node V K) (ne : a ≠ b) :
    (incident E (ends c) a ∩ incident E (ends c) b).card ≤ k := by
  classical
  have split (u v : Node V K) : incident E (ends c) u ∩ incident E (ends c) v =
      E.filter (fun e => u ∈ ends c e ∧ v ∈ ends c e) := by
    ext; simp [incident]; tauto
  rw [split]
  have xy (x y : V) : (E.filter (fun e => x = e.1 ∧ y = e.2)).card ≤ k := by
    apply le_trans _ k1
    apply card_le_one.mpr
    intro e he f hf
    have a := (mem_filter.mp he).2
    have b := (mem_filter.mp hf).2
    exact Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2)
  rcases a with x|y|d <;> rcases b with x'|y'|d'
  · have n : x ≠ x' := fun eq => ne (congrArg Sum.inl eq)
    simp [fun e : V × V => show ¬(x = e.1 ∧ x' = e.1) from fun h => n (h.1.trans h.2.symm)]
  · simpa using xy x y'
  · simpa using left x d'
  · simpa [and_comm] using xy x' y
  · have n : y ≠ y' := fun eq => ne (eq ▸ rfl)
    simp [fun e : V × V => show ¬(y = e.2 ∧ y' = e.2) from fun h => n (h.1.trans h.2.symm)]
  · simpa using right y d'
  · simpa [and_comm] using left x' d
  · simpa [and_comm] using right y' d
  · have n : d ≠ d' := fun eq => ne (eq ▸ rfl)
    simp [fun e : V × V => show ¬(d = c e.1 e.2 ∧ d' = c e.1 e.2) from fun h => n (h.1.trans h.2.symm)]

/-- A dense, locally k-bounded coloured graph contains a rainbow matching
missing at most εN source vertices. Here N = 2|V|+|K| counts both copies of
the vertex type and the palette. Vertices outside X and small colour classes
only need the degree upper bound. -/
theorem near_perfect (k : ℕ) (k1 : 1 ≤ k) (p ε : ℝ) (p0 : 0 < p) (ep : 0 < ε) :
    ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ γ < p ∧
      ∀ {V : Type u} {K : Type v} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K],
      let N := 2*Fintype.card V + Fintype.card K
      N₀ ≤ N → ∀ (c : V → V → K) (E : Finset (V × V)) (X : Finset V),
      (∀ x d, (E.filter (fun e => x = e.1 ∧ d = c e.1 e.2)).card ≤ k) →
      (∀ y d, (E.filter (fun e => y = e.2 ∧ d = c e.1 e.2)).card ≤ k) →
      (∀ x, (E.filter (fun e => x = e.1)).card ≤ ⌈(p+γ)*N⌉₊) →
      (∀ y, (E.filter (fun e => y = e.2)).card ≤ ⌈(p+γ)*N⌉₊) →
      (∀ d, (E.filter (fun e => d = c e.1 e.2)).card ≤ ⌈(p+γ)*N⌉₊) →
      (∀ x ∈ X, ⌊(p-γ)*N⌋₊ ≤ (E.filter (fun e => x = e.1)).card) →
      ∃ M ⊆ E, Covers c M (M.image Prod.fst) (M.image Prod.snd) (M.image (fun e => c e.1 e.2)) ∧
        ((X \ M.image Prod.fst).card:ℝ) ≤ ε*N := by
  classical
  obtain ⟨γ,N₀,g0,gp,main⟩ := KotzigDenseMatching.near_perfect.{max u v,u} k p ε p0 ep
  refine ⟨γ,N₀,g0,gp,?_⟩
  intro V K _ _ _ _ N large c E X left right src tgt clr low
  let L : V ↪ Node V K := Function.Embedding.inl
  have size : Fintype.card (Node V K) = N := by simp [Node,N]; omega
  obtain ⟨M,sub,match',loss⟩ := main (V:=Node V K) (I:=V × V) (size ▸ large) E (ends c) (X.map L)
    (fun i _ => by simp [ends]) (by
      rintro (x|y|d)
      · simpa [incident,size] using src x
      · simpa [incident,size] using tgt y
      · simpa [incident,size] using clr d) (thin E c k k1 left right) (by
      intro v hv; obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      simpa [L,incident,size] using low x hx)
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
  exact ⟨M,sub,cov,loss⟩

end KotzigRainbowNibble
