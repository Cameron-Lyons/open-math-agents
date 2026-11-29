import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Max

/-! # A closed walk of length 2(|V|-1) visiting every vertex
This form of the tree-tour argument only requires connectedness. -/
namespace KotzigCoverWalk
open Finset SimpleGraph
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A}

omit [Fintype A] in
private theorem cross {S : Finset A} {u v : A} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons u a v edge rest ih =>
    by_cases h : a ∈ S
    · exact ih h hv
    · exact ⟨u,hu,a,h,edge⟩

omit [Fintype A] in
/-- Duplicate a single boundary edge in a closed walk, adding just its new
endpoint to the visited set. -/
private theorem insert_edge {r x y} (p : G.Walk r r) (hx : x ∈ p.support) (adj : G.Adj x y) :
    ∃ q : G.Walk r r, q.length=p.length+2 ∧ q.support.toFinset=insert y p.support.toFinset := by
  let left := p.takeUntil x hx
  let right := p.dropUntil x hx
  let turn : G.Walk x x := .cons adj (.cons adj.symm .nil)
  let q := left.append (turn.append right)
  have orig : left.append right=p := p.take_spec hx
  refine ⟨q,?_,?_⟩
  · have len := congrArg Walk.length orig
    simp only [Walk.length_append] at len
    simp [q,turn,Walk.length_append]; omega
  · ext a
    have prior : a ∈ p.support ↔ a ∈ left.support ∨ a ∈ right.support := by
      rw [← orig]; exact Walk.mem_support_append_iff ..
    have known : x ∈ left.support := left.end_mem_support
    simp only [q,List.mem_toFinset,Walk.mem_support_append_iff,turn,Walk.support_cons,Walk.support_nil,
      List.mem_cons,mem_insert,prior]
    grind

/-- Every finite connected graph has a short tour, rooted wherever desired. -/
theorem spanning (connected : G.Connected) (r : A) :
    ∃ p : G.Walk r r, p.support.toFinset=univ ∧ p.length=2*(Fintype.card A-1) := by
  classical
  have build (k : ℕ) (small : k < Fintype.card A) : ∃ p : G.Walk r r, p.support.toFinset.card=k+1 ∧ p.length=2*k := by
    induction k with
    | zero => exact ⟨.nil,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨p,card,len⟩ := ih (by omega)
      have miss : p.support.toFinset ≠ univ := by
        intro eq; rw [eq,card_univ] at card; omega
      obtain ⟨v,_,out⟩ := Finset.not_subset.mp (show ¬univ ⊆ p.support.toFinset from fun h => miss (Subset.antisymm (subset_univ _) h))
      obtain ⟨walk⟩ := connected.preconnected r v
      obtain ⟨x,hx,y,hy,edge⟩ := cross walk (List.mem_toFinset.mpr p.start_mem_support) out
      obtain ⟨q,eq,points⟩ := insert_edge p (List.mem_toFinset.mp hx) edge
      exact ⟨q,by rw [points,card_insert_of_notMem hy,card],by omega⟩
  have pos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨r⟩
  obtain ⟨p,card,len⟩ := build (Fintype.card A-1) (by omega)
  exact ⟨p,eq_univ_of_card _ (by omega),len⟩

end KotzigCoverWalk

