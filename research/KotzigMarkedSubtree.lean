import research.KotzigCoverWalk
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A small connected subtree meeting many designated vertices
Cut a short spanning walk into consecutive intervals. Each interval induces
a connected set. Averaging the designated vertices over the intervals
requires no edge-disjointness assumption. -/
namespace KotzigMarkedSubtree
open Finset SimpleGraph
variable {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A}

omit [Fintype A] in
private theorem piece {a b : A} (p : G.Walk a b) :
    (G.induce (p.support.toFinset : Set A)).Connected ∧ p.support.toFinset.card ≤ p.length+1 := by
  have eq : (p.support.toFinset : Set A) = {x | x ∈ p.support} := by ext; simp
  exact ⟨eq ▸ p.connected_induce_support,by simpa [Walk.length_support] using p.support.toFinset_card_le⟩

omit [Fintype A] in
/-- At most k+1 walk windows of at most m edges cover the walk. -/
private theorem windows (m k : ℕ) {a b : A} (p : G.Walk a b) (short : p.length ≤ (k+1)*m) :
    ∃ S : Fin (k+1) → Finset A, (∀ i, (G.induce (S i : Set A)).Connected ∧ (S i).card ≤ m+1) ∧
      ∀ x ∈ p.support, ∃ i, x ∈ S i := by
  induction k generalizing a b with
  | zero =>
    exact ⟨fun _ => p.support.toFinset,fun _ => ⟨(piece p).1,(piece p).2.trans (by simpa using short)⟩,
      fun x hx => ⟨0,List.mem_toFinset.mpr hx⟩⟩
  | succ k ih =>
    let l := p.take m
    let r := p.drop m
    have rem : r.length ≤ (k+1)*m := by
      dsimp [r]; rw [Walk.drop_length]; rw [Nat.succ_mul] at short; omega
    obtain ⟨S,small,cover⟩ := ih r rem
    let T : Fin (k+1+1) → Finset A := Fin.cases l.support.toFinset S
    refine ⟨T,?_,?_⟩
    · intro i; refine Fin.cases ?_ (fun j => small j) i
      exact ⟨(piece l).1,(piece l).2.trans (Nat.add_le_add_right (by simp [l,Walk.take_length]) _)⟩
    · intro x hx
      have split : x ∈ l.support ∨ x ∈ r.support :=
        (Walk.mem_support_append_iff ..).mp (show x ∈ (l.append r).support by rw [show l.append r = p from p.append_take_drop_eq m]; exact hx)
      rcases split with before|after
      · exact ⟨0,List.mem_toFinset.mpr before⟩
      · obtain ⟨j,mem⟩ := cover _ after; exact ⟨j.succ,mem⟩

/-- If b intervals of length m can cover a spanning tour, some connected
piece on at most m+1 vertices captures at least a 1/b share of any marked set. -/
theorem marked (connected : G.Connected) (r : A) (U : Finset A) (m b : ℕ) (b0 : 0 < b)
    (budget : 2*(Fintype.card A-1) ≤ b*m) :
    ∃ S : Finset A, (G.induce (S : Set A)).Connected ∧ S.card ≤ m+1 ∧ U.card ≤ b*(U ∩ S).card := by
  classical
  obtain ⟨p,full,len⟩ := KotzigCoverWalk.spanning connected r
  cases b with
  | zero => omega
  | succ b =>
    obtain ⟨S,small,cover⟩ := windows m b p (len ▸ budget)
    let points i := U ∩ S i
    obtain ⟨j,_,best⟩ := exists_max_image (univ : Finset (Fin (b+1))) (fun i => (points i).card) ⟨0,mem_univ _⟩
    have sub : U ⊆ univ.biUnion points := by
      intro x hx
      have h : x ∈ p.support := List.mem_toFinset.mp (full ▸ mem_univ x)
      obtain ⟨i,hi⟩ := cover x h; exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hx,hi⟩⟩
    refine ⟨S j,(small j).1,(small j).2,?_⟩
    apply ((card_le_card sub).trans (card_biUnion_le ..)).trans
    simpa using sum_le_sum (s:=univ) (fun i h => best i h)

/-- The designated subtree needed at the start of MPS 3.9.
Both cardinal bounds are integral. The parameter d may vary with |V|. -/
theorem protected_subtree (connected : G.Connected) (r : A) (U : Finset A) (d : ℕ) (large : 16 ≤ d)
    (order : 4*d^2 ≤ Fintype.card A) (markedCount : Fintype.card A ≤ d^3*U.card) :
    ∃ S : Finset A, (G.induce (S : Set A)).Connected ∧ 2*d^2*S.card ≤ Fintype.card A ∧
      Fintype.card A ≤ d^6*(U ∩ S).card := by
  let N := Fintype.card A
  let q := 4*d^2
  let m := N/q
  have q0 : 0 < q := by dsimp [q]; positivity
  have m0 : 1 ≤ m := (Nat.le_div_iff_mul_le q0).mpr (by simpa [q,N] using order)
  have lower : m*q ≤ N := Nat.div_mul_le_self .. 
  have upper : N < (m+1)*q := by simpa only [m,Nat.mul_comm q] using Nat.lt_mul_div_succ N q0
  have twice : m+1 ≤ 2*m := by omega
  have le : N ≤ 2*m*q := upper.le.trans (Nat.mul_le_mul_right q twice)
  have budget : 2*(N-1) ≤ (16*d^2)*m := calc
    2*(N-1) ≤ 2*N := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ ≤ 2*(2*m*q) := Nat.mul_le_mul_left _ le
    _ = _ := by dsimp [q]; ring
  obtain ⟨S,con,size,covered⟩ := marked connected r U m (16*d^2) (by positivity) budget
  refine ⟨S,con,?_,?_⟩
  · calc
      2*d^2*S.card ≤ 2*d^2*(2*m) := Nat.mul_le_mul_left _ (size.trans twice)
      _ = m*q := by dsimp [q]; ring
      _ ≤ _ := lower
  · calc
      Fintype.card A ≤ d^3*U.card := markedCount
      _ ≤ d^3*((16*d^2)*(U ∩ S).card) := Nat.mul_le_mul_left _ covered
      _ = 16*(d^5*(U ∩ S).card) := by ring
      _ ≤ d*(d^5*(U ∩ S).card) := Nat.mul_le_mul_right _ large
      _ = _ := by ring

end KotzigMarkedSubtree

