import OMAStatements.S_mo_191539
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Prod.Lex

/-!
# From a sequence of optional swaps to a single array

Source: https://mathoverflow.net/questions/191539
Credit: @Cameron-Lyons

This answers the request for a direct Karp map in the second question.
For the first question, Venkat-RJ already gave a proof via clique token
swapping in a companion to PR 147265. The construction here starts with
the permutation problem in https://cstheory.stackexchange.com/questions/25427.

## Source and encoding

Use r positions, m stages and target z in final position order, so z i
is the token required at position i. A stage may permute each class of
g t independently. To implement an optional swap, group just the two
offered positions. More generally, grouping one prescribed subset and
leaving the rest singleton gives Permutation Generation, MS6 in Garey
and Johnson. In the product convention the successive lists are obtained
by composing on the right. Reversing the order of the stages converts
the opposite product convention.

Make an outgoing vertex A and an incoming vertex B for every row. There
is a row for each (stage, class) with r ports, even for empty classes,
and a singleton terminal row for each token. Draw A → B wires along
each position i from terminal i through its successive classes and
finally to terminal z i. In each class, join each unused outgoing port
to its own unused incoming port as a filler wire. Include parallel arcs
as separate records. Thus each port on each side belongs to one wire.

Add a vertex C for each token color. For each class row add B → C and
C → A for every color. For terminal i use only color i. There are
n = m*r*r+r arcs of each of the three types. Number rows consecutively
on each side in lexicographic order, terminals last. Number vertices
in the order A, one padding vertex, B, C starting at 1. Add n loops
at the padding vertex. Sort the 4n records by tail, breaking ties in
generation order. Return the list of heads. Every vertex is balanced,
so the sorted target array is the list of tails.

## Correctness

In a legal routing, color each real wire by its token and each filler
at port i by the input token at i in that stage. Each class then uses
every color once on each side. Conversely the fillers use the same
colors on both sides, forcing a permutation between the real inputs
and outputs within each class. Terminals fix both boundary conditions.

Such colorings are precisely partitions of the nonpadding arcs into
directed triangles. Pair a wire of color c with the two palette arcs
through c at its endpoints. Conversely read the color from the third
vertex of each triangle. Each palette arc must be used once.

At three positions with tails a,b,c in such a triangle, the entries
are b,c,a. Swap the first position with the second and then the third.
Both swaps cross the padding block. This gives 2n legal swaps. In the
other direction, distinguish tokens even with repeated values. Every
sorting permutation sends each head to a matching tail. Its cycles stay
in the padding or rotate through A,B,C. There are at most n cycles of
each kind. Starting from 4n cycles a swap loses at most one. Thus 2n
swaps are necessary, and equality forces fixed padding and n triangles.
The Lean proof uses labels constant on the cycles to prove this bound.

## Time bounds and references

The source explicitly lists the permutation and stages. Construct the
class table by scanning each stage and use nested loops over stages,
rows and ports, followed by comparison sorting. This takes polynomial
time, with O(n log(n+1)) work on indices after reading the input. The
largest label is at most 2*(m*r+r)+r+1. No routing witness is needed
to build the array. Malformed source strings may be sent to [2,1].

For membership in NP, check the input and reject out-of-range indices.
A certificate for length 2N has at most N pairs of indices, costing
O(N log(N+1)) bits. The verifier uses at most (2N)^2 order comparisons,
tracing each compared position through at most N swaps. All compared
values are input entries. For exactly N swaps, also test length equality.
These bounds apply to binary encodings. Together with the NP-hardness
of MS6 this proves NP-completeness. The cost analysis and published
source hardness theorem are external to Lean.

* Garey, Johnson, Miller and Papadimitriou, The Complexity of Coloring
  Circular Arcs and Chords (1980), https://doi.org/10.1137/0601025.
* For the connection of triangle decompositions to unrestricted swaps,
  see Bonnet, Miltzow and Rzążewski, Complexity of Token Swapping and its
  Variants (2018), Lemma 2 and Theorem 9, https://doi.org/10.1007/s00453-017-0387-0.
* Prior answer to the first question via a different reduction
  https://github.com/Venkat-RJ/open-math-agents/blob/9d1bdccad989ccafe5359173396374f4bc6f8fea/research/mo191539/Reduction.md
-/

open OMA.S_mo_191539 Finset

namespace SeparatedSwaps

variable {k n : ℕ}

private theorem trace_eq (ps : List (Move k)) (i : Fin k) :
    origin ps i = (route ps).symm i := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (if origin ps i = p.1 then p.2 else if origin ps i = p.2 then p.1 else
      origin ps i) = Equiv.swap p.1 p.2 ((route ps).symm i)
    rw [ih, Equiv.swap_apply_def]

private theorem verifier (m : ℕ) (a : Fin (2*m) → ℕ) (ps : List (Move (2*m))) :
    verify m a ps = true ↔ ps.length ≤ m ∧ (∀ i, 0 < a i) ∧ sorts a ps := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const, trace_eq, sorts, legal]
  constructor
  · rintro ⟨⟨len, ok⟩, h⟩
    exact ⟨len, fun i => (h i).1, ok, fun {i j} hij => (h i).2 j hij⟩
  · rintro ⟨len, pos, ok, sorted⟩
    exact ⟨⟨len, ok⟩, fun i => ⟨pos i, fun _ h => sorted h⟩⟩

/-- Sorted arrays with the same multiset agree, including at ties. -/
private theorem sorted_le {a b : Fin k → ℕ} (ha : Monotone a) (hb : Monotone b)
    (e : Equiv.Perm (Fin k)) (he : ∀ i, a i = b (e i)) (i : Fin k) : b i ≤ a i := by
  by_contra! h
  have low : Set.MapsTo e (Iic i : Finset _) (Iio i : Finset _) := by
    intro j hj
    have hij := ha (show j ≤ i from mem_Iic.mp hj)
    rw [he] at hij
    apply mem_Iio.mpr
    exact lt_of_not_ge fun h' => (not_le_of_gt h) ((hb h').trans hij)
  have s := card_le_card_of_injOn e low e.injective.injOn
  rw [Fin.card_Iic, Fin.card_Iio] at s
  omega

private theorem follows {tail head : Slot n → ℕ} {part : ℕ → ℕ}
    (D : Layout n tail head part) {ps : List (Move (2*(2*n)))} (ok : sorts head ps) :
    ∀ i, tail (route ps i) = head i := by
  obtain ⟨e, he⟩ := D.balance
  let a := fun j => head ((route ps).symm j)
  let g := (route ps).symm.trans e
  have ha : Monotone a := ok.2
  have hg : ∀ j, a j = tail (g j) := fun j => he _
  have back : ∀ j, tail j = a (g.symm j) := by
    intro j
    rw [hg, Equiv.apply_symm_apply]
  intro i
  have eq : tail (route ps i) = a (route ps i) :=
    le_antisymm (sorted_le ha D.ordered g hg _) (sorted_le D.ordered ha g.symm back _)
  simpa [a] using eq

/-- Initially every position has its own label. Each move requires
identifying at most two labels to keep the label constant on token paths. -/
private theorem label_bound (ps : List (Move k)) :
    ∃ g : Fin k → Fin k, (∀ i, g (route ps i) = g i) ∧
      k ≤ (univ.image g).card + ps.length := by
  induction ps with
  | nil => exact ⟨id, fun _ => rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨g, inv, bound⟩ := ih
    let merge := fun c => if c = g p.1 then g p.2 else c
    let f := merge ∘ g
    have same : f p.1 = f p.2 := by simp [f, merge]
    refine ⟨f, ?_, ?_⟩
    · intro i
      change merge (g (route ps (Equiv.swap p.1 p.2 i))) = f i
      rw [inv]
      change f (Equiv.swap p.1 p.2 i) = f i
      by_cases h : i = p.1
      · rw [h, Equiv.swap_apply_left, same]
      by_cases h' : i = p.2
      · rw [h', Equiv.swap_apply_right, same]
      rw [Equiv.swap_apply_of_ne_of_ne h h']
    · have sub : univ.image g ⊆ insert (g p.1) (univ.image f) := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        by_cases h : g j = g p.1
        · exact mem_insert.mpr (.inl h)
        · exact mem_insert.mpr (.inr (mem_image.mpr ⟨j, mem_univ _, by simp [f, merge, h]⟩))
      have lim := (card_le_card sub).trans (card_insert_le _ _)
      rw [List.length_cons]
      omega

private def first (n r : ℕ) : Finset (Slot n) := univ.filter (fun i => i.val < r)

private theorem first_card (r : ℕ) (hr : r ≤ 2*(2*n)) : (first n r).card = r := by
  conv_rhs => rw [← card_fin r]
  refine card_bij (fun i hi => (⟨i.val, (mem_filter.mp hi).2⟩ : Fin r))
    (fun _ _ => mem_univ _) ?_ ?_
  · intro i _ j _ e
    exact Fin.ext (congrArg (fun z : Fin r => z.val) e)
  · intro i _
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hr⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩

private theorem moves_class {tail head : Slot n → ℕ} {part : ℕ → ℕ}
    (D : Layout n tail head part) {f : Slot n → Slot n} (hf : ∀ i, tail (f i) = head i)
    (i : Slot n) : block (f i) = nextClass (block i) := by
  rw [← D.tails, hf, D.heads]

private theorem low {i : Slot n} : i.val < 2*n ↔ block i = 0 ∨ block i = 1 := by
  unfold block
  split_ifs <;> simp <;> omega

private theorem active_cases (i : Slot n) (h : block i ≠ 1) :
    block i = 0 ∨ block i = 2 ∨ block i = 3 := by
  unfold block at *
  split_ifs at * <;> omega

private theorem cycle_shape {f : Slot n → Slot n}
    (rot : ∀ i, block (f i) = nextClass (block i)) {i : Slot n} (hi : block i = 0) :
    block (f i) = 2 ∧ block (f (f i)) = 3 ∧ block (f (f (f i))) = 0 := by
  simp only [rot, hi]
  decide

/-- Each active label has a representative in A, and the padding
labels are already in the first half. -/
private theorem visit {f : Slot n → Slot n}
    (rot : ∀ i, block (f i) = nextClass (block i)) (i : Slot n) :
    block i = 0 ∨ block i = 1 ∨ block (f i) = 0 ∨ block (f (f i)) = 0 := by
  by_cases h : block i = 1
  · exact .inr (.inl h)
  rcases active_cases i h with h0 | h2 | h3
  · exact .inl h0
  · right; right; right
    rw [rot, rot, h2]
    rfl
  · right; right; left
    rw [rot, h3]
    rfl

private theorem necessary {tail head : Slot n → ℕ} {part : ℕ → ℕ}
    (D : Layout n tail head part) {ps : List (Move (2*(2*n)))} (ok : sorts head ps) :
    2*n ≤ ps.length ∧ (ps.length ≤ 2*n → triangles tail head) := by
  let f := route ps
  have hf : ∀ i, tail (f i) = head i := follows D ok
  have rot := moves_class D hf
  obtain ⟨g, hg, bound⟩ := label_bound ps
  change ∀ i, g (f i) = g i at hg
  let S := first n (2*n)
  have mem {i : Slot n} (h : block i = 0 ∨ block i = 1) : i ∈ S :=
    mem_filter.mpr ⟨mem_univ _, low.mpr h⟩
  have sub : univ.image g ⊆ S.image g := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    apply mem_image.mpr
    rcases visit rot i with a | b | c | d
    · exact ⟨i, mem (.inl a), rfl⟩
    · exact ⟨i, mem (.inr b), rfl⟩
    · exact ⟨f i, mem (.inl c), hg i⟩
    · exact ⟨f (f i), mem (.inl d), (hg _).trans (hg _)⟩
  have sCard : S.card = 2*n := first_card _ (by omega)
  have upper := (card_le_card sub).trans card_image_le
  refine ⟨by omega, ?_⟩
  intro len
  have uniq : Set.InjOn g S := by
    apply card_image_iff.mp
    have lower := card_le_card sub
    exact le_antisymm card_image_le (by omega)
  have pad : ∀ i, block i = 1 → f i = i := by
    intro i hi
    have hi' : block (f i) = 1 := by rw [rot, hi]; rfl
    exact uniq (mem (.inr hi')) (mem (.inr hi)) (hg _)
  have three : ∀ i, block i = 0 → f (f (f i)) = i := by
    intro i hi
    exact uniq (mem (.inl (cycle_shape rot hi).2.2)) (mem (.inl hi))
      ((hg _).trans ((hg _).trans (hg _)))
  refine ⟨f, hf, ?_, pad⟩
  intro i
  rcases visit rot i with a | b | c | d
  · exact three i a
  · rw [pad i b, pad i b, pad i b]
  · exact f.injective (three _ c)
  · exact f.injective (f.injective (three _ d))

/-- The first class is separated from both of the other active classes. -/
private theorem gap {x y : Slot n} (hx : block x = 0) (hy : block y = 2 ∨ block y = 3) :
    x.val + 1 < y.val := by
  have a : x.val < n := by
    unfold block at hx
    split_ifs at hx
    omega
  have b : 2*n ≤ y.val := by
    unfold block at hy
    split_ifs at hy <;> simp at hy <;> omega
  omega

/-- Representative of each triangle in the first block. -/
private def anchor (f : Slot n → Slot n) (i : Slot n) : Slot n :=
  if block i = 2 then f (f i) else if block i = 3 then f i else i

private theorem make_moves (f : Slot n → Slot n)
    (rot : ∀ i, block (f i) = nextClass (block i))
    (three : ∀ i, f (f (f i)) = i)
    (s : Finset (Slot n)) (hs : ∀ i ∈ s, block i = 0) :
    ∃ ps : List (Move (2*(2*n))), ps.length = 2*s.card ∧
      (∀ p ∈ ps, legal p) ∧
      ∀ i, route ps i = if anchor f i ∈ s then f i else i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp [route]⟩
  | @insert x s hx ih =>
    have h0 := hs x (mem_insert_self x s)
    obtain ⟨h2,h3,_⟩ := cycle_shape rot h0
    have d1 := gap h0 (.inl h2)
    have d2 := gap h0 (.inr h3)
    have ne : f x ≠ f (f x) := by
      intro e
      rw [e] at h2
      omega
    have nz : f (f x) ≠ x := by
      intro e
      rw [e] at h3
      omega
    have nx : f x ≠ x := by
      intro e
      rw [e] at h2
      omega
    obtain ⟨ps, len, legal_ps, act⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    refine ⟨(x, f x) :: (x, f (f x)) :: ps, ?_, ?_, ?_⟩
    · rw [List.length_cons, List.length_cons, len, card_insert_of_notMem hx]
      omega
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact Or.inl d1
      · exact Or.inl d2
      · exact legal_ps p hp
    · have a0 : anchor f x = x := by simp [anchor, h0]
      have a2 : anchor f (f x) = x := by simp [anchor, h2, three]
      have a3 : anchor f (f (f x)) = x := by simp [anchor, h3, three]
      intro i
      change route ps (Equiv.swap x (f (f x)) (Equiv.swap x (f x) i)) = _
      by_cases e0 : i = x
      · subst i
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne nx ne, act]
        simp [a0, a2, hx]
      by_cases e2 : i = f x
      · subst i
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left, act]
        simp [a2, a3, hx]
      by_cases e3 : i = f (f x)
      · subst i
        rw [Equiv.swap_apply_of_ne_of_ne nz ne.symm, Equiv.swap_apply_right, act]
        simp [a3, a0, hx, three]
      have other : anchor f i ≠ x := by
        unfold anchor
        split_ifs
        · intro h
          exact e2 ((three i).symm.trans (congrArg f h))
        · intro h
          exact e3 ((three i).symm.trans (congrArg (fun j => f (f j)) h))
        · exact e0
      rw [Equiv.swap_apply_of_ne_of_ne e0 e2, Equiv.swap_apply_of_ne_of_ne e0 e3, act]
      simp [other]

private theorem sufficient {tail head : Slot n → ℕ} {part : ℕ → ℕ}
    (D : Layout n tail head part) (ht : triangles tail head) :
    ∃ ps : List (Move (2*(2*n))), ps.length = 2*n ∧ sorts head ps := by
  obtain ⟨f, hf, three, pad⟩ := ht
  have rot := moves_class D hf
  have inA (i : Slot n) : i ∈ first n n ↔ block i = 0 := by
    simp only [first, mem_filter, mem_univ, true_and, block]
    split_ifs <;> simp <;> omega
  obtain ⟨ps,len,ok,act⟩ := make_moves f rot three (first n n) (fun i h => (inA i).mp h)
  rw [first_card _ (by omega)] at len
  have action : ∀ i, route ps i = f i := by
    intro i
    rw [act]
    by_cases h : block i = 1
    · simp [pad i h]
    have ha : block (anchor f i) = 0 := by
      rcases active_cases i h with a | b | c
      · simp [anchor, a]
      · simp [anchor, rot, b, nextClass]
      · simp [anchor, rot, c, nextClass]
    rw [if_pos ((inA _).mpr ha)]
  refine ⟨ps, len, ok, ?_⟩
  have eq : (fun j => head ((route ps).symm j)) = tail := by
    funext j
    rw [← hf, ← action, Equiv.apply_symm_apply]
  rw [eq]
  exact D.ordered

end SeparatedSwaps

open OMA.S_mo_191539

namespace SeparatedSwaps

/-- Use the original index only to resolve ties in the key. -/
private theorem rank_by {α : Type} [Fintype α] {n : ℕ}
    (cnt : Fintype.card α = n) (key : α → ℕ) :
    ∃ e : α ≃ Fin n, ∀ i j, e i ≤ e j → key i ≤ key j := by
  let idx := Fintype.equivFinOfCardEq cnt
  let pair := fun i => toLex (key i, idx i)
  have hinj : Function.Injective pair := by
    intro i j h
    exact idx.injective (congrArg Prod.snd (toLex_inj.mp h))
  let : LinearOrder α := LinearOrder.lift' pair hinj
  let e := (Fintype.orderIsoFinOfCardEq α cnt).symm
  refine ⟨e.toEquiv, ?_⟩
  intro i j h
  have h' : i ≤ j := e.le_iff_le.mp h
  exact Prod.Lex.monotone_fst (pair i) (pair j) h'

private theorem block_bounds {n b : ℕ} (hb : b < 4) (i : Slot n) :
    block i = b ↔ b*n ≤ i.val ∧ i.val < b*n+n := by
  unfold block
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl <;>
    split_ifs <;> simp <;> omega

theorem arrange {m r n : ℕ} (count : n = m*r*r+r) (b : ℕ) (hb : b < 4)
    (key : Port m r → ℕ) :
    ∃ X : Port m r → Slot n, Indexing X b ∧ ∀ i j, X i ≤ X j → key i ≤ key j := by
  have cnt : Fintype.card (Port m r) = n := by
    simp [Port, Fintype.card_sum, Fintype.card_prod, count, Nat.mul_assoc]
  obtain ⟨e, he⟩ := rank_by cnt key
  have upper : b*n+n ≤ 2*(2*n) := by
    have hh := Nat.mul_le_mul_right n (show b ≤ 3 by omega)
    omega
  let X : Port m r → Slot n := fun i => ⟨b*n+(e i).val, by omega⟩
  refine ⟨X, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j h
    have eq : b*n+(e i).val = b*n+(e j).val := congrArg Fin.val h
    exact e.injective (Fin.ext (Nat.add_left_cancel eq))
  · intro i
    apply (block_bounds hb _).mpr
    change b*n ≤ b*n+(e i).val ∧ b*n+(e i).val < b*n+n
    omega
  · intro j hj
    obtain ⟨lower, high⟩ := (block_bounds hb j).mp hj
    let k : Fin n := ⟨j.val - b*n, by omega⟩
    refine ⟨e.symm k, Fin.ext ?_⟩
    change b*n+(e (e.symm k)).val = j.val
    rw [e.apply_symm_apply]
    exact Nat.add_sub_of_le lower
  · intro i j h
    change b*n+(e i).val ≤ b*n+(e j).val at h
    exact he _ _ (Nat.le_of_add_le_add_left h)

end SeparatedSwaps

open OMA.S_mo_191539

namespace SeparatedSwaps

/-- Outgoing port carrying position i at time u, including the start terminal. -/
private def outgoing {m r : ℕ} (g : Fin m → Fin r → Fin r)
    (u : Fin (m+1)) (i : Fin r) : Port m r :=
  Fin.cases (.inr i) (fun t => .inl (t, g t i, i)) u

/-- Locate the outgoing port attached to an incoming port.
Each unused port is connected to the corresponding unused port. -/
private def previousPort {m r : ℕ} (g : Fin m → Fin r → Fin r) (z : Equiv.Perm (Fin r)) :
    Port m r → Port m r
  | .inl (t,b,i) =>
      if b = g t i then outgoing g t.castSucc i else .inl (t,b,i)
  | .inr j => outgoing g (Fin.last m) (z.symm j)

private theorem link_bij {m r : ℕ} [Finite (Port m r)] (g : Fin m → Fin r → Fin r) (z : Equiv.Perm (Fin r)) :
    Function.Bijective (previousPort g z) := by
  have hit (u : Fin (m+1)) (i : Fin r) : ∃ d, previousPort g z d = outgoing g u i := by
    induction u using Fin.lastCases with
    | last => exact ⟨.inr (z i), by simp [previousPort]⟩
    | cast t => exact ⟨.inl (t, g t i, i), by simp [previousPort]⟩
  have onto : Function.Surjective (previousPort g z) := by
    rintro (⟨t,b,i⟩ | i)
    · by_cases h : b = g t i
      · subst b
        exact hit t.succ i
      · exact ⟨.inl (t, b, i), by simp [previousPort, h]⟩
    · exact hit 0 i
  exact ⟨Finite.injective_iff_surjective.mpr onto, onto⟩

theorem wire_supply {m r n : ℕ} (g : Fin m → Fin r → Fin r)
    (z : Equiv.Perm (Fin r)) {X : Port m r → Slot n} (A : Indexing X 0) :
    ∃ Y w, Indexing Y 0 ∧ Wiring g z X Y w := by
  have : Finite (Port m r) := Finite.of_injective _ A.inj
  obtain ⟨inj, sur⟩ := link_bij g z
  let Y := X ∘ previousPort g z
  let w := fun t i => X (outgoing g t i)
  have unique : Function.Injective Y := A.inj.comp inj
  have cover (e : Port m r) : ∃ d, X e = Y d := by
    obtain ⟨d, rfl⟩ := sur e
    exact ⟨d, rfl⟩
  refine ⟨Y, w, ⟨unique, fun _ => A.atBlock _, ?_⟩,
    ⟨fun _ => rfl, ?_, fun _ _ => rfl, ?_, ?_, cover, unique⟩⟩
  · intro i h
    obtain ⟨e, rfl⟩ := A.onto i h
    obtain ⟨d, hd⟩ := cover e
    exact ⟨d, hd.symm⟩
  · intro i
    simp [Y, previousPort, w]
  · intro t i
    simp [Y, previousPort, w]
  · intro t b i h
    simp [Y, previousPort, h]

end SeparatedSwaps

open OMA.S_mo_191539
namespace SeparatedSwaps
variable {m r n : ℕ} {X Y U V : Port m r → Slot n}

/-- Define an array by independently prescribing its four blocks. -/
private theorem assemble {T : Type} (A : Indexing X 0) (B : Indexing U 2)
    (C : Indexing V 3) (a b c : Port m r → T) (pad : Slot n → T) :
    ∃ d : Slot n → T, (∀ i, d (X i) = a i) ∧ (∀ i, d (U i) = b i) ∧
      (∀ i, d (V i) = c i) ∧ ∀ j, block j = 1 → d j = pad j := by
  classical
  let d := fun j =>
    if h : block j = 0 then a (A.onto j h).choose
    else if h : block j = 2 then b (B.onto j h).choose
    else if h : block j = 3 then c (C.onto j h).choose
    else pad j
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [d]
    rw [dif_pos (A.atBlock i), A.inj (A.onto _ (A.atBlock i)).choose_spec]
  · intro i
    dsimp [d]
    rw [dif_neg (by rw [B.atBlock]; decide), dif_pos (B.atBlock i),
      B.inj (B.onto _ (B.atBlock i)).choose_spec]
  · intro i
    dsimp [d]
    rw [dif_neg (by rw [C.atBlock]; decide), dif_neg (by rw [C.atBlock]; decide),
      dif_pos (C.atBlock i), C.inj (C.onto _ (C.atBlock i)).choose_spec]
  · intro j hj
    simp [d, hj]

private theorem cases_slot (A : Indexing X 0) (B : Indexing U 2) (C : Indexing V 3)
    (j : Slot n) :
    (∃ e, X e = j) ∨ (∃ e, U e = j) ∨ (∃ e, V e = j) ∨ block j = 1 := by
  by_cases h : block j = 1
  · exact .inr (.inr (.inr h))
  have c : block j = 0 ∨ block j = 2 ∨ block j = 3 := by
    unfold block at *
    split_ifs at * <;> omega
  exact c.imp (A.onto j) (fun h' => h'.imp (B.onto j) (fun h3 => .inl (C.onto j h3)))

private theorem in_order {b : ℕ} {key : Port m r → ℕ} {t : Slot n → ℕ}
    (A : Indexing X b) (ha : ∀ i j, X i ≤ X j → key i ≤ key j) (ta : ∀ i, t (X i) = key i)
    {i j : Slot n} (hi : block i = b) (hj : block j = b) (h : i ≤ j) :
    t i ≤ t j := by
  obtain ⟨p,rfl⟩ := A.onto i hi
  obtain ⟨q,rfl⟩ := A.onto j hj
  rw [ta, ta]
  exact ha _ _ h

private theorem block_mono : Monotone (@block n) := by
  intro i j h
  have v : i.val ≤ j.val := h
  unfold block
  split_ifs <;> omega

private theorem choose_keys (m r : ℕ) :
    ∃ (L : ℕ) (a : Port m r → ℕ), L = m*r+r ∧ (∀ i, 0 < a i ∧ a i ≤ L) ∧
      (∀ i j, a i = a j ↔ row i = row j) := by
  let T := (Fin m × Fin r) ⊕ Fin r
  let e := Fintype.equivFin T
  refine ⟨Fintype.card T, fun i => (e (row i)).val + 1, ?_, ?_, ?_⟩
  · simp [T, Fintype.card_sum, Fintype.card_prod]
  · intro i
    exact ⟨Nat.succ_pos _, (e (row i)).isLt⟩
  · intro i j
    exact ⟨fun h => e.injective (Fin.ext (Nat.succ.inj h)), fun h => by simp only [h]⟩

private def zone (L v : ℕ) : ℕ :=
  if v ≤ L then 0 else if v = L+1 then 1 else if v ≤ 2*L+1 then 2 else 3

private theorem zone_mono (L : ℕ) : Monotone (zone L) := by
  intro i j h
  unfold zone
  split_ifs <;> omega

private theorem balance_table (A : Indexing X 0) (A' : Indexing Y 0)
    (B : Indexing U 2) (C : Indexing V 3) {t h : Slot n → ℕ}
    (h1 : ∀ i, h (Y i) = t (U i)) (h2 : ∀ i, h (U i) = t (V i))
    (h3 : ∀ i, h (V i) = t (X i)) (hp : ∀ j, block j = 1 → h j = t j) :
    ∃ e : Equiv.Perm (Slot n), ∀ j, h j = t (e j) := by
  obtain ⟨f, fa, fb, fc, fd⟩ := assemble A' B C U V X id
  have surj : Function.Surjective f := by
    intro j
    rcases cases_slot A B C j with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | hj
    · exact ⟨_,fc e⟩
    · exact ⟨_,fa e⟩
    · exact ⟨_,fb e⟩
    · exact ⟨_,fd j hj⟩
  refine ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj), ?_⟩
  intro j
  change h j = t (f j)
  rcases cases_slot A' B C j with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | hj
  · rw [fa, h1]
  · rw [fb, h2]
  · rw [fc, h3]
  · rw [fd j hj, hp j hj]; rfl

private theorem realize (g : Fin m → Fin r → Fin r) (z : Equiv.Perm (Fin r))
    (hn : n = m*r*r+r) :
    ∃ (tail head : Slot n → ℕ) (part : ℕ → ℕ) (X Y U V : Port m r → Slot n)
      (w : Fin (m+1) → Fin r → Slot n),
      Layout n tail head part ∧ Graph tail head X Y U V ∧ Wiring g z X Y w ∧
        ∀ i, head i ≤ 2*(m*r+r)+r+1 := by
  obtain ⟨L, a, size, bounds, distinct⟩ := choose_keys m r
  let b := fun i => L+1+a i
  let c := fun i : Port m r => 2*L+2+(col i).val
  obtain ⟨X, A, aord⟩ := arrange hn 0 (by decide) a
  obtain ⟨U, B, bord⟩ := arrange hn 2 (by decide) b
  obtain ⟨V, C, cord⟩ := arrange hn 3 (by decide) c
  obtain ⟨Y, w, A', W⟩ := wire_supply g z A
  obtain ⟨t, ta, tb, tc, td⟩ := assemble A B C a b c (fun _ => L+1)
  obtain ⟨h, ha, hb, hc, hd⟩ := assemble A' B C b c a (fun _ => L+1)
  have za (i) : zone L (a i) = 0 := by simp [zone, (bounds i).2]
  have zb (i) : zone L (b i) = 2 := by
    have := bounds i
    unfold zone b
    split_ifs <;> omega
  have zc (i) : zone L (c i) = 3 := by
    unfold zone c
    split_ifs <;> omega
  have zd : zone L (L+1) = 1 := by simp [zone]
  have zt (j) : zone L (t j) = block j := by
    rcases cases_slot A B C j with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | hj
    · rw [ta, za, A.atBlock]
    · rw [tb, zb, B.atBlock]
    · rw [tc, zc, C.atBlock]
    · rw [td j hj, zd, hj]
  have pad (i) (hi : block i = 1) : h i = t i := by rw [td i hi, hd i hi]
  refine ⟨t, h, zone L, X, Y, U, V, w, ⟨?_, ?_, ?_, zt, ?_, pad⟩,
    ⟨A, A', B, C, ?_, ?_, ?_⟩, W, ?_⟩
  · intro j
    rcases cases_slot A' B C j with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | hj
    · rw [ha]; unfold b; omega
    · rw [hb]; unfold c; omega
    · rw [hc]; exact (bounds e).1
    · rw [hd j hj]; omega
  · intro i j le
    have lm := block_mono le
    by_cases eq : block i = block j
    · rcases cases_slot A B C j with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | hj
      · exact in_order A aord ta (eq.trans (A.atBlock e)) (A.atBlock e) le
      · exact in_order B bord tb (eq.trans (B.atBlock e)) (B.atBlock e) le
      · exact in_order C cord tc (eq.trans (C.atBlock e)) (C.atBlock e) le
      · rw [td i (eq.trans hj), td j hj]
    · by_contra! bad
      have rev := zone_mono L bad.le
      rw [zt, zt] at rev
      exact eq (le_antisymm lm rev)
  · exact balance_table A A' B C (fun e => (ha e).trans (tb e).symm)
      (fun e => (hb e).trans (tc e).symm) (fun e => (hc e).trans (ta e).symm) pad
  · intro j
    rcases cases_slot A' B C j with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | hj
    · rw [ha, zb, A'.atBlock]; rfl
    · rw [hb, zc, B.atBlock]; rfl
    · rw [hc, za, C.atBlock]; rfl
    · rw [hd j hj, zd, hj]; rfl
  · intro i j
    rw [ha, tb]
    exact (Nat.add_left_cancel_iff).trans (distinct i j)
  · intro i j
    rw [hb, tc]
    exact Nat.add_left_cancel_iff.trans (Fin.val_injective.eq_iff)
  · intro i j
    rw [hc, ta]
    exact distinct i j
  · intro j
    rw [← size]
    rcases cases_slot A' B C j with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | hj
    · rw [ha]
      have := (bounds e).2
      unfold b
      omega
    · rw [hb]
      have := (col e).isLt
      unfold c
      omega
    · rw [hc]
      have := (bounds e).2
      omega
    · rw [hd j hj]
      omega

end SeparatedSwaps

open OMA.S_mo_191539

namespace SeparatedSwaps

/-- A permutation preserving the fibers of g may be restricted to one
fiber, fixing all other positions. The color map at the input is a
permutation, so the resulting row still uses every color once. -/
private theorem gate_row {r : ℕ} (g : Fin r → Fin r) (b : Fin r)
    (u v p : Equiv.Perm (Fin r)) (hp : ∀ i, g (p i) = g i)
    (hv : ∀ i, v i = u (p i)) :
    Function.Bijective (fun i => if b = g i then v i else u i) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  dsimp at h
  by_cases hi : b = g i
  · rw [if_pos hi] at h
    by_cases hj : b = g j
    · rw [if_pos hj] at h
      exact v.injective h
    rw [if_neg hj, hv] at h
    have h' := u.injective h
    exact (hj (hi.trans ((hp i).symm.trans (congrArg g h')))).elim
  rw [if_neg hi] at h
  by_cases hj : b = g j
  · rw [if_pos hj, hv] at h
    have h' := u.injective h.symm
    exact (hi (hj.trans ((hp j).symm.trans (congrArg g h')))).elim
  rw [if_neg hj] at h
  exact u.injective h

/-- Read the output colors back in the input palette of the same
gate. The unused ports agree, so an active output always selects an
active input. The selections assemble to one legal layer. -/
private theorem read_layer {r : ℕ} (g : Fin r → Fin r)
    (p q : Fin r → Equiv.Perm (Fin r))
    (idle : ∀ b i, b ≠ g i → p b i = q b i) :
    ∃ s : Equiv.Perm (Fin r), (∀ i, g (s i) = g i) ∧
      ∀ i, p (g i) i = q (g (s i)) (s i) := by
  let f := fun i => (q (g i)).symm (p (g i) i)
  have color (i : Fin r) : q (g i) (f i) = p (g i) i := by
    exact Equiv.apply_symm_apply _ _
  have group_eq (i : Fin r) : g (f i) = g i := by
    by_contra bad
    have same := (idle _ (f i) (Ne.symm bad)).trans (color i)
    exact bad (congrArg g ((p _).injective same))
  have inj : Function.Injective f := by
    intro i j eq
    have same := (group_eq i).symm.trans ((congrArg g eq).trans (group_eq j))
    have hi := color i
    rw [same, eq, color] at hi
    exact (p _).injective hi.symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), group_eq, ?_⟩
  intro i
  change p (g i) i = q (g (f i)) (f i)
  rw [group_eq, color]

theorem routing {m r n : ℕ} {g z} {X Y : Port m r → Slot n} {w}
    (W : @Wiring m r n g z X Y w) : generates g z ↔ painted X Y := by
  constructor
  · rintro ⟨a, start, stop, layer⟩
    let q : Rows m r := fun t _ => a t.castSucc
    have gate (t : Fin m) (b : Fin r) : Function.Bijective
        (fun i => if b = g t i then a t.succ i else a t.castSucc i) := by
      obtain ⟨p, hp, hv⟩ := layer t
      exact gate_row (g t) b _ _ p hp hv
    let p : Rows m r := fun t b => Equiv.ofBijective _ (gate t b)
    have at_input (u : Fin (m+1)) (i : Fin r) (d : Port m r) (h : w u i = Y d) :
        a u i = ink q d := by
      induction u using Fin.lastCases with
      | last =>
        have hd := W.unique ((W.finish i).trans h)
        rw [← hd]
        exact stop i
      | cast t =>
        have hd := W.unique ((W.inGate t i).trans h)
        rw [← hd]
        rfl
    refine ⟨p, q, ?_⟩
    rintro (⟨t,b,i⟩ | i) d h
    · change (if b = g t i then a t.succ i else a t.castSucc i) = ink q d
      by_cases hb : b = g t i
      · rw [if_pos hb]
        subst b
        exact at_input _ _ _ ((W.outGate t i).symm.trans h)
      · rw [if_neg hb]
        have hd := W.unique ((W.idle t b i hb).symm.trans h)
        rw [← hd]
        rfl
    · exact (start i).symm.trans (at_input _ _ _ ((W.start i).symm.trans h))
  · rintro ⟨p, q, agree⟩
    let wireColor : Fin (m+1) → Fin r → Fin r :=
      Fin.cases (fun i => i) (fun t i => p t (g t i) i)
    have at_output (u : Fin (m+1)) (i : Fin r) (d : Port m r) (h : w u i = Y d) :
        wireColor u i = ink q d := by
      induction u using Fin.cases with
      | zero =>
        exact agree _ _ ((W.start i).trans h)
      | succ t =>
        exact agree _ _ ((W.outGate t i).trans h)
    have input (t : Fin m) (i : Fin r) : wireColor t.castSucc i = q t (g t i) i :=
      at_output _ _ _ (W.inGate t i).symm
    have layer (t : Fin m) : ∃ s : Equiv.Perm (Fin r),
        (∀ i, g t (s i) = g t i) ∧ ∀ i, wireColor t.succ i = wireColor t.castSucc (s i) := by
      have idle (b i : Fin r) (h : b ≠ g t i) : p t b i = q t b i :=
        agree _ _ (W.idle t b i h)
      obtain ⟨s, hs, col⟩ := read_layer _ _ _ idle
      refine ⟨s, hs, fun i => ?_⟩
      rw [input]
      exact col i
    have perm (u : Fin (m+1)) : Function.Bijective (wireColor u) := by
      induction u using Fin.induction with
      | zero => exact Function.bijective_id
      | succ t ih =>
        obtain ⟨s, _, h⟩ := layer t
        have h' : wireColor t.succ = wireColor t.castSucc ∘ s := funext h
        rw [h']
        exact ih.comp s.bijective
    refine ⟨fun u => Equiv.ofBijective _ (perm u), fun _ => rfl, ?_, layer⟩
    intro i
    exact at_output _ _ _ (W.finish i).symm

end SeparatedSwaps

open OMA.S_mo_191539

namespace SeparatedSwaps

variable {m r n : ℕ}

private theorem join_triples {E : Type} {tail head : Slot n → ℕ} {part : ℕ → ℕ}
    (D : Layout n tail head part) (A B C : E → Slot n)
    (ha : Function.Injective A) (hb : Function.Injective B) (hc : Function.Injective C)
    (ca : ∀ e, block (A e) = 0) (cb : ∀ e, block (B e) = 2) (cc : ∀ e, block (C e) = 3)
    (all : ∀ i, block i = 1 ∨ (∃ e, A e = i) ∨ (∃ e, B e = i) ∨ ∃ e, C e = i)
    (ab : ∀ e, tail (B e) = head (A e))
    (bc : ∀ e, tail (C e) = head (B e))
    (ac : ∀ e, tail (A e) = head (C e)) : triangles tail head := by
  classical
  let f := fun i =>
    if h : ∃ e, A e = i then B h.choose else
    if h : ∃ e, B e = i then C h.choose else
    if h : ∃ e, C e = i then A h.choose else i
  have fA (e : E) : f (A e) = B e := by
    have h : ∃ d, A d = A e := ⟨e, rfl⟩
    dsimp only [f]
    rw [dif_pos h, ha h.choose_spec]
  have fB (e : E) : f (B e) = C e := by
    have na : ¬ ∃ d, A d = B e := by
      rintro ⟨d, hd⟩
      have h := ca d
      rw [hd, cb] at h
      contradiction
    have h : ∃ d, B d = B e := ⟨e, rfl⟩
    dsimp only [f]
    rw [dif_neg na, dif_pos h, hb h.choose_spec]
  have fC (e : E) : f (C e) = A e := by
    have na : ¬ ∃ d, A d = C e := by
      rintro ⟨d, hd⟩
      have h := ca d
      rw [hd, cc] at h
      contradiction
    have nb : ¬ ∃ d, B d = C e := by
      rintro ⟨d, hd⟩
      have h := cb d
      rw [hd, cc] at h
      contradiction
    have h : ∃ d, C d = C e := ⟨e, rfl⟩
    dsimp only [f]
    rw [dif_neg na, dif_neg nb, dif_pos h, hc h.choose_spec]
  have fp (i : Slot n) (hi : block i = 1) : f i = i := by
    dsimp only [f]
    split
    · rename_i h
      obtain ⟨d, rfl⟩ := h
      rw [ca] at hi
      contradiction
    split
    · rename_i h
      obtain ⟨d, rfl⟩ := h
      rw [cb] at hi
      contradiction
    split
    · rename_i h
      obtain ⟨d, rfl⟩ := h
      rw [cc] at hi
      contradiction
    rfl
  refine ⟨f, ?_, ?_, fp⟩
  · intro i
    rcases all i with h | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [fp i h, D.pad i h]
    · rw [fA, ab]
    · rw [fB, bc]
    · rw [fC, ac]
  · intro i
    rcases all i with h | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [fp i h, fp i h, fp i h]
    · rw [fA, fB, fC]
    · rw [fB, fC, fA]
    · rw [fC, fA, fB]

private theorem paint_bijective (p : Rows m r) : Function.Bijective (paint p) := by
  let q : Rows m r := fun t b => (p t b).symm
  have left : Function.LeftInverse (paint q) (paint p) := by
    rintro (⟨t,b,i⟩ | i)
    · simp [paint, q]
    · rfl
  have right : Function.RightInverse (paint q) (paint p) := by
    rintro (⟨t,b,i⟩ | i)
    · simp [paint, q]
    · rfl
  exact ⟨left.injective, right.surjective⟩

private theorem paint_row (p : Rows m r) (e : Port m r) :
    row (paint p e) = row e := by
  rcases e with ⟨t,b,i⟩ | i <;> rfl

private theorem paint_col (p : Rows m r) (e : Port m r) :
    col (paint p e) = ink p e := by
  rcases e with ⟨t,b,i⟩ | i <;> rfl

/-- Reading the same wire at both ends picks compatible colors on the
entry and exit palettes. Every palette arc is used exactly once because
both color choices permute each row independently. -/
theorem forward {tail head : Slot n → ℕ} {part : ℕ → ℕ}
    {X Y U V : Port m r → Slot n} (D : Layout n tail head part)
    (G : Graph tail head X Y U V) (h : painted X Y) : triangles tail head := by
  obtain ⟨p, q, agree⟩ := h
  have cross (e : Port m r) : ∃ d, Y d = X e := G.right.onto _ (G.left.atBlock e)
  let j := fun e => (cross e).choose
  have wire (e : Port m r) : Y (j e) = X e := (cross e).choose_spec
  have perm : Function.Bijective j := by
    constructor
    · intro e d he
      apply G.left.inj
      rw [← wire e, ← wire d, he]
    · intro d
      obtain ⟨e, he⟩ := G.left.onto _ (G.right.atBlock d)
      exact ⟨e, G.right.inj ((wire e).trans he)⟩
  have bp := paint_bijective p
  have bq := paint_bijective q
  refine join_triples D X (fun e => U (paint q (j e))) (fun e => V (paint p e))
    G.left.inj (G.entry.inj.comp (bq.1.comp perm.1)) (G.exit.inj.comp bp.1)
    G.left.atBlock (fun _ => G.entry.atBlock _) (fun _ => G.exit.atBlock _) ?_ ?_ ?_ ?_
  · intro i
    have cases : block i = 1 ∨ block i = 0 ∨ block i = 2 ∨ block i = 3 := by
      unfold block
      split_ifs <;> simp
    rcases cases with hi | hi | hi | hi
    · exact .inl hi
    · exact .inr (.inl (G.left.onto i hi))
    · obtain ⟨a, ha⟩ := G.entry.onto i hi
      obtain ⟨d, rfl⟩ := bq.2 a
      obtain ⟨e, rfl⟩ := perm.2 d
      exact .inr (.inr (.inl ⟨e, ha⟩))
    · obtain ⟨a, ha⟩ := G.exit.onto i hi
      obtain ⟨e, rfl⟩ := bp.2 a
      exact .inr (.inr (.inr ⟨e, ha⟩))
  · intro e
    rw [← wire e]
    exact ((G.into _ _).mpr (paint_row q (j e)).symm).symm
  · intro e
    symm
    apply (G.matchColor _ _).mpr
    rw [paint_col, paint_col]
    exact (agree e (j e) (wire e).symm).symm
  · intro e
    exact ((G.back _ _).mpr (paint_row p e)).symm

end SeparatedSwaps

open OMA.S_mo_191539

namespace SeparatedSwaps

variable {m r n : ℕ}

/-- An injective choice in the correct palette row permutes every
full row and fixes the singleton rows at the boundaries. -/
private theorem read_palette {U F : Port m r → Slot n} (inj : Function.Injective F)
    (h : ∀ e, ∃ a, U a = F e ∧ row e = row a) :
    ∃ q : Rows m r, ∀ e, U (paint q e) = F e := by
  have gate (t : Fin m) (b i : Fin r) :
      ∃ j, U (.inl (t,b,j)) = F (.inl (t,b,i)) := by
    obtain ⟨a, ha, hr⟩ := h (.inl (t,b,i))
    rcases a with ⟨t',b',j⟩ | j
    · simp only [row, Sum.inl.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨j, ha⟩
    · simp [row] at hr
  let c := fun t b i => (gate t b i).choose
  have read (t : Fin m) (b i : Fin r) :
      U (.inl (t,b,c t b i)) = F (.inl (t,b,i)) := (gate t b i).choose_spec
  have one (t : Fin m) (b : Fin r) : Function.Injective (c t b) := by
    intro i j eq
    have e : F (.inl (t,b,i)) = F (.inl (t,b,j)) := by
      rw [← read, ← read, eq]
    exact congrArg col (inj e)
  let q : Rows m r := fun t b =>
    Equiv.ofBijective (c t b) (Finite.injective_iff_bijective.mp (one t b))
  refine ⟨q, ?_⟩
  rintro (⟨t,b,i⟩ | i)
  · exact read t b i
  · obtain ⟨a, ha, hr⟩ := h (.inr i)
    rcases a with ⟨t,b,j⟩ | j
    · simp [row] at hr
    · simp only [row, Sum.inr.injEq] at hr
      subst j
      exact ha

/-- Read the entry palette one step after each wire and the exit
palette two steps after it. The intervening vertex forces their colors
to agree on that wire. -/
theorem backward {tail head : Slot n → ℕ} {part : ℕ → ℕ}
    {X Y U V : Port m r → Slot n} (D : Layout n tail head part)
    (G : Graph tail head X Y U V) (h : triangles tail head) : painted X Y := by
  obtain ⟨f, matchArc, cube, _⟩ := h
  have inj : Function.Injective f := by
    intro i j e
    exact (cube i).symm.trans ((congrArg (fun a => f (f a)) e).trans (cube j))
  have rot (i : Slot n) : block (f i) = nextClass (block i) := by
    rw [← D.tails, matchArc, D.heads]
  have enter (e : Port m r) : ∃ a, U a = f (Y e) ∧ row e = row a := by
    have cl : block (f (Y e)) = 2 := by rw [rot, G.right.atBlock]; rfl
    obtain ⟨a, ha⟩ := G.entry.onto _ cl
    refine ⟨a, ha, (G.into e a).mp ?_⟩
    rw [ha, matchArc]
  have leave (e : Port m r) : ∃ a, V a = f (f (X e)) ∧ row e = row a := by
    have cl : block (f (f (X e))) = 3 := by
      simp only [rot, G.left.atBlock]
      rfl
    obtain ⟨a, ha⟩ := G.exit.onto _ cl
    refine ⟨a, ha, ((G.back a e).mp ?_).symm⟩
    rw [ha, ← matchArc, cube]
  obtain ⟨q, hq⟩ := read_palette (F := fun e => f (Y e)) (inj.comp G.right.inj) enter
  obtain ⟨p, hp⟩ := read_palette (F := fun e => f (f (X e))) (inj.comp (inj.comp G.left.inj)) leave
  refine ⟨p, q, ?_⟩
  intro e d wire
  have color : col (paint q d) = col (paint p e) := by
    apply (G.matchColor _ _).mp
    rw [hq, hp, wire, matchArc]
  have ink_eq (s : Rows m r) (a : Port m r) : col (paint s a) = ink s a := by
    rcases a with ⟨t,b,i⟩ | i <;> rfl
  rw [ink_eq, ink_eq] at color
  exact color.symm

end SeparatedSwaps

open OMA.S_mo_191539

namespace SeparatedSwaps

private theorem preserve_pair {r : ℕ} (d : Move r) (p : Equiv.Perm (Fin r)) :
    (∀ i, foldPair d (p i) = foldPair d i) ↔
      p = Equiv.refl _ ∨ p = Equiv.swap d.1 d.2 := by
  constructor
  · intro h
    have hb := h d.2
    by_cases b : p d.2 = d.2
    · left
      apply Equiv.ext
      intro i
      have hi := h i
      have inj : p i = p d.2 → i = d.2 := fun he => p.injective he
      rw [Equiv.refl_apply]
      unfold foldPair at hi
      grind
    · right
      apply Equiv.ext
      intro i
      have hi := h i
      have inj : p i = p d.2 → i = d.2 := fun he => p.injective he
      rw [Equiv.swap_apply_def]
      unfold foldPair at hi hb
      grind
  · rintro (rfl | rfl) i
    · rfl
    · rw [Equiv.swap_apply_def]
      unfold foldPair
      grind

private theorem route_snoc {r : ℕ} (l : List (Move r)) (p : Move r) (x : Fin r) :
    (route (l ++ [p])).symm x = (route l).symm (Equiv.swap p.1 p.2 x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, route, route, Equiv.symm_trans_apply,
      Equiv.symm_trans_apply, ih]

private theorem selected_step {m r : ℕ} (offer : Fin m → Move r) (take : Fin m → Bool)
    (t : Fin m) (i : Fin r) :
    (route (selected offer take t.succ)).symm i =
      (route (selected offer take t.castSucc)).symm
        (if take t then Equiv.swap (offer t).1 (offer t).2 i else i) := by
  unfold selected
  rw [Fin.induction_succ]
  split
  · exact route_snoc _ _ _
  · rfl

/-- Collapsing the two offered positions gives a binary choice at each
stage. Reversing the resulting token permutation gives the final array. -/
theorem optional {m r : ℕ} (offer : Fin m → Move r) (z : Equiv.Perm (Fin r)) :
    generates (fun t => foldPair (offer t)) z ↔
      ∃ take, (route (selected offer take (Fin.last m))).symm = z := by
  constructor
  · rintro ⟨a, start, finish, step⟩
    have pick (t : Fin m) : ∃ b : Bool, ∀ i, a t.succ i = a t.castSucc
        (if b then Equiv.swap (offer t).1 (offer t).2 i else i) := by
      obtain ⟨p, hp, h⟩ := step t
      rcases (preserve_pair _ _).mp hp with rfl | rfl
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    let take := fun t => (pick t).choose
    have trace (u : Fin (m+1)) (i : Fin r) :
        (route (selected offer take u)).symm i = a u i := by
      induction u using Fin.induction generalizing i with
      | zero =>
        rw [start]
        rfl
      | succ t ih =>
        rw [selected_step, ih]
        exact ((pick t).choose_spec i).symm
    exact ⟨take, Equiv.ext fun i => (trace _ i).trans (finish i)⟩
  · rintro ⟨take, h⟩
    refine ⟨fun u => (route (selected offer take u)).symm, fun i => rfl,
      fun i => Equiv.congr_fun h i, ?_⟩
    intro t
    by_cases ht : take t = true
    · refine ⟨Equiv.swap (offer t).1 (offer t).2,
        (preserve_pair _ _).mpr (Or.inr rfl), fun i => ?_⟩
      simpa only [if_pos ht] using selected_step offer take t i
    · refine ⟨Equiv.refl _, (preserve_pair _ _).mpr (Or.inl rfl), fun i => ?_⟩
      simpa only [if_neg ht, Equiv.refl_apply] using selected_step offer take t i

end SeparatedSwaps

namespace SeparatedSwaps

private theorem equivalence {m r : ℕ} {g : Fin m → Fin r → Fin r} {z : Equiv.Perm (Fin r)}
    {head : Slot (m*r*r+r) → ℕ} (enc : encodes g z head) :
    (generates g z ↔ sortable (2*(m*r*r+r)) head) ∧
    (generates g z ↔ ∃ ps : List (Move (2*(2*(m*r*r+r)))),
      ps.length = 2*(m*r*r+r) ∧ sorts head ps) ∧
    (∀ ps, sorts head ps → 2*(m*r*r+r) ≤ ps.length) := by
  obtain ⟨tail, part, X, Y, U, V, w, D, G, W⟩ := enc
  have eqv : generates g z ↔ triangles tail head :=
    (routing W).trans ⟨forward D G, backward D G⟩
  have weaken : (∃ ps : List (Move (2*(2*(m*r*r+r)))),
      ps.length = 2*(m*r*r+r) ∧ sorts head ps) → sortable (2*(m*r*r+r)) head := by
    rintro ⟨ps, len, h⟩
    exact ⟨D.positive, ps, len.le, h⟩
  have extract : sortable (2*(m*r*r+r)) head → triangles tail head := by
    rintro ⟨_, ps, len, ok⟩
    exact (necessary D ok).2 len
  exact ⟨eqv.trans ⟨fun t => weaken (sufficient D t), extract⟩,
    eqv.trans ⟨sufficient D, fun h => extract (weaken h)⟩,
    fun _ ok => (necessary D ok).1⟩

end SeparatedSwaps

open SeparatedSwaps

theorem OMA.solution : type_of% @OMA.S_mo_191539.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m a
    constructor
    · rintro ⟨pos, ps, len, good⟩
      exact ⟨ps, len, (verifier m a ps).mpr ⟨len, pos, good⟩⟩
    · rintro ⟨ps, len, h⟩
      obtain ⟨_, pos, good⟩ := (verifier m a ps).mp h
      exact ⟨pos, ps, len, good⟩
  · intro m r g z
    obtain ⟨tail, head, part, X, Y, U, V, w, D, G, W, bound⟩ := realize (n := m*r*r+r) g z rfl
    exact ⟨⟨head, ⟨tail, part, X, Y, U, V, w, D, G, W⟩, bound⟩, fun _ E => equivalence E⟩
  · intro m r offer z head E
    exact (SeparatedSwaps.optional offer z).symm.trans (equivalence E).1
