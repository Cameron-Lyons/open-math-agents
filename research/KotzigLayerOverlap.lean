import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! Overlap of consecutive near-perfect matchings in MPS Lemma 5.9.
The layers can have independent partial matchings and different exceptional rows. -/
namespace KotzigLayerOverlap
open Finset

/-- Each domain row has its own distinct endpoint in the shared layer. -/
structure Matching (M : ℕ) {V : Type*} (pool : Finset V) where
  rows : Finset (Fin M)
  dest : rows ↪ ↥pool

def Linked {M : ℕ} {V : Type*} {pool : Finset V} (a b : Matching M pool) (i j : Fin M) : Prop :=
  ∃ (hi : i ∈ a.rows) (hj : j ∈ b.rows), a.dest ⟨i,hi⟩ = b.dest ⟨j,hj⟩

/-- Each missing source on either side and each excess intermediate vertex
costs at most one row when completing the transition to a permutation. -/
theorem overlap {M l r e : ℕ} {V : Type*} [DecidableEq V] (pool : Finset V)
    (a b : Matching M pool) (left : M ≤ a.rows.card+l) (right : M ≤ b.rows.card+r)
    (size : pool.card ≤ M+e) :
    ∃ (π : Equiv.Perm (Fin M)) (T : Finset (Fin M)),
      M ≤ T.card + l+r+e ∧ ∀ i ∈ T, Linked a b i (π i) := by
  classical
  let A := univ.image a.dest
  let B := univ.image b.dest
  let common := A ∩ B
  have asize : A.card = a.rows.card := by simp [A,card_image_of_injective _ a.dest.injective]
  have bsize : B.card = b.rows.card := by simp [B,card_image_of_injective _ b.dest.injective]
  have unionSize := card_le_univ (A ∪ B)
  simp only [Fintype.card_coe] at unionSize
  have ab := card_union_add_card_inter A B
  have cover : M ≤ common.card + l+r+e := by dsimp [common]; omega
  have hitA (w : common) : ∃ i : a.rows, a.dest i = w.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp w.property).1
    exact ⟨i,hi⟩
  have hitB (w : common) : ∃ i : b.rows, b.dest i = w.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp w.property).2
    exact ⟨i,hi⟩
  choose f hf using hitA
  choose g hg using hitB
  let L : common ↪ Fin M := ⟨fun w => (f w).val,fun {x y} eq =>
    Subtype.ext ((hf x).symm.trans ((congrArg a.dest (Subtype.ext eq)).trans (hf y)))⟩
  let R : common ↪ Fin M := ⟨fun w => (g w).val,fun {x y} eq =>
    Subtype.ext ((hg x).symm.trans ((congrArg b.dest (Subtype.ext eq)).trans (hg y)))⟩
  let part := L.toEquivRange.symm.trans R.toEquivRange
  let π := part.extendSubtype
  have agrees w : π (L w) = R w := by
    have h := part.extendSubtype_apply_of_mem (L w) ⟨w,rfl⟩
    exact h.trans (congrArg Subtype.val (show part (L.toEquivRange w) = R.toEquivRange w by simp [part]))
  refine ⟨π,univ.image L,by simpa [card_image_of_injective _ L.injective] using cover,?_⟩
  intro i hi
  obtain ⟨w,_,rfl⟩ := mem_image.mp hi
  rw [agrees]
  exact ⟨(f w).property,(g w).property,(hf w).trans (hg w).symm⟩

/-- At most the sum of the per-layer losses is paid along a whole chain.
Every surviving path has a distinct row in every layer. -/
theorem chain {M t count : ℕ} (π : Fin t → Equiv.Perm (Fin M)) (T : Fin t → Finset (Fin M))
    (d : Fin t → ℕ) (loss : ∀ i, M ≤ (T i).card+d i) (room : count + ∑ i, d i ≤ M) :
    ∃ row : Fin (t+1) → (Fin count ↪ Fin M),
      ∀ i a, row i.castSucc a ∈ T i ∧ row i.succ a = π i (row i.castSucc a) := by
  classical
  let state : Fin (t+1) → Equiv.Perm (Fin M) :=
    Fin.induction (Equiv.refl _) (fun i prev => prev.trans (π i))
  have step i k : state i.succ k = π i (state i.castSucc k) := by simp [state,Fin.induction_succ]
  let bad (i : Fin t) := (T i)ᶜ.map (state i.castSucc).symm.toEmbedding
  have lim i : (bad i).card ≤ d i := by
    have h := loss i
    simp [bad,card_compl]
    omega
  let excluded := univ.biUnion bad
  have hi : excluded.card ≤ ∑ i, d i :=
    card_biUnion_le.trans (sum_le_sum (fun i _ => lim i))
  obtain ⟨start⟩ : Nonempty (Fin count ↪ ↥excludedᶜ) := Function.Embedding.nonempty_of_card_le (by
    simp; omega)
  let seed := start.trans (Function.Embedding.subtype (· ∈ excludedᶜ))
  let row i := seed.trans (state i).toEmbedding
  refine ⟨row,fun i a => ⟨?_,step i (seed a)⟩⟩
  by_contra no
  have rejected : seed a ∈ bad i :=
    mem_map.mpr ⟨state i.castSucc (seed a),mem_compl.mpr no,(state i.castSucc).symm_apply_apply _⟩
  exact (mem_compl.mp (start a).property) (mem_biUnion.mpr ⟨i,mem_univ _,rejected⟩)

/-- Consequence of Q5 and Q6: any number of layers of independently chosen
matchings can be synchronized, retaining a common system of disjoint rows. -/
theorem matchings {M t count : ℕ} {V : Type*} [DecidableEq V] (pool : Fin t → Finset V)
    (a b : ∀ i, Matching M (pool i)) (l r e : Fin t → ℕ)
    (left : ∀ i, M ≤ (a i).rows.card + l i) (right : ∀ i, M ≤ (b i).rows.card+r i)
    (size : ∀ i, (pool i).card ≤ M+e i)
    (room : count + ∑ i, (l i+r i+e i) ≤ M) :
    ∃ row : Fin (t+1) → (Fin count ↪ Fin M),
      ∀ i j, Linked (a i) (b i) (row i.castSucc j) (row i.succ j) := by
  classical
  choose π T losses links using fun i => overlap (pool i) (a i) (b i) (left i) (right i) (size i)
  obtain ⟨row,ok⟩ := chain π T _ (fun i => by simpa only [Nat.add_assoc] using losses i) room
  refine ⟨row,fun i j => ?_⟩
  rw [(ok i j).2]
  exact links i _ (ok i j).1

#print axioms overlap
#print axioms matchings
end KotzigLayerOverlap
