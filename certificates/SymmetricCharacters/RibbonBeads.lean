import BetaBranching
import Mathlib.Combinatorics.Young.YoungDiagram

/-! A skew ribbon in a padded Young diagram changes precisely one beta number.
Rows use zero-based indices, with beta number λ_i+n-1-i. -/
namespace CharacterSupport.Beta
open Finset

def fits (D : YoungDiagram) (n : ℕ) : Prop := ∀ p ∈ D.cells, p.1 < n

def bead (D : YoungDiagram) (n i : ℕ) : ℕ := D.rowLen i + (n-1-i)
def beads (D : YoungDiagram) (n : ℕ) : Finset ℕ := (range n).image (bead D n)

private theorem bead_inj {D : YoungDiagram} {n i j : ℕ}
    (hi : i < n) (hj : j < n) (he : bead D n i = bead D n j) : i = j := by
  unfold bead at he
  rcases lt_trichotomy i j with hij | hij | hij
  · have := D.rowLen_anti _ _ hij.le
    omega
  · exact hij
  · have := D.rowLen_anti _ _ hij.le
    omega

private theorem bead_mem (D : YoungDiagram) {n i : ℕ} (hi : i < n) :
    bead D n i ∈ beads D n := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

theorem bead_count (D : YoungDiagram) (n : ℕ) : (beads D n).card = n := by
  have hinj : Set.InjOn (bead D n) ↑(range n) :=
    fun _ hi _ hj he => bead_inj (mem_range.mp hi) (mem_range.mp hj) he
  simpa [beads] using Finset.card_image_of_injOn hinj

private theorem bead_weight (D : YoungDiagram) {n : ℕ} (hf : fits D n) :
    ∑ x ∈ beads D n, x = D.card + ∑ i ∈ range n, (n-1-i) := by
  have hs : D.card = ∑ i ∈ range n, D.rowLen i := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := D.cells)
      (t := range n) (fun p hp => mem_range.mpr (hf p hp))
    simpa only [YoungDiagram.rowLen_eq_card, YoungDiagram.row, YoungDiagram.card] using h
  unfold beads
  rw [Finset.sum_image (fun i hi j hj he => bead_inj (mem_range.mp hi) (mem_range.mp hj) he)]
  simp [bead,Finset.sum_add_distrib,hs]

/-- Membership of a column in both successive rows of the skew diagram. -/
def overlap (inner outer : YoungDiagram) (i j : ℕ) : Prop :=
  ((i,j) ∈ outer ∧ (i,j) ∉ inner) ∧ ((i+1,j) ∈ outer ∧ (i+1,j) ∉ inner)

private theorem overlap_iff (inner outer : YoungDiagram) (i j : ℕ) :
    overlap inner outer i j ↔ inner.rowLen i ≤ j ∧ j < outer.rowLen (i+1) := by
  have := inner.rowLen_anti i (i+1) (by omega)
  have := outer.rowLen_anti i (i+1) (by omega)
  simp only [overlap,YoungDiagram.mem_iff_lt_rowLen,not_lt]
  omega

private theorem one_overlap {inner outer : YoungDiagram} {i : ℕ}
    (h : ∃! j, overlap inner outer i j) : outer.rowLen (i+1) = inner.rowLen i + 1 := by
  obtain ⟨w,hw,hu⟩ := h
  have ⟨_,_⟩ := (overlap_iff ..).mp hw
  by_contra hn
  have h0 := hu (inner.rowLen i) ((overlap_iff ..).mpr ⟨le_rfl,by omega⟩)
  have h1 := hu (inner.rowLen i+1) ((overlap_iff ..).mpr ⟨by omega,by omega⟩)
  omega

/-- Changed rows are consecutive. Inside that interval they are nonempty
and consecutive skew rows meet in exactly one column (edge-connected, no 2×2 square). -/
structure Ribbon (inner outer : YoungDiagram) (a b : ℕ) : Prop where
  subset : inner ≤ outer
  ordered : a ≤ b
  outside : ∀ i, i < a ∨ b < i → outer.rowLen i = inner.rowLen i
  changed : ∀ i, a ≤ i → i ≤ b → inner.rowLen i < outer.rowLen i
  junction : ∀ i, a ≤ i → i < b → ∃! j, overlap inner outer i j

private theorem erase_iff (D : YoungDiagram) {n k x : ℕ} (hk : k < n) :
    x ∈ (beads D n).erase (bead D n k) ↔ ∃ i, i < n ∧ i ≠ k ∧ bead D n i = x := by
  constructor
  · intro h
    obtain ⟨hne,hm⟩ := mem_erase.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact ⟨i,mem_range.mp hi,fun he => hne (he ▸ rfl),rfl⟩
  · rintro ⟨i,hi,hne,rfl⟩
    exact mem_erase.mpr ⟨fun h => hne (bead_inj hi hk h),bead_mem D hi⟩

private theorem shared {I O : YoungDiagram} {a b n : ℕ} (h : Ribbon I O a b) (hb : b < n) :
    (beads O n).erase (bead O n a) = (beads I n).erase (bead I n b) := by
  have hab := h.ordered
  have ha : a < n := by omega
  have hout (i) (hi : i < a ∨ b < i) : bead O n i = bead I n i := by simp [bead,h.outside i hi]
  have hshift (i) (hai : a ≤ i) (hib : i < b) : bead O n (i+1) = bead I n i := by
    have he := one_overlap (h.junction i hai hib)
    unfold bead
    omega
  ext x
  rw [erase_iff O ha, erase_iff I hb]
  constructor
  · rintro ⟨i,hi,hia,he⟩
    by_cases ho : i < a ∨ b < i
    · exact ⟨i,hi,by omega,(hout i ho).symm.trans he⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
      exact ⟨j,by omega,by omega,(hshift j (by omega) (by omega)).symm.trans he⟩
  · rintro ⟨i,hi,hib,he⟩
    by_cases ho : i < a ∨ b < i
    · exact ⟨i,hi,by omega,(hout i ho).trans he⟩
    · exact ⟨i+1,by omega,by omega,(hshift i (by omega) (by omega)).trans he⟩

theorem ribbon_move {I O : YoungDiagram} {a b n : ℕ} (h : Ribbon I O a b)
    (hb : b < n) (hf : fits O n) :
    beads O n ∈ moves (O.card-I.card) (beads I n) := by
  have hf' : fits I n := fun p hp => hf p (h.subset hp)
  have hc : I.card ≤ O.card := Finset.card_le_card h.subset
  have ho := bead_mem O (lt_of_le_of_lt h.ordered hb)
  have hi := bead_mem I hb
  have eq := shared h hb
  have wo := Finset.sum_erase_add (beads O n) (fun x => x) ho
  have wi := Finset.sum_erase_add (beads I n) (fun x => x) hi
  rw [eq,bead_weight O hf] at wo
  rw [bead_weight I hf'] at wi
  have step : bead I n b + (O.card-I.card) = bead O n a := by omega
  apply mem_image.mpr
  refine ⟨bead I n b,hi,?_⟩
  rw [step,← eq, Finset.insert_erase ho]

#print axioms bead_count
#print axioms ribbon_move
end CharacterSupport.Beta
