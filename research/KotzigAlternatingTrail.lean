import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

/-! # Short augmentations between two finite matchings
An incumbent matching and one row of candidate edges are indexed separately.
Each projects injectively to both sides. A trail records the candidates
already shifted and the incumbent edges they displaced. -/
namespace KotzigAlternatingTrail
open Finset
variable {A E V K : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
  [DecidableEq V] [DecidableEq K]

structure System (A E V K : Type*) where
  target : A ↪ V
  colour : A ↪ K
  oldTarget : E ↪ V
  oldColour : E ↪ K

variable (S : System A E V K)

/-- The next candidate is fresh and its colour is already free. -/
structure Trail (a : A) (U : Finset A) (D : Finset E) : Prop where
  fresh : a ∉ U
  equal : U.card = D.card
  paired : U.image S.target = D.image S.oldTarget
  freed : ∀ b ∈ insert a U, ∀ e, S.colour b = S.oldColour e → e ∈ D

noncomputable def Reach (k : ℕ) : Finset A := by
  classical exact univ.filter (fun a => ∃ U D, Trail S a U D ∧ U.card < k)

/-- Removing D and inserting U gives a matching larger by one. The
certificate records the number of inserted edges for the row capacity. -/
structure Augment (U : Finset A) (D : Finset E) (k : ℕ) : Prop where
  gain : U.card = D.card+1
  short : U.card ≤ k
  targets : ∀ a ∈ U, ∀ e, S.target a = S.oldTarget e → e ∈ D
  colours : ∀ a ∈ U, ∀ e, S.colour a = S.oldColour e → e ∈ D

omit [Fintype A] [Fintype E] [DecidableEq E] [DecidableEq K] in
private theorem removed {a U D} (t : Trail S a U D) {e} (same : S.target a = S.oldTarget e) : e ∉ D := by
  intro h
  obtain ⟨b,bu,eq⟩ := mem_image.mp (t.paired.symm ▸ mem_image_of_mem S.oldTarget h : S.oldTarget e ∈ U.image S.target)
  exact t.fresh (S.target.injective (eq.trans same.symm) ▸ bu)

omit [Fintype A] [Fintype E] [DecidableEq K] in
private theorem move {a U D} (t : Trail S a U D) {e b} (same : S.target a = S.oldTarget e)
    (next : S.colour b = S.oldColour e) : Trail S b (insert a U) (insert e D) := by
  have fresh := removed S t same
  refine ⟨fun h => fresh (t.freed b h e next),?_,?_,?_⟩
  · rw [card_insert_of_notMem t.fresh,card_insert_of_notMem fresh,t.equal]
  · simp [image_insert,t.paired,same]
  · intro x hx y eq
    rcases mem_insert.mp hx with rfl|mem
    · exact S.oldColour.injective (next.symm.trans eq) ▸ mem_insert_self e D
    · exact mem_insert_of_mem (t.freed _ mem _ eq)

omit [Fintype A] [Fintype E] [DecidableEq E] [DecidableEq K] in
private theorem finish {a U D k} (t : Trail S a U D) (len : U.card < k)
    (free : ∀ e, S.target a ≠ S.oldTarget e) : Augment S (insert a U) D k := by
  refine ⟨by rw [card_insert_of_notMem t.fresh,t.equal],by rw [card_insert_of_notMem t.fresh]; omega,?_,t.freed⟩
  intro b h e eq
  rcases mem_insert.mp h with rfl|mem
  · exact (free e eq).elim
  · obtain ⟨z,zd,same⟩ := mem_image.mp (t.paired ▸ mem_image_of_mem S.target mem : S.target b ∈ D.image S.oldTarget)
    exact S.oldTarget.injective (same.trans eq) ▸ zd

/-- In the absence of a short augmentation, each reachable candidate
has a distinct incumbent blocker. Freeing those blockers exposes the next
layer of reachable candidates. -/
theorem expand (k : ℕ) (no : ¬∃ U D, Augment S U D k) :
    Fintype.card A + (Reach S k).card ≤ Fintype.card E + (Reach S (k+1)).card := by
  classical
  let R := Reach S k
  let B := univ.filter (fun e => S.oldTarget e ∈ R.image S.target)
  have reach (a) (h : a ∈ R) : ∃ U D, Trail S a U D ∧ U.card < k := (mem_filter.mp h).2
  have blocker (a) (h : a ∈ R) : ∃ e, S.target a = S.oldTarget e := by
    by_contra! bad
    obtain ⟨U,D,t,len⟩ := reach a h
    exact no ⟨_,_,finish S t len bad⟩
  have paired : B.image S.oldTarget = R.image S.target := by
    apply Subset.antisymm
    · intro v h; obtain ⟨e,eb,rfl⟩ := mem_image.mp h; exact (mem_filter.mp eb).2
    · intro v h; obtain ⟨a,ar,rfl⟩ := mem_image.mp h; obtain ⟨e,eq⟩ := blocker a ar
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,eq ▸ mem_image_of_mem S.target ar⟩,eq.symm⟩
  have count : B.card = R.card := by simpa [card_image_of_injective _ S.oldTarget.injective,card_image_of_injective _ S.target.injective] using congrArg card paired
  let O := (univ : Finset E) \ B
  have blocked : (univ \ Reach S (k+1)).image S.colour ⊆ O.image S.oldColour := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    have nr := (mem_sdiff.mp hb).2
    by_cases h : ∃ e, S.colour b=S.oldColour e
    · obtain ⟨e,eq⟩ := h
      have eb : e ∉ B := by
        intro inside
        obtain ⟨a,ar,same⟩ := mem_image.mp (mem_filter.mp inside).2
        obtain ⟨U,D,t,len⟩ := reach a ar
        apply nr
        exact mem_filter.mpr ⟨mem_univ _,_,_,move S t same eq,by rw [card_insert_of_notMem t.fresh]; omega⟩
      exact mem_image.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,eb⟩,eq.symm⟩
    · apply (nr _).elim
      refine mem_filter.mpr ⟨mem_univ _,∅,∅,⟨by simp,by simp,by simp,?_⟩,by simp⟩
      intro a ha e eq; simp only [insert_empty_eq,mem_singleton] at ha; subst a; exact (h ⟨e,eq⟩).elim
  have left := card_le_card blocked
  simp only [card_image_of_injective _ S.colour.injective,card_image_of_injective _ S.oldColour.injective,
    O,card_sdiff_of_subset (subset_univ _),card_univ] at left
  have r1 := card_le_univ (Reach S (k+1))
  have r2 := card_le_univ B
  change Fintype.card A + R.card ≤ _
  omega

/-- A row larger than an incumbent matching by d has a bounded-length
augmentation once m*d exceeds the number of candidates. -/
theorem short_augmentation (d m : ℕ) (gap : Fintype.card E+d ≤ Fintype.card A)
    (length : Fintype.card A < m*d) : ∃ U D, Augment S U D m := by
  by_contra no
  have sizes (j) (jm : j ≤ m) : j*d ≤ (Reach S j).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have up := expand S j (fun ⟨U,D,h⟩ => no ⟨U,D,{h with short := h.short.trans (by omega)}⟩)
      have earlier := ih (by omega)
      rw [Nat.succ_mul]
      omega
  exact (Nat.not_lt_of_ge ((sizes m le_rfl).trans (card_le_univ _))) length

end KotzigAlternatingTrail

