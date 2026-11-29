import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Robustly matchable templates

Montgomery, *Spanning trees in random graphs*, Lemmas 3.42, 3.43 and 10.7;
Montgomery–Pokrovskiy–Sudakov, *A proof of Ringel's conjecture*, Lemma 4.2.
-/
namespace KotzigTemplate
open Finset

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

noncomputable def nbr (adj : I → J → Prop) (A : Finset I) (B : Finset J) : Finset J := by
  classical exact B.filter (fun y => ∃ x ∈ A, adj x y)

omit [DecidableEq I] [DecidableEq J] in
theorem mem_nbr {adj : I → J → Prop} {A : Finset I} {B : Finset J} {y : J} :
    y ∈ nbr adj A B ↔ y ∈ B ∧ ∃ x ∈ A, adj x y := by classical exact mem_filter

omit [DecidableEq I] [DecidableEq J] in
theorem nbr_mono {adj : I → J → Prop} {A A' : Finset I} {B B' : Finset J}
    (ha : A ⊆ A') (hb : B ⊆ B') : nbr adj A B ⊆ nbr adj A' B' := by
  intro y hy
  obtain ⟨yb,x,hx,e⟩ := mem_nbr.mp hy
  exact mem_nbr.mpr ⟨hb yb,x,ha hx,e⟩

/-- Hall on both sides for small sets; every two large sets must meet an edge. -/
theorem matching_of_expansion (adj : I → J → Prop) (X : Finset I) (Y : Finset J)
    (balance : X.card = Y.card) (r : ℕ)
    (left : ∀ A ⊆ X, A.card ≤ r → A.card ≤ (nbr adj A Y).card)
    (right : ∀ B ⊆ Y, B.card ≤ r → B.card ≤ (nbr (fun y x => adj x y) B X).card)
    (meet : ∀ A ⊆ X, ∀ B ⊆ Y, r < A.card → r < B.card → ∃ x ∈ A, ∃ y ∈ B, adj x y) :
    ∃ f : X ↪ J, (∀ x : X, adj x.val (f x)) ∧ univ.image f = Y := by
  classical
  have expansion (A : Finset I) (hA : A ⊆ X) : A.card ≤ (nbr adj A Y).card := by
    by_cases h : A.card ≤ r
    · exact left A hA h
    let B := Y \ nbr adj A Y
    have free {x y} (hx : x ∈ A) (hy : y ∈ B) : ¬ adj x y := fun e =>
      (mem_sdiff.mp hy).2 (mem_nbr.mpr ⟨(mem_sdiff.mp hy).1,x,hx,e⟩)
    have small : B.card ≤ r := by
      by_contra! big
      obtain ⟨x,hx,y,hy,e⟩ := meet A hA B sdiff_subset (by omega) big
      exact free hx hy e
    have sub : nbr (fun y x => adj x y) B X ⊆ X \ A := by
      intro x hx
      obtain ⟨xX,y,hy,e⟩ := mem_nbr.mp hx
      exact mem_sdiff.mpr ⟨xX,fun ha => free ha hy e⟩
    have bound := (right B sdiff_subset small).trans (card_le_card sub)
    have size := card_sdiff_add_card_eq_card (s:=nbr adj A Y) (t:=Y) (fun y hy => (mem_nbr.mp hy).1)
    have size' := card_sdiff_add_card_eq_card hA
    change B.card + _ = _ at size
    omega
  let opt (x : X) := nbr adj {x.val} Y
  obtain ⟨f,hf,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' opt).mp (by
    intro A
    let A' := A.image Subtype.val
    have sub : A' ⊆ X := by intro x hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact a.property
    have same : A.biUnion opt = nbr adj A' Y := by
      ext y
      constructor
      · intro hy; obtain ⟨a,ha,hy⟩ := mem_biUnion.mp hy
        obtain ⟨yY,x,hx,e⟩ := mem_nbr.mp hy
        exact mem_nbr.mpr ⟨yY,x,(mem_singleton.mp hx).symm ▸ mem_image_of_mem _ ha,e⟩
      · intro hy; obtain ⟨yY,x,hx,e⟩ := mem_nbr.mp hy
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        exact mem_biUnion.mpr ⟨a,ha,mem_nbr.mpr ⟨yY,_,mem_singleton_self _,e⟩⟩
    rw [same]
    simpa [A',card_image_of_injective _ Subtype.val_injective] using expansion A' sub)
  refine ⟨⟨f,hf⟩,?_,?_⟩
  · intro x
    obtain ⟨_,z,hz,e⟩ := mem_nbr.mp (ok x)
    exact mem_singleton.mp hz ▸ e
  · apply eq_of_subset_of_card_le
    · intro y hy; obtain ⟨x,_,rfl⟩ := mem_image.mp hy; exact (mem_nbr.mp (ok x)).1
    · simp [card_image_of_injective _ hf,balance]

/-- Half of A fits in one part of any two-set cover, even if those parts overlap. -/
private theorem half_part {A P Q : Finset I} (cover : A ⊆ P ∪ Q) :
    ∃ B ⊆ A, (B ⊆ P ∨ B ⊆ Q) ∧ B.card = (A.card+1)/2 := by
  have sub : A ⊆ (A ∩ P) ∪ (A ∩ Q) := by
    intro x hx
    rcases mem_union.mp (cover hx) with hp|hq
    exacts [mem_union_left _ (mem_inter.mpr ⟨hx,hp⟩),mem_union_right _ (mem_inter.mpr ⟨hx,hq⟩)]
  have size := (card_le_card sub).trans (card_union_le _ _)
  by_cases h : (A.card+1)/2 ≤ (A ∩ P).card
  · obtain ⟨B,hB,e⟩ := exists_subset_card_eq h
    exact ⟨B,hB.trans inter_subset_left,Or.inl (hB.trans inter_subset_right),e⟩
  · obtain ⟨B,hB,e⟩ := exists_subset_card_eq (show (A.card+1)/2 ≤ (A ∩ Q).card by omega)
    exact ⟨B,hB.trans inter_subset_left,Or.inr (hB.trans inter_subset_right),e⟩

/-- Local expansion and mixing in the four patches of Montgomery's template. -/
def Patch (adj : I → J → Prop) (P : Finset I) (Q : Finset J) (r : ℕ) : Prop :=
  (∀ A ⊆ P, A.card ≤ r → 2*A.card ≤ (nbr adj A Q).card) ∧
  (∀ B ⊆ Q, B.card ≤ r → 2*B.card ≤ (nbr (fun y x => adj x y) B P).card) ∧
  (∀ A ⊆ P, ∀ B ⊆ Q, r < A.card → r < B.card → ∃ x ∈ A, ∃ y ∈ B, adj x y)

/-- A robust matching survives every permitted choice of the flexible right vertices. -/
theorem robust_template (adj : I → J → Prop) (P Q : Finset I) (Y Z : Finset J) (r : ℕ)
    (patch : ∀ P' ∈ ({P,Q} : Finset (Finset I)), ∀ Y' ∈ ({Y,Z} : Finset (Finset J)), Patch adj P' Y' r)
    (Z' : Finset J) (selected : Z' ⊆ Z) (balance : (P ∪ Q).card = (Y ∪ Z').card) :
    ∃ f : (P ∪ Q : Finset I) ↪ J, (∀ x : (P ∪ Q : Finset I), adj x.val (f x)) ∧ univ.image f = Y ∪ Z' := by
  classical
  apply matching_of_expansion adj _ _ balance (2*r)
  · intro A hA small
    obtain ⟨A',sub,side,size⟩ := half_part hA
    have solve (P') (hp : P' ∈ ({P,Q} : Finset (Finset I))) (hs : A' ⊆ P') :
        A.card ≤ (nbr adj A (Y ∪ Z')).card := by
      have b := (patch P' hp Y (by simp)).1 A' hs (by omega)
      have e := card_le_card (nbr_mono (adj:=adj) sub (subset_union_left (s₂:=Z') (s₁:=Y)))
      omega
    rcases side with h|h
    exacts [solve _ (by simp) h,solve _ (by simp) h]
  · intro B hb small
    obtain ⟨B',sub,side,size⟩ := half_part hb
    have solve (Y') (hy : Y' ∈ ({Y,Z} : Finset (Finset J))) (hs : B' ⊆ Y') :
        B.card ≤ (nbr (fun y x => adj x y) B (P ∪ Q)).card := by
      have b := (patch P (by simp) Y' hy).2.1 B' hs (by omega)
      have e := card_le_card (nbr_mono (adj:=fun y x => adj x y) sub (subset_union_left (s₂:=Q) (s₁:=P)))
      omega
    rcases side with h|h
    exacts [solve _ (by simp) h,solve _ (by simp) (h.trans selected)]
  · intro A ha B hb bigA bigB
    obtain ⟨A',aA,ap,sizeA⟩ := half_part ha
    obtain ⟨B',bB,by',sizeB⟩ := half_part hb
    have solve (P') (hp : P' ∈ ({P,Q} : Finset (Finset I))) (Y') (hy : Y' ∈ ({Y,Z} : Finset (Finset J)))
        (ha' : A' ⊆ P') (hb' : B' ⊆ Y') : ∃ x ∈ A, ∃ y ∈ B, adj x y := by
      obtain ⟨x,hx,y,hy,e⟩ := (patch _ hp _ hy).2.2 A' ha' B' hb' (by omega) (by omega)
      exact ⟨x,aA hx,y,bB hy,e⟩
    rcases ap with a|a <;> rcases by' with b|b
    · exact solve P (by simp) Y (by simp) a b
    · exact solve P (by simp) Z (by simp) a (b.trans selected)
    · exact solve Q (by simp) Y (by simp) a b
    · exact solve Q (by simp) Z (by simp) a (b.trans selected)

end KotzigTemplate
