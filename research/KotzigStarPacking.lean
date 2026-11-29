import research.KotzigAlternatingTrail
import research.KotzigCyclicPrescribed

/-! # Prescribed rainbow stars from large injective rows
For each centre fix one candidate endpoint per usable colour, injectively.
A maximum packing with small slack at each centre admits a short alternating
augmentation whenever a requested row is deficient. -/
namespace KotzigStarPacking
open Finset KotzigAlternatingTrail
variable {J K V : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] [DecidableEq V]

def Packed (row : J → K ↪ V) (avail : J → Finset K) (M : Finset (J × K)) : Prop :=
  (∀ x ∈ M, x.2 ∈ avail x.1) ∧ Set.InjOn (fun x : J × K => row x.1 x.2) M ∧ Set.InjOn (fun x : J × K => x.2) M

def count (M : Finset (J × K)) (j : J) := (M.filter (fun x => x.1=j)).card

omit [Fintype J] [Fintype K] in
private theorem join_inj {B : Type*} (f : J × K → B) (M N : Finset (J × K))
    (h : Set.InjOn f M) (k : Set.InjOn f N) (apart : ∀ x ∈ M, ∀ y ∈ N, f x ≠ f y) :
    Set.InjOn f (M ∪ N : Finset _) := by
  intro a ha b hb eq
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact h ha hb eq
  · exact (apart _ ha _ hb eq).elim
  · exact (apart _ hb _ ha eq.symm).elim
  · exact k ha hb eq

omit [Fintype J] [Fintype K] in
/-- Add one edge while allowing the deficient centre at most m new edges.
Other centres gain no edges. -/
private theorem improve (row : J → K ↪ V) (avail : J → Finset K) (M : Finset (J × K))
    (ok : Packed row avail M) (j : J) (d m : ℕ) (gap : M.card+d ≤ (avail j).card)
    (length : (avail j).card < m*d) :
    ∃ N, Packed row avail N ∧ M.card < N.card ∧ count N j ≤ count M j+m ∧ ∀ i ≠ j, count N i ≤ count M i := by
  classical
  let S : System (avail j) M V K :=
    ⟨⟨fun a => row j a.val,fun _ _ e => Subtype.ext ((row j).injective e)⟩,⟨Subtype.val,Subtype.val_injective⟩,
      ⟨fun e => row e.val.1 e.val.2,fun a b h => Subtype.ext (ok.2.1 a.property b.property h)⟩,
      ⟨fun e => e.val.2,fun a b h => Subtype.ext (ok.2.2 a.property b.property h)⟩⟩
  obtain ⟨U,D,h⟩ := short_augmentation S d m (by simpa using gap) (by simpa using length)
  let keep := ((univ : Finset M) \ D).image Subtype.val
  let add (a : avail j) : J × K := (j,a.val)
  let extra := U.image add
  have subset : keep ⊆ M := by intro x hx; obtain ⟨e,_,rfl⟩ := mem_image.mp hx; exact e.property
  have inj : Function.Injective add := fun a b e => Subtype.ext (congrArg Prod.snd e)
  have eq (x) (hx : x ∈ extra) : x.1=j := by obtain ⟨a,_,rfl⟩ := mem_image.mp hx; rfl
  have diffV (x) (hx : x ∈ keep) (y) (hy : y ∈ extra) : row x.1 x.2 ≠ row y.1 y.2 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact fun b => (mem_sdiff.mp he).2 (h.targets a ha e b.symm)
  have diffC (x) (hx : x ∈ keep) (y) (hy : y ∈ extra) : x.2 ≠ y.2 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact fun b => (mem_sdiff.mp he).2 (h.colours a ha e b.symm)
  have separated : Disjoint keep extra := disjoint_left.mpr (fun _ hx hy => diffC _ hx _ hy rfl)
  have countNew : extra.card = U.card := card_image_of_injective _ inj
  have countOld : keep.card = M.card-D.card := by
    rw [show keep.card = (univ \ D).card from card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset (subset_univ D)]
    simp
  refine ⟨keep ∪ extra,⟨?_,join_inj _ _ _ (ok.2.1.mono subset) ?_ diffV,
    join_inj _ _ _ (ok.2.2.mono subset) ?_ diffC⟩,?_,?_,?_⟩
  · intro x hx; rcases mem_union.mp hx with old|new
    · exact ok.1 _ (subset old)
    · obtain ⟨a,_,rfl⟩ := mem_image.mp new; exact a.property
  · intro x hx y hy same; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact congrArg add (Subtype.ext ((row j).injective same))
  · intro x hx y hy same; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact congrArg add (Subtype.ext same)
  · rw [card_union_of_disjoint separated,countNew,countOld]
    have upper : D.card ≤ M.card := by simpa using card_le_univ D
    have gain := h.gain
    omega
  · unfold count
    rw [filter_union]
    apply (card_union_le ..).trans (Nat.add_le_add (card_le_card (filter_subset_filter _ subset)) _)
    exact (card_le_card (filter_subset _ _)).trans (countNew ▸ h.short)
  · intro i ne; apply card_le_card
    intro x hx; obtain ⟨mem,roweq⟩ := mem_filter.mp hx
    rcases mem_union.mp mem with old|new
    · exact mem_filter.mpr ⟨subset old,roweq⟩
    · exact (ne (roweq.symm.trans (eq x new))).elim

/-- Arbitrarily many labels per row are allowed. The only loss in the
total demand is one augmentation allowance for each centre. -/
theorem pack (row : J → K ↪ V) (avail : J → Finset K) (demand : J → ℕ) (d m : ℕ)
    (gap : ∀ j, (∑ i, (demand i+m))+d ≤ (avail j).card)
    (length : ∀ j, (avail j).card < m*d) :
    ∃ M, Packed row avail M ∧ ∀ j, demand j ≤ count M j := by
  classical
  let ok (M : Finset (J × K)) := Packed row avail M ∧ ∀ i, count M i ≤ demand i+m
  let candidates := univ.filter ok
  have empty : ∅ ∈ candidates := by apply mem_filter.mpr; exact ⟨mem_univ _,by simp [ok,Packed,count]⟩
  obtain ⟨M,hm,maximal⟩ := exists_max_image candidates card ⟨_,empty⟩
  obtain ⟨proper,cap⟩ := (mem_filter.mp hm).2
  have size : M.card ≤ ∑ i, (demand i+m) :=
    (card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (s:=M) (fun _ _ => mem_univ _)).le.trans
      (sum_le_sum (fun i _ => cap i))
  refine ⟨M,proper,fun j => ?_⟩
  by_contra! low
  obtain ⟨N,good,bigger,gain,rest⟩ := improve row avail M proper j d m ((Nat.add_le_add_right size d).trans (gap j)) (length j)
  apply (Nat.not_lt_of_ge (maximal N (mem_filter.mpr ⟨mem_univ _,good,?_⟩))) bigger
  intro i; by_cases eq : i=j
  · subst i; omega
  · exact (rest i eq).trans (cap i)

end KotzigStarPacking

