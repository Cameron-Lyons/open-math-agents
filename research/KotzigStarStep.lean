import research.KotzigPrunedBlocks

/-! # A large-star attachment as an exact relation between induced forests -/
namespace KotzigStarStep
open Finset SimpleGraph KotzigLeafPeeling KotzigStarPruning KotzigBarePeeling
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)

open Classical in
def AddsStars (d : ℕ) (R S : Finset A) : Prop :=
  ∃ Q : Finset A, Q ⊆ S ∧ R = S \ Q ∧
    ∃ parent : Q → R,
      (∀ x, At G S x.val (parent x).val) ∧
      ∀ y : R, (∃ x, parent x=y) → d ≤ (univ.filter (fun x : Q => parent x=y)).card

theorem pruned (S K : Finset A) (d m b k : ℕ) (F : Bare G S m b)
    (inside : ∀ z, F.v z ∈ S \ cut G S K d)
    (off : ∀ z, F.v z ∉ hubs G S K d) :
    AddsStars G d (active F k \ cut G S K d) (active F k) := by
  classical
  let Q := cut G S K d
  let T := active F k
  let R := T \ Q
  obtain ⟨qs,bs,large,parent,pb,pa⟩ := KotzigPrunedBlocks.stars_survive G S K d m b k F inside off
  refine ⟨Q,qs,rfl,parent,pa,?_⟩
  intro y used
  obtain ⟨x,hx⟩ := used
  have hub : y.val ∈ hubs G S K d := hx ▸ pb x
  let arms := KotzigStarPruning.arms G S K y.val
  have aq (z : arms) : z.val ∈ Q := mem_biUnion.mpr ⟨y.val,hub,z.property⟩
  have leaf (z : arms) : At G S z.val y.val := (mem_filter.mp z.property).2.2
  have eq (z : arms) : parent ⟨z.val,aq z⟩=y := by
    apply Subtype.ext
    have edge := (pa ⟨z.val,aq z⟩).2.2.1
    have ys : (parent ⟨z.val,aq z⟩).val ∈ S :=
      (mem_filter.mp (mem_sdiff.mp (parent ⟨z.val,aq z⟩).property).1).1
    exact (leaf z).2.2.2 _ ys edge
  let f : arms → {x : Q // parent x=y} := fun z => ⟨⟨z.val,aq z⟩,eq z⟩
  have injective : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (congrArg (fun z : {x : Q // parent x=y} => z.val.val) eq)
  have count := Fintype.card_le_of_injective f injective
  have estimate : arms.card ≤ (univ.filter (fun x : Q => parent x=y)).card := by
    simpa [Fintype.card_subtype] using count
  exact (large y.val hub).trans estimate

end KotzigStarStep
