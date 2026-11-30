import research.KotzigProtectedBareBlocks
import research.KotzigStarPruning

/-! # Protected bare-path covering inside an induced tree
This keeps the vertex sets and leaf counts in the original ambient type,
so the covering theorem can be applied directly after star pruning. -/
namespace KotzigInducedCover
open Finset SimpleGraph KotzigWalkBlocks KotzigStarPruning KotzigLeafPeeling
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)

open Classical in
theorem cover (S K Z : Finset A) (tree : (G.induce (S : Set A)).IsTree)
    (size : 1 < S.card) (ks : K ⊆ S) (connected : (G.induce (K : Set A)).Connected)
    (m : ℕ) (m0 : 0 < m) :
    ∃ b, ∃ F : Blocks (G.induce (S : Set A)) m b,
      (∀ z, (F.v z).val ∉ K ∪ Z ∧ (G.induce (S : Set A)).degree (F.v z)=2) ∧
      S.card ≤ b*m+K.card+(m+1)*(Z.card+2*(leaves G S \ K).card) := by
  classical
  let H := G.induce (S : Set A)
  let K' : Finset S := univ.filter (fun x => x.val ∈ K)
  let Z' : Finset S := univ.filter (fun x => x.val ∈ Z)
  have scard : Fintype.card (S : Set A) = S.card :=
    Fintype.card_of_subtype _ (fun _ => Iff.rfl)
  letI : Nontrivial (S : Set A) := ⟨Fintype.one_lt_card_iff.mp (scard.symm ▸ size)⟩
  let f : G.induce (K : Set A) →g H.induce (K' : Set S) :=
    ⟨fun x => ⟨⟨x.val,ks x.property⟩,by simp [K',x.property]⟩,fun h => h⟩
  have onto : Function.Surjective f := by
    intro x
    refine ⟨⟨x.val.val,(mem_filter.mp x.property).2⟩,?_⟩
    rfl
  have con := connected.map f onto
  obtain ⟨b,F,valid,bound⟩ := KotzigProtectedBareBlocks.cover_away H tree K' Z' con m m0
  have kcount : K'.card ≤ K.card := by
    apply card_le_card_of_injOn Subtype.val
    · intro x hx; exact (mem_filter.mp hx).2
    · intro x _ y _ eq; exact Subtype.ext eq
  have zcount : Z'.card ≤ Z.card := by
    apply card_le_card_of_injOn Subtype.val
    · intro x hx; exact (mem_filter.mp hx).2
    · intro x _ y _ eq; exact Subtype.ext eq
  have lcount : ((univ \ K').filter (fun v => H.degree v=1)).card ≤ (leaves G S \ K).card := by
    apply card_le_card_of_injOn Subtype.val
    · intro x hx
      obtain ⟨out,one⟩ := mem_filter.mp hx
      obtain ⟨y,edge,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp one
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨x.property,y.val,x.property,y.property,edge,?_⟩,?_⟩
      · intro z zs xz
        exact congrArg Subtype.val (unique ⟨z,zs⟩ xz)
      · intro xk
        exact (mem_sdiff.mp out).2 (mem_filter.mpr ⟨mem_univ _,xk⟩)
    · intro x _ y _ eq; exact Subtype.ext eq
  refine ⟨b,F,fun z => ⟨?_,(valid z).2⟩,?_⟩
  · intro h
    apply (valid z).1
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  · rw [scard] at bound
    have zcost := Nat.mul_le_mul_left (m+1) zcount
    have lcost := Nat.mul_le_mul_left (2*(m+1)) lcount
    nlinarith

end KotzigInducedCover
