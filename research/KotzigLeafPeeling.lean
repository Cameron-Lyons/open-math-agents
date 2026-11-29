import research.KotzigCoverWalk
import research.KotzigCoreLeaves

/-! # Peeling batches of leaves without removing designated vertices
Each step removes one leaf at each eligible parent. The recorded operations
can be reversed as actual matchings, even when the input is a forest. -/
namespace KotzigLeafPeeling
open Finset SimpleGraph KotzigCoreLeaves
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)

/-- x is a leaf in the induced graph on S with its unique neighbour y. -/
def At (S : Finset A) (x y : A) := x ∈ S ∧ y ∈ S ∧ G.Adj x y ∧ ∀ z ∈ S, G.Adj x z → z=y

/-- A parent of an unprotected leaf, itself of degree other than one.
This excludes the two ends of isolated single-edge components. -/
noncomputable def centers (S keep : Finset A) := by
  classical exact S.filter (fun y => (¬∃ z, At G S y z) ∧ ∃ x ∉ keep, At G S x y)

def Batch (S Q : Finset A) : Prop := Q ⊆ S ∧ ∃ parent : Q ↪ A,
  (∀ x, parent x ∈ S \ Q) ∧ ∀ x : Q, At G S x.val (parent x)

theorem select (S keep : Finset A) :
    ∃ Q, Batch G S Q ∧ Disjoint keep Q ∧ Q.card=(centers G S keep).card := by
  classical
  let J := centers G S keep
  have chooseLeaf (j : J) : ∃ x ∉ keep, At G S x j.val := (mem_filter.mp j.property).2.2
  choose leaf fresh adj using chooseLeaf
  have inj : Function.Injective leaf := by
    intro a b eq
    exact Subtype.ext ((adj a).2.2.2 _ (adj b).2.1 (eq ▸ (adj b).2.2.1)).symm
  let Q := univ.image leaf
  have qs : Q ⊆ S := by intro x h; obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact (adj j).1
  have pre (x : Q) : ∃ j, leaf j=x.val := by simpa [Q] using x.property
  choose j eq using pre
  let parent : Q ↪ A := ⟨fun x => (j x).val,fun x y e => Subtype.ext ((eq x).symm.trans ((congrArg leaf (Subtype.ext e)).trans (eq y)))⟩
  refine ⟨Q,⟨qs,parent,?_,?_⟩,?_,by simp [Q,J,card_image_of_injective _ inj]⟩
  · intro x; refine mem_sdiff.mpr ⟨(adj (j x)).2.1,?_⟩
    intro h; obtain ⟨k,_,same⟩ := mem_image.mp h
    change leaf k=(j x).val at same
    exact (mem_filter.mp (j x).property).2.1 ⟨k.val,same ▸ adj k⟩
  · intro x; exact eq x ▸ adj (j x)
  · apply Finset.disjoint_left.mpr; rintro x old h; obtain ⟨k,_,rfl⟩ := mem_image.mp h; exact fresh k old

/-- The chain is read from the residual forest up to the original forest. -/
inductive Restores (keep : Finset A) : ℕ → Finset A → Finset A → Prop
  | nil (S) : Restores keep 0 S S
  | step {k R S Q} (previous : Restores keep k R (S \ Q))
      (batch : Batch G S Q) (clean : Disjoint keep Q) : Restores keep (k+1) R S

/-- Peel as long as at least h parents are available. Every designated
vertex stays in the residual forest, and k layers remove at least kh vertices. -/
theorem peel (S keep : Finset A) (h : ℕ) (h0 : 0 < h) :
    ∃ R k, R ⊆ S ∧ keep ∩ S ⊆ R ∧ Restores G keep k R S ∧
      (centers G R keep).card < h ∧ R.card+k*h ≤ S.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases low : (centers G S keep).card < h
    · exact ⟨S,0,Subset.rfl,inter_subset_right,.nil S,low,by simp⟩
    obtain ⟨Q,batch,clean,size⟩ := select G S keep
    have qpos : 0 < Q.card := by omega
    have sub : S \ Q ⊂ S := sdiff_ssubset batch.1 (card_pos.mp qpos)
    obtain ⟨R,k,rs,selected,chain,stop,budget⟩ := ih _ sub
    have sum := card_sdiff_add_card_eq_card batch.1
    refine ⟨R,k+1,rs.trans sdiff_subset,?_,.step chain batch clean,stop,?_⟩
    · intro x hx; obtain ⟨a,b⟩ := mem_inter.mp hx
      exact selected (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨b,Finset.disjoint_left.mp clean a⟩⟩)
    · rw [Nat.succ_mul]; omega

end KotzigLeafPeeling

