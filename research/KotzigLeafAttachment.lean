import research.KotzigInducedEmbedding
import research.KotzigAnchoredStarsFinite

/-! # Restoring the deleted leaves from an exact anchor matching -/
namespace KotzigLeafAttachment
open Finset SimpleGraph KotzigLeafPeeling KotzigCoreLeaves KotzigCyclicPrescribed
open KotzigRandomSwitcher KotzigDistributive KotzigAnchoredStarsFinite

/-- Marking the surviving parents gives exactly the matching's source set. -/
theorem anchors_eq {A : Type*} [DecidableEq A] {n : ℕ} (K Q : Finset A)
    (parent : Q ↪ K) (f : K ↪ Host n) :
    anchors (univ.image (fun x : Q => (parent x).val)) K f=univ.image (parent.trans f) := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨x,_,eq⟩ := mem_image.mp (mem_filter.mp ha).2
    exact mem_image.mpr ⟨x,mem_univ _,congrArg f (Subtype.ext eq)⟩
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨parent x,mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ x)⟩,rfl⟩

/-- Attach one leaf to every distinct parent and transport the resulting
rainbow embedding back to the original vertex type. -/
theorem restore {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (Q : Finset A)
    (parent : Q ↪ (univ \ Q : Finset A))
    (leaf : ∀ x : Q, At G univ x.val (parent x).val) {n : ℕ} (hn : 0 < n)
    (f : (univ \ Q : Finset A) ↪ Host n)
    (old : Rainbow (nd n hn) f (fun a b => G.Adj a.val b.val))
    (V : Finset (Host n)) (C : Finset (Fin n))
    (freshV : Disjoint (univ.image f) V)
    (freshC : ∀ a b, G.Adj a.val b.val → nd n hn (f a) (f b) ∉ C)
    {M : Finset (Host n × Host n)} (matching : Covers (nd n hn) M (univ.image (parent.trans f)) V C) :
    ∃ g : A ↪ Host n, Rainbow (nd n hn) g G.Adj := by
  obtain ⟨e,left,right,adj⟩ := KotzigPeelingGraph.attach_any (subset_univ Q) parent leaf
  obtain ⟨h,fixed,rain⟩ := KotzigCoreLeaves.extend (nd n hn) (nd_symm hn) f parent
    (fun a b => G.Adj a.val b.val) old V C freshV freshC matching
  have transferred : Rainbow (nd n hn) (e.symm.toEmbedding.trans h)
      (fun a b : (univ : Finset A) => G.Adj a.val b.val) :=
    KotzigInducedEmbedding.transport e h (nd n hn)
    (Attached (fun a b => G.Adj a.val b.val) parent)
    (fun a b : (univ : Finset A) => G.Adj a.val b.val) adj rain
  let inc : A ↪ (univ : Finset A) := ⟨fun a => ⟨a,mem_univ _⟩,fun _ _ eq => congrArg Subtype.val eq⟩
  refine ⟨inc.trans (e.symm.toEmbedding.trans h),?_⟩
  intro a b x y ab xy eq
  rcases transferred ab xy eq with ⟨ax,by'⟩|⟨ay,bx⟩
  · exact .inl ⟨congrArg Subtype.val ax,congrArg Subtype.val by'⟩
  · exact .inr ⟨congrArg Subtype.val ay,congrArg Subtype.val bx⟩

end KotzigLeafAttachment
