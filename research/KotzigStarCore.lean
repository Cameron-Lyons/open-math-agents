import research.KotzigRandomStars
import research.KotzigCoreLeaves
import research.KotzigAdaptiveSampling

/-! # Combining a prescribed-centre star forest with a rainbow core -/
namespace KotzigStarCore
open Finset KotzigReservoir KotzigCoupling KotzigCyclicPrescribed KotzigRandomSwitcher KotzigCoreLeaves
  KotzigStarThinning KotzigReservoirEnlargement KotzigThinning KotzigFinishingLaw
variable {n : ℕ} {I J : Type*} [Fintype I]

def Core (hn : 0 < n) (f : I ↪ Host n) (R : I → I → Prop) (V : Finset (Host n)) (C : Finset (Fin n)) : Prop :=
  Rainbow (nd n hn) f R ∧ (∀ a, f a ∈ V) ∧ ∀ a b, R a b → nd n hn (f a) (f b) ∈ C

def Extended (hn : 0 < n) (f : I ↪ Host n) (R : I → I → Prop) (P : J → I) (d : J → ℕ)
    (V : Finset (Host n)) (C : Finset (Fin n)) (oldV : Finset (Host n)) (oldC : Finset (Fin n)) : Prop :=
  ∃ g : I ⊕ (Σ j, Fin (d j)) ↪ Host n, (∀ a, g (.inl a)=f a) ∧
    Core hn g (Attached R (fun a : Σ j, Fin (d j) => P a.1)) V C ∧ (∀ a, g (.inr a) ∉ oldV) ∧
    ∀ a : Σ j, Fin (d j), nd n hn (g (.inl (P a.1))) (g (.inr a)) ∉ oldC

omit [Fintype I] in
theorem enlarge {hn : 0 < n} {f : I ↪ Host n} {R : I → I → Prop} {P : J → I} {d : J → ℕ}
    {V V' oldV : Finset (Host n)} {C C' oldC : Finset (Fin n)} (ok : Extended hn f R P d V C oldV oldC) (v : V ⊆ V') (c : C ⊆ C') :
    Extended hn f R P d V' C' oldV oldC := by
  obtain ⟨g,base,⟨rb,place,pal⟩,fv,fc⟩ := ok
  exact ⟨g,base,⟨rb,fun a => v (place a),fun a b e => c (pal a b e)⟩,fv,fc⟩

def used {A : Type*} (x z : A → Bool) := KotzigReservoirEnlargement.flip (masked true (KotzigReservoirEnlargement.flip x) z)

private theorem rule {A : Type*} [Fintype A] [DecidableEq A] (x z : A → Bool) (a : A) :
      a ∈ bitSet (used x z) ↔ a ∈ bitSet x ∨ a ∈ (univ \ bitSet x) \ bitSet z := by
  cases hx : x a <;> cases hz : z a <;> simp [used,KotzigReservoirEnlargement.flip,masked,bitSet,hx,hz]

theorem attach (hn : 0 < n) (f : I ↪ Host n) (R : I → I → Prop) (P : J → I) (d : J → ℕ)
    (X U : Host n → Bool) (Y B : Fin n → Bool) (old : Core hn f R (bitSet X) (bitSet Y))
    (star : Fits hn (fun j => f (P j)) d ((univ \ bitSet X) \ bitSet U) ((univ \ bitSet Y) \ bitSet B)) :
    Extended hn f R P d (bitSet (used X U)) (bitSet (used Y B)) (bitSet X) (bitSet Y) := by
  classical
  obtain ⟨l,loc,col,inj⟩ := star
  obtain ⟨rb,place,pal⟩ := old
  have vd : Disjoint (univ.image f) ((univ \ bitSet X) \ bitSet U) := by
    apply disjoint_left.mpr
    rintro x h mem; obtain ⟨a,_,rfl⟩ := mem_image.mp h; exact (mem_sdiff.mp (mem_sdiff.mp mem).1).2 (place a)
  obtain ⟨g,base,rain,leaf,palette⟩ := from_leaves (nd n hn) (nd_symm hn) f (fun a : Σ j, Fin (d j) => P a.1)
    R rb _ _ vd (fun a b e h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (pal a b e)) l loc col inj
  refine ⟨g,base,⟨rain,?_,?_⟩,fun a => (mem_sdiff.mp (mem_sdiff.mp (leaf a)).1).2,
    fun a => (mem_sdiff.mp (mem_sdiff.mp (palette a)).1).2⟩
  · intro a; cases a with
    | inl a => rw [base]; exact (rule _ _ _).mpr (.inl (place a))
    | inr a => exact (rule _ _ _).mpr (.inr (leaf a))
  · intro a b edge; cases edge with
    | core e => rw [base,base]; exact (rule _ _ _).mpr (.inl (pal _ _ e))
    | leaf a => exact (rule _ _ _).mpr (.inr (palette a))
    | reverse a => rw [nd_symm hn]; exact (rule _ _ _).mpr (.inr (palette a))

end KotzigStarCore

