import research.KotzigMatchingLayers
import research.KotzigCoreLeaves

/-! # Growing a rainbow embedding by an ordered sequence of leaf matchings -/
namespace KotzigLayerEmbedding
open Finset KotzigCyclicPrescribed KotzigExactRequest KotzigPerfectMatching KotzigRandomSwitcher
  KotzigCoreLeaves KotzigMatchingLayers

universe u
def Vertex (I : Type u) (L : ℕ → Type u) : ℕ → Type u
  | 0 => I
  | k+1 => Vertex I L k ⊕ L k

instance instVertex (I : Type u) (L : ℕ → Type u) [Fintype I] [∀ k, Fintype (L k)] :
    (k : ℕ) → Fintype (Vertex I L k)
  | 0 => ‹Fintype I›
  | k+1 => by
      letI := instVertex I L k
      change Fintype (Vertex I L k ⊕ L k)
      infer_instance

def init {I : Type u} {L : ℕ → Type u} : (k : ℕ) → I → Vertex I L k
  | 0 => id
  | k+1 => Sum.inl ∘ init k

def Edges {I : Type u} {L : ℕ → Type u} (R : I → I → Prop) (P : (k : ℕ) → L k ↪ Vertex I L k) :
    (k : ℕ) → Vertex I L k → Vertex I L k → Prop
  | 0 => R
  | k+1 => Attached (Edges R P k) (P k)

variable {n l : ℕ} {I : Type u} {L : ℕ → Type u} [Fintype I] [∀ k, Fintype (L k)]

/-- Image and palette of each prefix are confined to the corresponding
prefix of the reserved pools. The core embedding is fixed pointwise. -/
theorem grow (hn : 0 < n) (f : I ↪ Host n) (R : I → I → Prop) (P : (k : ℕ) → L k ↪ Vertex I L k)
    (V₀ : Finset (Host n)) (D₀ : Finset (Fin n)) (old : Rainbow (nd n hn) f R)
    (pos : ∀ i, f i ∈ V₀) (palette : ∀ i j, R i j → nd n hn (f i) (f j) ∈ D₀)
    (T : Fin l → Finset (Host n)) (G : Fin l → Finset (Fin n))
    (freshV : ∀ i, Disjoint V₀ (T i)) (freshC : ∀ i, Disjoint D₀ (G i))
    (vt : Pairwise (fun i j => Disjoint (T i) (T j))) (ct : Pairwise (fun i j => Disjoint (G i) (G j)))
    (good : ∀ j, Perfect hn (T j) (G j) (Fintype.card (L j))) :
    ∀ k ≤ l, ∃ g : Vertex I L k ↪ Host n, (∀ i, g (init k i)=f i) ∧ Rainbow (nd n hn) g (Edges R P k) ∧
      (∀ a, g a ∈ V₀ ∨ ∃ j : Fin l, j.val < k ∧ g a ∈ T j) ∧
      ∀ a b, Edges R P k a b → nd n hn (g a) (g b) ∈ D₀ ∨ ∃ j : Fin l, j.val < k ∧ nd n hn (g a) (g b) ∈ G j := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨f,fun _ => rfl,old,fun a => .inl (pos a),fun a b e => .inl (palette a b e)⟩
  | succ k ih =>
    intro kl
    let i : Fin l := ⟨k,by omega⟩
    obtain ⟨g,fixed,rain,places,cols⟩ := ih (by omega)
    have cv (a) : g a ∉ T i := by
      rcases places a with h|⟨j,lt,h⟩
      · exact disjoint_left.mp (freshV i) h
      · exact disjoint_left.mp (vt (show j ≠ i from fun eq => (ne_of_lt lt) (congrArg Fin.val eq))) h
    have cc a b (edge : Edges R P k a b) : nd n hn (g a) (g b) ∉ G i := by
      rcases cols a b edge with h|⟨j,lt,h⟩
      · exact disjoint_left.mp (freshC i) h
      · exact disjoint_left.mp (ct (show j ≠ i from fun eq => (ne_of_lt lt) (congrArg Fin.val eq))) h
    have dis : Disjoint (univ.image g) (T i) := by
      apply disjoint_left.mpr
      rintro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      exact cv a
    let anchor := (P k).trans g
    have sub : univ.image anchor ⊆ univ.image g := by
      intro z hz; obtain ⟨a,_,rfl⟩ := mem_image.mp hz; exact mem_image_of_mem g (mem_univ ((P k) a))
    obtain ⟨M,C,cg,covers⟩ := good i (univ.image anchor) (dis.mono_left sub)
      (by simp [card_image_of_injective _ anchor.injective,anchor,i])
    obtain ⟨h,base,rb,loc,col⟩ := extend_with_resources (nd n hn) (nd_symm hn) g (P k) (Edges R P k) rain
      (T i) C dis (fun a b e h => cc a b e (cg h)) covers
    refine ⟨h,fun a => (base _).trans (fixed a),rb,?_,?_⟩
    · intro a
      change Vertex I L k ⊕ L k at a
      cases a with
      | inl a =>
        change h (.inl a) ∈ V₀ ∨ ∃ j : Fin l, j.val < k+1 ∧ h (.inl a) ∈ T j
        rw [base a]; exact (places a).imp_right (fun ⟨j,lt,mem⟩ => ⟨j,by omega,mem⟩)
      | inr z => exact .inr ⟨i,Nat.lt_succ_self k,loc z⟩
    · intro a b edge
      change Attached _ _ _ _ at edge
      cases edge with
      | @core a b e =>
        change nd n hn (h (.inl a)) (h (.inl b)) ∈ D₀ ∨ ∃ j : Fin l, j.val < k+1 ∧ nd n hn (h (.inl a)) (h (.inl b)) ∈ G j
        rw [base a,base b]; exact (cols _ _ e).imp_right (fun ⟨j,lt,mem⟩ => ⟨j,by omega,mem⟩)
      | leaf z => exact .inr ⟨i,Nat.lt_succ_self k,cg (col z)⟩
      | reverse z =>
        rw [nd_symm hn]; exact .inr ⟨i,Nat.lt_succ_self k,cg (col z)⟩

end KotzigLayerEmbedding

