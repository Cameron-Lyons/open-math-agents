import research.KotzigCoreCompletion

/-! # Extending a rainbow core by a matching of deleted leaves
The leaf at index l is attached to the distinct core vertex parent l. A
matching saturating the anchor images gives an embedding of the whole tree.
The final conclusion uses the signed-difference equality of the catalogue. -/
namespace KotzigCoreLeaves
open Finset KotzigCyclicPrescribed KotzigRandomSwitcher KotzigDistributive
variable {I L V K : Type*} [Fintype I] [Fintype L] [DecidableEq V] [DecidableEq K]

/-- Adjacency after attaching a single leaf at each specified parent. -/
inductive Attached (R : I → I → Prop) (parent : L → I) : I ⊕ L → I ⊕ L → Prop
  | core {i j} (h : R i j) : Attached R parent (.inl i) (.inl j)
  | leaf (l) : Attached R parent (.inl (parent l)) (.inr l)
  | reverse (l) : Attached R parent (.inr l) (.inl (parent l))

def Rainbow {A : Type*} (c : V → V → K) (f : A → V) (R : A → A → Prop) : Prop :=
  ∀ {u v x y}, R u v → R x y → c (f u) (f v) = c (f x) (f y) →
    (u=x ∧ v=y) ∨ (u=y ∧ v=x)

private theorem assign (c : V → V → K) (anchor : L ↪ V) (T : Finset V) (G : Finset K)
    {M : Finset (V × V)} (h : Covers c M (univ.image anchor) T G) :
    ∃ f : L ↪ V, (∀ l, f l ∈ T) ∧ (∀ l, c (anchor l) (f l) ∈ G) ∧
      Function.Injective (fun l => c (anchor l) (f l)) := by
  classical
  have ex (l : L) : ∃ y, (anchor l,y) ∈ M := by
    have mem : anchor l ∈ M.image Prod.fst := h.sources ▸ mem_image_of_mem _ (mem_univ l)
    obtain ⟨⟨u,v⟩,uv,eq⟩ := mem_image.mp mem
    exact ⟨v,eq ▸ uv⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro k l eq
    exact anchor.injective (congrArg Prod.fst (h.target_inj (hf k) (hf l) eq))
  refine ⟨⟨f,inj⟩,fun l => h.targets (mem_image_of_mem Prod.snd (hf l)),?_,?_⟩
  · intro l
    rw [← h.colours]
    exact mem_image_of_mem _ (hf l)
  · intro k l eq
    exact anchor.injective (congrArg Prod.fst (h.colour_inj (hf k) (hf l) eq))

omit [Fintype L] [DecidableEq K] in
/-- Assemble the extended graph from a supplied leaf assignment. Several
leaves may share their parent, as in a star forest. -/
theorem from_leaves (c : V → V → K) (sym : ∀ u v, c u v = c v u) (f : I ↪ V) (parent : L → I)
    (R : I → I → Prop) (old : Rainbow c f R) (T : Finset V) (G : Finset K)
    (freshV : Disjoint (univ.image f) T) (freshC : ∀ i j, R i j → c (f i) (f j) ∉ G)
    (l : L ↪ V) (position : ∀ j, l j ∈ T) (col : ∀ j, c (f (parent j)) (l j) ∈ G)
    (inj : Function.Injective (fun j => c (f (parent j)) (l j))) :
    ∃ g : I ⊕ L ↪ V, (∀ i, g (.inl i) = f i) ∧ Rainbow c g (Attached R parent) ∧
      (∀ j, g (.inr j) ∈ T) ∧ (∀ j, c (g (.inl (parent j))) (g (.inr j)) ∈ G) := by
  have sep (i : I) (j : L) : f i ≠ l j := fun e =>
    disjoint_left.mp freshV (mem_image_of_mem _ (mem_univ i)) (e ▸ position j)
  let g : I ⊕ L ↪ V := ⟨Sum.elim f l,by
    intro i j eq
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (f.injective eq)
      | inr j => exact (sep i j eq).elim
    | inr i =>
      cases j with
      | inl j => exact (sep j i eq.symm).elim
      | inr j => exact congrArg Sum.inr (l.injective eq)⟩
  have mixed {i j : I} (r : R i j) (k : L) : c (f i) (f j) ≠ c (f (parent k)) (l k) :=
    fun eq => freshC i j r (eq ▸ col k)
  refine ⟨g,fun _ => rfl,?_,position,col⟩
  intro u v x y uv xy eq
  cases uv with
  | core r =>
    cases xy with
    | core s =>
      rcases old r s eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    | leaf k => exact (mixed r k eq).elim
    | reverse k => exact (mixed r k (eq.trans (sym (l k) _))).elim
  | leaf i =>
    cases xy with
    | core s => exact (mixed s i eq.symm).elim
    | leaf j => have same := inj eq; subst j; simp
    | reverse j => have same := inj (eq.trans (sym (l j) _)); subst j; simp
  | reverse i =>
    cases xy with
    | core s => exact (mixed s i (eq.symm.trans (sym (l i) _))).elim
    | leaf j => have same := inj ((sym _ (l i)).trans eq); subst j; simp
    | reverse j => have same := inj (((sym _ (l i)).trans eq).trans (sym (l j) _)); subst j; simp

/-- Attach all deleted leaves at once, using only new targets and colours. -/
theorem extend_with_resources (c : V → V → K) (sym : ∀ u v, c u v = c v u) (f : I ↪ V) (parent : L ↪ I)
    (R : I → I → Prop) (old : Rainbow c f R) (T : Finset V) (G : Finset K)
    (freshV : Disjoint (univ.image f) T) (freshC : ∀ i j, R i j → c (f i) (f j) ∉ G)
    {M : Finset (V × V)} (h : Covers c M (univ.image (parent.trans f)) T G) :
    ∃ g : I ⊕ L ↪ V, (∀ i, g (.inl i) = f i) ∧ Rainbow c g (Attached R parent) ∧
      (∀ l, g (.inr l) ∈ T) ∧ (∀ l, c (g (.inl (parent l))) (g (.inr l)) ∈ G) := by
  obtain ⟨l,position,col,inj⟩ := assign c (parent.trans f) T G h
  exact from_leaves c sym f parent R old T G freshV freshC l position col inj

/-- Attach all deleted leaves at once, using only new targets and colours. -/
theorem extend (c : V → V → K) (sym : ∀ u v, c u v = c v u) (f : I ↪ V) (parent : L ↪ I)
    (R : I → I → Prop) (old : Rainbow c f R) (T : Finset V) (G : Finset K)
    (freshV : Disjoint (univ.image f) T) (freshC : ∀ i j, R i j → c (f i) (f j) ∉ G)
    {M : Finset (V × V)} (h : Covers c M (univ.image (parent.trans f)) T G) :
    ∃ g : I ⊕ L ↪ V, (∀ i, g (.inl i) = f i) ∧ Rainbow c g (Attached R parent) := by
  obtain ⟨g,fixed,rainbow,_,_⟩ := extend_with_resources c sym f parent R old T G freshV freshC h
  exact ⟨g,fixed,rainbow⟩

/-- Either orientation of a cyclic difference determines the same ND colour. -/
theorem colour_of_difference {n : ℕ} (hn : 0 < n) {u v x y : Host n} (uv : u ≠ v) (xy : x ≠ y)
    (eq : u-v = x-y ∨ u-v = y-x) : nd n hn u v = nd n hn x y := by
  let d := nd n hn u v
  have endpoint := (nd_eq_iff hn uv d).mp rfl
  apply Eq.symm
  apply (nd_eq_iff hn xy d).mpr
  simp only [KotzigLeaf.endpoints,mem_insert,mem_singleton] at endpoint ⊢
  rcases endpoint with e|e <;> rcases eq with h|h
  · left; calc y = x-(x-y) := by abel
               _ = _ := by rw [← h,e]; abel
  · right; calc y = x+(y-x) := by abel
                _ = _ := by rw [← h,e]; abel
  · right; calc y = x-(x-y) := by abel
                _ = _ := by rw [← h,e]; abel
  · left; calc y = x+(y-x) := by abel
               _ = _ := by rw [← h,e]; abel

/-- The direct signed-difference conclusion, as used by the open Case A leaf. -/
theorem signed {n : ℕ} (hn : 0 < n) {A : Type*} (g : A ↪ Host n) (R : A → A → Prop)
    (loopless : ∀ x, ¬R x x) (rainbow : Rainbow (nd n hn) g R) {u v x y : A}
    (uv : R u v) (xy : R x y) (eq : g u-g v = g x-g y ∨ g u-g v = g y-g x) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  apply rainbow uv xy (colour_of_difference hn _ _ eq)
  · exact fun e => loopless u (g.injective e ▸ uv)
  · exact fun e => loopless x (g.injective e ▸ xy)

end KotzigCoreLeaves
