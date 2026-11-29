import research.KotzigStarPacking

/-! # Rainbow star forests with prescribed cyclic centres (MPS 3.23)
The positive orientation gives each centre an injective row on all n
colours. Each omitted host vertex or colour loses at most one entry. -/
namespace KotzigCyclicStarForest
open Finset KotzigStarPacking KotzigLeaf KotzigRandomSwitcher KotzigCyclicPrescribed
variable {n : ℕ} {J : Type*} [Fintype J]

def row (v : Host n) : Fin n ↪ Host n := ⟨fun c => v+step c,fun a b eq =>
  Fin.ext (Nat.add_right_cancel (congrArg Fin.val (add_left_cancel eq : step a=step b)))⟩

theorem actual (hn : 0 < n) (v : Host n) (c : Fin n) : nd n hn v (row v c)=c := by
  have nz : step c ≠ 0 := by intro h; have := congrArg Fin.val h; simp [step] at this
  exact (nd_eq_iff hn (show v ≠ v+step c by simpa using nz) c).mpr (mem_insert_self _ _)

private theorem row_size (v : Host n) (V : Finset (Host n)) (C : Finset (Fin n)) :
    n ≤ (C.filter (fun d => row v d ∈ V)).card + ((univ : Finset (Host n)) \ V).card + ((univ : Finset (Fin n)) \ C).card := by
  classical
  let miss := C.filter (fun d => row v d ∉ V)
  have low : miss.image (row v) ⊆ univ \ V := by
    intro x h; obtain ⟨d,hd,rfl⟩ := mem_image.mp h; exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hd).2⟩
  have bound := card_le_card low
  rw [card_image_of_injective _ (row v).injective] at bound
  have part := card_filter_add_card_filter_not (s:=C) (fun d => row v d ∈ V)
  have full := card_sdiff_of_subset (show C ⊆ univ from subset_univ C)
  simp only [card_univ,Fintype.card_fin] at full
  dsimp [miss] at bound
  have cn : C.card ≤ n := by simpa using card_le_univ C
  omega

/-- Finite numerical form. It permits any number of rows, any integer
degrees, and independent numerical choices of the search depth and gap. -/
theorem finite (hn : 0 < n) (center : J → Host n) (V : Finset (Host n)) (C : Finset (Fin n))
    (deg : J → ℕ) (d m : ℕ)
    (budget : (∑ j, (deg j+m))+d+((univ : Finset (Host n)) \ V).card+((univ : Finset (Fin n)) \ C).card ≤ n)
    (len : n < m*d) :
    ∃ leaf : (Σ j, Fin (deg j)) ↪ Host n, (∀ a, leaf a ∈ V) ∧
      (∀ a, nd n hn (center a.1) (leaf a) ∈ C) ∧ Function.Injective (fun a => nd n hn (center a.1) (leaf a)) := by
  classical
  let avail j := C.filter (fun c => row (center j) c ∈ V)
  obtain ⟨M,good,enough⟩ := pack (fun j => row (center j)) avail deg d m (fun j => by
    have := row_size (center j) V C; dsimp [avail]; omega) (fun j => by
    exact lt_of_le_of_lt (by simpa using card_le_univ (avail j)) len)
  let fiber j := M.filter (fun e => e.1=j)
  have ex (j) : Nonempty (Fin (deg j) ↪ fiber j) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact enough j)
  let f (j) := Classical.choice (ex j)
  let tag (a : Σ j, Fin (deg j)) : J × Fin n := (f a.1 a.2).val
  have mem (a) : tag a ∈ M := (mem_filter.mp (f a.1 a.2).property).1
  have fst (a) : (tag a).1=a.1 := (mem_filter.mp (f a.1 a.2).property).2
  have inj : Function.Injective tag := by
    rintro ⟨j,a⟩ ⟨k,b⟩ eq
    have same : j=k := ((fst ⟨j,a⟩).symm.trans (congrArg Prod.fst eq)).trans (fst ⟨k,b⟩)
    subst k
    exact congrArg (Sigma.mk j) ((f j).injective (Subtype.ext eq))
  let loc (a : Σ j, Fin (deg j)) := row (center (tag a).1) (tag a).2
  have co (a) : nd n hn (center a.1) (loc a) = (tag a).2 := by
    dsimp [loc]; rw [fst]; exact actual hn _ _
  refine ⟨⟨loc,fun a b eq => inj (good.2.1 (mem a) (mem b) eq)⟩,
    fun a => (mem_filter.mp (good.1 _ (mem a))).2,?_,?_⟩
  · intro a; change nd n hn (center a.1) (loc a) ∈ C; rw [co]; exact (mem_filter.mp (good.1 _ (mem a))).1
  · intro a b eq; change nd n hn (center a.1) (loc a) = nd n hn (center b.1) (loc b) at eq
    rw [co,co] at eq; exact inj (good.2.2 (mem a) (mem b) eq)

end KotzigCyclicStarForest

