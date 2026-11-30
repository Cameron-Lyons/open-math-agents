import research.KotzigLayerOverlap
import research.KotzigFinishingLaw

/-! Turn the Q6 matching event of MPS Lemma 5.9 into synchronized rows,
retaining the actual intermediate vertices and rainbow colours on both sides. -/
namespace KotzigMatchedPathLayers
open Finset KotzigLayerOverlap KotzigRandomSwitcher KotzigFinishingLaw

theorem from_middle {n M b : ℕ} (hn : 0 < n) (V : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (hit : middle hn V D M b) (x : Fin M ↪ Fin (2*n+1))
    (outside : Disjoint (univ.image x) V) :
    ∃ a : Matching M V, M ≤ a.rows.card+b ∧
      (∀ i : a.rows, nd n hn (x i) (a.dest i).val ∈ D) ∧
      Function.Injective (fun i : a.rows => nd n hn (x i) (a.dest i).val) := by
  classical
  let X := univ.image x
  have size : X.card = M := by simp [X,card_image_of_injective _ x.injective]
  obtain ⟨S,G,P,sub,pal,cap,ok⟩ := hit X outside size.le
  let rows := univ.filter (fun i : Fin M => x i ∈ S)
  have rowsImage : rows.image x = S := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hv)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  have edge (i : rows) : ∃ y, (x i,y) ∈ P := by
    have xi : x i ∈ P.image Prod.fst := ok.sources.symm ▸ (mem_filter.mp i.property).2
    obtain ⟨⟨u,v⟩,hu,eq⟩ := mem_image.mp xi
    exact ⟨v,(show u = x i from eq) ▸ hu⟩
  choose y hy using edge
  have mem i : y i ∈ V := ok.targets (mem_image_of_mem Prod.snd (hy i))
  let dest : rows ↪ ↥V := ⟨fun i => ⟨y i,mem i⟩,by
    intro i j eq
    have eqE := ok.target_inj (hy i) (hy j) (congrArg Subtype.val eq)
    exact Subtype.ext (x.injective (congrArg Prod.fst eqE))⟩
  refine ⟨⟨rows,dest⟩,?_,?_,?_⟩
  · have sz := congrArg Finset.card rowsImage
    rw [card_image_of_injective _ x.injective] at sz
    simpa only [size,←sz] using cap
  · intro i
    apply pal
    rw [← ok.colours]
    exact mem_image_of_mem _ (hy i)
  · intro i j eq
    have eqE := ok.colour_inj (hy i) (hy j) eq
    exact Subtype.ext (x.injective (congrArg Prod.fst eqE))

/-- Pair near-perfect rainbow matchings on the two faces of each layer.
Each row survives all transitions and each colour map is injective within
its face. Distinct colour pools can now ensure global injectivity. -/
theorem synchronize {n M t m : ℕ} (hn : 0 < n)
    (V : Fin t → Finset (Fin (2*n+1))) (D : Fin t → Bool → Finset (Fin n))
    (x y : Fin (t+1) → (Fin M ↪ Fin (2*n+1))) (l r e : Fin t → ℕ)
    (left : ∀ i, middle hn (V i) (D i false) M (l i))
    (right : ∀ i, middle hn (V i) (D i true) M (r i))
    (yout : ∀ i, Disjoint (univ.image (y i.castSucc)) (V i))
    (xout : ∀ i, Disjoint (univ.image (x i.succ)) (V i))
    (size : ∀ i, (V i).card ≤ M+e i) (room : m+∑ i,(l i+r i+e i) ≤ M) :
    ∃ (row : Fin (t+1) → (Fin m ↪ Fin M)) (z : ∀ i, Fin m ↪ ↥(V i)),
      ∀ i, (∀ a, nd n hn (y i.castSucc (row i.castSucc a)) (z i a).val ∈ D i false) ∧
        (∀ a, nd n hn (z i a).val (x i.succ (row i.succ a)) ∈ D i true) ∧
        Function.Injective (fun a => nd n hn (y i.castSucc (row i.castSucc a)) (z i a).val) ∧
        Function.Injective (fun a => nd n hn (z i a).val (x i.succ (row i.succ a))) := by
  classical
  choose A aSize aMem aInj using fun i => from_middle hn _ _ (left i) _ (yout i)
  choose B bSize bMem bInj using fun i => from_middle hn _ _ (right i) _ (xout i)
  obtain ⟨row,joined⟩ := matchings V A B l r e aSize bSize size room
  have existsJoin i a := joined i a
  dsimp [Linked] at existsJoin
  choose ha hb same using existsJoin
  let ia (i : Fin t) : Fin m ↪ ↥(A i).rows :=
    ⟨fun a => ⟨row i.castSucc a,ha i a⟩,fun {_ _} eq => (row i.castSucc).injective (congrArg Subtype.val eq)⟩
  let ib (i : Fin t) : Fin m ↪ ↥(B i).rows :=
    ⟨fun a => ⟨row i.succ a,hb i a⟩,fun {_ _} eq => (row i.succ).injective (congrArg Subtype.val eq)⟩
  let z i := (ia i).trans (A i).dest
  have reflect i a : nd n hn (z i a).val (x i.succ (row i.succ a)) =
      nd n hn (x i.succ (row i.succ a)) ((B i).dest (ib i a)).val := by
    rw [nd_symm hn]
    exact congrArg (fun w : V i => nd n hn (x i.succ (row i.succ a)) w.val) (same i a)
  refine ⟨row,z,fun i => ⟨fun a => aMem i (ia i a),fun a => (reflect i a) ▸ bMem i (ib i a),
    (aInj i).comp (ia i).injective,?_⟩⟩
  intro a b eq
  exact (ib i).injective (bInj i ((reflect i a).symm.trans (eq.trans (reflect i b))))

#print axioms from_middle
#print axioms synchronize
end KotzigMatchedPathLayers
