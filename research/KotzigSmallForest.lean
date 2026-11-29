import research.KotzigCoreLeaves
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Greedy rainbow embedding of a forest in two pairs of reservoirs
A designated vertex consumes one target and one colour from its own pools.
Root vertices can be assigned an unused auxiliary colour as well. The
degree conditions depend only on the number of vertices of the given type. -/
namespace KotzigSmallForest
open Finset SimpleGraph KotzigRandomSwitcher KotzigCyclicPrescribed KotzigCoreLeaves
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An endpoint of a longest path in an induced forest has at most one
neighbour in that induced forest. Allows isolated vertices and empty edge sets. -/
theorem peel (T : SimpleGraph I) (forest : T.IsAcyclic) (S : Finset I) (ne : S.Nonempty) :
    ∃ u ∈ S, ∃ p : I, ∀ j ∈ S, T.Adj u j → j=p := by
  classical
  let T' := T.induce (S : Set I)
  let _ : Nonempty (↥(S : Set I)) := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  obtain ⟨a,b,P,path,maximal⟩ := Walk.exists_isPath_forall_isPath_length_le_length T'
  refine ⟨b,b.property,P.penultimate,fun j hj adj => ?_⟩
  let j' : ↥(S : Set I) := ⟨j,hj⟩
  have e : T'.Adj b j' := adj
  have outside : ¬(P.concat e).IsPath := by
    intro ok
    have h := maximal _ _ _ ok
    simp at h
  have inside : j' ∈ P.support := by
    by_contra no
    exact outside (path.concat no e)
  exact congrArg Subtype.val ((forest.induce (S : Set I)).eq_penultimate_of_adj_end path e inside)

structure Partial {n : ℕ} (hn : 0 < n) (T : SimpleGraph I) (S : Finset I) (label : I → Bool)
    (Y : Bool → Finset (Host n)) (D : Bool → Finset (Fin n)) where
  f : I → Host n
  shade : I → Fin n
  parent : I → I
  inj : Set.InjOn f (S : Set I)
  cinj : Set.InjOn shade (S : Set I)
  target : ∀ i ∈ S, f i ∈ Y (label i)
  palette : ∀ i ∈ S, shade i ∈ D (label i)
  edge : ∀ i ∈ S, ∀ j ∈ S, T.Adj i j →
    (parent i=j ∧ nd n hn (f i) (f j)=shade i) ∨ (parent j=i ∧ nd n hn (f j) (f i)=shade j)

omit [DecidableEq I] in
private theorem fresh {n : ℕ} (hn : 0 < n) (T : SimpleGraph I) (S : Finset I) (label : I → Bool)
    (Y : Bool → Finset (Host n)) (D : Bool → Finset (Fin n))
    (yd : Disjoint (Y false) (Y true)) (dd : Disjoint (D false) (D true))
    (h : Partial hn T S label Y D) (u p : I) (us : u ∉ S)
    (deg : 3*(univ.filter (fun i => label i=label u)).card ≤
      ((Y (label u)).filter (fun y => y ≠ h.f p ∧ nd n hn (h.f p) y ∈ D (label u))).card) :
    ∃ y ∈ Y (label u), y ∉ S.image h.f ∧ nd n hn (h.f p) y ∈ D (label u) ∧
      nd n hn (h.f p) y ∉ S.image h.shade := by
  classical
  let C := S.filter (fun i => label i=label u)
  let F := univ.filter (fun i => label i=label u)
  have sub : C ⊆ F := fun _ i => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2⟩
  have lt : C.card < F.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
    intro eq
    have a : u ∈ C := eq ▸ mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact us (mem_filter.mp a).1⟩)
  let N := neighbours (nd n hn) (h.f p)
  let bad := C.image h.f ∪ (C.image h.shade).biUnion N
  have bound : bad.card ≤ 3*C.card := by
    have x := card_union_le (C.image h.f) ((C.image h.shade).biUnion N)
    have y := card_biUnion_le_card_mul (C.image h.shade) N 2 (fun k _ => (nd_two hn _ k).le)
    have x' : (C.image h.f).card ≤ C.card := card_image_le
    have y' : (C.image h.shade).card ≤ C.card := card_image_le
    dsimp [bad]; omega
  obtain ⟨y,hy,safe⟩ := exists_mem_notMem_of_card_lt_card (bound.trans_lt ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 3)).trans_le deg))
  obtain ⟨yt,yp,yc⟩ := mem_filter.mp hy
  have same {A : Type} [DecidableEq A] (P : Bool → Finset A) (apart : Disjoint (P false) (P true))
      {i j : I} {a : A} (x : a ∈ P (label i)) (y : a ∈ P (label j)) : label i=label j := by
    cases ei : label i <;> cases ej : label j <;> simp_all [Finset.disjoint_left]
  refine ⟨y,yt,?_,yc,?_⟩
  · intro used
    obtain ⟨i,hi,eq⟩ := mem_image.mp used
    have eq' := same Y yd (i:=i) (j:=u) (eq ▸ h.target i hi) yt
    exact safe (mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,eq'⟩,eq⟩))
  · intro used
    obtain ⟨i,hi,eq⟩ := mem_image.mp used
    have eq' := same D dd (i:=i) (j:=u) (eq ▸ h.palette i hi) yc
    exact safe (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,eq'⟩,eq⟩,
      mem_filter.mpr ⟨mem_univ _,yp,rfl⟩⟩))

omit [Fintype I] in
private theorem grow {n : ℕ} (hn : 0 < n) (T : SimpleGraph I) (S : Finset I) (label : I → Bool)
    (Y : Bool → Finset (Host n)) (D : Bool → Finset (Fin n)) (h : Partial hn T S label Y D)
    (u p : I) (us : u ∉ S) (only : ∀ j ∈ S, T.Adj u j → j=p)
    (y : Host n) (yt : y ∈ Y (label u)) (yu : y ∉ S.image h.f)
    (yc : nd n hn (h.f p) y ∈ D (label u)) (cu : nd n hn (h.f p) y ∉ S.image h.shade) :
    Nonempty (Partial hn T (insert u S) label Y D) := by
  classical
  let k := nd n hn (h.f p) y
  have inject {A : Type} [DecidableEq A] (f : I → A) (a : A) (inj : Set.InjOn f (S : Set I)) (abs : a ∉ S.image f) :
      Set.InjOn (Function.update f u a) (insert u S : Finset I) := by
    intro i hi j hj eq
    have outside (z) (hz : z ∈ S) : f z ≠ a := fun e => abs (mem_image.mpr ⟨z,hz,e⟩)
    rcases mem_insert.mp hi with rfl|hsi <;> rcases mem_insert.mp hj with rfl|hsj
    · rfl
    · have ne : j ≠ i := by grind
      exact (outside j hsj (by simpa [Function.update_of_ne ne] using eq.symm)).elim
    · have ne : i ≠ j := by grind
      exact (outside i hsi (by simpa [Function.update_of_ne ne] using eq)).elim
    · exact inj hsi hsj (by simpa [Function.update_of_ne (show i ≠ u by grind) ,
        Function.update_of_ne (show j ≠ u by grind)] using eq)
  refine ⟨⟨Function.update h.f u y,Function.update h.shade u k,Function.update h.parent u p,
    inject _ _ h.inj yu,inject _ _ h.cinj cu,?_,?_,?_⟩⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa using yt
    · simpa [Function.update_of_ne (show i ≠ u by grind)] using h.target i hi
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa using yc
    · simpa [Function.update_of_ne (show i ≠ u by grind)] using h.palette i hi
  · intro i hi j hj adj
    rcases mem_insert.mp hi with rfl|hsi <;> rcases mem_insert.mp hj with rfl|hsj
    · exact (T.loopless.irrefl _ adj).elim
    · left
      have jp := only j hsj adj
      simp [Function.update_of_ne (show j ≠ i by grind),← jp,k,nd_symm hn y]
    · right
      have ip := only i hsi adj.symm
      simp [Function.update_of_ne (show i ≠ j by grind),← ip,k,nd_symm hn y]
    · simpa [Function.update_of_ne (show i ≠ u by grind),Function.update_of_ne (show j ≠ u by grind)]
        using h.edge i hsi j hsj adj

/-- For each type separately, degree at least three times its population
suffices. The constructed map embeds every edge of an actual finite forest. -/
theorem embed {n : ℕ} (hn : 0 < n) (T : SimpleGraph I) (forest : T.IsAcyclic) (label : I → Bool)
    (Y : Bool → Finset (Host n)) (D : Bool → Finset (Fin n))
    (yd : Disjoint (Y false) (Y true)) (dd : Disjoint (D false) (D true))
    (deg : ∀ b x, 3*(univ.filter (fun i => label i=b)).card ≤
      ((Y b).filter (fun y => y ≠ x ∧ nd n hn x y ∈ D b)).card) :
    ∃ f : I ↪ Host n, (∀ i, f i ∈ Y (label i)) ∧ Rainbow (nd n hn) f T.Adj ∧
      ∀ i j, T.Adj i j → nd n hn (f i) (f j) ∈ D false ∪ D true := by
  classical
  have make (S : Finset I) : Nonempty (Partial hn T S label Y D) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl|ne
      · exact ⟨⟨fun _ => 0,fun _ => ⟨0,hn⟩,id,by simp,by simp,by simp,by simp,by simp⟩⟩
      obtain ⟨u,hu,p,only⟩ := peel T forest S ne
      let S' := S.erase u
      have us : u ∉ S' := Finset.notMem_erase u S
      let h := (ih S' (erase_ssubset hu)).some
      obtain ⟨y,yt,yu,yc,cu⟩ := fresh hn T S' label Y D yd dd h u p us (deg _ _)
      simpa [S',hu] using grow hn T S' label Y D h u p us (fun j hj => only j (mem_of_mem_erase hj)) y yt yu yc cu
  let h := (make univ).some
  let f : I ↪ Host n := ⟨h.f,fun _ _ eq => h.inj (mem_univ _) (mem_univ _) eq⟩
  have one (i j : I) (edge : T.Adj i j) :
      (h.parent i=j ∧ nd n hn (f i) (f j)=h.shade i) ∨ (h.parent j=i ∧ nd n hn (f i) (f j)=h.shade j) := by
    rcases h.edge i (mem_univ _) j (mem_univ _) edge with a|⟨a,b⟩
    · exact .inl a
    · exact .inr ⟨a,(nd_symm hn _ _).trans b⟩
  have inj : Function.Injective h.shade := fun _ _ eq => h.cinj (mem_univ _) (mem_univ _) eq
  refine ⟨f,fun i => h.target i (mem_univ _),?_,?_⟩
  · intro i j k l ij kl eq
    rcases one i j ij with ⟨p,c⟩|⟨p,c⟩ <;> rcases one k l kl with ⟨q,d⟩|⟨q,d⟩ <;>
      have id := inj (c.symm.trans (eq.trans d)) <;> grind
  · intro i j e
    have sub (k) : h.shade k ∈ D false ∪ D true := by
      have m := h.palette k (mem_univ _)
      cases hb : label k <;> simp [hb] at m <;> simp [m]
    rcases one i j e with ⟨_,eq⟩|⟨_,eq⟩ <;> rw [eq] <;> exact sub _

end KotzigSmallForest
