import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A finite colour switcher for the Kotzig tree embedding

Deterministic part of Lemma 4.1 of Montgomery, Pokrovskiy and Sudakov,
*A proof of Ringel's conjecture*, https://arxiv.org/abs/2001.02665 .
Links on consecutive anchors can use the same auxiliary colour at either end.
Choosing a distinguished anchor then chooses exactly one end of each link.
-/

namespace KotzigSwitcher
open Finset

private theorem footprint_bound {V A : Type*} [DecidableEq V] {t b : ℕ}
    (f : Fin t → A) (foot : A → Finset V) (small : ∀ i, (foot (f i)).card ≤ b) :
    (univ.biUnion (fun i => foot (f i))).card ≤ t*b := by
  apply Finset.card_biUnion_le.trans
  simpa using (Finset.sum_le_sum (s:=univ) (g:=fun _ : Fin t => b) (fun i _ => small i))

/-- Choose gadgets one at a time while reserving separate vertex and colour budgets. -/
private theorem pack {V K A : Type*} [DecidableEq V] [DecidableEq K]
    (vf : A → Finset V) (cf : A → Finset K) (v c t : ℕ) (good : Fin t → A → Prop)
    (next : ∀ i : Fin t, ∀ X : Finset V, ∀ D : Finset K, X.card ≤ i.val*v → D.card ≤ i.val*c →
      ∃ a, good i a ∧ (vf a).card ≤ v ∧ (cf a).card ≤ c ∧ Disjoint (vf a) X ∧ Disjoint (cf a) D) :
    ∃ f : Fin t → A, (∀ i, good i (f i) ∧ (vf (f i)).card ≤ v ∧ (cf (f i)).card ≤ c) ∧
      Pairwise (fun i j => Disjoint (vf (f i)) (vf (f j)) ∧ Disjoint (cf (f i)) (cf (f j))) := by
  classical
  induction t with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ t ih =>
    obtain ⟨f,ok,sep⟩ := ih (fun i => good i.castSucc) (fun i => next i.castSucc)
    let X := univ.biUnion (fun i => vf (f i))
    let D := univ.biUnion (fun i => cf (f i))
    obtain ⟨a,ha,hv,hc,fv,fc⟩ := next (Fin.last t) X D
      (footprint_bound f vf (fun i => (ok i).2.1))
      (footprint_bound f cf (fun i => (ok i).2.2))
    have fresh (i : Fin t) :
        Disjoint (vf a) (vf (f i)) ∧ Disjoint (cf a) (cf (f i)) :=
      ⟨fv.mono_right (fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩),
       fc.mono_right (fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩)⟩
    refine ⟨Fin.snoc f a, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using And.intro ha (And.intro hv hc)
      | cast i => simpa using ok i
    · intro i j h
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (h rfl).elim
        | cast j => simpa using fresh j
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using And.intro (fresh i).1.symm (fresh i).2.symm
        | cast j => simpa using sep (fun e => h (congrArg Fin.castSucc e))

structure Link (V K : Type*) where
  shade : K
  left : V
  right : V

def Link.vertices {V K : Type*} [DecidableEq V] (d : Link V K) : Finset V := {d.left,d.right}

/-- Select common colours for consecutive anchors after discarding all forbidden vertices
and colours. The two tips belonging to one link may coincide. -/
theorem choose_links {V K : Type*} [DecidableEq V] [DecidableEq K] {t : ℕ}
    (edgeColour : V → V → K) (x : Fin (t+1) → V) (pool banV : Finset V) (banC : Finset K)
    (common : Fin t → Finset K)
    (witness : ∀ i, ∀ d ∈ common i,
      (∃ z ∈ pool, edgeColour (x i.castSucc) z = d) ∧ (∃ z ∈ pool, edgeColour (x i.succ) z = d))
    (room : ∀ i : Fin t, banC.card + i.val + 2*(banV.card + 2*i.val) < (common i).card) :
    ∃ L : Fin t → Link V K,
      (∀ i, (L i).shade ∈ common i ∧ (L i).shade ∉ banC ∧
        (L i).vertices ⊆ pool ∧ Disjoint (L i).vertices banV ∧
        edgeColour (x i.castSucc) (L i).left = (L i).shade ∧
        edgeColour (x i.succ) (L i).right = (L i).shade) ∧
      Pairwise (fun i j => Disjoint (L i).vertices (L j).vertices ∧ (L i).shade ≠ (L j).shade) := by
  classical
  let ok (i : Fin t) (l : Link V K) := l.shade ∈ common i ∧ l.shade ∉ banC ∧
    l.vertices ⊆ pool ∧ Disjoint l.vertices banV ∧
    edgeColour (x i.castSucc) l.left = l.shade ∧ edgeColour (x i.succ) l.right = l.shade
  obtain ⟨L,hL,sep⟩ := pack Link.vertices (fun l : Link V K => {l.shade}) 2 1 t ok (by
    intro i X D hx hd
    let B := banV ∪ X
    let bad := (banC ∪ D) ∪ (B.image (edgeColour (x i.castSucc)) ∪ B.image (edgeColour (x i.succ)))
    have bsize : B.card ≤ banV.card + 2*i.val :=
      (card_union_le _ _).trans (Nat.add_le_add_left (by omega) _)
    have sz : bad.card ≤ banC.card + i.val + 2*(banV.card + 2*i.val) := by
      have h1 := card_union_le banC D
      have h2 := card_union_le (B.image (edgeColour (x i.castSucc))) (B.image (edgeColour (x i.succ)))
      have h3 := card_union_le (banC ∪ D) (B.image (edgeColour (x i.castSucc)) ∪ B.image (edgeColour (x i.succ)))
      have h4 : (B.image (edgeColour (x i.castSucc))).card ≤ B.card := card_image_le
      have h5 : (B.image (edgeColour (x i.succ))).card ≤ B.card := card_image_le
      dsimp only [bad]; omega
    obtain ⟨d,di,free⟩ : ∃ d ∈ common i, d ∉ bad := by
      by_contra! h
      exact (Nat.not_le_of_lt (room i)) ((card_le_card h).trans sz)
    obtain ⟨⟨u,up,cu⟩,⟨v,vp,cv⟩⟩ := witness i d di
    have uf : u ∉ B := fun h => free (mem_union_right _ (mem_union_left _ (cu ▸ mem_image_of_mem _ h)))
    have vf : v ∉ B := fun h => free (mem_union_right _ (mem_union_right _ (cv ▸ mem_image_of_mem _ h)))
    have dc : d ∉ banC := fun h => free (mem_union_left _ (mem_union_left _ h))
    have dd : d ∉ D := fun h => free (mem_union_left _ (mem_union_right _ h))
    let l : Link V K := ⟨d,u,v⟩
    have fresh : Disjoint l.vertices B := by simpa [l,Link.vertices,Finset.disjoint_insert_left] using And.intro uf vf
    have poolOK : l.vertices ⊆ pool := by
      intro z hz
      rcases (by simpa [l,Link.vertices] using hz : z = u ∨ z = v) with rfl|rfl
      exacts [up,vp]
    refine ⟨l,⟨di,dc,poolOK,fresh.mono_right Finset.subset_union_left,cu,cv⟩,?_,by simp,?_,?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    · exact fresh.mono_right Finset.subset_union_right
    · simpa [l] using dd)
  exact ⟨L,fun i => (hL i).1,fun _ _ ne => ⟨(sep ne).1,by simpa using (sep ne).2⟩⟩

/-- From each replete colour class, reserve a base edge with both endpoints unused.
The load is measured on ordered edge candidates incident with an individual vertex. -/
theorem choose_bases {V : Type*} [DecidableEq V] {t b : ℕ}
    (edges : Fin t → Finset (V × V)) (avoid : Finset V)
    (load : ∀ i w, ((edges i).filter (fun e => e.1 = w ∨ e.2 = w)).card ≤ b)
    (room : ∀ i : Fin t, (avoid.card + 2*i.val)*b < (edges i).card) :
    ∃ f : Fin t → V × V, (∀ i, f i ∈ edges i ∧ (f i).1 ∉ avoid ∧ (f i).2 ∉ avoid) ∧
      Pairwise (fun i j => Disjoint ({(f i).1,(f i).2} : Finset V) {(f j).1,(f j).2}) := by
  let foot (e : V × V) : Finset V := {e.1,e.2}
  let ok (i : Fin t) (e : V × V) := e ∈ edges i ∧ e.1 ∉ avoid ∧ e.2 ∉ avoid
  obtain ⟨f,hf,sep⟩ := pack foot (fun _ => (∅ : Finset Unit)) 2 0 t ok (by
    intro i X D hx _
    let B := avoid ∪ X
    let incident (w : V) := (edges i).filter (fun e => e.1 = w ∨ e.2 = w)
    have count : (B.biUnion incident).card ≤ (avoid.card + 2*i.val)*b := by
      calc
        _ ≤ ∑ w ∈ B, (incident w).card := card_biUnion_le
        _ ≤ ∑ _w ∈ B, b := sum_le_sum fun w _ => load i w
        _ = B.card*b := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add_left (by omega) _))
    obtain ⟨e,hm,hnot⟩ : ∃ e ∈ edges i, e ∉ B.biUnion incident := by
      by_contra! h
      exact (Nat.not_le_of_lt (room i)) ((card_le_card h).trans count)
    have f1 : e.1 ∉ B := fun h => hnot (mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨hm,Or.inl rfl⟩⟩)
    have f2 : e.2 ∉ B := fun h => hnot (mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨hm,Or.inr rfl⟩⟩)
    have fB : Disjoint (foot e) B := by simpa [foot,disjoint_insert_left] using And.intro f1 f2
    exact ⟨e,⟨hm,fun h => f1 (mem_union_left _ h),fun h => f2 (mem_union_left _ h)⟩,
      (card_insert_le _ _).trans (by simp),by simp,fB.mono_right subset_union_right,by simp⟩)
  exact ⟨f,fun i => (hf i).1,fun _ _ h => (sep h).1⟩

/-- Assemble the alternative perfect matchings of MPS Figure 3.
Every output uses all auxiliary colours and exactly the selected input colour. -/
theorem assemble {V K : Type*} [DecidableEq V] [DecidableEq K] {t : ℕ}
    (colour : V → V → K) (a y : Fin (t+1) → V) (c : Fin (t+1) → K) (L : Fin t → Link V K)
    (base : ∀ j, colour (a j) (y j) = c j)
    (sides : ∀ i, colour (a i.castSucc) (L i).left = (L i).shade ∧
      colour (a i.succ) (L i).right = (L i).shade)
    (clean : ∀ j i, y j ∉ (L i).vertices ∧ c j ≠ (L i).shade)
    (sep : Pairwise (fun i j => Disjoint (L i).vertices (L j).vertices ∧ (L i).shade ≠ (L j).shade))
    (j : Fin (t+1)) :
    ∃ f : Fin (t+1) ↪ V,
      (∀ i, f i ∈ univ.image y ∪ univ.biUnion (fun k => (L k).vertices)) ∧
      Function.Injective (fun i => colour (a i) (f i)) ∧
      univ.image (fun i => colour (a i) (f i)) = insert (c j) (univ.image (fun k => (L k).shade)) := by
  let tip (k : Fin t) := if k.castSucc < j then (L k).left else (L k).right
  have mem (k : Fin t) : tip k ∈ (L k).vertices := by
    dsimp [tip,Link.vertices]
    split <;> simp
  have shade (k : Fin t) : colour (a (j.succAbove k)) (tip k) = (L k).shade := by
    by_cases h : k.castSucc < j
    · simpa [tip,h,Fin.succAbove_of_castSucc_lt _ _ h] using (sides k).1
    · simpa [tip,h,Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)] using (sides k).2
  let f : Fin (t+1) → V := Fin.insertNth j (y j) tip
  have fst : f j = y j := Fin.insertNth_apply_same ..
  have snd (k : Fin t) : f (j.succAbove k) = tip k := Fin.insertNth_apply_succAbove ..
  have different (k : Fin t) : y j ≠ tip k := fun h => (clean j k).1 (h ▸ mem k)
  have ti : Function.Injective tip := by
    intro k l eq
    by_contra ne
    exact disjoint_left.mp (sep ne).1 (mem k) (eq ▸ mem l)
  have reflColour : colour (a j) (f j) = c j := by rw [fst,base]
  have auxColour (k : Fin t) : colour (a (j.succAbove k)) (f (j.succAbove k)) = (L k).shade := by
    rw [snd,shade]
  have split (i : Fin (t+1)) : i = j ∨ ∃ k, i = j.succAbove k := by
    by_cases h : i = j
    · exact Or.inl h
    · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
      exact Or.inr ⟨k,hk.symm⟩
  have fi : Function.Injective f := by
    intro p q eq
    rcases split p with rfl|⟨k,rfl⟩ <;> rcases split q with rfl|⟨l,rfl⟩
    · rfl
    · exact ((different l) (fst.symm.trans (eq.trans (snd l)))).elim
    · exact ((different k) (fst.symm.trans (eq.symm.trans (snd k)))).elim
    · exact congrArg _ (ti ((snd k).symm.trans (eq.trans (snd l))))
  refine ⟨⟨f,fi⟩,?_,?_,?_⟩
  · intro p
    change f p ∈ _
    rcases split p with rfl|⟨k,rfl⟩
    · rw [fst]
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · rw [snd]
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,mem k⟩)
  · intro p q
    change colour (a p) (f p) = colour (a q) (f q) → _
    rcases split p with rfl|⟨k,rfl⟩ <;> rcases split q with rfl|⟨l,rfl⟩
    · exact fun _ => rfl
    · rw [reflColour,auxColour]; exact fun h => ((clean _ l).2 h).elim
    · rw [reflColour,auxColour]; exact fun h => ((clean _ k).2 h.symm).elim
    · rw [auxColour,auxColour]
      intro eq
      by_cases h : k = l
      · exact congrArg _ h
      · exact ((sep h).2 eq).elim
  · ext u
    change u ∈ univ.image (fun i => colour (a i) (f i)) ↔ _
    simp only [mem_image,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨i,rfl⟩
      rcases split i with rfl|⟨k,rfl⟩
      · exact Or.inl reflColour
      · exact Or.inr ⟨k,(auxColour k).symm⟩
    · rintro (rfl|⟨k,rfl⟩)
      · exact ⟨j,reflColour⟩
      · exact ⟨_,auxColour k⟩


/-- The deterministic implication in MPS Lemma 4.1 with explicit finite budgets.
The edge load is per vertex and desired colour. Property I supplies common colours
at distinct anchors, with neighbours on both sides in the same reservoir. -/
theorem finite_switcher {V K : Type*} [DecidableEq V] [DecidableEq K] {t b : ℕ}
    (colour : V → V → K) (c : Fin (t+1) ↪ K) (X Z pool avoid : Finset V) (D banC : Finset K)
    (edges : Fin (t+1) → Finset (V × V))
    (valid : ∀ i, ∀ e ∈ edges i, e.1 ∈ X ∧ e.2 ∈ Z ∧ e.1 ≠ e.2 ∧ colour e.1 e.2 = c i)
    (load : ∀ i w, ((edges i).filter (fun e => e.1 = w ∨ e.2 = w)).card ≤ b)
    (replete : ∀ i : Fin (t+1), (avoid.card + 2*i.val)*b < (edges i).card)
    (common : V → V → Finset K)
    (witness : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ d ∈ common x y,
      d ∈ D ∧ (∃ z ∈ pool, colour x z = d) ∧ (∃ z ∈ pool, colour y z = d))
    (room : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      banC.card + (t+1) + t + 2*(avoid.card + 2*(t+1) + 2*t) < (common x y).card) :
    ∃ (x : Fin (t+1) ↪ V) (T : Finset V) (aux : Finset K),
      (∀ i, x i ∈ X \ avoid ∧ x i ∉ T) ∧ T ⊆ (pool ∪ Z) \ avoid ∧
      T.card ≤ (t+1) + 2*t ∧ aux.card = t ∧ aux ⊆ D \ banC ∧
      (∀ i, c i ∉ aux) ∧ ∀ j, ∃ f : Fin (t+1) ↪ V,
        (∀ i, f i ∈ T) ∧ Function.Injective (fun i => colour (x i) (f i)) ∧
        univ.image (fun i => colour (x i) (f i)) = insert (c j) aux := by
  classical
  obtain ⟨g,hg,apart⟩ := choose_bases edges avoid load replete
  let a (i : Fin (t+1)) := (g i).1
  let y (i : Fin (t+1)) := (g i).2
  let foot (i : Fin (t+1)) : Finset V := {a i,y i}
  let B := avoid ∪ univ.biUnion foot
  let F := banC ∪ univ.image c
  have ax i := (valid i _ (hg i).1).1
  have yz i := (valid i _ (hg i).1).2.1
  have af (i) : a i ∈ foot i := by simp [foot]
  have yf (i) : y i ∈ foot i := by simp [foot]
  have ai : Function.Injective a := by
    intro i j h
    by_contra ne
    exact disjoint_left.mp (apart ne) (af i) (h ▸ af j)
  have a_ne_y (i j) : a i ≠ y j := by
    by_cases h : i = j
    · subst j; exact (valid i _ (hg i).1).2.2.1
    · exact fun e => disjoint_left.mp (apart h) (af i) (e ▸ yf j)
  have base_in {i z} (h : z ∈ foot i) : z ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  have bs : B.card ≤ avoid.card + (t+1)*2 := by
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_left (footprint_bound id foot (fun i => (card_insert_le _ _).trans (by simp))) _
  have fs : F.card ≤ banC.card + (t+1) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)
  have ne (i : Fin t) : a i.castSucc ≠ a i.succ := by
    intro h
    have e := congrArg Fin.val (ai h)
    change i.val = i.val+1 at e
    omega
  obtain ⟨L,ok,sep⟩ := choose_links colour a pool B F (fun i => common (a i.castSucc) (a i.succ))
    (fun i d hd => (witness _ (ax _) _ (ax _) (ne i) d hd).2) (by
      intro i
      have hi := i.isLt
      have bound := room (a i.castSucc) (ax _) (a i.succ) (ax _) (ne i)
      omega)
  have fresh (i) {z} (h : z ∈ B) : z ∉ (L i).vertices :=
    fun hz => disjoint_left.mp (ok i).2.2.2.1 hz h
  have cold (j i) : c j ≠ (L i).shade := fun h =>
    (ok i).2.1 (mem_union_right _ (h ▸ mem_image_of_mem c (mem_univ j)))
  let T := univ.image y ∪ univ.biUnion (fun i => (L i).vertices)
  let aux := univ.image (fun i => (L i).shade)
  refine ⟨⟨a,ai⟩,T,aux,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨mem_sdiff.mpr ⟨ax _,(hg i).2.1⟩,?_⟩
    intro hm
    rcases mem_union.mp hm with hy | hl
    · obtain ⟨j,_,e⟩ := mem_image.mp hy
      exact a_ne_y i j e.symm
    · obtain ⟨j,_,hz⟩ := mem_biUnion.mp hl
      exact fresh j (base_in (af i)) hz
  · intro z hz
    rcases mem_union.mp hz with hy | hl
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_sdiff.mpr ⟨mem_union_right _ (yz j),(hg j).2.2⟩
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
      exact mem_sdiff.mpr ⟨mem_union_left _ ((ok i).2.2.1 hi),
        fun h => fresh i (mem_union_left _ h) hi⟩
  · have hy : (univ.image y).card ≤ t+1 := card_image_le.trans (by simp)
    have hl := footprint_bound L Link.vertices (b:=2) (fun i => (card_insert_le _ _).trans (by simp))
    exact (card_union_le _ _).trans (by omega)
  · have inj : Function.Injective (fun i => (L i).shade) := by
      intro i j h
      by_contra ne
      exact (sep ne).2 h
    simp [aux,card_image_of_injective _ inj]
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact mem_sdiff.mpr ⟨(witness _ (ax _) _ (ax _) (ne i) _ (ok i).1).1,
      fun h => (ok i).2.1 (mem_union_left _ h)⟩
  · intro j h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact cold j i hi.symm
  · exact assemble colour a y c L (fun i => (valid i _ (hg i).1).2.2.2)
      (fun i => (ok i).2.2.2.2) (fun j i => ⟨fresh i (base_in (yf j)),cold j i⟩) sep

end KotzigSwitcher
