import research.KotzigExpander
import Mathlib.Tactic.FinCases

/-! # A degree-100 robust matching template for every positive size
This is the auxiliary graph in MPS Lemma 4.2. Four relabelled copies of a
single expander patch suffice. -/
namespace KotzigRobustGraph
open Finset KotzigExpander KotzigTemplate

private theorem pull {I V : Type*} [Fintype I] [DecidableEq V] (f : I ↪ V) (A : Finset V)
    (sub : A ⊆ univ.map f) : ∃ T : Finset I, T.map f = A := by
  classical
  refine ⟨univ.filter (fun i => f i ∈ A),?_⟩
  ext v
  constructor
  · intro h; obtain ⟨i,hi,rfl⟩ := mem_map.mp h; exact (mem_filter.mp hi).2
  · intro h; obtain ⟨i,_,rfl⟩ := mem_map.mp (sub h); exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

private theorem lift_nbr {I J X Y : Type*} [Fintype J] [DecidableEq X] [DecidableEq Y]
    (f : I ↪ X) (g : J ↪ Y) (a : I → J → Prop) (E : X → Y → Prop)
    (edge : ∀ i j, a i j → E (f i) (g j)) (S : Finset I) :
    (nbr a S univ).map g ⊆ nbr E (S.map f) (univ.map g) := by
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
  obtain ⟨_,i,hi,e⟩ := mem_nbr.mp hj
  exact mem_nbr.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,_,mem_map.mpr ⟨i,hi,rfl⟩,edge i j e⟩

private theorem lift_patch {I J X Y : Type*} [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq Y]
    (f : I ↪ X) (g : J ↪ Y) (a : I → J → Prop) (E : X → Y → Prop)
    (edge : ∀ i j, a i j → E (f i) (g j)) {r : ℕ} (h : Patch a univ univ r) :
    Patch E (univ.map f) (univ.map g) r := by
  refine ⟨?_,?_,?_⟩
  · intro A sub size
    obtain ⟨S,rfl⟩ := pull f A sub
    simp only [card_map] at size ⊢
    exact (h.1 S (subset_univ _) size).trans (by simpa using card_le_card (lift_nbr f g a E edge S))
  · intro B sub size
    obtain ⟨S,rfl⟩ := pull g B sub
    simp only [card_map] at size ⊢
    have sub := lift_nbr g f (fun j i => a i j) (fun y x => E x y) (fun j i => edge i j) S
    exact (h.2.1 S (subset_univ _) size).trans (by simpa using card_le_card sub)
  · intro A ha B hb sa sb
    obtain ⟨S,rfl⟩ := pull f A ha
    obtain ⟨T,rfl⟩ := pull g B hb
    obtain ⟨i,hi,j,hj,e⟩ := h.2.2 S (subset_univ _) T (subset_univ _) (by simpa using sa) (by simpa using sb)
    exact ⟨_,mem_map.mpr ⟨_,hi,rfl⟩,_,mem_map.mpr ⟨_,hj,rfl⟩,edge _ _ e⟩

abbrev Base (h : ℕ) := Fin 2 × Fin h
abbrev Left (h : ℕ) := Fin 3 × Fin h
abbrev Right (h : ℕ) := Bool × Base h

private def source {h : ℕ} (q : Bool) : Base h ↪ Left h :=
  if q then ⟨fun i => (i.1.succ,i.2),fun _ _ e => Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst e)) (congrArg (fun v : Left h => v.2) e)⟩
  else ⟨fun i => (i.1.castSucc,i.2),fun _ _ e => Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst e)) (congrArg (fun v : Left h => v.2) e)⟩

private def target {h : ℕ} (q : Bool) : Base h ↪ Right h :=
  ⟨fun i => (q,i),fun _ _ e => congrArg Prod.snd e⟩

private def graph {h : ℕ} (σ : Sample (Base h)) (x : Left h) (y : Right h) : Prop :=
  ∃ q : Bool, ∃ i, source q i = x ∧ adj σ i y.2

private theorem degrees {h : ℕ} (σ : Sample (Base h)) :
    (∀ x, (nbr (graph σ) {x} univ).card ≤ 100) ∧
    (∀ y, (nbr (fun y x => graph σ x y) {y} univ).card ≤ 50) := by
  constructor
  · intro x
    let images := (univ : Finset (Bool × Fin 25 × Fin 2)).image (fun u => (u.1,σ u.2.1 (u.2.2,x.2)))
    have sub : nbr (graph σ) {x} univ ⊆ images := by
      rintro ⟨b,v⟩ hy
      obtain ⟨_,z,hz,q,⟨i,w⟩,eq,j,ej⟩ := mem_nbr.mp hy
      have xz := mem_singleton.mp hz
      have wv : w = x.2 := by cases q <;> exact congrArg Prod.snd (eq.trans xz)
      exact mem_image.mpr ⟨(b,j,i),mem_univ _,by dsimp; rw [← wv,ej]⟩
    exact (card_le_card sub).trans (card_image_le.trans (by decide))
  · intro y
    let images := (univ : Finset (Bool × Fin 25)).image (fun u => source u.1 ((σ u.2).symm y.2))
    have sub : nbr (fun y x => graph σ x y) {y} univ ⊆ images := by
      intro x hx
      obtain ⟨_,z,hz,q,i,eq,j,ej⟩ := mem_nbr.mp hx
      have zy := mem_singleton.mp hz
      have inv : (σ j).symm y.2 = i := (σ j).symm_apply_eq.mpr ((congrArg Prod.snd zy).symm.trans ej.symm)
      exact mem_image.mpr ⟨(q,j),mem_univ _,by dsimp; rw [inv,eq]⟩
    exact (card_le_card sub).trans (card_image_le.trans (by decide))

/-- On 3h left vertices and two classes of 2h right vertices, every selection
of h vertices from the second class extends the first class to a perfect matching. -/
theorem exists_robust_graph (h : ℕ) (pos : 0 < h) :
    ∃ E : Left h → Right h → Prop,
      (∀ x, (nbr E {x} univ).card ≤ 100) ∧ (∀ y, (nbr (fun y x => E x y) {y} univ).card ≤ 50) ∧
      ∀ Z' ⊆ (univ.map (target true) : Finset (Right h)), Z'.card = h →
        ∃ f : Left h ↪ Right h, (∀ x, E x (f x)) ∧ univ.image f = univ.map (target false) ∪ Z' := by
  classical
  let _ : Nonempty (Fin h) := ⟨⟨0,pos⟩⟩
  obtain ⟨σ,patch⟩ := exists_patch (I:=Base h)
  refine ⟨graph σ,(degrees σ).1,(degrees σ).2,?_⟩
  let P := (univ : Finset (Base h)).map (source false)
  let Q := (univ : Finset (Base h)).map (source true)
  let Y := (univ : Finset (Base h)).map (target false)
  let Z := (univ : Finset (Base h)).map (target true)
  have cover : P ∪ Q = univ := by
    apply eq_univ_of_forall
    rintro ⟨i,w⟩
    fin_cases i
    · exact mem_union_left _ (mem_map.mpr ⟨(0,w),mem_univ _,rfl⟩)
    · exact mem_union_left _ (mem_map.mpr ⟨(1,w),mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨(1,w),mem_univ _,rfl⟩)
  have shapes (b d : Bool) : Patch (graph σ) (univ.map (source b)) (univ.map (target d)) _ :=
    lift_patch _ _ _ _ (fun i _ hi => ⟨b,i,rfl,hi⟩) patch
  intro Z' hZ size
  have dis : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro v hY hZ
    obtain ⟨a,_,eq⟩ := mem_map.mp hY
    obtain ⟨b,_,eq'⟩ := mem_map.mp hZ
    exact Bool.false_ne_true (congrArg Prod.fst (eq.trans eq'.symm))
  have bal : (P ∪ Q).card = (Y ∪ Z').card := by
    rw [cover,card_union_of_disjoint (dis.mono_right hZ),size]
    simp [Y,Left,Base,Nat.mul_comm]; omega
  obtain ⟨f,ef,image⟩ := robust_template (graph σ) P Q Y Z _ (by
    intro A hA B hB
    rcases mem_insert.mp hA with rfl|ap <;> rcases mem_insert.mp hB with rfl|bp
    · exact shapes false false
    · rw [mem_singleton.mp bp]; exact shapes false true
    · rw [mem_singleton.mp ap]; exact shapes true false
    · rw [mem_singleton.mp ap,mem_singleton.mp bp]; exact shapes true true) Z' hZ bal
  let iso : Left h ≃ (P ∪ Q : Finset (Left h)) :=
    ⟨fun x => ⟨x,cover ▸ mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  refine ⟨iso.toEmbedding.trans f,fun x => ef (iso x),?_⟩
  rw [← image]
  ext y
  simp only [mem_image,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x,hx⟩; exact ⟨_,hx⟩
  · rintro ⟨x,hx⟩; exact ⟨iso.symm x,by simpa using hx⟩

end KotzigRobustGraph
