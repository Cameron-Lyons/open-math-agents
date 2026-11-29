import research.KotzigSmallForest
import research.KotzigSmallTreeReservoirs

/-! # Embedding the starting forest with replete anchors outside the active pool -/
namespace KotzigSmallCore
open Finset KotzigReservoir KotzigCoupling KotzigCyclicPrescribed KotzigRandomSwitcher KotzigCoreLeaves
  KotzigExactRequest KotzigConditionalRepletion KotzigThinning KotzigSmallTreeReservoirs

variable {I : Type*} [Fintype I] [DecidableEq I]

def designated (label : I → Bool) := univ.filter (fun i => label i=true)

def Copy {n : ℕ} (hn : 0 < n) (T : SimpleGraph I) (label : I → Bool) (A : Field n) (X : Finset (Host n)) : Prop :=
  ∃ f : I ↪ Host n, (designated label).image f = X ∧ (∀ i, f i ∈ verts A) ∧
    Rainbow (nd n hn) f T.Adj ∧ ∀ i j, T.Adj i j → nd n hn (f i) (f j) ∈ rainbowPool A

private theorem exterior {n : ℕ} (hn : 0 < n) (X Y A : Finset (Host n)) (sub : X ⊆ Y) (s : ℝ)
    (sz : s ≤ (X.card:ℝ)) (sparse : ∀ d, ((edges (nd n hn) Y A d).card:ℝ) ≤ s) :
    Replete hn X (univ \ A) s := by
  intro d
  let c := nd n hn
  let E := edges c X univ d
  have inside : E.filter (fun e => e.2 ∈ A) ⊆ edges c Y A d := by
    intro e he
    obtain ⟨base,a⟩ := mem_filter.mp he
    obtain ⟨hp,k⟩ := mem_filter.mp base
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp hp).1,a⟩,k⟩
  have outside : E.filter (fun e => e.2 ∉ A) = edges c X (univ \ A) d := by
    ext e; simp only [E,edges,mem_filter,mem_product,mem_sdiff,mem_univ,true_and,and_true]; tauto
  have eq := card_filter_add_card_filter_not (s:=E) (fun e => e.2 ∈ A)
  rw [outside] at eq
  have full : E.card = 2*X.card := KotzigInducedEdgeTail.from_count hn X d
  have cr : ((E.filter (fun e => e.2 ∈ A)).card:ℝ) + (edges c X (univ \ A) d).card = 2*X.card := by exact_mod_cast eq.trans full
  linarith [show ((E.filter (fun e => e.2 ∈ A)).card:ℝ) ≤ (edges c Y A d).card by exact_mod_cast card_le_card inside,sparse d]

/-- The embedding already reserves, in the complement of the active union,
a linear supply of edges of each colour incident with its designated image. -/
theorem embed {n : ℕ} (hn : 0 < n) (T : SimpleGraph I) (forest : T.IsAcyclic) (label : I → Bool)
    (A m : Field n) (q p b ν : ℝ) (prep : Prepared hn A (masked false A m) (masked true A m) q p b ν)
    (small : 3*((univ.filter (fun i => label i=false)).card:ℝ) ≤ (q/4)*(p*(1-b))*n)
    (design : 3*((designated label).card:ℝ) ≤ (q/4)*(p*b)*n) (enough : ν*n/2 ≤ ((designated label).card:ℝ)) :
    ∃ X, Copy hn T label A X ∧ Replete hn X (univ \ verts A) (ν*n/2) := by
  classical
  let Y (flag : Bool) := verts (masked flag A m)
  let D (flag : Bool) := rainbowPool (masked flag A m)
  have apart {J : Type} [Fintype J] [DecidableEq J] (j : J → Fin n ⊕ Host n) :
      Disjoint (bitSet (fun u => masked false A m (j u))) (bitSet (fun u => masked true A m (j u))) := by
    apply disjoint_left.mpr
    intro i hi hj
    have f := (Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).2
    have t := (Bool.and_eq_true_iff.mp (mem_filter.mp hj).2).2
    cases eq : m (j i) <;> simp [eq] at f t
  have avail (flag x) : (Y flag).filter (fun y => y ≠ x ∧ nd n hn x y ∈ D flag) =
      KotzigDegrees.available (nd n hn) (masked flag A m) x := by
    ext y; simp [Y,D,verts,bitSet,rainbowPool,KotzigDegrees.available]; tauto
  obtain ⟨f,position,rainbow,col⟩ := KotzigSmallForest.embed hn T forest label Y D (apart Sum.inr) (apart Sum.inl)
    (fun flag x => by
      rw [avail]
      cases flag
      · exact_mod_cast small.trans (prep.ordinary x)
      · exact_mod_cast design.trans (prep.special x))
  let X := (designated label).image f
  have sub : X ⊆ Y true := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    simpa [(mem_filter.mp hi).2] using position i
  have size : X.card = (designated label).card := card_image_of_injective _ f.injective
  have under {J : Type} [Fintype J] [DecidableEq J] (j : J → Fin n ⊕ Host n) (flag) :
      bitSet (fun k => masked flag A m (j k)) ⊆ bitSet (fun k => A (j k)) := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩
  refine ⟨X,⟨f,rfl,fun i => under Sum.inr _ (position i),rainbow,fun i j h => ?_⟩,
    exterior hn X (Y true) (verts A) sub (ν*n/2) (by simpa only [size] using enough) prep.sparse⟩
  exact (union_subset (under Sum.inl false) (under Sum.inl true)) (col i j h)

end KotzigSmallCore
