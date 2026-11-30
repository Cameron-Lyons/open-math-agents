import research.KotzigStarStep

/-! # Grouping a star step by its centres
This is the vertex representation used by the large-star embedding
lemma: one injectively indexed centre and a finite list of leaves per star. -/
namespace KotzigStarCoordinates
open Finset SimpleGraph KotzigStarStep KotzigLeafPeeling KotzigCoreLeaves

theorem grouped {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (d : ℕ) (R S : Finset A) (step : AddsStars G d R S) :
    ∃ J : Finset R, ∃ deg : J → ℕ, ∃ e : (R ⊕ (Σ j : J, Fin (deg j))) ≃ S,
      (∀ j, d ≤ deg j) ∧ (∑ j, deg j) = S.card-R.card ∧
      (∀ a, (e (.inl a)).val=a.val) ∧
      ∀ a b, G.Adj (e a).val (e b).val ↔
        Attached (fun x y : R => G.Adj x.val y.val) (fun z : Σ j : J, Fin (deg j) => z.1.val) a b := by
  classical
  obtain ⟨Q,qs,rfl,parent,leaf,large⟩ := step
  let R := S \ Q
  let J := univ.image parent
  let p (x : Q) : J := ⟨parent x,mem_image_of_mem parent (mem_univ x)⟩
  let fibre (j : J) := {x : Q // p x=j}
  let deg (j : J) := Fintype.card (fibre j)
  let q : (Σ j : J, Fin (deg j)) ≃ Q :=
    (Equiv.sigmaCongrRight (fun j => (Fintype.equivFin (fibre j)).symm)).trans (Equiv.sigmaFiberEquiv p)
  have par (z : Σ j : J, Fin (deg j)) : parent (q z)=z.1.val := by
    exact congrArg Subtype.val ((Fintype.equivFin (fibre z.1)).symm z.2).property
  obtain ⟨e₀,left,_,adj⟩ := KotzigPeelingGraph.attach_any qs parent leaf
  let s := Equiv.sumCongr (Equiv.refl R) q
  let e := s.trans e₀
  have related (a b : R ⊕ (Σ j : J, Fin (deg j))) :
      Attached (fun x y : R => G.Adj x.val y.val) parent (s a) (s b) ↔
        Attached (fun x y : R => G.Adj x.val y.val) (fun z : Σ j : J, Fin (deg j) => z.1.val) a b := by
    cases a with
    | inl a =>
      cases b with
      | inl b => constructor <;> intro h <;> cases h with | core edge => exact .core edge
      | inr b =>
        change Attached _ parent (.inl a) (.inr (q b)) ↔ _
        constructor
        · intro h; cases h; rw [par]; exact .leaf b
        · intro h; cases h; rw [← par b]; exact .leaf (q b)
    | inr a =>
      cases b with
      | inl b =>
        change Attached _ parent (.inr (q a)) (.inl b) ↔ _
        constructor
        · intro h; cases h; rw [par]; exact .reverse a
        · intro h; cases h; rw [← par a]; exact .reverse (q a)
      | inr b => constructor <;> intro h <;> cases h
  refine ⟨J,deg,e,?_,?_,fun a => left a,fun a b => (adj (s a) (s b)).trans (related a b)⟩
  · intro j
    obtain ⟨x,_,eq⟩ := mem_image.mp j.property
    have lower := large j.val ⟨x,eq⟩
    change d ≤ Fintype.card {x : Q // p x=j}
    rw [Fintype.card_subtype]
    have same : (univ.filter (fun x : Q => p x=j)) =
        (univ.filter (fun x : Q => parent x=j.val)) := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩
    rw [same]
    exact lower
  · have count := Fintype.card_congr q
    simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe] at count
    have partition := card_sdiff_add_card_eq_card qs
    omega

end KotzigStarCoordinates
