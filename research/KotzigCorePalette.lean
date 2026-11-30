import research.KotzigStarCore
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The exact unused palette of a rainbow tree core -/
namespace KotzigCorePalette
open Finset SimpleGraph KotzigCoreLeaves KotzigCyclicPrescribed KotzigRandomSwitcher

noncomputable def used {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph I) (f : I ↪ Host n) : Finset (Fin n) := by
  classical
  exact G.edgeFinset.image (Sym2.lift ⟨fun a b => nd n hn (f a) (f b),fun a b => nd_symm hn _ _⟩)

theorem mem_used {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph I) (f : I ↪ Host n) (c : Fin n) :
    c ∈ used hn G f ↔ ∃ a b, G.Adj a b ∧ nd n hn (f a) (f b)=c := by
  classical
  unfold used
  constructor
  · intro h
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    induction z using Sym2.ind with
    | _ a b => exact ⟨a,b,by simpa using hz,eq⟩
  · rintro ⟨a,b,ab,eq⟩
    exact mem_image.mpr ⟨s(a,b),by simpa using ab,eq⟩

open Classical in
theorem card_used {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph I) (f : I ↪ Host n) (rain : Rainbow (nd n hn) f G.Adj) :
    (used hn G f).card=G.edgeFinset.card := by
  classical
  unfold used
  apply card_image_of_injOn
  intro z hz w hw eq
  induction z using Sym2.ind with
  | _ a b =>
    induction w using Sym2.ind with
    | _ x y =>
      apply Sym2.eq_iff.mpr
      exact rain (by simpa using hz) (by simpa using hw) eq

/-- A core on n+1-m vertices uses n-m distinct colours. -/
theorem unused_card {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph I) (tree : G.IsTree) (f : I ↪ Host n)
    (rain : Rainbow (nd n hn) f G.Adj) (m : ℕ) (size : Fintype.card I+m=n+1) :
    (univ \ used hn G f).card=m := by
  classical
  have edges := tree.card_edgeFinset
  have count := card_used hn G f rain
  have comp := card_sdiff_add_card_eq_card (subset_univ (used hn G f))
  simp only [card_univ,Fintype.card_fin] at comp
  omega

/-- Every colour avoided by the core belongs to its exact unused palette. -/
theorem avoided {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph I) (f : I ↪ Host n) (C : Finset (Fin n))
    (avoid : ∀ a b, G.Adj a b → nd n hn (f a) (f b) ∉ C) :
    C ⊆ univ \ used hn G f := by
  intro c hc
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  rintro used
  obtain ⟨a,b,ab,eq⟩ := (mem_used hn G f c).mp used
  exact avoid a b ab (eq ▸ hc)

end KotzigCorePalette
