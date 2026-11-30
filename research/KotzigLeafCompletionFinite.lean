import research.KotzigCoreCompletionFinite
import research.KotzigCorePalette
import research.KotzigLeafAttachment

/-! # Completing a random rainbow core to the original tree
The two finite probability estimates are combined without assuming
independence of the core, its anchors, or the unused palette.
-/
namespace KotzigLeafCompletionFinite
universe u v
open Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
open KotzigExactRequest KotzigCoreCompletion KotzigConditionalRepletion KotzigDistributive
open KotzigRandomSwitcher KotzigLeafPeeling KotzigCoreLeaves KotzigAnchoredStarsFinite

theorem finish {A : Type v} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (Q : Finset A)
    (parent : Q ↪ (univ \ Q : Finset A)) (leaf : ∀ x : Q, At G univ x.val (parent x).val)
    (tree : (G.induce ((univ \ Q : Finset A) : Set A)).IsTree)
    {n : ℕ} (hn : 0 < n) (order : Fintype.card A=n+1) (P r e μ ξ Bnear Bfinish : ℝ)
    (ξ0 : 0 < ξ) (ξ1 : ξ ≤ 1) (low : e*n/2 ≤ (Q.card:ℝ)) (high : (Q.card:ℝ) ≤ e*n)
    (total : Bnear+Bfinish+2*n*Real.exp (-ξ^2*n/3072) < 1)
    (exactFinish : ∀ {Θ : Type u} [Fintype Θ] (ρ : Θ → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Θ → Host n → Bool) (C : Θ → Fin n → Bool) (W : Θ → Field n),
      HasLaw ρ V (fun _ => P) → HasLaw ρ C (fun _ => r) → HasLaw ρ W (rates (μ/2) (μ/2)) →
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) →
      (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) →
      prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (W w))
        (bitSet (C w) ∪ rainbowPool (W w)) e (ξ/4)) ≤ Bfinish)
    {Ω : Type u} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (V : Ω → Host n → Bool) (C : Ω → Fin n → Bool) (W : Ω → Field n)
    (f : Ω → (univ \ Q : Finset A) ↪ Host n)
    (vl : HasLaw ρ V (fun _ => P)) (cl : HasLaw ρ C (fun _ => r)) (wl : HasLaw ρ W (rates μ μ))
    (vd : ∀ w, Disjoint (bitSet (V w)) (verts (W w)))
    (cd : ∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w)))
    (embedding : prob ρ (fun w => ¬Anchored hn G (univ \ Q)
      (univ.image (fun x : Q => (parent x).val)) (f w)
      (univ \ (bitSet (V w) ∪ verts (W w)))
      (univ \ (bitSet (C w) ∪ rainbowPool (W w))) (verts (W w)) (ξ*n)) ≤ Bnear) :
    ∃ g : A ↪ Host n, Rainbow (nd n hn) g G.Adj := by
  classical
  let K := univ \ Q
  let U := univ.image (fun x : Q => (parent x).val)
  let H := G.induce (K : Set A)
  let X (w : Ω) := anchors U K (f w)
  let D (w : Ω) := univ \ KotzigCorePalette.used hn H (f w)
  let Good (w : Ω) := Anchored hn G K U (f w)
    (univ \ (bitSet (V w) ∪ verts (W w)))
    (univ \ (bitSet (C w) ∪ rainbowPool (W w))) (verts (W w)) (ξ*n)
  have sources (w) : X w=univ.image (parent.trans (f w)) := KotzigLeafAttachment.anchors_eq K Q parent (f w)
  have xcard (w) : (X w).card=Q.card := by
    rw [sources]
    simp only [card_image_of_injective _ (parent.trans (f w)).injective,card_univ,Fintype.card_coe]
  have size : Fintype.card K+Q.card=n+1 := by
    have h := card_sdiff_add_card_eq_card (subset_univ Q)
    rw [Fintype.card_coe]
    simpa only [K,card_univ,order] using h
  have fresh (w) (ok : Good w) : Disjoint (univ.image (f w)) (bitSet (V w) ∪ verts (W w)) := by
    apply Finset.disjoint_left.mpr
    intro x hx mem
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (ok.1.2.1 a)).2 mem
  have ready (w) (ok : Good w) : Ready hn (bitSet (V w)) (X w) (bitSet (C w)) (D w) (W w) e ξ := by
    have dc : (D w).card=Q.card := KotzigCorePalette.unused_card hn H tree (f w) ok.1.1 Q.card size
    refine ⟨?_,?_,(xcard w).trans dc.symm,?_,?_,ok.2⟩
    · rw [sources]
      apply (fresh w ok).mono_left
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (mem_univ (parent a))
    · exact KotzigCorePalette.avoided hn H (f w) _
        (fun a b edge => (mem_sdiff.mp (ok.1.2.2 a b edge)).2)
    · simpa only [xcard] using low
    · simpa only [xcard] using high
  have complete := KotzigCoreCompletionFinite.completion hn P r e μ ξ Bfinish ξ0 ξ1 exactFinish
    ρ nn V C W vl cl wl vd cd X D
  by_contra no
  let Bad (w : Ω) := Ready hn (bitSet (V w)) (X w) (bitSet (C w)) (D w) (W w) e ξ ∧
    ¬∃ M, Covers (nd n hn) M (X w) (bitSet (V w) ∪ verts (W w)) (D w)
  have all (w) : ¬Good w ∨ Bad w := by
    by_cases ok : Good w
    · right
      refine ⟨ready w ok,?_⟩
      rintro ⟨M,covers⟩
      apply no
      rw [sources] at covers
      apply KotzigLeafAttachment.restore G Q parent leaf hn (f w) ok.1.1 _ _ (fresh w ok) _ covers
      intro a b edge mem
      exact (mem_sdiff.mp mem).2 ((KotzigCorePalette.mem_used hn H (f w) _).mpr ⟨a,b,edge,rfl⟩)
    · exact .inl ok
  have norm := KotzigReservoirEnlargement.norm ρ V (fun _ => P) vl
  have bound : 1 ≤ prob ρ (fun w => ¬Good w)+prob ρ Bad := by
    unfold prob
    rw [← sum_add_distrib,← norm]
    apply sum_le_sum
    intro w _
    rcases all w with h|h <;> split_ifs <;> simp_all <;> linarith only [nn w]
  change prob ρ (fun w => ¬Good w) ≤ Bnear at embedding
  change prob ρ Bad ≤ Bfinish+2*n*Real.exp (-ξ^2*n/3072) at complete
  linarith only [bound,embedding,complete,total]

end KotzigLeafCompletionFinite
