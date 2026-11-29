import research.KotzigAlmostCover
import research.KotzigRandomAbsorber

/-! # Recovering every prescribed colour in Case A

Finite matching assembly for MPS Lemma 2.6. The middle matching can be chosen
after the first matching reveals precisely which colours it missed. -/

namespace KotzigExactAssembly
open Finset KotzigRandomSwitcher KotzigDistributive
variable {V K : Type*} [DecidableEq V] [DecidableEq K]

theorem balance (c : V → V → K) {M : Finset (V × V)} {S T : Finset V} {G : Finset K}
    (h : Covers c M S T G) : S.card = G.card := by
  rw [← h.sources, ← h.colours, card_image_of_injOn h.source_inj, card_image_of_injOn h.colour_inj]

/-- Prescribe every colour of R on edges into Z, then use fresh colours of B
to match the remaining sources into W. This is MPS Lemma 4.4 with integer budgets. -/
theorem prescribed [Fintype V] [Fintype K] (c : V → V → K)
    (sym : ∀ u v, c u v = c v u) (two : ∀ u d, (neighbours c u d).card = 2)
    (S Z W : Finset V) (R B : Finset K) (targets : Disjoint Z W) (pal : Disjoint R B)
    (rich : ∀ d ∈ R, 8*R.card < (edges c S Z d).card)
    (degree : ∀ u ∈ S, 3*(S.card-R.card) ≤ (W.filter (fun v => v ≠ u ∧ c u v ∈ B)).card) :
    ∃ M F, F ⊆ B ∧ F.card = S.card-R.card ∧ Covers c M S (Z ∪ W) (R ∪ F) := by
  obtain ⟨A,T,M,h,size,sub,tz,_,_⟩ := greedy c sym two S Z ∅ R (by
    intro d hd
    simpa [Nat.mul_comm,Nat.mul_assoc] using rich d hd)
  have rem := card_sdiff_of_subset sub
  obtain ⟨N,F,fb,g⟩ := KotzigAlmostCover.finish_small c (fun u d => (two u d).le) (S \ A) W B
    (fun u hu => by simpa [rem,size] using degree u (mem_sdiff.mp hu).1)
  have all := glue_two c h g disjoint_sdiff_self_right (targets.mono_left tz) (pal.mono_right fb)
  have eq : A ∪ (S \ A) = S := by ext; simp; grind
  refine ⟨M ∪ N,F,fb,by rw [← balance c g,rem,size],?_⟩
  exact { all with sources := all.sources.trans eq
                   targets := all.targets.trans (union_subset_union tz (Subset.rfl)) }

/-- The unmatched colours in A determine the request for the second matching.
The unused colours of B then determine the request for the third matching. -/
theorem assemble (c : V → V → K) (X₁ X₂ X₃ V₁ V₂ V₃ : Finset V) (A B D : Finset K)
    (sources : Disjoint X₁ X₂) (sources₃ : Disjoint (X₁ ∪ X₂) X₃)
    (targets : Disjoint V₁ V₂) (targets₃ : Disjoint (V₁ ∪ V₂) V₃)
    (pals : Disjoint A B) (pals₃ : Disjoint (A ∪ B) D)
    (slack k : ℕ) (first_size : X₁.card + slack = A.card)
    (second_size : X₂.card - slack + k = B.card)
    (first : ∃ M G, G ⊆ A ∧ Covers c M X₁ V₁ G)
    (second : ∀ R ⊆ A, R.card = slack → ∃ M F, F ⊆ B ∧ F.card = X₂.card-slack ∧
      Covers c M X₂ V₂ (R ∪ F))
    (third : ∀ H ⊆ B, H.card = k → ∃ M, Covers c M X₃ V₃ (D ∪ H)) :
    ∃ M, Covers c M (X₁ ∪ X₂ ∪ X₃) (V₁ ∪ V₂ ∪ V₃) (A ∪ B ∪ D) := by
  obtain ⟨M,G,ga,h⟩ := first
  have rsize : (A \ G).card = slack := by
    rw [card_sdiff_of_subset ga,← balance c h]; omega
  obtain ⟨N,F,fb,fs,g⟩ := second (A \ G) sdiff_subset rsize
  have bsize : (B \ F).card = k := by rw [card_sdiff_of_subset fb,fs]; omega
  obtain ⟨P,j⟩ := third (B \ F) sdiff_subset bsize
  have h12 := glue_two c h g sources targets (disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right,(pals.mono_left ga).mono_right fb⟩)
  have h123 := glue_two c h12 j sources₃ targets₃ (by
    apply disjoint_left.mpr
    intro d used later
    simp only [mem_union,mem_sdiff] at used later
    rcases later with hd | ⟨hb,hf⟩
    · apply disjoint_left.mp pals₃ _ hd
      rcases used with hg | ⟨ha,_⟩ | hf
      exacts [mem_union_left _ (ga hg),mem_union_left _ ha,mem_union_right _ (fb hf)]
    · rcases used with hg | ⟨ha,_⟩ | hh
      exacts [disjoint_left.mp pals (ga hg) hb,disjoint_left.mp pals ha hb,hf hh])
  refine ⟨_,{ h123 with colours := h123.colours.trans ?_ }⟩
  ext d
  simp only [mem_union,mem_sdiff]
  grind

end KotzigExactAssembly
