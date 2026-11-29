import research.KotzigDistributive

/-!
# Completing a rainbow matching with three disjoint reservoirs

Finite deterministic assembly underlying Lemma 4.5 of Montgomery, Pokrovskiy
and Sudakov. All capacities are natural numbers, so the result also covers
rounding and small source sets.
-/
namespace KotzigAlmostCover
open Finset KotzigRandomSwitcher KotzigDistributive
variable {V K : Type*} [DecidableEq V] [DecidableEq K]

private theorem same_size (c : V → V → K) {M : Finset (V × V)} {S T : Finset V} {G : Finset K}
    (h : Covers c M S T G) : S.card = G.card := by
  rw [← h.sources, ← h.colours, card_image_of_injOn h.source_inj, card_image_of_injOn h.colour_inj]

/-- One colour can exclude two neighbours, and a used target can exclude one. -/
theorem finish_small [Fintype V] (c : V → V → K)
    (two : ∀ u d, (neighbours c u d).card ≤ 2) (S T : Finset V) (D : Finset K)
    (degree : ∀ u ∈ S, 3*S.card ≤ (T.filter (fun v => v ≠ u ∧ c u v ∈ D)).card) :
    ∃ (M : Finset (V × V)) (G : Finset K), G ⊆ D ∧ Covers c M S T G := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,∅,empty_subset _,by constructor <;> simp⟩
  | @insert u S hu ih =>
    have su := card_insert_of_notMem hu
    obtain ⟨M,G,gd,h⟩ := ih (by
      intro v hv
      exact le_trans (by omega) (degree v (mem_insert_of_mem hv)))
    let used := M.image Prod.snd
    let bad := used ∪ G.biUnion (neighbours c u)
    have mc : M.card = S.card := by rw [← h.sources, card_image_of_injOn h.source_inj]
    have gc := same_size c h
    have bound : bad.card ≤ 3*S.card := by
      have h1 := card_union_le used (G.biUnion (neighbours c u))
      have h2 := card_biUnion_le_card_mul G (neighbours c u) 2 (fun d _ => two u d)
      have h3 : used.card ≤ M.card := card_image_le
      dsimp [bad]
      omega
    let A := T.filter (fun v => v ≠ u ∧ c u v ∈ D)
    have lt : bad.card < A.card := by
      have h1 := degree u (mem_insert_self u S)
      change 3*(insert u S).card ≤ A.card at h1
      omega
    obtain ⟨v, va, fresh⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨vt,vu,cd⟩ := mem_filter.mp va
    have fv : v ∉ used := fun hv => fresh (mem_union_left _ hv)
    have fc : c u v ∉ G := fun hc => fresh (mem_union_right _ (mem_biUnion.mpr
      ⟨_,hc,mem_filter.mpr ⟨mem_univ _,vu,rfl⟩⟩))
    have old : Covers c M S used G := { h with targets := Subset.rfl }
    have one : Covers c {(u,v)} {u} {v} {c u v} := by constructor <;> simp
    have both := glue_two c one old (by simpa) (by simpa) (by simpa)
    refine ⟨{(u,v)} ∪ M,{c u v} ∪ G,union_subset (singleton_subset_iff.mpr cd) gd,?_⟩
    exact { both with sources := by simpa using both.sources
                      targets := both.targets.trans (union_subset (singleton_subset_iff.mpr vt) h.targets) }

/-- The first reservoir nearly covers prescribed colours. The second one
nearly covers prescribed sources. Degree in the third completes the matching.
The first stage is skipped when the second reservoir already has capacity. -/
theorem almost_cover [Fintype V] (c : V → V → K)
    (two : ∀ u d, (neighbours c u d).card ≤ 2)
    (U V₁ V₂ V₀ : Finset V) (C D D₂ : Finset K)
    (q cap lower b slack : ℕ)
    (dt : Disjoint V₁ V₂) (dt₀ : Disjoint (V₁ ∪ V₂) V₀)
    (dc : Disjoint D D₂) (dcC : D ∪ D₂ ⊆ C)
    (large : U.card + slack ≤ C.card)
    (room : (D ∪ D₂).card + b ≤ q + slack)
    (budget : U.card + b ≤ q + cap) (low : lower ≤ q+1)
    (K₁ : ∀ P ⊆ C \ (D ∪ D₂), lower ≤ U.card → P.card ≤ cap →
      ∃ (S : Finset V) (G : Finset K) (M : Finset (V × V)),
        S ⊆ U ∧ G ⊆ P ∧ P.card ≤ G.card + b ∧ Covers c M S V₁ G)
    (K₂ : ∀ X ⊆ U, X.card ≤ q →
      ∃ (S : Finset V) (G : Finset K) (M : Finset (V × V)),
        S ⊆ X ∧ G ⊆ D ∧ X.card ≤ S.card + b ∧ Covers c M S V₂ G)
    (K₃ : ∀ u ∈ U, 3*b ≤ (V₀.filter (fun v => v ≠ u ∧ c u v ∈ D₂)).card) :
    ∃ (M : Finset (V × V)) (G : Finset K), G ⊆ C ∧ Covers c M U (V₁ ∪ V₂ ∪ V₀) G := by
  classical
  obtain ⟨S,G,M,sU,gC,left,h⟩ :
      ∃ (S : Finset V) (G : Finset K) (M : Finset (V × V)),
        S ⊆ U ∧ G ⊆ C \ (D ∪ D₂) ∧ (U \ S).card ≤ q ∧ Covers c M S V₁ G := by
    by_cases small : U.card ≤ q
    · exact ⟨∅,∅,∅,empty_subset _,empty_subset _,by simpa,by constructor <;> simp⟩
    · have enough : U.card-q+b ≤ (C \ (D ∪ D₂)).card := by
        have := card_le_card_sdiff_add_card (s:=C) (t:=D ∪ D₂)
        omega
      obtain ⟨P,pp,ps⟩ := exists_subset_card_eq enough
      obtain ⟨S,G,M,sU,gP,near,h⟩ := K₁ P pp (by omega) (by omega)
      have sc := same_size c h
      have diff := card_sdiff_add_card_eq_card sU
      exact ⟨S,G,M,sU,gP.trans pp,by omega,h⟩
  let X := U \ S
  have xU : X ⊆ U := sdiff_subset
  obtain ⟨S',G',M',sx,gD,near,h'⟩ := K₂ X xU left
  let R := X \ S'
  have rb : R.card ≤ b := by
    have eq := card_sdiff_add_card_eq_card sx
    change R.card + S'.card = X.card at eq
    omega
  have rU : R ⊆ U := sdiff_subset.trans xU
  obtain ⟨M₀,G₀,gD₂,h₀⟩ := finish_small c two R V₀ D₂ (fun u hu =>
    (Nat.mul_le_mul_left 3 rb).trans (K₃ u (rU hu)))
  have gSep : Disjoint G (D ∪ D₂) := disjoint_left.mpr (fun _ hg => (mem_sdiff.mp (gC hg)).2)
  have h₁₂ := glue_two c h h'
    (disjoint_left.mpr (fun u hu hu' => (mem_sdiff.mp (sx hu')).2 hu)) dt
    (gSep.mono_right (gD.trans subset_union_left))
  have res : Disjoint (S ∪ S') R := by
    apply disjoint_left.mpr
    intro u hu hr
    obtain ⟨hx,hs⟩ := mem_sdiff.mp hr
    exact (mem_union.mp hu).elim (mem_sdiff.mp hx).2 hs
  have full := glue_two c h₁₂ h₀ res dt₀
    (disjoint_union_left.mpr ⟨gSep.mono_right (gD₂.trans subset_union_right),dc.mono gD gD₂⟩)
  have src : S ∪ S' ∪ R = U := by
    ext u
    simp only [R,X,mem_union,mem_sdiff]
    have a := @sU u
    have b' := @sx u
    simp only [X,mem_sdiff] at b'
    tauto
  rw [src] at full
  exact ⟨_,_,union_subset (union_subset (gC.trans sdiff_subset)
    (gD.trans (subset_union_left.trans dcC))) (gD₂.trans (subset_union_right.trans dcC)),full⟩

end KotzigAlmostCover
