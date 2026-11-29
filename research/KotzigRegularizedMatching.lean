import research.KotzigRainbowNibble
import research.KotzigFinishingLaw

/-! # From regularized pairs to the dependent-reservoir matching

Specializes the nibble to the actual near-distance host. Only pairs of the
full requested size need regularizing. Smaller requests are enlarged, and
the resulting matching is restricted back to their original source set.
-/
namespace KotzigRegularizedMatching
open Finset KotzigRandomSwitcher KotzigCyclicPrescribed KotzigDistributive KotzigFinishingLaw

/-- A one-sided variant of the output needed from MPS 3.12. No lower
degree bound on the target or colour classes is required. -/
def Regularized {n : ℕ} (hn : 0 < n) (Z : Finset (Host n)) (D : Finset (Fin n))
    (p γ : ℝ) (q a : ℕ) : Prop :=
  let N := 2*Fintype.card (Host n)+Fintype.card (Fin n)
  ∀ U : Finset (Host n), U.card = q → Disjoint U Z →
    ∃ (S : Finset (Host n)) (E : Finset (Host n × Host n)),
      S ⊆ U ∧ U.card ≤ S.card+a ∧ E ⊆ U ×ˢ Z ∧ (∀ e ∈ E, nd n hn e.1 e.2 ∈ D) ∧
      (∀ x, (E.filter (fun e => x = e.1)).card ≤ ⌈(p+γ)*N⌉₊) ∧
      (∀ y, (E.filter (fun e => y = e.2)).card ≤ ⌈(p+γ)*N⌉₊) ∧
      (∀ d, (E.filter (fun e => d = nd n hn e.1 e.2)).card ≤ ⌈(p+γ)*N⌉₊) ∧
      (∀ x ∈ S, ⌊(p-γ)*N⌋₊ ≤ (E.filter (fun e => x = e.1)).card)

private theorem local_bounds {n : ℕ} (hn : 0 < n) (U Z : Finset (Host n)) (dis : Disjoint U Z)
    (E : Finset (Host n × Host n)) (sub : E ⊆ U ×ˢ Z) :
    (∀ x d, (E.filter (fun e => x = e.1 ∧ d = nd n hn e.1 e.2)).card ≤ 2) ∧
    (∀ y d, (E.filter (fun e => y = e.2 ∧ d = nd n hn e.1 e.2)).card ≤ 2) := by
  have diff {x y} (e : (x,y) ∈ E) : x ≠ y := by
    have h := mem_product.mp (sub e)
    exact fun eq => disjoint_left.mp dis h.1 (eq ▸ h.2)
  constructor
  · intro x d
    let N := neighbours (nd n hn) x d
    have incl : E.filter (fun e => x = e.1 ∧ d = nd n hn e.1 e.2) ⊆ N.image (fun y => (x,y)) := by
      rintro ⟨u,v⟩ e
      obtain ⟨he,rfl,rfl⟩ := mem_filter.mp e
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(diff he).symm,rfl⟩,rfl⟩
    exact (card_le_card incl).trans (card_image_le.trans (nd_two hn x d).le)
  · intro y d
    let N := neighbours (nd n hn) y d
    have incl : E.filter (fun e => y = e.2 ∧ d = nd n hn e.1 e.2) ⊆ N.image (fun x => (x,y)) := by
      rintro ⟨u,v⟩ e
      obtain ⟨he,rfl,rfl⟩ := mem_filter.mp e
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,diff he,nd_symm hn _ _⟩,rfl⟩
    exact (card_le_card incl).trans (card_image_le.trans (nd_two hn y d).le)

/-- The full matching event for MPS 3.19 follows pointwise from regularization.
All thresholds are uniform in both reservoirs and all choices of sources. -/
theorem cyclic_middle (p ε : ℝ) (p0 : 0 < p) (ep : 0 < ε) :
    ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ γ < p ∧
      ∀ {n : ℕ} (hn : 0 < n) (Z : Finset (Host n)) (D : Finset (Fin n)) (q a b : ℕ),
        N₀ ≤ 5*n+2 → q ≤ Zᶜ.card → a+ε*(5*n+2) ≤ (b:ℝ) →
        Regularized hn Z D p γ q a → middle hn Z D q b := by
  classical
  obtain ⟨γ,N₀,g0,gp,solve⟩ := KotzigRainbowNibble.near_perfect 2 (by decide) p ε p0 ep
  refine ⟨γ,N₀,g0,gp,?_⟩
  intro n hn Z D q a b large room loss good X dis small
  have sub : X ⊆ Zᶜ := fun x hx => mem_compl.mpr (disjoint_left.mp dis hx)
  obtain ⟨U,xU,clean,size⟩ := exists_subsuperset_card_eq sub small room
  have sep : Disjoint U Z := disjoint_left.mpr (fun v uv => mem_compl.mp (clean uv))
  obtain ⟨S,E,sU,near,rect,pal,src,tgt,clr,low⟩ := good U size sep
  have loc := local_bounds hn U Z sep E rect
  have N : 2*Fintype.card (Host n)+Fintype.card (Fin n) = 5*n+2 := by simp [Host]; omega
  obtain ⟨M,mE,cov,short⟩ := solve (V:=Host n) (K:=Fin n) (N ▸ large) (nd n hn) E S
    loc.1 loc.2 src tgt clr low
  let M' := M.filter (fun e => e.1 ∈ X)
  let S' := M'.image Prod.fst
  let G := M'.image (fun e => nd n hn e.1 e.2)
  have mM : M' ⊆ M := filter_subset _ _
  have sx : S' ⊆ X := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp he).2
  have unused : X \ S' ⊆ (U \ S) ∪ (S \ M.image Prod.fst) := by
    intro x hx
    obtain ⟨xin,miss⟩ := mem_sdiff.mp hx
    by_cases xs : x ∈ S
    · apply mem_union_right _ (mem_sdiff.mpr ⟨xs,?_⟩)
      intro found
      obtain ⟨e,he,eq⟩ := mem_image.mp found
      exact miss (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,eq ▸ xin⟩,eq⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨xU xin,xs⟩)
  have rest := (card_le_card unused).trans (card_union_le _ _)
  have sc := card_sdiff_add_card_eq_card sU
  have xc := card_sdiff_add_card_eq_card sx
  have aL : ((U \ S).card:ℝ) ≤ a := by exact_mod_cast (show (U \ S).card ≤ a by omega)
  have rr : ((X \ S').card:ℝ) ≤ (U \ S).card+(S \ M.image Prod.fst).card := by exact_mod_cast rest
  rw [N] at short
  push_cast at short
  have missing : (X \ S').card ≤ b := by exact_mod_cast (show ((X \ S').card:ℝ) ≤ b by linarith)
  refine ⟨S',G,M',sx,?_,by omega,?_⟩
  · intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact pal e (mE (mM he))
  · refine ⟨rfl,?_,rfl,cov.source_inj.mono mM,cov.target_inj.mono mM,cov.colour_inj.mono mM⟩
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact (mem_product.mp (rect (mE (mM he)))).2

end KotzigRegularizedMatching
