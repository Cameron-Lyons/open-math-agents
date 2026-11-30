import research.KotzigRainbowNibbleFinite
import research.KotzigRegularizedMatching

/-! # Quantitative matching from a regularized cyclic reservoir -/
namespace KotzigRegularizedMatchingFinite
open Finset KotzigRandomSwitcher KotzigCyclicPrescribed KotzigDistributive KotzigFinishingLaw
  KotzigRegularizedMatching KotzigNibblePolynomialMargin

theorem cyclic_middle (p ε : ℝ) (p0 : 0 < p) (p1 : p ≤ 1) (ep : 0 < ε) (e1 : ε ≤ 1)
    {n : ℕ} (hn : 0 < n) (Z : Finset (Host n)) (D : Finset (Fin n)) (q a b : ℕ)
    (large : 72*(6:ℝ)^4 ≤ (tolerance p ε)^3*(5*n+2))
    (room : q ≤ Zᶜ.card) (loss : a+ε*(5*n+2) ≤ (b:ℝ))
    (good : Regularized hn Z D p (tolerance p ε) q a) : middle hn Z D q b := by
  classical
  intro X dis small
  have sub : X ⊆ Zᶜ := fun x hx => mem_compl.mpr (disjoint_left.mp dis hx)
  obtain ⟨U,xU,clean,size⟩ := exists_subsuperset_card_eq sub small room
  have sep : Disjoint U Z := disjoint_left.mpr (fun v uv => mem_compl.mp (clean uv))
  obtain ⟨S,E,sU,near,rect,pal,src,tgt,clr,low⟩ := good U size sep
  have loc := local_bounds hn U Z sep E rect
  have N : 2*Fintype.card (Host n)+Fintype.card (Fin n) = 5*n+2 := by simp [Host]; omega
  have NR : 2*(Fintype.card (Host n):ℝ)+Fintype.card (Fin n) = 5*n+2 := by exact_mod_cast N
  push_cast at src tgt clr low
  obtain ⟨M,mE,cov,short⟩ := KotzigRainbowNibbleFinite.near_perfect 2 (by decide) p ε p0 p1 ep e1 (V:=Host n) (K:=Fin n) (by rw [NR]; norm_num at large ⊢; exact large) (nd n hn) E S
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
  rw [NR] at short
  have missing : (X \ S').card ≤ b := by exact_mod_cast (show ((X \ S').card:ℝ) ≤ b by linarith)
  refine ⟨S',G,M',sx,?_,by omega,?_⟩
  · intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact pal e (mE (mM he))
  · refine ⟨rfl,?_,rfl,cov.source_inj.mono mM,cov.target_inj.mono mM,cov.colour_inj.mono mM⟩
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact (mem_product.mp (rect (mE (mM he)))).2

end KotzigRegularizedMatchingFinite
