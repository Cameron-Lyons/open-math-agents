import research.KotzigNearPoolAllocation
import research.KotzigAnchoredCompletionFinite

/-! # A finite randomized near-embedding from the five-stage decomposition
All reservoirs live on one finite probability space. The output keeps
main unused pools and an independent small leftover field, with repletion.
-/
namespace KotzigNearEmbeddingFinite
open Finset SimpleGraph KotzigLeafPeeling KotzigCyclicPrescribed KotzigExactRequest
open KotzigCoupling KotzigReservoir KotzigFinishingLaw KotzigAnchoredStarsFinite
open KotzigMatchingLayers KotzigInitialStarLawFinite KotzigAnchoredCompletionFinite

abbrev Space (n : ℕ) := KotzigComplementPools.Space
  (KotzigInitialStarLawFinite.Space n) (Host n) (Fin n) (Fin 3)

theorem assemble {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (forest : G.IsAcyclic) (U R₁ R₂ R₃ R₄ S : Finset A) (d l : ℕ) (l0 : 0 < l)
    (stars : KotzigStarStep.AddsStars G d R₁ R₂)
    (chain₃ : Restores G ∅ l R₂ R₃) (chain₅ : Restores G ∅ l R₄ S)
    {b n : ℕ} (paths : KotzigTreeSplitting.AddsPaths G b R₃ R₄) (hn : 0 < n)
    (large : 16 ≤ n) (card₂ : R₂.card ≤ 2*n+1) (card : S.card ≤ 2*n+1)
    (q ν p β p₃ p₅ v c : ℝ) (q0 : 0 < q) (q6 : 6*q ≤ 1)
    (ν0 : 0 < ν) (νq : ν ≤ q^2/65536) (p1 : p < 1) (β0 : 0 < β) (βp : β < p)
    (γsmall : 6*q ≤ β^2/1048576) (starLarge : 65536 ≤ β^2*n)
    (small : (R₁.card:ℝ) ≤ (q^2/65536)*n)
    (lo : ν*n/2 ≤ ((U ∩ R₁).card:ℝ)) (hi : ((U ∩ R₁).card:ℝ) ≤ ν*n)
    (starBudget : (R₂.card:ℝ)-R₁.card ≤ (1-p)*n)
    (p₃0 : 0 ≤ p₃) (p₅0 : 0 ≤ p₅) (p₃1 : p₃ ≤ 1) (p₅1 : p₅ ≤ 1) (v0 : 0 ≤ v) (c0 : 0 ≤ c)
    (budget₃ : (R₃.card:ℝ)-R₂.card ≤ p₃*n) (budget₅ : (S.card:ℝ)-R₄.card ≤ p₅*n)
    (allocV : p₃/2+p₅/2+v ≤ p-β) (allocC : p₃+p₅+c ≤ p-β)
    (cubic : 18 ≤ (KotzigMatchingScale.scale (q/l))^3*n)
    (k : ℕ) (pathCount : 7*b ≤ k) (pathBudget : (k:ℝ) ≤ q^5*n/128) :
    ∃ (θ : Space n → ℝ) (V : Space n → Host n → Bool) (C : Space n → Fin n → Bool)
      (W : Space n → Field n) (g : Space n → S ↪ Host n),
      (∀ w, 0 ≤ θ w) ∧ HasLaw θ V (fun _ => v) ∧ HasLaw θ C (fun _ => c) ∧
      HasLaw θ W (rates (q/2) (q/2)) ∧
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) ∧
      (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) ∧
      prob θ (fun w => ¬Anchored hn G S U (g w)
        (univ \ (bitSet (V w) ∪ verts (W w)))
        (univ \ (bitSet (C w) ∪ rainbowPool (W w))) (verts (W w)) ((q*ν/8)*n)) ≤
        (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
          (2*Real.exp (-(β^2/1048576)^2*n)+R₁.card*Real.exp (-(β/16)^2*d))+
          2*matchingError n l q+(2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64) := by
  classical
  obtain ⟨ρ,X,Y,P,W,f,nn,xl,yl,pl,wl,ws,pp,pv,pc,startFail⟩ := KotzigInitialStarLawFinite.start
    G forest R₁ R₂ U d stars q ν p β q0 q6 ν0 νq p1 β0 βp γsmall hn starLarge
    small lo hi starBudget card₂
  let vr : Fin 3 → ℝ := ![p₃/2,p₅/2,v]
  let cr : Fin 3 → ℝ := ![p₃,p₅,c]
  have vr0 (j) : 0 ≤ vr j := by fin_cases j <;> simp [vr] <;> positivity
  have cr0 (j) : 0 ≤ cr j := by fin_cases j <;> simp [cr] <;> positivity
  have vrb : ∑ j, vr j ≤ p-β := by simpa [vr,Fin.sum_univ_succ,add_assoc] using allocV
  have crb : ∑ j, cr j ≤ p-β := by simpa [cr,Fin.sum_univ_succ,add_assoc] using allocC
  have rate : 1-p+β=1-(p-β) := by ring
  obtain ⟨θ,DV,DC,pos,keep,dvl,dcl,vd,cd,vv,cc⟩ := KotzigComplementPools.split ρ nn X Y
    (p-β) (by linarith) (by rwa [← rate]) (by rwa [← rate]) vr cr vr0 cr0 vrb crb
  let o : Space n → KotzigInitialStarLawFinite.Space n := KotzigComplementPools.original
  let V₂ (w : Space n) := bitSet (X (o w)) \ (reserveV (fun j => P j (o w)) ∪ verts (W (o w)))
  let C₂ (w : Space n) := bitSet (Y (o w)) \ (reserveC (fun j => P j (o w)) ∪ rainbowPool (W (o w)))
  have wv (z) : verts (W z) ⊆ verts (P 0 z) := fun a ha => (in_v _ _).mp (ws z ((in_v _ _).mpr ha))
  have wc (z) : rainbowPool (W z) ⊆ rainbowPool (P 0 z) := fun a ha => (in_c _ _).mp (ws z ((in_c _ _).mpr ha))
  have ppv (z) : Pairwise (fun i j => Disjoint (verts (P i z)) (verts (P j z))) := by
    intro i j ne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp (pp z ne) ((in_v _ _).mpr ha) ((in_v _ _).mpr hb)
  have ppc (z) : Pairwise (fun i j => Disjoint (rainbowPool (P i z)) (rainbowPool (P j z))) := by
    intro i j ne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp (pp z ne) ((in_c _ _).mpr ha) ((in_c _ _).mpr hb)
  have av (w : Space n) := KotzigNearPoolAllocation.allocate (bitSet (X (o w))) (verts (W (o w)))
    (fun j => verts (P j (o w))) (fun j => bitSet (DV j w)) (fun j => pv j (o w))
    (ppv (o w)) (wv (o w)) (fun j => vd j w) (vv w)
  have ac (w : Space n) := KotzigNearPoolAllocation.allocate (bitSet (Y (o w))) (rainbowPool (W (o w)))
    (fun j => rainbowPool (P j (o w))) (fun j => bitSet (DC j w)) (fun j => pc j (o w))
    (ppc (o w)) (wc (o w)) (fun j => cd j w) (cc w)
  have pl' (j) : HasLaw θ (fun w => P j (o w)) (rates q q) := fun E => (keep _).trans (pl j E)
  have oldFail : prob θ (fun w => ¬Anchored hn G R₂ U (f (o w)) (V₂ w) (C₂ w)
      (verts (W (o w))) ((q*ν/8)*n)) ≤
      (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
        (2*Real.exp (-(β^2/1048576)^2*n)+R₁.card*Real.exp (-(β/16)^2*d)) := by
    exact (keep _).le.trans startFail
  obtain ⟨g,finishFail⟩ := KotzigAnchoredCompletionFinite.finish G U R₂ R₃ R₄ S l l0 chain₃ chain₅ paths hn
    large card q p₃ p₅ q0 (by linarith) p₃1 p₅1 budget₃ budget₅ cubic k pathCount pathBudget
    θ pos (fun w => f (o w)) V₂ (fun w => verts (W (o w))) C₂ (DV 0) (DV 1) (DC 0) (DC 1)
    (fun w => P 1 (o w)) (fun w => P 2 (o w)) (fun w => P 3 (o w))
    (by simpa [vr] using dvl 0) (by simpa [cr] using dcl 0)
    (by simpa [vr] using dvl 1) (by simpa [cr] using dcl 1) (pl' 1) (pl' 2) (pl' 3)
    (fun w => (vd 0 w).symm.mono_right (pv 1 (o w)))
    (fun w => (cd 0 w).symm.mono_right (pc 1 (o w)))
    (fun w => (vd 1 w).symm.mono_right (pv 3 (o w)))
    (fun w => (cd 1 w).symm.mono_right (pc 3 (o w)))
    (fun w => (av w).1) (fun w => (ac w).1)
    (fun w => (av w).2.1) (fun w => (ac w).2.1)
    (fun w => (av w).2.2.1) (fun w => (ac w).2.2.1) ((q*ν/8)*n) _ oldFail
  refine ⟨θ,DV 2,DC 2,fun w => W (o w),g,pos,
    by simpa [vr] using dvl 2,by simpa [cr] using dcl 2,
    fun E => (keep _).trans (wl E),
    fun w => (vd 2 w).symm.mono_right ((wv (o w)).trans (pv 0 (o w))),
    fun w => (cd 2 w).symm.mono_right ((wc (o w)).trans (pc 0 (o w))),?_⟩
  apply (prob_mono θ pos ?_).trans finishFail
  intro w no good
  apply no
  refine ⟨⟨good.1.1,?_,?_⟩,good.2⟩
  · intro a
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro bad
    rcases mem_union.mp bad with main|small
    · exact Finset.disjoint_left.mp (av w).2.2.2.2 (good.1.2.1 a) main
    · exact Finset.disjoint_left.mp (av w).2.2.2.1 (good.1.2.1 a) small
  · intro a b edge
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro bad
    rcases mem_union.mp bad with main|small
    · exact Finset.disjoint_left.mp (ac w).2.2.2.2 (good.1.2.2 a b edge) main
    · exact Finset.disjoint_left.mp (ac w).2.2.2.1 (good.1.2.2 a b edge) small

end KotzigNearEmbeddingFinite
