import research.KotzigAnchoredStarsFinite

/-! # Composing the small-forest start and large-star extension
The initial core pool may be one piece of a larger family. Other reserved
pieces and the newly constructed independent leftovers stay unused.
-/
namespace KotzigSmallStarStartFinite
open Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
open KotzigCyclicPrescribed KotzigExactRequest KotzigStarCore KotzigSmallCore
open KotzigPrescribedSmallTreeFinite KotzigAnchoredStarsFinite

abbrev Space (Ω : Type*) (n : ℕ) := KotzigLargeStarExtension.Space (Ω × KotzigSmallTreeLaw.Space n) n
def original {Ω : Type*} {n : ℕ} (w : Space Ω n) := (KotzigLargeStarExtension.original w).1

open Classical in
theorem marked_card {A : Type*} [DecidableEq A] (U R : Finset A) :
    (univ.filter (fun a : R => a.val ∈ U)).card=(U ∩ R).card := by
  apply card_bij (fun a _ => a.val)
  · intro a ha; exact mem_inter.mpr ⟨(mem_filter.mp ha).2,a.property⟩
  · intro a _ b _ eq; exact Subtype.ext eq
  · intro a ha
    exact ⟨⟨a,(mem_inter.mp ha).2⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp ha).1⟩,rfl⟩

theorem start {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (forest : G.IsAcyclic) (R S U : Finset A) (d : ℕ) (step : KotzigStarStep.AddsStars G d R S)
    (q ν p β γ : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (ν0 : 0 < ν) (νq : ν ≤ q^2/65536)
    (p1 : p < 1) (β0 : 0 < β) (βp : β < p) (γ0 : 0 ≤ γ) (γsmall : γ ≤ β^2/1048576)
    {n : ℕ} (hn : 0 < n) (large : 65536 ≤ β^2*n)
    (small : (R.card:ℝ) ≤ (q^2/65536)*n)
    (lo : ν*n/2 ≤ ((U ∩ R).card:ℝ)) (hi : ((U ∩ R).card:ℝ) ≤ ν*n)
    (budget : (S.card:ℝ)-R.card ≤ (1-p)*n) (card : S.card ≤ 2*n+1)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (P : Ω → Field n) (pl : HasLaw ρ P (rates q q))
    (X : Ω → Host n → Bool) (Y : Ω → Fin n → Bool)
    (xl : HasLaw ρ X (fun _ => γ)) (yl : HasLaw ρ Y (fun _ => γ))
    (pv : ∀ w, verts (P w) ⊆ bitSet (X w)) (pc : ∀ w, rainbowPool (P w) ⊆ bitSet (Y w))
    (ZV : Ω → Finset (Host n)) (ZC : Ω → Finset (Fin n))
    (zv : ∀ w, ZV w ⊆ bitSet (X w)) (zc : ∀ w, ZC w ⊆ bitSet (Y w))
    (dv : ∀ w, Disjoint (verts (P w)) (ZV w))
    (dc : ∀ w, Disjoint (rainbowPool (P w)) (ZC w)) :
    ∃ (θ : Space Ω n → ℝ) (V : Space Ω n → Host n → Bool)
      (C : Space Ω n → Fin n → Bool) (W : Space Ω n → Field n) (g : Space Ω n → S ↪ Host n),
      (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E (original w))=prob ρ E) ∧
      HasLaw θ V (fun _ => 1-p+β) ∧ HasLaw θ C (fun _ => 1-p+β) ∧
      HasLaw θ W (rates (q/2) (q/2)) ∧ (∀ w, bitSet (W w) ⊆ bitSet (P (original w))) ∧
      (∀ w, bitSet (X (original w)) ⊆ bitSet (V w)) ∧
      (∀ w, bitSet (Y (original w)) ⊆ bitSet (C w)) ∧
      prob θ (fun w => ¬Anchored hn G S U (g w)
        (bitSet (V w) \ (ZV (original w) ∪ verts (W w)))
        (bitSet (C w) \ (ZC (original w) ∪ rainbowPool (W w))) (verts (W w)) ((q*ν/8)*n)) ≤
        (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
          (2*Real.exp (-(β^2/1048576)^2*n)+R.card*Real.exp (-(β/16)^2*d)) := by
  classical
  let label (a : R) := decide (a.val ∈ U)
  have count : (designated label).card=(U ∩ R).card := by
    simpa [designated,label] using marked_card U R
  obtain ⟨τ,W,f,pos,left,wl,sub,fail⟩ := KotzigPrescribedSmallTreeFinite.selected
    q ν q0 q1 ν0 νq hn (G.induce (R : Set A)) (forest.induce _) label
    (by simpa using small) (by rwa [count]) (by rwa [count]) ρ nn P pl
  let XV (w : Ω × KotzigSmallTreeLaw.Space n) := X w.1
  let YC (w : Ω × KotzigSmallTreeLaw.Space n) := Y w.1
  let RV (w : Ω × KotzigSmallTreeLaw.Space n) := ZV w.1 ∪ verts (W w)
  let RC (w : Ω × KotzigSmallTreeLaw.Space n) := ZC w.1 ∪ rainbowPool (W w)
  have vx : HasLaw τ XV (fun _ => γ) := fun E => (left _).trans (xl E)
  have cy : HasLaw τ YC (fun _ => γ) := fun E => (left _).trans (yl E)
  have wv (w) : verts (W w) ⊆ verts (P w.1) := by
    intro a ha
    have h := sub w (show Sum.inr a ∈ bitSet (W w) by simpa [bitSet,verts] using ha)
    simpa [bitSet,verts] using h
  have wc (w) : rainbowPool (W w) ⊆ rainbowPool (P w.1) := by
    intro a ha
    have h := sub w (show Sum.inl a ∈ bitSet (W w) by simpa [bitSet,rainbowPool] using ha)
    simpa [bitSet,rainbowPool] using h
  have rv (w) : RV w ⊆ bitSet (XV w) := union_subset (zv w.1) ((wv w).trans (pv w.1))
  have rc (w) : RC w ⊆ bitSet (YC w) := union_subset (zc w.1) ((wc w).trans (pc w.1))
  have old : prob τ (fun w => ¬Anchored hn G R U (f w)
      (bitSet (XV w) \ RV w) (bitSet (YC w) \ RC w) (verts (W w)) ((q*ν/8)*n)) ≤
      (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768) := by
    apply (prob_mono τ pos ?_).trans fail
    intro w no good
    apply no
    refine ⟨⟨good.1.1,?_,?_⟩,?_⟩
    · intro a
      have h := good.1.2.1 a
      have loc : f w a ∈ verts (P w.1) ∧ f w a ∉ verts (W w) := by
        simpa [verts,bitSet,KotzigSmallTreeLaw.minus] using h
      exact mem_sdiff.mpr ⟨pv _ loc.1,fun bad => (mem_union.mp bad).elim
        (fun h => disjoint_left.mp (dv _) loc.1 h) loc.2⟩
    · intro a b e
      have h := good.1.2.2 a b e
      have loc : KotzigRandomSwitcher.nd n hn (f w a) (f w b) ∈ rainbowPool (P w.1) ∧
          KotzigRandomSwitcher.nd n hn (f w a) (f w b) ∉ rainbowPool (W w) := by
        simpa [rainbowPool,KotzigSmallTreeLaw.minus] using h
      exact mem_sdiff.mpr ⟨pc _ loc.1,fun bad => (mem_union.mp bad).elim
        (fun h => disjoint_left.mp (dc _) loc.1 h) loc.2⟩
    · simpa [anchors,designated,label] using good.2
  obtain ⟨θ,V,C,g,pos',keep,vl,cl,vsub,csub,bound⟩ := KotzigAnchoredStarsFinite.extension
    G R S U d step p β p1 β0 βp hn large budget card τ pos f XV YC γ γ0 γsmall vx cy
    RV (fun w => verts (W w)) RC rv rc ((q*ν/8)*n) _ old
  refine ⟨θ,V,C,fun w => W (KotzigLargeStarExtension.original w),g,pos',
    fun E => (keep _).trans (left E),vl,cl,fun E => (keep _).trans (wl E),
    fun w => sub _,vsub,csub,?_⟩
  apply (prob_mono θ pos' ?_).trans bound
  intro w no good
  exact no good.2

end KotzigSmallStarStartFinite
