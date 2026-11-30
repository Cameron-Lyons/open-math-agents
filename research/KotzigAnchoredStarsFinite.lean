import research.KotzigInducedStars
import research.KotzigPrescribedSmallTreeFinite

/-! # A selected star extension preserving repletion and reserved pools -/
namespace KotzigAnchoredStarsFinite
open Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
open KotzigCyclicPrescribed KotzigStarCore KotzigConditionalRepletion KotzigRandomSwitcher
open KotzigInducedStars KotzigLargeStarExtension

noncomputable def anchors {A : Type*} [DecidableEq A] {n : ℕ} (U R : Finset A)
    (f : R ↪ Host n) := (univ.filter (fun a : R => a.val ∈ U)).image f

def Anchored {A : Type*} [DecidableEq A] {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph A) (R U : Finset A) (f : R ↪ Host n)
    (V : Finset (Host n)) (C : Finset (Fin n)) (W : Finset (Host n)) (s : ℝ) : Prop :=
  Core hn f (fun a b => G.Adj a.val b.val) V C ∧ Replete hn (anchors U R f) W s

theorem replete_fixed {A : Type*} [DecidableEq A] {n : ℕ} (hn : 0 < n)
    (U R S : Finset A) (rs : R ⊆ S) (f : R ↪ Host n) (g : S ↪ Host n)
    (fix : ∀ a : R, ∀ ha : a.val ∈ S, g ⟨a.val,ha⟩=f a)
    (W : Finset (Host n)) (s : ℝ) (rich : Replete hn (anchors U R f) W s) :
    Replete hn (anchors U S g) W s := by
  classical
  have sub : anchors U R f ⊆ anchors U S g := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨a.val,rs a.property⟩,by simpa using ha,fix a _⟩
  intro c
  apply (rich c).trans
  exact_mod_cast card_le_card (show edges (nd n hn) (anchors U R f) W c ⊆
      edges (nd n hn) (anchors U S g) W c from by
    intro e he
    obtain ⟨pair,col⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp pair).1,(mem_product.mp pair).2⟩,col⟩)

theorem extension {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (R S U : Finset A) (d : ℕ) (step : KotzigStarStep.AddsStars G d R S)
    (p β : ℝ) (p1 : p < 1) (β0 : 0 < β) (βp : β < p)
    {n : ℕ} (hn : 0 < n) (large : 65536 ≤ β^2*n)
    (budget : (S.card:ℝ)-R.card ≤ (1-p)*n) (card : S.card ≤ 2*n+1)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (f : Ω → R ↪ Host n)
    (X : Ω → Host n → Bool) (Y : Ω → Fin n → Bool) (γ : ℝ)
    (γ0 : 0 ≤ γ) (γsmall : γ ≤ β^2/1048576)
    (xl : HasLaw ρ X (fun _ => γ)) (yl : HasLaw ρ Y (fun _ => γ))
    (ZV W : Ω → Finset (Host n)) (ZC : Ω → Finset (Fin n))
    (zv : ∀ w, ZV w ⊆ bitSet (X w)) (zc : ∀ w, ZC w ⊆ bitSet (Y w))
    (s B : ℝ) (oldFail : prob ρ (fun w => ¬Anchored hn G R U (f w)
      (bitSet (X w) \ ZV w) (bitSet (Y w) \ ZC w) (W w) s) ≤ B) :
    ∃ (θ : Space Ω n → ℝ) (V : Space Ω n → Host n → Bool)
      (C : Space Ω n → Fin n → Bool) (g : Space Ω n → S ↪ Host n),
      (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E (original w))=prob ρ E) ∧
      HasLaw θ V (fun _ => 1-p+β) ∧ HasLaw θ C (fun _ => 1-p+β) ∧
      (∀ w, bitSet (X (original w)) ⊆ bitSet (V w)) ∧
      (∀ w, bitSet (Y (original w)) ⊆ bitSet (C w)) ∧
      prob θ (fun w => ¬((∀ a : R, ∀ ha : a.val ∈ S, g w ⟨a.val,ha⟩=f (original w) a) ∧
        Anchored hn G S U (g w) (bitSet (V w) \ ZV (original w))
          (bitSet (C w) \ ZC (original w)) (W (original w)) s)) ≤
        B+(2*Real.exp (-(β^2/1048576)^2*n)+R.card*Real.exp (-(β/16)^2*d)) := by
  classical
  have rs : R ⊆ S := by obtain ⟨Q,_,rfl,_⟩ := step; exact sdiff_subset
  obtain ⟨fallback⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Host n) by simpa [Host] using card)
  obtain ⟨θ,V,C,pos,keep,vl,cl,vsub,csub,bound⟩ := KotzigInducedStars.extension
    G R S d step p β p1 β0 βp hn large budget ρ nn f X Y γ γ0 γsmall xl yl
  let Old (w : Ω) := Anchored hn G R U (f w) (bitSet (X w) \ ZV w)
    (bitSet (Y w) \ ZC w) (W w) s
  let Ext (w : Space Ω n) := Extension G R S hn (f (original w))
    (bitSet (V w)) (bitSet (C w)) (bitSet (X (original w))) (bitSet (Y (original w)))
  have choice (w : Space Ω n) : ∃ h : S ↪ Host n, Old (original w) ∧ Ext w →
      (∀ a : R, ∀ ha : a.val ∈ S, h ⟨a.val,ha⟩=f (original w) a) ∧
      Anchored hn G S U h (bitSet (V w) \ ZV (original w))
        (bitSet (C w) \ ZC (original w)) (W (original w)) s := by
    by_cases good : Old (original w) ∧ Ext w
    · obtain ⟨h,fix,core⟩ := preserve_pools G R S hn (f (original w))
        (bitSet (V w)) (bitSet (X (original w))) (ZV (original w))
        (bitSet (C w)) (bitSet (Y (original w))) (ZC (original w))
        (zv _) (zc _) good.1.1 good.2
      exact ⟨h,fun _ => ⟨fix,core,replete_fixed hn U R S rs _ h fix _ s good.1.2⟩⟩
    · exact ⟨fallback,fun yes => (good yes).elim⟩
  choose g good using choice
  refine ⟨θ,V,C,g,pos,keep,vl,cl,vsub,csub,?_⟩
  have union := KotzigSmallTreeStart.union θ pos
    (fun w => ¬((∀ a : R, ∀ ha : a.val ∈ S, g w ⟨a.val,ha⟩=f (original w) a) ∧
      Anchored hn G S U (g w) (bitSet (V w) \ ZV (original w))
        (bitSet (C w) \ ZC (original w)) (W (original w)) s))
    (fun w => ¬Old (original w))
    (fun w => Core hn (f (original w)) (fun a b => G.Adj a.val b.val)
      (bitSet (X (original w))) (bitSet (Y (original w))) ∧ ¬Ext w) (by
      intro w no
      by_cases old : Old (original w)
      · refine Or.inr ⟨⟨old.1.1,fun a => (mem_sdiff.mp (old.1.2.1 a)).1,
          fun a b e => (mem_sdiff.mp (old.1.2.2 a b e)).1⟩,?_⟩
        exact fun ext => no (good w ⟨old,ext⟩)
      · exact Or.inl old)
  rw [keep (fun w => ¬Old w)] at union
  exact union.trans (add_le_add oldFail bound)

end KotzigAnchoredStarsFinite
