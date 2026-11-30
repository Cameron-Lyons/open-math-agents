import research.KotzigPrescribedSmallTree
import research.KotzigSmallTreeLawFinite
import research.KotzigStarCore

/-! # A finite small-tree law on prescribed pools, with selected embeddings -/
namespace KotzigPrescribedSmallTreeFinite
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigExactRequest KotzigSmallCore KotzigSmallTreeLaw KotzigPrescribedSmallTree KotzigStarCore

theorem prescribed (q ν : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (ν0 : 0 < ν) (νq : ν ≤ q^2/65536)
    {n : ℕ} (hn : 0 < n) : ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (T : SimpleGraph I), T.IsAcyclic → ∀ label : I → Bool,
      (Fintype.card I:ℝ) ≤ (q^2/65536)*n →
      ν*n/2 ≤ ((designated label).card:ℝ) → ((designated label).card:ℝ) ≤ ν*n →
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) → ∀ U : Ω → Field n,
      HasLaw ρ U (rates q q) →
      ∃ (θ : Ω × Space n → ℝ) (Z : Ω × Space n → Field n),
        (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E w.1) = prob ρ E) ∧
        HasLaw θ Z (rates (q/2) (q/2)) ∧ (∀ w, bitSet (Z w) ⊆ bitSet (U w.1)) ∧
        prob θ (fun w => ¬Success hn T label (U w.1) (Z w) ((q*ν/8)*n)) ≤ (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768) := by
  intro I _ _ T forest label small lo hi Ω _ ρ nn U law
  obtain ⟨σ,P,W,pos,_,pl,wl,sub,ok⟩ := KotzigSmallTreeLawFinite.start q ν q0 q1 ν0 νq hn T forest label small lo hi
  classical
  obtain ⟨θ,θ0,left,right,off⟩ := KotzigFiniteCoupling.glue ρ σ nn pos U P
    (fun a => (law (fun z => z=a)).trans (pl (fun z => z=a)).symm)
  let Z (w : Ω × Space n) : Field n := if U w.1=P w.2 then W w.2 else fun _ => false
  have agree (w : Ω × Space n) (live : θ w ≠ 0) : U w.1=P w.2 := by
    by_contra ne; exact live (off w ne)
  refine ⟨θ,Z,θ0,left,?_,?_,?_⟩
  · intro E
    exact (support_congr θ _ (fun w => E (W w.2)) (fun w live => by simp [Z,agree w live])).trans
      ((right _).trans (wl E))
  · intro w
    by_cases e : U w.1=P w.2
    · simpa [Z,e] using sub w.2
    · simp [Z,e,bitSet]
  · apply le_of_eq_of_le _ ok
    apply Eq.trans _ (right (fun z => ¬Success hn T label (P z) (W z) ((q*ν/8)*n)))
    apply support_congr
    intro w live
    simp only [Z,agree w live,if_true]

def Good {n : ℕ} (hn : 0 < n) {I : Type*} [Fintype I] [DecidableEq I]
    (T : SimpleGraph I) (label : I → Bool) (U W : Field n) (f : I ↪ Host n) (s : ℝ) : Prop :=
  Core hn f T.Adj (verts (minus U W)) (rainbowPool (minus U W)) ∧
    KotzigConditionalRepletion.Replete hn ((designated label).image f) (verts W) s

/-- Select an embedding on every outcome. A fallback is used only where
the asserted successful copy does not exist, with no extra probability loss. -/
theorem select {n : ℕ} (hn : 0 < n) {I : Type*} [Fintype I] [DecidableEq I]
    (T : SimpleGraph I) (label : I → Bool) (fallback : I ↪ Host n)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (U W : Ω → Field n) (s B : ℝ)
    (bound : prob ρ (fun w => ¬Success hn T label (U w) (W w) s) ≤ B) :
    ∃ f : Ω → I ↪ Host n, prob ρ (fun w => ¬Good hn T label (U w) (W w) (f w) s) ≤ B := by
  classical
  have choice (w : Ω) : ∃ f : I ↪ Host n, Success hn T label (U w) (W w) s →
      Good hn T label (U w) (W w) f s := by
    by_cases h : Success hn T label (U w) (W w) s
    · obtain ⟨X,⟨f,image,place,rain,pal⟩,rich⟩ := h.exists_copy
      refine ⟨f,fun _ => ⟨⟨rain,place,pal⟩,?_⟩⟩
      rwa [image]
    · exact ⟨fallback,fun yes => (h yes).elim⟩
  choose f valid using choice
  refine ⟨f,(prob_mono ρ nn ?_).trans bound⟩
  intro w no yes
  exact no (valid w yes)

/-- A usable random embedding together with its protected independent
leftovers, on an extension of the caller's original probability space. -/
theorem selected (q ν : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (ν0 : 0 < ν) (νq : ν ≤ q^2/65536)
    {n : ℕ} (hn : 0 < n) {I : Type*} [Fintype I] [DecidableEq I]
    (T : SimpleGraph I) (forest : T.IsAcyclic) (label : I → Bool)
    (small : (Fintype.card I:ℝ) ≤ (q^2/65536)*n)
    (lo : ν*n/2 ≤ ((designated label).card:ℝ)) (hi : ((designated label).card:ℝ) ≤ ν*n)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (U : Ω → Field n)
    (law : HasLaw ρ U (rates q q)) :
    ∃ (θ : Ω × Space n → ℝ) (Z : Ω × Space n → Field n) (f : Ω × Space n → I ↪ Host n),
      (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E w.1) = prob ρ E) ∧
      HasLaw θ Z (rates (q/2) (q/2)) ∧ (∀ w, bitSet (Z w) ⊆ bitSet (U w.1)) ∧
      prob θ (fun w => ¬Good hn T label (U w.1) (Z w) (f w) ((q*ν/8)*n)) ≤
        (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768) := by
  classical
  obtain ⟨θ,Z,pos,left,zlaw,sub,bound⟩ := prescribed q ν q0 q1 ν0 νq hn T forest label small lo hi ρ nn U law
  have factor : q^2/65536 ≤ 1 := by linarith [pow_le_one₀ q0.le q1 (n:=2)]
  have h := mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg n)
  have card : Fintype.card I ≤ Fintype.card (Host n) := by
    simp only [Host,Fintype.card_fin]
    exact_mod_cast (show (Fintype.card I:ℝ) ≤ 2*n+1 by linarith)
  obtain ⟨fallback⟩ := Function.Embedding.nonempty_of_card_le card
  obtain ⟨f,good⟩ := select hn T label fallback θ pos (fun w => U w.1) Z ((q*ν/8)*n) _ bound
  exact ⟨θ,Z,f,pos,left,zlaw,sub,good⟩

end KotzigPrescribedSmallTreeFinite
