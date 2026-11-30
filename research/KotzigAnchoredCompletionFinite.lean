import research.KotzigAnchoredCompletion
import research.KotzigShortPathRate

/-! # Finite probability bound for the last three near-embedding stages -/
namespace KotzigAnchoredCompletionFinite
open Finset SimpleGraph KotzigLeafPeeling KotzigCyclicPrescribed KotzigExactRequest
open KotzigCoupling KotzigReservoir KotzigFinishingLaw KotzigAnchoredStarsFinite
open KotzigMatchingLayers KotzigShortConnections

noncomputable def matchingError (n l : ℕ) (q : ℝ) : ℝ := (l:ℝ)*
  ((2*n+1:ℕ)*(4*Real.exp (((KotzigMatchingScale.scale (q/l))^3/54)/96-
    ((KotzigMatchingScale.scale (q/l))^3/54)^2*(2*n+1:ℕ)/576))+
      (2*(n:ℝ)+1)*(2*Real.exp (-((q/l)*(q/l)*n)/8)))

theorem finish {A : Type*} [DecidableEq A] (G : SimpleGraph A) (U R₂ R₃ R₄ S : Finset A)
    (l : ℕ) (l0 : 0 < l)
    (chain₃ : Restores G ∅ l R₂ R₃) (chain₅ : Restores G ∅ l R₄ S)
    {b n : ℕ} (step : KotzigTreeSplitting.AddsPaths G b R₃ R₄) (hn : 0 < n)
    (large : 16 ≤ n) (card : S.card ≤ 2*n+1)
    (q p₃ p₅ : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (p₃1 : p₃ ≤ 1) (p₅1 : p₅ ≤ 1)
    (budget₃ : (R₃.card:ℝ)-R₂.card ≤ p₃*n) (budget₅ : (S.card:ℝ)-R₄.card ≤ p₅*n)
    (cubic : 18 ≤ (KotzigMatchingScale.scale (q/l))^3*n)
    (k : ℕ) (paths : 7*b ≤ k) (pathBudget : (k:ℝ) ≤ q^5*n/128)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (f : Ω → R₂ ↪ Host n)
    (V₂ W : Ω → Finset (Host n)) (C₂ : Ω → Finset (Fin n))
    (V₃ V₅ : Ω → Host n → Bool) (C₃ C₅ : Ω → Fin n → Bool) (P₃ P₄ P₅ : Ω → Field n)
    (vl₃ : HasLaw ρ V₃ (fun _ => p₃/2)) (cl₃ : HasLaw ρ C₃ (fun _ => p₃))
    (vl₅ : HasLaw ρ V₅ (fun _ => p₅/2)) (cl₅ : HasLaw ρ C₅ (fun _ => p₅))
    (pl₃ : HasLaw ρ P₃ (rates q q)) (pl₄ : HasLaw ρ P₄ (rates q q)) (pl₅ : HasLaw ρ P₅ (rates q q))
    (vd₃ : ∀ w, Disjoint (bitSet (V₃ w)) (verts (P₃ w)))
    (cd₃ : ∀ w, Disjoint (bitSet (C₃ w)) (rainbowPool (P₃ w)))
    (vd₅ : ∀ w, Disjoint (bitSet (V₅ w)) (verts (P₅ w)))
    (cd₅ : ∀ w, Disjoint (bitSet (C₅ w)) (rainbowPool (P₅ w)))
    (freshV₃ : ∀ w, Disjoint (V₂ w) (bitSet (V₃ w) ∪ verts (P₃ w)))
    (freshC₃ : ∀ w, Disjoint (C₂ w) (bitSet (C₃ w) ∪ rainbowPool (P₃ w)))
    (freshV₄ : ∀ w, Disjoint (V₂ w ∪ (bitSet (V₃ w) ∪ verts (P₃ w))) (verts (P₄ w)))
    (freshC₄ : ∀ w, Disjoint (C₂ w ∪ (bitSet (C₃ w) ∪ rainbowPool (P₃ w))) (rainbowPool (P₄ w)))
    (freshV₅ : ∀ w, Disjoint ((V₂ w ∪ (bitSet (V₃ w) ∪ verts (P₃ w))) ∪ verts (P₄ w))
      (bitSet (V₅ w) ∪ verts (P₅ w)))
    (freshC₅ : ∀ w, Disjoint ((C₂ w ∪ (bitSet (C₃ w) ∪ rainbowPool (P₃ w))) ∪ rainbowPool (P₄ w))
      (bitSet (C₅ w) ∪ rainbowPool (P₅ w)))
    (s B : ℝ) (oldFail : prob ρ (fun w => ¬Anchored hn G R₂ U (f w) (V₂ w) (C₂ w) (W w) s) ≤ B) :
    ∃ g : Ω → S ↪ Host n,
      prob ρ (fun w => ¬Anchored hn G S U (g w)
        (((V₂ w ∪ (bitSet (V₃ w) ∪ verts (P₃ w))) ∪ verts (P₄ w)) ∪ (bitSet (V₅ w) ∪ verts (P₅ w)))
        (((C₂ w ∪ (bitSet (C₃ w) ∪ rainbowPool (P₃ w))) ∪ rainbowPool (P₄ w)) ∪
          (bitSet (C₅ w) ∪ rainbowPool (P₅ w))) (W w) s) ≤
        B+2*matchingError n l q+(2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64) := by
  classical
  obtain ⟨T₃,cap₃,first₃,last₃,steps₃,_,law₃⟩ := KotzigInducedLayerLawFinite.reservoirs
    l l0 q q0 q1 hn cubic G ∅ R₂ R₃ chain₃ p₃ p₃1 budget₃
  obtain ⟨T₅,cap₅,first₅,last₅,steps₅,_,law₅⟩ := KotzigInducedLayerLawFinite.reservoirs
    l l0 q q0 q1 hn cubic G ∅ R₄ S chain₅ p₅ p₅1 budget₅
  let Q₃ w := Ready hn (bitSet (V₃ w) ∪ verts (P₃ w)) (bitSet (C₃ w) ∪ rainbowPool (P₃ w)) cap₃
  let Q₅ w := Ready hn (bitSet (V₅ w) ∪ verts (P₅ w)) (bitSet (C₅ w) ∪ rainbowPool (P₅ w)) cap₅
  let Q₄ w := Robust hn (bitSet (P₄ w)) k
  let Old w := Anchored hn G R₂ U (f w) (V₂ w) (C₂ w) (W w) s
  have fail₃ : prob ρ (fun w => ¬Q₃ w) ≤ matchingError n l q :=
    law₃ ρ nn V₃ C₃ P₃ vl₃ cl₃ pl₃ vd₃ cd₃
  have fail₅ : prob ρ (fun w => ¬Q₅ w) ≤ matchingError n l q :=
    law₅ ρ nn V₅ C₅ P₅ vl₅ cl₅ pl₅ vd₅ cd₅
  have fail₄ : prob ρ (fun w => ¬Q₄ w) ≤ (2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64) := by
    rw [pl₄ (fun v => ¬Robust hn (bitSet v) k)]
    have eq : rates (K:=Fin n) (V:=Host n) q q=(fun _ => q) := by funext a; cases a <;> rfl
    rw [eq]
    exact KotzigShortPathRate.rate hn large q q0.le q1 k pathBudget
  let End (w : Ω) (g : S ↪ Host n) := Anchored hn G S U g
    (((V₂ w ∪ (bitSet (V₃ w) ∪ verts (P₃ w))) ∪ verts (P₄ w)) ∪ (bitSet (V₅ w) ∪ verts (P₅ w)))
    (((C₂ w ∪ (bitSet (C₃ w) ∪ rainbowPool (P₃ w))) ∪ rainbowPool (P₄ w)) ∪
      (bitSet (C₅ w) ∪ rainbowPool (P₅ w))) (W w) s
  obtain ⟨fallback⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Host n) by simpa [Host] using card)
  have chooseEnd (w : Ω) : ∃ g : S ↪ Host n, Old w ∧ Q₃ w ∧ Q₄ w ∧ Q₅ w → End w g := by
    by_cases good : Old w ∧ Q₃ w ∧ Q₄ w ∧ Q₅ w
    · obtain ⟨g,ok⟩ := KotzigAnchoredCompletion.finish G U R₂ R₃ R₄ S T₃ T₅ l
        first₃ last₃ first₅ last₅
        (fun i hi => ⟨(steps₃ ⟨i,hi⟩).1,(steps₃ ⟨i,hi⟩).2.1⟩)
        (fun i hi => ⟨(steps₅ ⟨i,hi⟩).1,(steps₅ ⟨i,hi⟩).2.1⟩)
        cap₃ cap₅ (fun i => (steps₃ i).2.2) (fun i => (steps₅ i).2.2) step hn (f w)
        (V₂ w) (bitSet (V₃ w) ∪ verts (P₃ w)) (bitSet (V₅ w) ∪ verts (P₅ w)) (W w)
        (C₂ w) (bitSet (C₃ w) ∪ rainbowPool (P₃ w)) (bitSet (C₅ w) ∪ rainbowPool (P₅ w)) s
        good.1 (P₄ w) k good.2.1 good.2.2.2 good.2.2.1 paths
        (freshV₃ w) (freshC₃ w) (freshV₄ w) (freshC₄ w) (freshV₅ w) (freshC₅ w)
      exact ⟨g,fun _ => ok⟩
    · exact ⟨fallback,fun yes => (good yes).elim⟩
  choose g valid using chooseEnd
  refine ⟨g,?_⟩
  have tails := KotzigSmallTreeReservoirs.three ρ nn (fun w => ¬Q₃ w) (fun w => ¬Q₄ w)
    (fun w => ¬Q₅ w) (fun w => ¬Q₃ w ∨ ¬Q₄ w ∨ ¬Q₅ w) (fun _ h => h)
  have all := KotzigSmallTreeStart.union ρ nn (fun w => ¬End w (g w)) (fun w => ¬Old w)
    (fun w => ¬Q₃ w ∨ ¬Q₄ w ∨ ¬Q₅ w) (by
      intro w no
      by_contra! yes
      exact no (valid w ⟨yes.1,yes.2.1,yes.2.2.1,yes.2.2.2⟩))
  linarith

end KotzigAnchoredCompletionFinite
