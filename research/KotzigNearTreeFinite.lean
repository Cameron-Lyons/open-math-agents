import research.KotzigInducedSplitting
import research.KotzigNearDensity

/-! # A finite near-embedding for an induced core of the original forest
The retained-core hypothesis is applied to the original ambient graph;
no stability assertion for pruning after leaf deletion is needed.
-/
namespace KotzigNearTreeFinite
open Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
open KotzigCyclicPrescribed KotzigExactRequest KotzigAnchoredStarsFinite KotzigAnchoredCompletionFinite

set_option maxHeartbeats 1600000 in
theorem embed {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (forest : G.IsAcyclic) (K U : Finset A) (tree : (G.induce (K : Set A)).IsTree) (uk : U ⊆ K)
    (n d kStar : ℕ) (hn : 0 < n) (large : 16 ≤ n) (dlarge : 16 ≤ d)
    (ambient : Fintype.card A ≤ n+1) (order : 4*d^2 ≤ K.card) (marked : K.card ≤ d^3*U.card)
    (P e η q β : ℝ) (P0 : 0 < P) (e0 : 0 ≤ e) (η0 : 0 ≤ η) (η1 : η ≤ 1)
    (q0 : 0 < q) (q6 : 6*q ≤ 1) (β0 : 0 < β) (βP : β < P/4) (βe : β ≤ e/2) (βη : β ≤ η*e)
    (half : (n:ℝ)/2 ≤ K.card) (size : (K.card:ℝ) ≤ (1-e)*n)
    (core : P*n ≤ (KotzigStarRemainder.retained G kStar).card)
    (hierarchy : (kStar:ℝ)+2 ≤ P*d/4) (margin : 2 ≤ P*n/4)
    (smallGate : 65536 ≤ (d:ℝ)*q^2) (starGate : 65536 ≤ β^2*n)
    (initialGate : 6*q ≤ β^2/1048576)
    (matchingGate : 18 ≤ (KotzigMatchingScale.scale (q/(d^8:ℕ)))^3*n)
    (pathGate : 896 ≤ (d:ℝ)*q^5) :
    ∃ ν : ℝ, 1/(2*(d:ℝ)^6) ≤ ν ∧ 0 < ν ∧ ν ≤ q^2/65536 ∧
    ∃ (θ : KotzigNearEmbeddingFinite.Space n → ℝ)
      (V : KotzigNearEmbeddingFinite.Space n → Host n → Bool)
      (C : KotzigNearEmbeddingFinite.Space n → Fin n → Bool)
      (W : KotzigNearEmbeddingFinite.Space n → Field n)
      (g : KotzigNearEmbeddingFinite.Space n → K ↪ Host n),
      (∀ w, 0 ≤ θ w) ∧ HasLaw θ V (fun _ => P/24) ∧ HasLaw θ C (fun _ => (1-η)*e) ∧
      HasLaw θ W (rates (q/2) (q/2)) ∧
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) ∧
      (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) ∧
      prob θ (fun w => ¬Anchored hn G K U (g w)
        (univ \ (bitSet (V w) ∪ verts (W w)))
        (univ \ (bitSet (C w) ∪ rainbowPool (W w))) (verts (W w)) ((q*ν/8)*n)) ≤
        (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
          (2*Real.exp (-(β^2/1048576)^2*n)+n*Real.exp (-(β/16)^2*d))+
          2*matchingError n (d^8) q+(2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64) := by
  classical
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have dpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have Nn : (K.card:ℝ) ≤ n := by nlinarith only [size,mul_nonneg e0 npos.le]
  obtain ⟨R₁,R₂,R₃,R₄,b,s₁,s₂,s₃,s₄,small,marks,stars,chain₃,pathCount,paths,chain₅⟩ :=
    KotzigInducedSplitting.split G K U tree uk d dlarge order marked
  have r₁k := s₁.trans (s₂.trans (s₃.trans s₄))
  have r₂k := s₂.trans (s₃.trans s₄)
  have r₁N : (R₁.card:ℝ) ≤ K.card := by exact_mod_cast card_le_card r₁k
  have r₁n : (R₁.card:ℝ) ≤ n := r₁N.trans Nn
  have h₁ : (R₁.card:ℝ) ≤ R₂.card := by exact_mod_cast card_le_card s₁
  have h₂ : (R₂.card:ℝ) ≤ R₃.card := by exact_mod_cast card_le_card s₂
  have h₃ : (R₃.card:ℝ) ≤ R₄.card := by exact_mod_cast card_le_card s₃
  have h₄ : (R₄.card:ℝ) ≤ K.card := by exact_mod_cast card_le_card s₄
  have smallR : (d:ℝ)*R₁.card ≤ K.card := by exact_mod_cast small
  have marksR : (K.card:ℝ) ≤ (d:ℝ)^6*(U ∩ R₁).card := by exact_mod_cast marks
  have markpos : 0 < (U ∩ R₁).card := by
    by_contra h
    have eq : (U ∩ R₁).card=0 := by omega
    simp only [eq,Nat.cast_zero,mul_zero] at marksR
    linarith only [marksR,half,npos]
  have r₂pos : (0:ℝ) < R₂.card := by
    have sub := (card_le_card (inter_subset_right (s₁:=U) (s₂:=R₁))).trans (card_le_card s₁)
    exact_mod_cast (show 0 < R₂.card by omega)
  have retain := KotzigStarRemainder.retained_bound G forest R₁ R₂ d kStar stars
  have retainR : ((KotzigStarRemainder.retained G kStar).card:ℝ) ≤
      2*((Fintype.card A:ℝ)-R₂.card)+((kStar:ℝ)+2)*R₁.card := by
    have h := Nat.cast_le (α:=ℝ).mpr retain
    push_cast [Nat.cast_sub (card_le_univ R₂)] at h
    exact h
  have ambientR : (Fintype.card A:ℝ) ≤ n+1 := by exact_mod_cast ambient
  have raw : P*n ≤ 2*((n:ℝ)+1-R₂.card)+((kStar:ℝ)+2)*R₁.card := by
    linarith only [core,retainR,ambientR]
  let p : ℝ := 1-R₂.card/n
  let p₃ : ℝ := ((R₃.card:ℝ)-R₂.card)/n
  let p₅ : ℝ := ((K.card:ℝ)-R₄.card)/n
  obtain ⟨βp,p1,_,p₃0,p₃1,p₅0,p₅1,allocV,allocC⟩ := KotzigNearDensity.budgets
    n K.card R₁.card R₂.card R₃.card R₄.card d kStar P e η β npos P0 e0 η0 η1 β0 βP βe βη
    (Nat.cast_nonneg _) r₂pos h₁ h₂ h₃ h₄ size (smallR.trans Nn) hierarchy margin raw
  have coreSmall : (R₁.card:ℝ) ≤ (q^2/65536)*n := by
    have x := mul_le_mul_of_nonneg_right smallGate (Nat.cast_nonneg (α:=ℝ) R₁.card)
    have y := mul_le_mul_of_nonneg_left (smallR.trans Nn) (sq_nonneg q)
    nlinarith only [x,y]
  let ν : ℝ := (U ∩ R₁).card/n
  have νeq : ν*n=(U ∩ R₁).card := div_mul_cancel₀ _ npos.ne'
  have ν0 : 0 < ν := div_pos (by exact_mod_cast markpos) npos
  have νq : ν ≤ q^2/65536 := by
    apply (div_le_iff₀ npos).mpr
    have sub : ((U ∩ R₁).card:ℝ) ≤ R₁.card := by exact_mod_cast card_le_card (inter_subset_right (s₁:=U) (s₂:=R₁))
    exact sub.trans coreSmall
  have νmin : 1/(2*(d:ℝ)^6) ≤ ν := by
    apply (div_le_div_iff₀ (by positivity) npos).mpr
    nlinarith only [marksR,half]
  have card₂ : R₂.card ≤ 2*n+1 := by
    have hN : (R₂.card:ℝ) ≤ K.card := by exact_mod_cast card_le_card r₂k
    have h : (R₂.card:ℝ) ≤ n := hN.trans Nn
    have h' : R₂.card ≤ n := by exact_mod_cast h
    omega
  have card : K.card ≤ 2*n+1 := by
    have h : K.card ≤ n := by exact_mod_cast Nn
    omega
  have budgetStar : (R₂.card:ℝ)-R₁.card ≤ (1-p)*n := by
    have eq : (1-p)*n=(R₂.card:ℝ) := by
      dsimp [p]
      rw [sub_sub_cancel,div_mul_cancel₀ _ npos.ne']
    rw [eq]; exact sub_le_self _ (Nat.cast_nonneg _)
  have budget₃ : (R₃.card:ℝ)-R₂.card ≤ p₃*n := by dsimp [p₃]; rw [div_mul_cancel₀ _ npos.ne']
  have budget₅ : (K.card:ℝ)-R₄.card ≤ p₅*n := by dsimp [p₅]; rw [div_mul_cancel₀ _ npos.ne']
  have pathBudget : ((7*b:ℕ):ℝ) ≤ q^5*n/128 := by
    have countN : (d:ℝ)*b ≤ K.card := by exact_mod_cast pathCount
    have count : (d:ℝ)*b ≤ n := countN.trans Nn
    have x := mul_le_mul_of_nonneg_right pathGate (Nat.cast_nonneg (α:=ℝ) b)
    have y := mul_le_mul_of_nonneg_left count (pow_nonneg q0.le 5)
    push_cast
    nlinarith only [x,y]
  obtain ⟨θ,V,C,W,g,pos,vl,cl,wl,vd,cd,bound⟩ := KotzigNearEmbeddingFinite.assemble
    G forest U R₁ R₂ R₃ R₄ K d (d^8) (by positivity) stars chain₃ chain₅ paths hn large card₂ card
    q ν p β p₃ p₅ (P/24) ((1-η)*e) q0 q6 ν0 νq p1 β0 βp initialGate starGate coreSmall
    (by rw [νeq]; linarith only [Nat.cast_nonneg (α:=ℝ) (U ∩ R₁).card])
    (by rw [νeq]) budgetStar p₃0 p₅0 p₃1 p₅1
    (by positivity) (mul_nonneg (sub_nonneg.mpr η1) e0) budget₃ budget₅ allocV allocC matchingGate
    (7*b) le_rfl pathBudget
  refine ⟨ν,νmin,ν0,νq,θ,V,C,W,g,pos,vl,cl,wl,vd,cd,bound.trans ?_⟩
  have h := mul_le_mul_of_nonneg_right r₁n (Real.exp_pos (-(β/16)^2*d)).le
  linarith only [h]

end KotzigNearTreeFinite
