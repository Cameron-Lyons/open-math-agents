import research.KotzigNearTreeFinite

/-! # Near-embedding bounds independent of the selected initial core -/
namespace KotzigNearTreeUniform
open Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
open KotzigCyclicPrescribed KotzigExactRequest KotzigAnchoredStarsFinite KotzigAnchoredCompletionFinite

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
        (univ \ (bitSet (C w) ∪ rainbowPool (W w))) (verts (W w)) ((q/(16*(d:ℝ)^6))*n)) ≤
        (14*(n:ℝ)+4)*Real.exp (-q^2*n/(131072*(d:ℝ)^12))+
          (2*Real.exp (-(β^2/1048576)^2*n)+n*Real.exp (-(β/16)^2*d))+
          2*matchingError n (d^8) q+(2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64) := by
  obtain ⟨ν,νmin,ν0,νq,θ,V,C,W,g,pos,vl,cl,wl,vd,cd,bound⟩ :=
    KotzigNearTreeFinite.embed G forest K U tree uk n d kStar hn large dlarge ambient order marked
      P e η q β P0 e0 η0 η1 q0 q6 β0 βP βe βη half size core hierarchy margin smallGate starGate
      initialGate matchingGate pathGate
  have dpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have level : (q/(16*(d:ℝ)^6))*n ≤ (q*ν/8)*n := by
    have h := mul_le_mul_of_nonneg_left νmin (show 0 ≤ q*n by positivity)
    have eq : (q*n)*(1/(2*(d:ℝ)^6))/8 = (q/(16*(d:ℝ)^6))*n := by ring
    rw [← eq]
    nlinarith only [h]
  have tail : Real.exp (-q^2*ν^2*n/32768) ≤ Real.exp (-q^2*n/(131072*(d:ℝ)^12)) := by
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(2*(d:ℝ)^6)) νmin 2
    have h := mul_le_mul_of_nonneg_left sq (show 0 ≤ q^2*n by positivity)
    have eq : -q^2*(1/(2*(d:ℝ)^6))^2*n/32768 = -q^2*n/(131072*(d:ℝ)^12) := by
      field_simp
      <;> ring
    rw [← eq]
    apply Real.exp_le_exp.mpr
    nlinarith only [h]
  refine ⟨θ,V,C,W,g,pos,vl,cl,wl,vd,cd,?_⟩
  apply (prob_mono θ pos (fun w bad good => bad ⟨good.1,fun c => level.trans (good.2 c)⟩)).trans
    (bound.trans ?_)
  have h := mul_le_mul_of_nonneg_left tail (show 0 ≤ 14*(n:ℝ)+4 by positivity)
  linarith only [h]

end KotzigNearTreeUniform
