import research.KotzigInducedLayers
import research.KotzigMatchingLayersFinite

/-! # Random reservoirs for the exact induced matching schedule
This specializes the simultaneous matching law to integer layer sizes
whose sum is exactly the number of vertices added by a Restores chain.
Both the layer count and reserve density may vary with host size. -/
namespace KotzigInducedLayerLawFinite
open Finset Filter SimpleGraph KotzigLeafPeeling KotzigMatchingLayers
open KotzigCyclicPrescribed KotzigReservoir KotzigCoupling KotzigExactRequest KotzigFinishingLaw

theorem reservoirs (l : ℕ) (l0 : 0 < l) (q : ℝ) (q0 : 0 < q) (q1 : q ≤ 1)
    {n : ℕ} (hn : 0 < n) (cubic : 18 ≤ (KotzigMatchingScale.scale (q/l))^3*n) :
      ∀ {A : Type*} [DecidableEq A] (G : SimpleGraph A) (K R S : Finset A),
      Restores G K l R S → ∀ p : ℝ, p ≤ 1 → (S.card:ℝ)-R.card ≤ p*n →
      ∃ T : ℕ → Finset A, ∃ cap : Fin l → ℕ,
        T 0=R ∧ T l=S ∧
        (∀ i : Fin l, T i.val ⊆ T (i.val+1) ∧
          Batch G (T (i.val+1)) (T (i.val+1) \ T i.val) ∧
          cap i = (T (i.val+1) \ T i.val).card) ∧
        (∑ i, cap i) + R.card = S.card ∧
        ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
        ∀ (V : Ω → Host n → Bool) (C : Ω → Fin n → Bool) (W : Ω → Field n),
          HasLaw ρ V (fun _ => p/2) → HasLaw ρ C (fun _ => p) → HasLaw ρ W (rates q q) →
          (∀ w, Disjoint (bitSet (V w)) (verts (W w))) →
          (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) →
          prob ρ (fun w => ¬Ready hn (bitSet (V w) ∪ verts (W w))
            (bitSet (C w) ∪ rainbowPool (W w)) cap) ≤ (l:ℝ)*
            ((2*n+1:ℕ)*(4*Real.exp (((KotzigMatchingScale.scale (q/l))^3/54)/96-
              ((KotzigMatchingScale.scale (q/l))^3/54)^2*(2*n+1:ℕ)/576))+
                (2*(n:ℝ)+1)*(2*Real.exp (-((q/l)*(q/l)*n)/8))) := by
  intro A _ G K R S chain p p1 budget
  obtain ⟨T,cap,first,last,steps,total⟩ := KotzigMatchingSchedule.schedule G chain
  refine ⟨T,cap,first,last,steps,total,?_⟩
  intro Ω _ ρ nn V C W vl cl wl vd cd
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  let s (i : Fin l) : ℝ := cap i/n
  have s0 (i) : 0 ≤ s i := div_nonneg (Nat.cast_nonneg _) npos.le
  have count : (∑ i, (cap i:ℝ)) + R.card = S.card := by exact_mod_cast total
  have sum : ∑ i, s i ≤ p := by
    simp only [s,← sum_div]
    apply (div_le_iff₀ npos).mpr
    linarith
  have floors : (fun i => ⌊s i*n⌋₊) = cap := by
    funext i
    simp [s,div_mul_cancel₀ _ npos.ne']
  simpa only [floors] using KotzigMatchingLayersFinite.polynomial l l0 q q0 q1 hn cubic p s p1 s0 sum ρ nn V C W vl cl wl vd cd

end KotzigInducedLayerLawFinite
