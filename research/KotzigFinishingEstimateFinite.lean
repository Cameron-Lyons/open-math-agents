import research.KotzigMiddleReservoirFinite
import research.KotzigFinishingLaw

/-! # Finite surplus-matching failure for partitioned reservoirs -/
namespace KotzigFinishingEstimateFinite
open Finset KotzigReservoir KotzigCoupling KotzigRandomSwitcher KotzigCyclicPrescribed KotzigFinishingLaw
open KotzigNibblePolynomialMargin

noncomputable def error (n : ℕ) (p η μ β t ζ : ℝ) (a : ℕ) : ℝ :=
  (2*(n:ℝ)+1)*(4*Real.exp ((ζ^3/54)/96-(ζ^3/54)^2*(2*n+1)/576))+
  (64*(2*(n:ℝ)+1)^3)^2/((⌊β*n⌋₊:ℝ)*(p/2)^2*a)^4+
  (2*(n:ℝ)+1)*(2*Real.exp (-(η*μ*n)/8))+2*Real.exp (-t^2*n)

theorem finishing {n : ℕ} (hn : 0 < n) (p r η μ β t ζ : ℝ)
    (p0 : 0 < p) (p1 : p ≤ 1) (r0 : 0 < r) (r1 : r < 1)
    (η0 : 0 ≤ η) (η1 : η ≤ 1) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1)
    (β0 : 0 < β) (β1 : β ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/8) (ζγ : ζ ≤ tolerance (r^2/5) (β/20)/20)
    (ζβ : ζ ≤ β/10) (ζr : ζ ≤ (1-r)/2)
    (rounding : 2 ≤ β*n) (room : 10 ≤ ζ*n) (cubic : 18 ≤ ζ^3*n)
    (large : 72*(6:ℝ)^4 ≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (w₁ w₂ : Ω → Host n → Bool) (d : Ω → Fin n → Bool) (w₀ : Ω → Fin n ⊕ Host n → Bool)
    (law₁ : HasLaw ρ w₁ (fun _ => p)) (law₂ : HasLaw ρ w₂ (fun _ => r/2))
    (lawD : HasLaw ρ d (fun _ => r)) (law₀ : HasLaw ρ w₀ (rates η μ))
    (dt : ∀ w, Disjoint (bitSet (w₁ w)) (bitSet (w₂ w)))
    (dt₀ : ∀ w, Disjoint (bitSet (w₁ w) ∪ bitSet (w₂ w)) (bitSet (fun u => w₀ w (.inr u))))
    (dc : ∀ w, Disjoint (bitSet (d w)) (rainbowPool (w₀ w)))
    (a cap slack : ℕ) (a0 : 0 < a) (aU : a ≤ ⌊r*n⌋₊+1)
    (size : 32*(cap:ℝ) ≤ p*a) (deg : 3*(⌊β*n⌋₊:ℝ) ≤ η*μ*n)
    (budget : (r+η+4*t)*n+(⌊β*n⌋₊:ℝ) ≤ (⌊r*n⌋₊:ℝ)+slack) :
    prob ρ (fun w => ¬completes hn
      (bitSet (w₁ w) ∪ bitSet (w₂ w) ∪ bitSet (fun u => w₀ w (.inr u)))
      (bitSet (d w) ∪ rainbowPool (w₀ w)) ⌊r*n⌋₊ cap ⌊β*n⌋₊ slack) ≤ error n p η μ β t ζ a := by
  classical
  have palette : Cylinders univ ρ (fun w => bitSet (d w)) r := by
    intro s
    have eq := lawD (fun z => s ⊆ bitSet z)
    have right : mass (fun _ => r) (fun z : Fin n → Bool => s ⊆ bitSet z) = r^s.card := by
      apply Eq.trans _ (bit_cylinders (A:=Fin n) r s)
      unfold mass
      apply sum_congr rfl
      intro z _
      by_cases e : s ⊆ bitSet z <;> simp [e,weight,bitMass]
    apply Eq.trans _ (eq.trans right)
    unfold prob
    apply sum_congr rfl
    intro w _
    by_cases e : s ⊆ bitSet (d w) <;> simp [e]
  have b0 : 0 < ⌊β*n⌋₊ := Nat.floor_pos.mpr (by linarith only [rounding])
  have bound := cyclic_finishing_bound hn ρ nn w₁ w₀ (fun w => bitSet (w₂ w)) (fun w => bitSet (d w))
    p r η μ t p0 p1 r0.le r1.le η0 μ0 η1 μ1 t0 t1 law₁ law₀ palette
    ⌊r*n⌋₊ cap a ⌊β*n⌋₊ slack a0 b0 aU size deg budget dt dt₀ dc
  have middle := KotzigMiddleReservoirFinite.failure r β ζ r0 r1 β0 β1 ζ0 ζ1 ζγ ζβ ζr
    hn room cubic large ρ nn w₂ d law₂ lawD
  unfold error
  push_cast at bound middle
  exact bound.trans (by linarith only [middle])

end KotzigFinishingEstimateFinite
