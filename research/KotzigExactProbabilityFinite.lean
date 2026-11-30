import research.KotzigExactRequestFinite
import research.KotzigRandomAbsorberFinite

/-! # Finite exact-finishing failure after the surplus-matching stage
The surplus-matching failure is supplied explicitly; all other contributions
are bounded here, without any fixed-density eventual hypothesis.
-/
namespace KotzigExactProbabilityFinite
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigRandomAbsorber KotzigRandomSwitcher KotzigAlmostCoverWhp KotzigExactParameters KotzigExactRequest

private theorem combine {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (A B C D E F : Ω → Prop) (works : ∀ w, A w → B w → C w → D w → E w → F w) :
    prob ρ (fun w => ¬F w) ≤ prob ρ (fun w => ¬A w)+prob ρ (fun w => ¬B w)+
      prob ρ (fun w => ¬C w)+prob ρ (fun w => ¬D w)+prob ρ (fun w => ¬E w) := by
  classical
  unfold prob
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  by_cases a : A w <;> by_cases b : B w <;> by_cases c : C w <;> by_cases d : D w <;> by_cases e : E w <;>
    by_cases f : F w <;> simp_all <;> linarith [nn w]

theorem partitioned (n : ℕ) (hn : 0 < n) (a : Rates) (P r e ξ μ u B : ℝ)
    (ξ0 : 0 < ξ) (e1 : e ≤ 1) (μ1 : μ ≤ 1) (u0 : 0 < u) (u1 : u ≤ 1)
    (v : Valid a μ u ξ) (cap : e ≤ r+(P-r/2)*r/256)
    (gs : 1000 < (e/2-(a.surplus+2*(a.absorber+a.middle)))*n)
    (gr : 1000 < (ξ/3-(9600*a.middle+16*a.absorber))*n)
    (gx : 1000 < (a.remainder-(a.sample+a.error))*n)
    (gk : 1000 < (a.sample*ξ/6-a.error-8*a.surplus)*n)
    (splitGate : 4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((ξ/6)/96))*(ξ/6)*n/2) < 1)
    (thinGate : 4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (a.error/96))*a.error*n/2) < 1)
    (absorberGate : 24000 ≤ (min a.absorber u)^3*n)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (V : Ω → Host n → Bool) (C : Ω → Fin n → Bool) (f b d : Ω → Field n)
    (bl : HasLaw ρ b (rates a.middle u)) (dl : HasLaw ρ d (rates a.absorber u))
    (db : ∀ w, Disjoint (bitSet (V w) ∪ verts (f w)) (verts (b w)))
    (dd : ∀ w, Disjoint (bitSet (V w) ∪ verts (f w) ∪ verts (b w)) (verts (d w)))
    (cp : ∀ w, Disjoint (bitSet (C w) ∪ rainbowPool (f w)) (rainbowPool (b w) ∪ rainbowPool (d w)))
    (bsep : ∀ w, Disjoint (rainbowPool (b w)) (rainbowPool (d w)))
    (matchable : prob ρ (fun w => ¬Matchable hn (bitSet (V w) ∪ verts (f w))
      (bitSet (C w) ∪ rainbowPool (f w)) r ((P-r/2)*r/256) a.surplus) ≤ B) :
    prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (f w) ∪ verts (b w) ∪ verts (d w))
      (bitSet (C w) ∪ rainbowPool (f w) ∪ rainbowPool (b w) ∪ rainbowPool (d w)) e ξ) ≤
      B+(2*(n:ℝ)+1)*(2*Real.exp (-(a.middle*u*n)/8))+2*Real.exp (-a.middle*n/4)+
        ((2*(n:ℝ)+1)^2*Real.exp (1-(min a.absorber u)^3*n/12)+2*Real.exp (-a.absorber*n/4)) := by
  have α1 : a.absorber ≤ 1 := by linarith [v.free,v.bpos]
  have β1 : a.middle ≤ 1 := by linarith [v.free,v.apos]
  have ready := KotzigExactRequestFinite.realize n hn a P r e ξ μ u ξ0 e1 v cap gs gr gx gk splitGate thinGate
  let M (w : Ω) := Matchable hn (bitSet (V w) ∪ verts (f w)) (bitSet (C w) ∪ rainbowPool (f w))
    r ((P-r/2)*r/256) a.surplus
  let G (w : Field n) := ∀ x, a.middle*u*n ≤ ((KotzigDegrees.available (nd n hn) w x).card:ℝ)
  let L (w : Field n) := a.middle*n/4 ≤ ((rainbowPool w).card:ℝ)
  let H (w : Field n) := ((rainbowPool w).card:ℝ) ≤ 2*a.middle*n
  let Q := ⌊2*a.middle*n⌋₊
  let A := Good (nd n hn) a.absorber Q
  have dg := KotzigDegrees.degrees_failure (nd n hn) (nd_two hn) a.middle u v.bpos.le u0.le β1 u1
  have dg' : prob ρ (fun w => ¬G (b w)) ≤ (2*(n:ℝ)+1)*(2*Real.exp (-(a.middle*u*n)/8)) := by
    rw [bl (fun z => ¬G z)]
    simpa [G,not_forall,not_le] using dg
  have sz := size_tails (K:=Fin n) (V:=Host n) a.middle u v.bpos.le u0.le β1 u1
  simp only [Fintype.card_fin] at sz
  have lo : prob ρ (fun w => ¬L (b w)) ≤ Real.exp (-a.middle*n/4) := by
    rw [bl (fun z => ¬L z)]; simpa [L] using sz.1
  have hi : prob ρ (fun w => ¬H (b w)) ≤ Real.exp (-a.middle*n/4) := by
    rw [bl (fun z => ¬H z)]; simpa [H] using sz.2
  have qU : (Q:ℝ) ≤ 2*a.middle*n := Nat.floor_le (by have := v.bpos; positivity)
  have aa : prob ρ (fun w => ¬A (d w)) ≤
      (2*(n:ℝ)+1)^2*Real.exp (1-(min a.absorber u)^3*n/12)+2*Real.exp (-a.absorber*n/4) := by
    rw [dl (fun z => ¬A z)]
    apply KotzigRandomAbsorberFinite.failure hn a.absorber u v.apos.le u0.le α1 u1 Q _ absorberGate
    linarith only [qU,mul_le_mul_of_nonneg_right v.switches (Nat.cast_nonneg (α:=ℝ) n)]
  have combined := combine ρ nn M (fun w => G (b w)) (fun w => L (b w)) (fun w => H (b w))
    (fun w => A (d w)) _ (fun w => ready _ _ _ _ (db w) (dd w) (cp w) (bsep w))
  exact combined.trans (by linarith only [matchable,dg',lo,hi,aa])

end KotzigExactProbabilityFinite
