import research.KotzigExactRequest

/-! # Probability of exact finishing with partitioned reservoirs -/
namespace KotzigExactProbability
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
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

private theorem nonneg_prob {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (E : Ω → Prop) :
    0 ≤ prob ρ E := by classical unfold prob; apply sum_nonneg; intro w _; split <;> simp [nn]

private theorem decay (z : ℝ) (z0 : 0 < z) :
    Tendsto (fun n : ℕ => Real.exp (-z*n/4)) atTop (nhds 0) := by
  have q1 : Real.exp (-z/4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 0 (Real.exp_pos _).le q1
  apply lim.congr
  intro n
  simp only [pow_zero,one_mul,← Real.exp_nat_mul]
  congr 1; ring

theorem partitioned (a : Rates) (P r e ξ μ u g ε : ℝ) (p1 : P ≤ 1) (r0 : 0 < r) (r1 : r < 1)
    (capacity : r/2 < P) (cap : e ≤ r+(P-r/2)*r/256) (ξ0 : 0 < ξ) (e1 : e ≤ 1)
    (μ1 : μ ≤ 1) (u0 : 0 < u) (u1 : u ≤ 1) (g0 : 0 < g) (g1 : g ≤ 1) (ε0 : 0 < ε)
    (v : Valid a μ u ξ) (room : a.surplus+2*(a.absorber+a.middle) < e/2) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (C : Ω → Fin n → Bool) (f b d : Ω → Field n),
      HasLaw ρ V (fun _ => P) → HasLaw ρ C (fun _ => r) →
      HasLaw ρ f (rates g u) → HasLaw ρ b (rates a.middle u) → HasLaw ρ d (rates a.absorber u) →
      (∀ w, Disjoint (bitSet (V w)) (verts (f w))) → (∀ w, Disjoint (bitSet (C w)) (rainbowPool (f w))) →
      (∀ w, Disjoint (bitSet (V w) ∪ verts (f w)) (verts (b w))) →
      (∀ w, Disjoint (bitSet (V w) ∪ verts (f w) ∪ verts (b w)) (verts (d w))) →
      (∀ w, Disjoint (bitSet (C w) ∪ rainbowPool (f w)) (rainbowPool (b w) ∪ rainbowPool (d w))) →
      (∀ w, Disjoint (rainbowPool (b w)) (rainbowPool (d w))) →
      prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (f w) ∪ verts (b w) ∪ verts (d w))
        (bitSet (C w) ∪ rainbowPool (f w) ∪ rainbowPool (b w) ∪ rainbowPool (d w)) e ξ) < ε := by
  have small : 0 < ε/5 := by positivity
  have α1 : a.absorber ≤ 1 := by linarith [v.free,v.bpos]
  have β1 : a.middle ≤ 1 := by linarith [v.free,v.apos]
  filter_upwards [realize a P r e ξ μ u ξ0 e1 v room cap,
    cyclic_almost_cover P r g u a.surplus (ε/5) p1 r0 r1 capacity g0 g1 u0 u1 v.surplus0 small,
    cyclic_absorber_whp v.apos u0 α1 u1 small,
    (KotzigDegrees.degrees_rate v.bpos u0).eventually_lt_const small,
    (decay a.middle v.bpos).eventually_lt_const small,eventually_ge_atTop 1] with n ready matchable absorb degree tiny hn'
  intro hn Ω _ ρ nn V C f b d vl cl fl bl dl vdis cdis db dd cp bsep
  let M (w : Ω) := Matchable hn (bitSet (V w) ∪ verts (f w)) (bitSet (C w) ∪ rainbowPool (f w))
    r ((P-r/2)*r/256) a.surplus
  let G (w : Field n) := ∀ x, a.middle*u*n ≤ ((KotzigDegrees.available (nd n hn) w x).card:ℝ)
  let L (w : Field n) := a.middle*n/4 ≤ ((rainbowPool w).card:ℝ)
  let H (w : Field n) := ((rainbowPool w).card:ℝ) ≤ 2*a.middle*n
  let Q := ⌊2*a.middle*n⌋₊
  let A := Good (nd n hn) a.absorber Q
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have mm := matchable hn ρ nn V C f vl cl fl vdis cdis
  change (n:ℝ)*prob ρ (fun w => ¬M w) < ε/5 at mm
  have m' : prob ρ (fun w => ¬M w) < ε/5 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr nr) (nonneg_prob ρ nn (fun w => ¬M w))]
  have dg := KotzigDegrees.degrees_failure (nd n hn) (nd_two hn) a.middle u v.bpos.le u0.le β1 u1
  have dg' : prob ρ (fun w => ¬G (b w)) < ε/5 := by
    rw [bl (fun z => ¬G z)]
    simp only [G,not_forall,not_le]
    simp only [Fintype.card_fin] at dg
    apply dg.trans_lt
    push_cast at *
    nlinarith [mul_nonneg (sub_nonneg.mpr nr) (mul_nonneg (show 0 ≤ 2*(n:ℝ)+1 by positivity)
      (show 0 ≤ 2*Real.exp (-(a.middle*u*n)/8) by positivity))]
  have sz := size_tails (K:=Fin n) (V:=Host n) a.middle u v.bpos.le u0.le β1 u1
  simp only [Fintype.card_fin] at sz
  have lo : prob ρ (fun w => ¬L (b w)) < ε/5 := by
    rw [bl (fun z => ¬L z)]; simpa [L] using sz.1.trans_lt tiny
  have hi : prob ρ (fun w => ¬H (b w)) < ε/5 := by
    rw [bl (fun z => ¬H z)]; simpa [H] using sz.2.trans_lt tiny
  have qU : (Q:ℝ) ≤ 2*a.middle*n := Nat.floor_le (by have := v.bpos; positivity)
  have aa : prob ρ (fun w => ¬A (d w)) < ε/5 := by
    rw [dl (fun z => ¬A z)]
    apply absorb hn
    linarith [mul_le_mul_of_nonneg_right v.switches (Nat.cast_nonneg (α:=ℝ) n)]
  apply lt_of_le_of_lt (combine ρ nn M (fun w => G (b w)) (fun w => L (b w)) (fun w => H (b w))
    (fun w => A (d w)) _ (fun w => ready hn _ _ _ _ (db w) (dd w) (cp w) (bsep w))) _
  linarith

end KotzigExactProbability
