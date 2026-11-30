import research.KotzigExactProbabilityFinite
import research.KotzigAlmostCoverFinite
import research.KotzigTripleSplit

/-! # Finite cyclic exact finishing with shrinking reservoir densities
All host-size assumptions and all contributions to the failure bound are explicit.
-/
namespace KotzigCaseAFinishingFinite
open Finset KotzigCoupling KotzigFinishingLaw KotzigReservoir KotzigCyclicPrescribed
  KotzigExactParameters KotzigExactRequest KotzigTripleSplit

private theorem parts {J : Type*} [DecidableEq J] (M R F B D : Finset J)
    (apart : Disjoint M R) (all : F ∪ B ∪ D = R) (fb : Disjoint F B) (fd : Disjoint (F ∪ B) D) :
    Disjoint M F ∧ Disjoint (M ∪ F) B ∧ Disjoint (M ∪ F ∪ B) D ∧
      Disjoint (M ∪ F) (B ∪ D) ∧ Disjoint B D ∧ M ∪ F ∪ B ∪ D = M ∪ R := by
  rw [← all] at apart ⊢
  simp only [disjoint_union_left,disjoint_union_right] at apart fd ⊢
  simp only [union_assoc]
  tauto

/-- Finite form of the cyclic exact-finishing lemma. The auxiliary rates
are caller-supplied, so the statement applies to rates depending on n. -/
theorem cyclic_finishing {n : ℕ} (hn : 0 < n) (a : Rates) (P r e μ ξ ζ : ℝ)
    (p1 : P ≤ 1) (r0 : 0 < r) (r1 : r < 1) (capacity : r/2 < P)
    (cap : e ≤ r+(P-r/2)*r/256) (e1 : e ≤ 1) (μ0 : 0 < μ) (μ1 : μ ≤ 1) (ξ0 : 0 < ξ)
    (v : Valid a μ (μ/3) ξ)
    (gs : 1000 < (e/2-(a.surplus+2*(a.absorber+a.middle)))*n)
    (gr : 1000 < (ξ/3-(9600*a.middle+16*a.absorber))*n)
    (gx : 1000 < (a.remainder-(a.sample+a.error))*n)
    (gk : 1000 < (a.sample*ξ/6-a.error-8*a.surplus)*n)
    (splitGate : 4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((ξ/6)/96))*(ξ/6)*n/2) < 1)
    (thinGate : 4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (a.error/96))*a.error*n/2) < 1)
    (absorberGate : 24000 ≤ (min a.absorber (μ/3))^3*n) :
    let u := μ/3
    let g := μ-a.absorber-a.middle
    let η := min (g/2) (a.surplus/4)
    let β := min (η*u/6) (min (((P-r/2)*r/256)/4) (a.surplus/8))
    let t := min (1/2:ℝ) (a.surplus/16)
    0 < ζ → ζ ≤ 1/8 → ζ ≤ KotzigNibblePolynomialMargin.tolerance (r^2/5) (β/20)/20 →
    ζ ≤ β/10 → ζ ≤ (1-r)/2 → 2 ≤ β*n → 10 ≤ ζ*n → 18 ≤ ζ^3*n →
    72*(6:ℝ)^4 ≤ (KotzigNibblePolynomialMargin.tolerance (r^2/5) (β/20))^3*(5*n+2) →
    8 ≤ ((P-r/2)*r/256)*n → 8 ≤ a.surplus*n →
    ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (C : Ω → Fin n → Bool) (W : Ω → Field n),
      HasLaw ρ V (fun _ => P) → HasLaw ρ C (fun _ => r) → HasLaw ρ W (rates μ μ) →
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) →
      (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) →
      prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (W w)) (bitSet (C w) ∪ rainbowPool (W w)) e ξ) ≤
      KotzigFinishingEstimateFinite.error n (P-r/2) η u β t ζ ⌈(r/2)*n⌉₊+
        (2*(n:ℝ)+1)*(2*Real.exp (-(a.middle*u*n)/8))+2*Real.exp (-a.middle*n/4)+
        ((2*(n:ℝ)+1)^2*Real.exp (1-(min a.absorber u)^3*n/12)+2*Real.exp (-a.absorber*n/4)) := by
  intro u g η β t ζ0 ζ1 ζγ ζβ ζr rounding regRoom cubic large extran σn Ω _ ρ nn V C W vl cl wl vd cd
  have u0 : 0 < u := by dsimp [u]; positivity
  have u1 : u ≤ 1 := by dsimp [u]; linarith only [μ1]
  have g0 : 0 < g := by dsimp [g]; linarith only [v.free]
  have g1 : g ≤ 1 := by dsimp [g]; linarith only [μ1,v.apos,v.bpos]
  let J := Fin n ⊕ Host n
  let Ω' := World Ω J
  obtain ⟨ρ',f,b,d,nn',marg,fl,bl,dl,ps⟩ :=
    KotzigTripleSplit.split ρ nn W (rates μ μ) (rates g u) (rates a.middle u) (rates a.absorber u)
    (fun i => by cases i <;> first | exact g0 | exact u0)
    (fun i => by cases i <;> first | exact v.bpos.le | exact u0.le)
    (fun i => by cases i <;> first | exact v.apos.le | exact u0.le)
    (fun i => by
      cases i with
      | inl _ => change (μ-a.absorber-a.middle)+a.middle+a.absorber = μ; ring
      | inr _ => change μ/3+μ/3+μ/3 = μ; ring) wl
  let V' (w : Ω') := V w.1.1
  let C' (w : Ω') := C w.1.1
  have v' : HasLaw ρ' V' (fun _ => P) := fun E => (marg (fun w => E (V w))).trans (vl E)
  have c' : HasLaw ρ' C' (fun _ => r) := fun E => (marg (fun w => E (C w))).trans (cl E)
  have pv (w : Ω') := project (ps w) (Sum.inr : Host n → J)
  have pc (w : Ω') := project (ps w) (Sum.inl : Fin n → J)
  have vv (w : Ω') := parts (bitSet (V' w)) (verts (W w.1.1)) (verts (f w)) (verts (b w)) (verts (d w))
    (vd _) (pv w).1 (pv w).2.1 (pv w).2.2
  have cc (w : Ω') := parts (bitSet (C' w)) (rainbowPool (W w.1.1))
    (rainbowPool (f w)) (rainbowPool (b w)) (rainbowPool (d w))
    (cd _) (pc w).1 (pc w).2.1 (pc w).2.2
  have mm := KotzigAlmostCoverFinite.cyclic_almost_cover hn P r g u a.surplus ζ
    p1 r0 r1 capacity g0 g1 u0 u1 v.surplus0 ζ0 ζ1 ζγ ζβ ζr rounding regRoom cubic large extran σn
    ρ' nn' V' C' f v' c' fl (fun w => (vv w).1) (fun w => (cc w).1)
  have h := KotzigExactProbabilityFinite.partitioned n hn a P r e ξ μ u
    (KotzigFinishingEstimateFinite.error n (P-r/2) η u β t ζ ⌈(r/2)*n⌉₊)
    ξ0 e1 μ1 u0 u1 v cap gs gr gx gk splitGate thinGate absorberGate
    ρ' nn' V' C' f b d bl dl (fun w => (vv w).2.1) (fun w => (vv w).2.2.1)
    (fun w => (cc w).2.2.2.1) (fun w => (cc w).2.2.2.2.1) mm
  let fail (w : Ω) := ¬Exact hn (bitSet (V w) ∪ verts (W w)) (bitSet (C w) ∪ rainbowPool (W w)) e ξ
  change prob ρ fail ≤ KotzigFinishingEstimateFinite.error n (P-r/2) η u β t ζ ⌈(r/2)*n⌉₊+
    (2*(n:ℝ)+1)*(2*Real.exp (-(a.middle*u*n)/8))+2*Real.exp (-a.middle*n/4)+
    ((2*(n:ℝ)+1)^2*Real.exp (1-(min a.absorber u)^3*n/12)+2*Real.exp (-a.absorber*n/4))
  rw [← marg fail]
  apply le_trans (prob_mono ρ' nn' ?_) h
  intro w bad good
  apply bad
  rw [(vv w).2.2.2.2.2,(cc w).2.2.2.2.2] at good
  exact good

end KotzigCaseAFinishingFinite
