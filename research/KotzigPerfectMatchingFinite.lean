import research.KotzigMiddleReservoirFinite
import research.KotzigPerfectMatching

/-! # Finite thinning and completion estimates -/
namespace KotzigPerfectMatchingFinite
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigThinning KotzigDistributive KotzigExactRequest KotzigRandomSwitcher KotzigPerfectMatching
  KotzigNibblePolynomialMargin

/-- Thinning transfers the explicit middle-reservoir bound to any larger
main density without changing the caller's probability space. -/
theorem lower_density (s β η : ℝ) (s0 : 0 < s) (s1 : s < 1)
    (β0 : 0 < β) (β1 : β ≤ 1) (η0 : 0 < η) (η1 : η ≤ 1/8)
    (ηγ : η ≤ tolerance (s^2/5) (β/20)/20)
    (ηβ : η ≤ β/10) (ηs : η ≤ (1-s)/2)
    {n : ℕ} (hn : 0 < n) (room : 10 ≤ η*n) (cubic : 18 ≤ η^3*n)
    (large : 72*(6:ℝ)^4 ≤ (tolerance (s^2/5) (β/20))^3*(5*n+2))
    (p : ℝ) (sp : s ≤ p) {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool)
    (vl : HasLaw ρ V (fun _ => p/2)) (dl : HasLaw ρ D (fun _ => p)) :
    prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊s*n⌋₊ ⌊β*n⌋₊) ≤
      (2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576)) := by
  let t := s/p
  have p0 := s0.trans_le sp
  have t0 : 0 ≤ t := div_nonneg s0.le p0.le
  have t1 : t ≤ 1 := (div_le_one p0).mpr sp
  have scale : p*t = s := by dsimp [t]; field_simp
  let mv (_ : Host n) := t
  let mc (_ : Fin n) := t
  let ρ₁ := extend ρ mv
  let ρ₂ := extend ρ₁ mc
  let Z (w : Ω × (Host n → Bool)) := masked true (V w.1) w.2
  let C (w : (Ω × (Host n → Bool)) × (Fin n → Bool)) := masked true (D w.1.1) w.2
  have zlaw : HasLaw ρ₁ Z (fun _ => s/2) := by
    simpa only [↓reduceIte,mv,div_mul_eq_mul_div,scale] using thin_law ρ V (fun _ => p/2) mv vl true
  have claw : HasLaw ρ₂ C (fun _ => s) := by
    simpa only [↓reduceIte,mc,scale] using thin_law ρ₁ _ (fun _ => p) mc (lift_law ρ mv D _ dl) true
  have nn₂ (w : (Ω × (Host n → Bool)) × (Fin n → Bool)) : 0 ≤ ρ₂ w :=
    mul_nonneg (mul_nonneg (nn _) (weight_nonneg mv (fun _ => t0) (fun _ => t1) _)) (weight_nonneg mc (fun _ => t0) (fun _ => t1) _)
  have bound := KotzigMiddleReservoirFinite.failure s β η s0 s1 β0 β1 η0 η1 ηγ ηβ ηs hn room cubic large ρ₂ nn₂ (fun w => Z w.1) C (lift_law ρ₁ mc Z _ zlaw) claw
  let bad (w : Ω) := ¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊s*n⌋₊ ⌊β*n⌋₊
  have eq : prob ρ bad = prob ρ₂ (fun w => bad w.1.1) :=
    ((marginal ρ₁ mc (fun w => bad w.1)).trans (marginal ρ mv bad)).symm
  change prob ρ bad ≤ _
  rw [eq]
  apply le_trans (prob_mono ρ₂ nn₂ ?_) bound
  intro w fail ok
  apply fail
  apply enlarge hn _ _ ok <;> intro i hi <;>
    exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩

/-- Completion loses only the failure probability of the main matching
and the explicit degree-tail probability of the independent reserve. -/
theorem finish_failure (p s β γ B : ℝ) (s0 : 0 ≤ s) (sp : s ≤ p) (β0 : 0 ≤ β)
    (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) {n : ℕ} (hn : 0 < n)
    (budget : 3*((p-s+β)*n+1) ≤ γ*γ*n)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Field n)
    (wl : HasLaw ρ W (rates γ γ))
    (dv : ∀ w, Disjoint (bitSet (V w)) (verts (W w)))
    (dc : ∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w)))
    (near : prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊s*n⌋₊ ⌊β*n⌋₊) ≤ B) :
    prob ρ (fun w => ¬Perfect hn (bitSet (V w) ∪ verts (W w))
      (bitSet (D w) ∪ rainbowPool (W w)) ⌊p*n⌋₊) ≤
      B+(2*(n:ℝ)+1)*(2*Real.exp (-(γ*γ*n)/8)) := by
  classical
  let q := ⌊s*n⌋₊
  let b := ⌊β*n⌋₊
  let k := ⌊p*n⌋₊
  let a := k-q
  have p0 := s0.trans sp
  have nr := Nat.cast_nonneg (α:=ℝ) n
  have qk : q ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_right sp nr)
  have aq : q+a=k := by dsimp [a]; omega
  have qL : s*n < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have kU : (k:ℝ) ≤ p*n := Nat.floor_le (by positivity)
  have bU : (b:ℝ) ≤ β*n := Nat.floor_le (by positivity)
  have aeq : (q:ℝ)+a = k := by exact_mod_cast aq
  have dg : 3*((a:ℝ)+b) ≤ γ*γ*n := by nlinarith only [budget,qL,kU,bU,aeq]
  let bad (w : Field n) := ∃ u, ((KotzigDegrees.available (nd n hn) w u).card:ℝ) < γ*γ*n
  have df : prob ρ (fun w => bad (W w)) ≤ (2*(n:ℝ)+1)*(2*Real.exp (-(γ*γ*n)/8)) := by
    rw [wl bad]
    simpa [bad] using KotzigDegrees.degrees_failure (nd n hn) (nd_two hn) γ γ γ0 γ0 γ1 γ1
  have either (w : Ω) (fail : ¬Perfect hn (bitSet (V w) ∪ verts (W w))
      (bitSet (D w) ∪ rainbowPool (W w)) k) :
      (¬middle hn (bitSet (V w)) (bitSet (D w)) q b) ∨ bad (W w) := by
    by_contra! no
    apply fail
    rw [← aq]
    apply finish hn _ _ _ _ q a b (dv w) (dc w) no.1
    intro u
    have val : γ*γ*n ≤ ((KotzigDegrees.available (nd n hn) (W w) u).card:ℝ) :=
      le_of_not_gt (fun h => no.2 ⟨u,h⟩)
    have eq : (verts (W w)).filter (fun v => v ≠ u ∧ nd n hn u v ∈ rainbowPool (W w)) =
        KotzigDegrees.available (nd n hn) (W w) u := by
      ext z; simp [verts,bitSet,rainbowPool,KotzigDegrees.available]; tauto
    rw [eq]; exact_mod_cast dg.trans val
  have join : prob ρ (fun w => ¬Perfect hn (bitSet (V w) ∪ verts (W w))
      (bitSet (D w) ∪ rainbowPool (W w)) k) ≤
      prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) q b)+prob ρ (fun w => bad (W w)) := by
    unfold prob
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro w _
    have imp := either w
    by_cases e : ¬Perfect hn (bitSet (V w) ∪ verts (W w)) (bitSet (D w) ∪ rainbowPool (W w)) k
    <;> by_cases x : ¬middle hn (bitSet (V w)) (bitSet (D w)) q b
    <;> by_cases y : bad (W w) <;> simp_all
  exact join.trans (add_le_add near df)

end KotzigPerfectMatchingFinite
