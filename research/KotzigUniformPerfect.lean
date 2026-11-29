import research.KotzigPerfectMatching

/-! # A perfect matching uniformly over the main density
Discretizing only the main rate permits p=p(n), including 0 and 1. The
independent reserve has a fixed positive density γ. -/
namespace KotzigUniformPerfect
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigPerfectMatching KotzigExactRequest KotzigRandomSwitcher

private theorem grid (δ : ℝ) (δ0 : 0 < δ) : ∃ N : ℕ, 0 < N ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∃ i : Fin N, (i.val:ℝ)/N ≤ p ∧ p ≤ (i.val:ℝ)/N+δ := by
  obtain ⟨N,large⟩ := exists_nat_gt (1/δ)
  have Npos : (0:ℝ) < N := (by positivity : (0:ℝ) < 1/δ).trans large
  have N0 : 0 < N := by exact_mod_cast Npos
  have gap : 1 < δ*N := (div_lt_iff₀' δ0).mp large
  refine ⟨N,N0,fun p p0 p1 => ?_⟩
  let k := ⌊p*N⌋₊
  let i : Fin N := ⟨min k (N-1),by omega⟩
  have kU : (k:ℝ) ≤ p*N := Nat.floor_le (by positivity)
  have kL : p*N < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have kN : k ≤ N := by exact_mod_cast (kU.trans (by linarith [mul_le_mul_of_nonneg_right p1 Npos.le] : p*(N:ℝ) ≤ N))
  have il : i.val ≤ k := min_le_left ..
  have step : p*N ≤ (i.val:ℝ)+1 := by
    by_cases small : k<N
    · have eq : i.val=k := min_eq_left (by omega)
      rw [eq]; exact kL.le
    · have eq : i.val+1 = N := by dsimp [i]; omega
      have eq' : (i.val:ℝ)+1 = N := by exact_mod_cast eq
      linarith [mul_le_mul_of_nonneg_right p1 Npos.le]
  refine ⟨i,(div_le_iff₀ Npos).mpr ((Nat.cast_le.mpr il).trans kU),?_⟩
  by_contra! h
  have diff := mul_lt_mul_of_pos_right h Npos
  rw [add_mul,div_mul_cancel₀ _ Npos.ne'] at diff
  linarith

private theorem either_bound {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (E A B : Ω → Prop) (imp : ∀ w, E w → A w ∨ B w) : prob ρ E ≤ prob ρ A+prob ρ B := by
  classical
  unfold prob; rw [← sum_add_distrib]; apply sum_le_sum; intro w _
  have point := imp w
  by_cases e : E w <;> by_cases a : A w <;> by_cases b : B w <;> simp_all

/-- For every fixed γ>0 the o(1/n) bound is simultaneous in the choice of
p in [0,1]. Every source set of at most pn vertices can be saturated after
seeing the pools. Only the small vertex/colour pair must be independent. -/
theorem lemma_3_20 (γ ε : ℝ) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Field n),
      HasLaw ρ V (fun _ => p/2) → HasLaw ρ D (fun _ => p) → HasLaw ρ W (rates γ γ) →
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) → (∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) →
      (n:ℝ)*prob ρ (fun w => ¬Perfect hn (bitSet (V w) ∪ verts (W w)) (bitSet (D w) ∪ rainbowPool (W w)) ⌊p*n⌋₊) < ε := by
  let δ := γ^2/16
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  have err : 0 < ε/3 := by positivity
  obtain ⟨N,N0,net⟩ := grid δ δ0
  have Np : (0:ℝ) < N := by exact_mod_cast N0
  let s (i : Fin N) := (i.val:ℝ)/N
  have rate (i : Fin N) := lower_density (s i) δ (ε/3) (by dsimp [s]; positivity)
    ((div_lt_one Np).mpr (by exact_mod_cast i.isLt)) δ0 err
  obtain ⟨K,hK⟩ := exists_nat_gt (1/δ)
  filter_upwards [eventually_all.mpr rate,(KotzigDegrees.degrees_rate γ0 γ0).eventually_lt_const err,
    eventually_ge_atTop K] with n all degree big
  intro hn p p0 p1 Ω _ ρ nn V D W vl dl wl dv dc
  obtain ⟨i,sp,ps⟩ := net p p0 p1
  change s i ≤ p at sp
  change p ≤ s i+δ at ps
  have near := all i hn p sp ρ nn V D vl dl
  let q := ⌊s i*n⌋₊
  let b := ⌊δ*n⌋₊
  let k := ⌊p*n⌋₊
  let a := k-q
  have nr := Nat.cast_nonneg (α:=ℝ) n
  have qk : q ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_right sp nr)
  have aq : q+a=k := by dsimp [a]; omega
  have qL : s i*n < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have kU : (k:ℝ) ≤ p*n := Nat.floor_le (by positivity)
  have bU : (b:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
  have aeq : (q:ℝ)+a = k := by exact_mod_cast aq
  have dg : 3*((a:ℝ)+b) ≤ γ*γ*n := by
    have grow := (div_lt_iff₀' δ0).mp (hK.trans_le (Nat.cast_le.mpr big))
    have cap := mul_le_mul_of_nonneg_right ps nr
    dsimp [δ] at *; nlinarith
  let bad (w : Field n) := ∃ u, ((KotzigDegrees.available (nd n hn) w u).card:ℝ) < γ*γ*n
  have df : prob ρ (fun w => bad (W w)) ≤ (2*(n:ℝ)+1)*(2*Real.exp (-(γ*γ*n)/8)) := by
    rw [wl bad]
    simpa [bad] using KotzigDegrees.degrees_failure (nd n hn) (nd_two hn) γ γ γ0.le γ0.le γ1 γ1
  have join := either_bound ρ nn _ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) q b)
    (fun w => bad (W w)) (fun w (fail : ¬Perfect hn (bitSet (V w) ∪ verts (W w))
      (bitSet (D w) ∪ rainbowPool (W w)) k) => by
      by_contra! no
      apply fail
      rw [← aq]
      apply finish hn _ _ _ _ q a b (dv w) (dc w) no.1
      intro u
      have val : γ*γ*n ≤ ((KotzigDegrees.available (nd n hn) (W w) u).card:ℝ) :=
        le_of_not_gt (fun h => no.2 ⟨u,h⟩)
      have eq : (verts (W w)).filter (fun v => v ≠ u ∧ nd n hn u v ∈ rainbowPool (W w)) =
          KotzigDegrees.available (nd n hn) (W w) u := by ext z; simp [verts,bitSet,rainbowPool,KotzigDegrees.available]; tauto
      rw [eq]; exact_mod_cast dg.trans val)
  have add := mul_le_mul_of_nonneg_left join nr
  have small := mul_le_mul_of_nonneg_left df nr
  change n*prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) q b) < ε/3 at near
  change n*prob ρ (fun w => ¬Perfect hn (bitSet (V w) ∪ verts (W w)) (bitSet (D w) ∪ rainbowPool (W w)) k) < ε
  linarith

end KotzigUniformPerfect
