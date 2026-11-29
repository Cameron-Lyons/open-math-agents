import research.KotzigMiddleReservoir
import research.KotzigFinishingLaw

/-! # The cyclic three-reservoir finishing estimate

All three matching stages are proved. The fields are the already partitioned
reservoirs, described by their marginal laws and pointwise disjointness.
No independence is required between stages.
-/
namespace KotzigFinishingEstimate
open Finset Filter Topology KotzigReservoir KotzigCoupling KotzigRandomSwitcher KotzigCyclicPrescribed KotzigFinishingLaw

private theorem palette_cylinders {A Ω : Type*} [Fintype A] [DecidableEq A] [Fintype Ω] (ρ : Ω → ℝ)
    (D : Ω → A → Bool) (r : ℝ) (law : HasLaw ρ D (fun _ => r)) :
    Cylinders univ ρ (fun ω => bitSet (D ω)) r := by
  classical
  intro s
  have eq := law (fun z => s ⊆ bitSet z)
  have right : mass (fun _ => r) (fun z : A → Bool => s ⊆ bitSet z) = r^s.card := by
    apply Eq.trans _ (bit_cylinders (A:=A) r s)
    unfold mass; apply sum_congr rfl
    intro z _; by_cases e : s ⊆ bitSet z <;> simp [e,weight,bitMass]
  apply Eq.trans _ (eq.trans right)
  unfold prob; apply sum_congr rfl
  intro ω _; by_cases e : s ⊆ bitSet (D ω) <;> simp [e]

private theorem inverse_square {p α β ε : ℝ} (p0 : 0 < p) (α0 : 0 < α) (β0 : 0 < β) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, α*n ≤ a → β*n ≤ b →
      (n:ℝ)*((64*((2*n+1:ℕ):ℝ)^3)^2/((b:ℝ)*(p/2)^2*a)^4) < ε := by
  let c := β*(p/2)^2*α
  have c0 : 0 < c := by dsimp [c]; positivity
  obtain ⟨N,large⟩ := exists_nat_gt (1728^2/(ε*c^4))
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  intro a b ha hb
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left 1 N).trans hn
  have nr : 0 < (n:ℝ) := by linarith
  have lhs : (64*((2*n+1:ℕ):ℝ)^3)^2 ≤ (1728*(n:ℝ)^3)^2 := by
    push_cast
    have := pow_le_pow_left₀ (show 0 ≤ 2*(n:ℝ)+1 by positivity) (show 2*(n:ℝ)+1 ≤ 3*n by linarith) 3
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith
  have coef : c*(n:ℝ)^2 ≤ (b:ℝ)*(p/2)^2*a := by
    calc _ = ((β*n)*(p/2)^2)*(α*n) := by dsimp [c]; ring
         _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) ha (by positivity) (by positivity)
  have pos : 0 < (b:ℝ)*(p/2)^2*a := (show 0 < c*(n:ℝ)^2 by positivity).trans_le coef
  have const : 1728^2 < ε*c^4*n :=
    (div_lt_iff₀' (show 0 < ε*c^4 by positivity)).mp (large.trans_le (Nat.cast_le.mpr ((le_max_right 1 N).trans hn)))
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos pos _)]
  calc
    _ ≤ n*(1728*(n:ℝ)^3)^2 := mul_le_mul_of_nonneg_left lhs nr.le
    _ = 1728^2*(n:ℝ)^7 := by ring
    _ < (ε*c^4*n)*n^7 := mul_lt_mul_of_pos_right const (pow_pos nr _)
    _ = ε*(c*(n:ℝ)^2)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) coef 4) ep.le

/-- For every jointly drawn collection with the stated marginal laws, the
matching failure is o(1/n). This is the cyclic partitioned form of MPS 4.5.
The capacity and slack are integral and may vary with n. -/
theorem finishing_o_inv (p r η μ α β t ε : ℝ) (p0 : 0 < p) (p1 : p ≤ 1)
    (r0 : 0 < r) (r1 : r < 1) (η0 : 0 < η) (η1 : η ≤ 1) (μ0 : 0 < μ) (μ1 : μ ≤ 1)
    (α0 : 0 < α) (β0 : 0 < β) (t0 : 0 < t) (t1 : t ≤ 1) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
      ∀ (w₁ w₂ : Ω → Host n → Bool) (d : Ω → Fin n → Bool) (w₀ : Ω → Fin n ⊕ Host n → Bool),
      HasLaw ρ w₁ (fun _ => p) → HasLaw ρ w₂ (fun _ => r/2) → HasLaw ρ d (fun _ => r) → HasLaw ρ w₀ (rates η μ) →
      (∀ ω, Disjoint (bitSet (w₁ ω)) (bitSet (w₂ ω))) →
      (∀ ω, Disjoint (bitSet (w₁ ω) ∪ bitSet (w₂ ω)) (bitSet (fun u => w₀ ω (.inr u)))) →
      (∀ ω, Disjoint (bitSet (d ω)) (rainbowPool (w₀ ω))) →
      ∀ a cap slack : ℕ, α*n ≤ a → a ≤ ⌊r*n⌋₊+1 → 32*(cap:ℝ) ≤ p*a →
        3*(⌊β*n⌋₊:ℝ) ≤ η*μ*n → (r+η+4*t)*n+(⌊β*n⌋₊:ℝ) ≤ (⌊r*n⌋₊:ℝ)+slack →
        (n:ℝ)*prob ρ (fun ω => ¬completes hn
          (bitSet (w₁ ω) ∪ bitSet (w₂ ω) ∪ bitSet (fun u => w₀ ω (.inr u)))
          (bitSet (d ω) ∪ rainbowPool (w₀ ω)) ⌊r*n⌋₊ cap ⌊β*n⌋₊ slack) < ε := by
  have quarter : 0 < ε/4 := by positivity
  let q := Real.exp (-t^2)
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (by have := sq_pos_of_pos t0; linarith)
  have geo := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (Real.exp_pos (-t^2)).le q1).const_mul (2:ℝ)
  simp only [mul_zero] at geo
  obtain ⟨N,grow⟩ := exists_nat_gt (2/β)
  filter_upwards [KotzigMiddleReservoir.middle_o_inv r β (ε/4) r0 r1 β0 quarter,
    inverse_square p0 α0 (show 0 < β/2 by positivity) quarter,
    (KotzigDegrees.degrees_rate η0 μ0).eventually_lt_const quarter,geo.eventually_lt_const quarter,
    eventually_ge_atTop N] with n middle small degree expSmall big
  intro hn Ω _ ρ nn w₁ w₂ d w₀ law₁ law₂ lawD law₀ dt dt₀ dc a cap slack aL aU size deg room
  have two : 2 < β*n := (div_lt_iff₀' β0).mp (grow.trans_le (Nat.cast_le.mpr big))
  have floor := Nat.lt_floor_add_one (β*n)
  have bL : β/2*n ≤ (⌊β*n⌋₊:ℝ) := by linarith
  have b0 : 0 < ⌊β*n⌋₊ := Nat.floor_pos.mpr (by linarith)
  have a0 : 0 < a := by exact_mod_cast ((show (0:ℝ) < α*n by positivity).trans_le aL)
  have bound := cyclic_finishing_bound hn ρ nn w₁ w₀ (fun ω => bitSet (w₂ ω)) (fun ω => bitSet (d ω))
    p r η μ t p0 p1 r0.le r1.le η0.le μ0.le η1 μ1 t0.le t1 law₁ law₀ (palette_cylinders ρ d r lawD)
    ⌊r*n⌋₊ cap a ⌊β*n⌋₊ slack a0 b0 aU size deg room dt dt₀ dc
  have mini := middle hn ρ nn w₂ d law₂ lawD
  have sq := small a ⌊β*n⌋₊ aL bL
  have expEq : Real.exp (-t^2*n) = q^n := by
    rw [mul_comm,Real.exp_nat_mul]
  have end' := mul_le_mul_of_nonneg_left bound (show 0 ≤ (n:ℝ) by positivity)
  rw [expEq] at end'
  push_cast at end' sq
  simp only [pow_one] at expSmall
  linarith

end KotzigFinishingEstimate
