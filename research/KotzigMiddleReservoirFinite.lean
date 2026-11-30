import research.KotzigMiddleReservoir
import research.KotzigRegularizedMatchingFinite

/-! # Finite random-reservoir estimates
The density, loss allowance and regularity scale may depend on host size.
Every size condition is explicit. -/
namespace KotzigMiddleReservoirFinite
open Finset KotzigReservoir KotzigCyclicPrescribed KotzigShiftEnergy KotzigReservoirCounts
open KotzigCyclicRegularity KotzigRegularizedPair KotzigRegularizedMatching KotzigFinishingLaw
open KotzigMiddleReservoir KotzigNibblePolynomialMargin

theorem from_regular (r β η : ℝ) (r0 : 0 < r) (r1 : r < 1)
    (β0 : 0 < β) (β1 : β ≤ 1) (η0 : 0 < η) (η1 : η ≤ 1/8)
    (ηγ : η ≤ tolerance (r^2/5) (β/20)/20)
    (ηβ : η ≤ β/10) (ηr : η ≤ (1-r)/2)
    {n : ℕ} (hn : 0 < n) (room : 10 ≤ η*n) (cubic : 18 ≤ η^3*n)
    (large : 72*(6:ℝ)^4 ≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
    (w : Host n → Bool) (v : Fin n → Bool)
    (vr : Regular id (r/2) (η^3/54) w)
    (cr : Regular (offset hn) r (η^3/54) v) :
    middle hn (bitSet w) (bitSet v) ⌊r*n⌋₊ ⌊β*n⌋₊ := by
  let p := r^2/5
  let ε := β/20
  let γ := tolerance p ε
  let κ := η^3/54
  have p0 : 0 < p := by dsimp [p]; positivity
  have p1 : p ≤ 1 := by dsimp [p]; linarith [pow_le_one₀ r0.le r1.le (n:=2)]
  have ε0 : 0 < ε := by dsimp [ε]; positivity
  have ε1 : ε ≤ 1 := by dsimp [ε]; linarith
  have γ0 : 0 < γ := by dsimp [γ,tolerance]; positivity
  have γp : γ < p := by
    have expBound : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have prod : Real.exp (-2)*p*ε^7 ≤ p := calc
      _ ≤ 1*p*1 := mul_le_mul
        (mul_le_mul_of_nonneg_right expBound p0.le) (pow_le_one₀ ε0.le ε1) (by positivity) (by positivity)
      _ = p := by ring
    dsimp [γ,tolerance]
    linarith
  have κ0 : 0 < κ := by dsimp [κ]; positivity
  let q := ⌊r*n⌋₊
  let h := ⌈η*n⌉₊
  let τ := η*n
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have τ0 : 0 < τ := by dsimp [τ]; positivity
  have qU : (q:ℝ) ≤ r*n := Nat.floor_le (by positivity)
  have hL : τ ≤ h := Nat.le_ceil _
  have hU : (h:ℝ) ≤ τ+1 := (Nat.ceil_lt_add_one τ0.le).le
  have T : τ ≤ (n:ℝ)/8 := by dsimp [τ]; linarith [mul_le_mul_of_nonneg_right η1 (Nat.cast_nonneg n)]
  have hsmall : h < 2*n+1 := by exact_mod_cast (show (h:ℝ) < 2*(n:ℝ)+1 by linarith)
  have bound : ((2*n+1:ℕ):ℝ)*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2) ≤ h*τ^2 := by
    push_cast
    have host : 2*(n:ℝ)+1 ≤ 3*n := by linarith
    have lhs : (2*(n:ℝ)+1)*((2*n+1)+κ*(2*n+1)^2) ≤ (3*n)*((3*n)+κ*(3*n)^2) := by gcongr
    have c := mul_le_mul_of_nonneg_right cubic (sq_nonneg (n:ℝ))
    have rh := mul_le_mul_of_nonneg_right hL (sq_nonneg τ)
    dsimp [κ,τ] at *
    nlinarith only [lhs,c,rh]
  have wsize := size_of_regular w (r/2) κ τ (by positivity) (by linarith) κ0.le τ0 vr h bound hsmall
  have zlo := (abs_lt.mp wsize).1
  have zhi := (abs_lt.mp wsize).2
  have τγ : 20*τ ≤ γ*n := by dsimp [τ]; linarith [mul_le_mul_of_nonneg_right ηγ (Nat.cast_nonneg n)]
  have τβ : 10*τ ≤ β*n := by dsimp [τ]; linarith [mul_le_mul_of_nonneg_right ηβ (Nat.cast_nonneg n)]
  have τr : 2*τ ≤ (1-r)*n := by dsimp [τ]; linarith [mul_le_mul_of_nonneg_right ηr (Nat.cast_nonneg n)]
  have R : r^2 ≤ 1 := pow_le_one₀ r0.le r1.le
  have extra := mul_le_mul_of_nonneg_right r1.le τ0.le
  have lower' := mul_le_mul_of_nonneg_left zlo.le r0.le
  have upper' := mul_le_mul_of_nonneg_left zhi.le r0.le
  have q' := mul_le_mul_of_nonneg_left qU r0.le
  change 10 ≤ τ at room
  have up := Nat.le_ceil ((p+γ)*(5*n+2))
  have down := Nat.floor_le (show 0 ≤ (p-γ)*(5*(n:ℝ)+2) by have := sub_nonneg.mpr γp.le; positivity)
  have pair := of_regular hn w v r (r/2) κ τ p γ r0.le r1.le (by positivity) (by linarith) κ0.le τ0 q h cr vr bound (by
    apply le_trans _ up; dsimp [p]; nlinarith only [upper',extra,τγ,R,room,γ0.le]) (by
    apply le_trans _ up; dsimp [p]; nlinarith only [q',τγ,room,γ0.le,sq_nonneg r]) (by
    apply le_trans _ up; dsimp [p]; nlinarith only [q',τγ,room,γ0.le,sq_nonneg r]) (by
    dsimp [p] at down
    dsimp [p]
    nlinarith only [down,lower',extra,τγ,R,hU,room,γ0.le,sq_nonneg r])
  apply KotzigRegularizedMatchingFinite.cyclic_middle p ε p0 p1 ε0 ε1 hn (bitSet w) (bitSet v) q h _ large _ _ pair
  · have total := card_compl (bitSet w)
    simp [Host] at total
    have can : (q:ℝ)+(bitSet w).card ≤ 2*n+1 := by linarith [qU,zhi,τr,r1.le,room]
    have nat : q+(bitSet w).card ≤ 2*n+1 := by exact_mod_cast can
    omega
  · have f := Nat.lt_floor_add_one (β*n)
    dsimp [ε]
    nlinarith only [f,hU,τβ,nr,room,mul_le_mul_of_nonneg_left nr β0.le]

open KotzigCoupling

/-- A finite failure estimate uniform over joint laws with the stated
Bernoulli marginals, including dependent vertex and colour samples. -/
theorem failure (r β η : ℝ) (r0 : 0 < r) (r1 : r < 1)
    (β0 : 0 < β) (β1 : β ≤ 1) (η0 : 0 < η) (η1 : η ≤ 1/8)
    (ηγ : η ≤ tolerance (r^2/5) (β/20)/20)
    (ηβ : η ≤ β/10) (ηr : η ≤ (1-r)/2)
    {n : ℕ} (hn : 0 < n) (room : 10 ≤ η*n) (cubic : 18 ≤ η^3*n)
    (large : 72*(6:ℝ)^4 ≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω)
    (Z : Ω → Host n → Bool) (D : Ω → Fin n → Bool)
    (zlaw : HasLaw ρ Z (fun _ => r/2)) (dlaw : HasLaw ρ D (fun _ => r)) :
    prob ρ (fun ω => ¬middle hn (bitSet (Z ω)) (bitSet (D ω)) ⌊r*n⌋₊ ⌊β*n⌋₊) ≤
      (2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576)) := by
  let κ := η^3/54
  have k0 : 0 < κ := by dsimp [κ]; positivity
  have k1 : κ ≤ 1 := by
    have h := pow_le_one₀ η0.le (show η ≤ 1 by linarith) (n:=3)
    dsimp [κ]; linarith
  have good := from_regular r β η r0 r1 β0 β1 η0 η1 ηγ ηβ ηr hn room cubic large
  classical
  let E (w : Host n → Bool) := ¬Regular id (r/2) κ w
  let F (v : Fin n → Bool) := ¬Regular (offset hn) r κ v
  have vz := vertex_failure (n:=n) (r/2) κ (by positivity) (by linarith) k0 k1
  have vd := colour_failure hn r κ r0.le r1.le k0 k1
  have ez : prob ρ (fun ω => E (Z ω)) ≤ _ := (zlaw E).trans_le vz
  have ed : prob ρ (fun ω => F (D ω)) ≤ _ := (dlaw F).trans_le vd
  have add : prob ρ (fun ω => ¬middle hn (bitSet (Z ω)) (bitSet (D ω)) ⌊r*n⌋₊ ⌊β*n⌋₊) ≤
      prob ρ (fun ω => E (Z ω)) + prob ρ (fun ω => F (D ω)) := by
    unfold prob
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    by_cases e : E (Z ω) <;> by_cases f : F (D ω)
    all_goals try (split_ifs <;> linarith [nn ω])
    have ok := good (Z ω) (D ω) (not_not.mp e) (not_not.mp f)
    simp [e,f,ok]
  linarith

end KotzigMiddleReservoirFinite
