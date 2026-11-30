import research.KotzigAlmostCoverWhp
import research.KotzigFinishingReservoirFinite

/-! # Finite surplus-colour matching with unpartitioned pools -/
namespace KotzigAlmostCoverFinite
open Finset KotzigCoupling KotzigReservoir KotzigRandomSwitcher KotzigDistributive
  KotzigFinishingLaw KotzigCyclicPrescribed KotzigAlmostCoverWhp

theorem cyclic_almost_cover {n : ℕ} (hn : 0 < n) (P r g μ σ ζ : ℝ)
    (p1 : P ≤ 1) (r0 : 0 < r) (r1 : r < 1) (room : r/2 < P)
    (g0 : 0 < g) (g1 : g ≤ 1) (μ0 : 0 < μ) (μ1 : μ ≤ 1) (σ0 : 0 < σ) :
    let extra := (P-r/2)*r/256
    let η := min (g/2) (σ/4)
    let β := min (η*μ/6) (min (extra/4) (σ/8))
    let t := min (1/2:ℝ) (σ/16)
    0 < ζ → ζ ≤ 1/8 → ζ ≤ KotzigNibblePolynomialMargin.tolerance (r^2/5) (β/20)/20 →
    ζ ≤ β/10 → ζ ≤ (1-r)/2 → 2 ≤ β*n → 10 ≤ ζ*n → 18 ≤ ζ^3*n →
    72*(6:ℝ)^4 ≤ (KotzigNibblePolynomialMargin.tolerance (r^2/5) (β/20))^3*(5*n+2) →
    8 ≤ extra*n → 8 ≤ σ*n →
    ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Fin n ⊕ Host n → Bool),
      HasLaw ρ V (fun _ => P) → HasLaw ρ D (fun _ => r) → HasLaw ρ W (rates g μ) →
      (∀ w, Disjoint (bitSet (V w)) (bitSet (fun u => W w (.inr u)))) →
      (∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) →
      prob ρ (fun w => ¬Matchable hn (bitSet (V w) ∪ bitSet (fun u => W w (.inr u)))
        (bitSet (D w) ∪ rainbowPool (W w)) r extra σ) ≤
      KotzigFinishingEstimateFinite.error n (P-r/2) η μ β t ζ ⌈(r/2)*n⌉₊ := by
  intro extra η β t ζ0 ζ1 ζγ ζβ ζr rounding regRoom cubic large extran σn
  have extra0 : 0 < extra := by dsimp [extra]; exact div_pos (mul_pos (sub_pos.mpr room) r0) (by norm_num)
  have η0 : 0 < η := lt_min (by positivity) (by positivity)
  have β0 : 0 < β := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have t0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ηg : η ≤ g/2 := min_le_left ..
  have ησ : η ≤ σ/4 := min_le_right ..
  have βη : β ≤ η*μ/6 := min_le_left ..
  have βextra : β ≤ extra/4 := (min_le_right ..).trans (min_le_left ..)
  have βσ : β ≤ σ/8 := (min_le_right ..).trans (min_le_right ..)
  have tσ : t ≤ σ/16 := min_le_right ..
  have t1 : t ≤ 1 := (min_le_left ..).trans (by norm_num : (1/2:ℝ) ≤ 1)
  have β1 : β ≤ 1 := by
    have η1 : η ≤ 1 := ηg.trans (by linarith only [g1])
    have prod := mul_le_mul η1 μ1 μ0.le (by norm_num : (0:ℝ) ≤ 1)
    linarith only [βη,prod]
  intro Ω _ ρ nn V D W vlaw dlaw wlaw vd dd
  let a := ⌈(r/2)*n⌉₊
  let cap := ⌈2*extra*n⌉₊
  let slack := ⌊σ*n⌋₊
  let q := ⌊r*n⌋₊
  let b := ⌊β*n⌋₊
  have nr : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have aL : r/2*n ≤ a := Nat.le_ceil _
  have aU : (a:ℝ) ≤ r/2*n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have qL : r*n < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have enough : a ≤ q+1 := Nat.ceil_le.mpr (by push_cast; linarith [mul_nonneg r0.le nr])
  have bU : (b:ℝ) ≤ β*n := Nat.floor_le (by positivity)
  have cL : 2*extra*n ≤ cap := Nat.le_ceil _
  have cU : (cap:ℝ) ≤ 2*extra*n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have sL : σ*n < (slack:ℝ)+1 := Nat.lt_floor_add_one _
  have sU : (slack:ℝ) ≤ σ*n := Nat.floor_le (by positivity)
  have size : 32*(cap:ℝ) ≤ (P-r/2)*a := by
    have lower := mul_le_mul_of_nonneg_left aL (sub_nonneg.mpr room.le)
    have eq : (P-r/2)*(r/2*n) = 128*extra*n := by dsimp [extra]; ring
    linarith
  have deg : 3*(b:ℝ) ≤ η*μ*n := by linarith [mul_le_mul_of_nonneg_right βη nr]
  have budget : (r+η+4*t)*n+b ≤ (q:ℝ)+slack := by
    linarith [mul_le_mul_of_nonneg_right ησ nr,mul_le_mul_of_nonneg_right tσ nr,mul_le_mul_of_nonneg_right βσ nr]
  have cover := KotzigFinishingReservoirFinite.finishing hn P r g μ η (r/2) β t ζ
    p1 r0 r1 room η0 (by linarith only [ηg,g0]) g1 μ0 μ1 (by positivity) β0 β1 t0 t1
    ζ0 ζ1 ζγ ζβ ζr rounding regRoom cubic large ρ nn V D W vlaw dlaw wlaw vd dd a cap slack aL enough size deg budget
  apply le_trans (prob_mono ρ nn ?_) cover
  intro ω fail ok
  apply fail
  intro U C dis reserve us cs
  apply ok U C dis reserve
  · exact_mod_cast (show (U.card:ℝ)+slack ≤ C.card by linarith)
  · change U.card+b ≤ q+cap
    exact_mod_cast (show (U.card:ℝ)+b ≤ q+cap by linarith [mul_le_mul_of_nonneg_right βextra nr])


end KotzigAlmostCoverFinite
