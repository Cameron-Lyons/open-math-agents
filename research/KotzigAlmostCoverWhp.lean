import research.KotzigFinishingReservoir

/-! # Rainbow matching with a surplus of available colours in the cyclic host

Fixed-density cyclic form of Montgomery–Pokrovskiy–Sudakov Lemma 4.5.
The result is uniform over all requests made after observing the reservoirs.
-/
namespace KotzigAlmostCoverWhp
open Finset Filter KotzigCoupling KotzigReservoir KotzigRandomSwitcher KotzigDistributive KotzigFinishingLaw KotzigCyclicPrescribed

def Matchable {n : ℕ} (hn : 0 < n) (V : Finset (Host n)) (D : Finset (Fin n)) (r extra σ : ℝ) : Prop :=
  ∀ (U : Finset (Host n)) (C : Finset (Fin n)), Disjoint U V → D ⊆ C →
    (U.card:ℝ) ≤ (r+extra)*n → (U.card:ℝ)+σ*n ≤ C.card →
      ∃ M G, G ⊆ C ∧ Covers (nd n hn) M U V G

private theorem grow (s : ℝ) (s0 : 0 < s) : ∀ᶠ n : ℕ in atTop, 8 ≤ s*n := by
  obtain ⟨N,h⟩ := exists_nat_gt (8/s)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (div_le_iff₀' s0).mp (h.le.trans (Nat.cast_le.mpr hn))

/-- For large-target density P, large-palette density r and positive
small-reservoir densities g and μ, choose extra = (P-r/2)r/256. Any positive
colour surplus σn suffices to match up to (r+extra)n sources. Failure is
o(1/n) under every joint law satisfying only the stated marginal,
disjointness, and small-reservoir independence assumptions. -/
theorem cyclic_almost_cover (P r g μ σ ε : ℝ) (p1 : P ≤ 1) (r0 : 0 < r) (r1 : r < 1)
    (room : r/2 < P) (g0 : 0 < g) (g1 : g ≤ 1) (μ0 : 0 < μ) (μ1 : μ ≤ 1) (σ0 : 0 < σ) (ep : 0 < ε) :
    let extra := (P-r/2)*r/256
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
      ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Fin n ⊕ Host n → Bool),
      HasLaw ρ V (fun _ => P) → HasLaw ρ D (fun _ => r) → HasLaw ρ W (rates g μ) →
      (∀ ω, Disjoint (bitSet (V ω)) (bitSet (fun u => W ω (.inr u)))) →
      (∀ ω, Disjoint (bitSet (D ω)) (rainbowPool (W ω))) →
      (n:ℝ)*prob ρ (fun ω => ¬Matchable hn (bitSet (V ω) ∪ bitSet (fun u => W ω (.inr u)))
        (bitSet (D ω) ∪ rainbowPool (W ω)) r extra σ) < ε := by
  intro extra
  have extra0 : 0 < extra := by dsimp [extra]; exact div_pos (mul_pos (sub_pos.mpr room) r0) (by norm_num)
  let η := min (g/2) (σ/4)
  let β := min (η*μ/6) (min (extra/4) (σ/8))
  let t := min (1/2:ℝ) (σ/16)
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
  have theorem' := KotzigFinishingReservoir.finishing_o_inv P r g μ η (r/2) β t ε p1 r0 r1 room
    η0 (by linarith) g1 μ0 μ1 (by positivity) β0 t0 t1 ep
  filter_upwards [theorem',grow extra extra0,grow σ σ0] with n done extran σn
  intro hn Ω _ ρ nn V D W vlaw dlaw wlaw vd dd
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
  have cover := done hn ρ nn V D W vlaw dlaw wlaw vd dd a cap slack aL enough size deg budget
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (prob_mono ρ nn ?_) nr) cover
  intro ω fail ok
  apply fail
  intro U C dis reserve us cs
  apply ok U C dis reserve
  · exact_mod_cast (show (U.card:ℝ)+slack ≤ C.card by linarith)
  · change U.card+b ≤ q+cap
    exact_mod_cast (show (U.card:ℝ)+b ≤ q+cap by linarith [mul_le_mul_of_nonneg_right βextra nr])

end KotzigAlmostCoverWhp
