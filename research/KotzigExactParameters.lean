import research.KotzigExactFinishing

/-! # Choosing the fixed-density parameters for the Case A finishing lemma -/
namespace KotzigExactParameters
open Filter

structure Rates where
  absorber : ℝ
  middle : ℝ
  remainder : ℝ
  sample : ℝ
  error : ℝ
  surplus : ℝ

structure Valid (a : Rates) (μ u ξ : ℝ) : Prop where
  apos : 0 < a.absorber
  bpos : 0 < a.middle
  free : a.absorber+a.middle < μ
  sample0 : 0 < a.sample
  sample1 : a.sample ≤ 1
  error0 : 0 < a.error
  surplus0 : 0 < a.surplus
  lpos : 0 < a.remainder
  lsmall : a.remainder ≤ a.middle/4
  degree : 3*a.remainder ≤ a.middle*u
  switches : 240000*a.middle ≤ (min a.absorber u)^3
  replete : 9600*a.middle+16*a.absorber < ξ/3
  loss : 8*(a.absorber+a.middle) ≤ ξ/6
  size : a.sample+a.error < a.remainder
  retain : 8*a.surplus < a.sample*ξ/6-a.error

theorem choose (μ u ξ e : ℝ) (μ0 : 0 < μ) (u0 : 0 < u) (u1 : u ≤ 1) (ξ0 : 0 < ξ) (e0 : 0 < e) :
    ∃ a : Rates, Valid a μ u ξ ∧ a.surplus+2*(a.absorber+a.middle) < e/2 := by
  let α := min (μ/4) (min (ξ/512) (e/32))
  let β := min α (min (ξ/1000000) ((min α u)^3/480000))
  let l := β*u/12
  let p := l/8
  let δ := min (l/8) (p*ξ/48)
  let σ := min (p*ξ/384) (e/16)
  have α0 : 0 < α := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have β0 : 0 < β := lt_min α0 (lt_min (by positivity) (by exact div_pos (pow_pos (lt_min α0 u0) _) (by norm_num)))
  have l0 : 0 < l := by dsimp [l]; positivity
  have p0 : 0 < p := by dsimp [p]; positivity
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have σ0 : 0 < σ := lt_min (by positivity) (by positivity)
  have αμ : α ≤ μ/4 := min_le_left ..
  have αξ : α ≤ ξ/512 := (min_le_right ..).trans (min_le_left ..)
  have αe : α ≤ e/32 := (min_le_right ..).trans (min_le_right ..)
  have βα : β ≤ α := min_le_left ..
  have βξ : β ≤ ξ/1000000 := (min_le_right ..).trans (min_le_left ..)
  have βsw : β ≤ (min α u)^3/480000 := (min_le_right ..).trans (min_le_right ..)
  have lβ : l ≤ β/12 := by dsimp [l]; linarith [mul_le_mul_of_nonneg_left u1 β0.le]
  have βone : β ≤ 1 := by
    have m1 : min α u ≤ 1 := (min_le_right ..).trans u1
    have m0 : 0 ≤ min α u := le_min α0.le u0.le
    linarith [pow_le_one₀ m0 m1 (n:=3)]
  have δl : δ ≤ l/8 := min_le_left ..
  have δξ : δ ≤ p*ξ/48 := min_le_right ..
  have σξ : σ ≤ p*ξ/384 := min_le_left ..
  have σe : σ ≤ e/16 := min_le_right ..
  refine ⟨⟨α,β,l,p,δ,σ⟩,⟨α0,β0,by linarith,p0,?_,δ0,σ0,l0,by linarith,?_,by linarith,by linarith,
    by linarith,?_,by linarith [mul_pos p0 ξ0]⟩,by dsimp; linarith⟩
  · dsimp [p]; linarith
  · dsimp [l]; linarith [mul_pos β0 u0]
  · dsimp [p]; linarith

/-- The hierarchy continues to hold after integer rounding, simultaneously
for every observed middle/absorber palette size in the concentration window. -/
theorem budgets (a : Rates) (μ u ξ e : ℝ) (v : Valid a μ u ξ)
    (size : a.surplus+2*(a.absorber+a.middle) < e/2) (e1 : e ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ A B D X : ℕ,
      a.middle*n/4 ≤ (B:ℝ) → (B:ℝ) ≤ 2*a.middle*n → (D:ℝ) ≤ 2*a.absorber*n →
      X = A+B+D → e*n/2 ≤ (X:ℝ) → (X:ℝ) ≤ e*n →
      let Q := ⌊2*a.middle*n⌋₊
      let l := ⌊a.remainder*n⌋₊
      let s := ⌈a.surplus*n⌉₊
      s ≤ A ∧ l ≤ B ∧ 0 < B ∧ B ≤ Q ∧ 120000*(Q:ℝ) ≤ (min a.absorber u)^3*n ∧
      (1200*(Q:ℝ)+2*(99+2*a.absorber*n))*4 < ξ*n/3 ∧
      4*((B:ℝ)+D) ≤ ξ*n/6 ∧ a.sample*X+a.error*n ≤ (l:ℝ)+s ∧
      8*(s:ℝ) < a.sample*(ξ*n/6)-a.error*n ∧ 3*(l:ℝ) ≤ a.middle*u*n := by
  have grow (x : ℝ) (xp : 0 < x) : ∀ᶠ n : ℕ in atTop, 1000 < x*n := by
    obtain ⟨N,lt⟩ := exists_nat_gt (1000/x)
    filter_upwards [eventually_ge_atTop N] with n h
    exact (div_lt_iff₀' xp).mp (lt.trans_le (Nat.cast_le.mpr h))
  filter_upwards [grow _ (sub_pos.mpr size),grow _ (sub_pos.mpr v.replete),
    grow _ (sub_pos.mpr v.size),grow _ (sub_pos.mpr v.retain),eventually_ge_atTop 1] with n gs gr gx gk hn
  intro A B D X blo bhi dhi total xlo xhi Q l s
  have nn := Nat.cast_nonneg (α:=ℝ) n
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have b0 := v.bpos
  have l0 := v.lpos
  have s0 := v.surplus0
  have qU : (Q:ℝ) ≤ 2*a.middle*n := Nat.floor_le (by positivity)
  have lU : (l:ℝ) ≤ a.remainder*n := Nat.floor_le (by positivity)
  have lL : a.remainder*n < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have sU : (s:ℝ) ≤ a.surplus*n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have tot : (X:ℝ) = A+B+D := by exact_mod_cast total
  refine ⟨?_,?_,?_,Nat.le_floor bhi,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (s:ℝ) ≤ A by linarith)
  · exact_mod_cast (show (l:ℝ) ≤ B by linarith [mul_le_mul_of_nonneg_right v.lsmall nn])
  · exact_mod_cast (show (0:ℝ) < B by linarith [mul_pos b0 np])
  · linarith [mul_le_mul_of_nonneg_right v.switches nn]
  · linarith
  · linarith [mul_le_mul_of_nonneg_right v.loss nn]
  · have xn : (X:ℝ) ≤ n := xhi.trans ((mul_le_mul_of_nonneg_right e1 nn).trans_eq (one_mul _))
    linarith [mul_le_mul_of_nonneg_left xn v.sample0.le,Nat.cast_nonneg (α:=ℝ) s]
  · linarith
  · linarith [mul_le_mul_of_nonneg_right v.degree nn]

end KotzigExactParameters
