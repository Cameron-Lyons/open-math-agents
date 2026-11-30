import research.KotzigExactParameters

/-! # Explicit auxiliary rates for varying-density exact finishing -/
namespace KotzigExactRates
open KotzigExactParameters

noncomputable def chosen (μ u ξ e : ℝ) : Rates :=
  let α := min (μ/4) (min (ξ/512) (e/32))
  let β := min α (min (ξ/1000000) ((min α u)^3/480000))
  let l := β*u/12
  let p := l/8
  let δ := min (l/8) (p*ξ/48)
  let σ := min (p*ξ/384) (e/16)
  ⟨α,β,l,p,δ,σ⟩

/-- The displayed rates are exactly the constructive choice used in the
fixed-density proof; callers can now bound them as functions of n. -/
theorem valid (μ u ξ e : ℝ) (μ0 : 0 < μ) (u0 : 0 < u) (u1 : u ≤ 1)
    (ξ0 : 0 < ξ) (e0 : 0 < e) :
    Valid (chosen μ u ξ e) μ u ξ ∧
      (chosen μ u ξ e).surplus+2*((chosen μ u ξ e).absorber+(chosen μ u ξ e).middle) < e/2 := by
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
  change Valid ⟨α,β,l,p,δ,σ⟩ μ u ξ ∧ σ+2*(α+β) < e/2
  refine ⟨⟨α0,β0,by linarith,p0,?_,δ0,σ0,l0,by linarith,?_,by linarith,by linarith,
    by linarith,?_,by linarith [mul_pos p0 ξ0]⟩,by linarith⟩
  · dsimp [p]; linarith
  · dsimp [l]; linarith [mul_pos β0 u0]
  · dsimp [p]; linarith

/-- Quantitative slack remains after choosing the auxiliary rates. -/
theorem margins (μ u ξ e : ℝ) (μ0 : 0 ≤ μ) (u0 : 0 ≤ u) (ξ0 : 0 ≤ ξ) (e0 : 0 ≤ e) :
    let a := chosen μ u ξ e
    μ/2 ≤ μ-a.absorber-a.middle ∧
    e/4 ≤ e/2-(a.surplus+2*(a.absorber+a.middle)) ∧
    ξ/4 ≤ ξ/3-(9600*a.middle+16*a.absorber) ∧
    a.remainder/2 ≤ a.remainder-(a.sample+a.error) ∧
    a.sample*ξ/8 ≤ a.sample*ξ/6-a.error-8*a.surplus := by
  intro a
  have αμ : a.absorber ≤ μ/4 := min_le_left ..
  have αξ : a.absorber ≤ ξ/512 := (min_le_right ..).trans (min_le_left ..)
  have αe : a.absorber ≤ e/32 := (min_le_right ..).trans (min_le_right ..)
  have βα : a.middle ≤ a.absorber := min_le_left ..
  have βξ : a.middle ≤ ξ/1000000 := (min_le_right ..).trans (min_le_left ..)
  have δl : a.error ≤ a.remainder/8 := min_le_left ..
  have δξ : a.error ≤ a.sample*ξ/48 := min_le_right ..
  have σξ : a.surplus ≤ a.sample*ξ/384 := min_le_left ..
  have σe : a.surplus ≤ e/16 := min_le_right ..
  have sample : a.sample = a.remainder/8 := rfl
  have l0 : 0 ≤ a.remainder := by dsimp [a,chosen]; positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [αμ,βα]
  · linarith only [αe,βα,σe,e0]
  · linarith only [αξ,βξ,ξ0]
  · linarith only [sample,δl,l0]
  · linarith only [δξ,σξ]

/-- If the four input densities exceed s, all six chosen rates have
explicit polynomial lower bounds in s. -/
theorem lower_bounds (μ u ξ e s : ℝ) (s0 : 0 < s) (s1 : s ≤ 1)
    (sμ : s ≤ μ) (su : s ≤ u) (sξ : s ≤ ξ) (se : s ≤ e) :
    let a := chosen μ u ξ e
    s/512 ≤ a.absorber ∧
    s^3/(512^3*480000) ≤ a.middle ∧
    s^4/(512^3*480000*12) ≤ a.remainder ∧
    s^4/(512^3*480000*96) ≤ a.sample ∧
    s^5/(512^3*480000*96*48) ≤ a.error ∧
    s^5/(512^3*480000*96*384) ≤ a.surplus := by
  intro a
  have s3 : s^3 ≤ s := by simpa using pow_le_pow_of_le_one s0.le s1 (by decide : 1 ≤ 3)
  have s5 : s^5 ≤ s := by simpa using pow_le_pow_of_le_one s0.le s1 (by decide : 1 ≤ 5)
  have s54 : s^5 ≤ s^4 := pow_le_pow_of_le_one s0.le s1 (by decide : 4 ≤ 5)
  have α : s/512 ≤ a.absorber := by
    apply le_min
    · linarith only [sμ,s0]
    · apply le_min <;> linarith only [sξ,se,s0]
  have m : s/512 ≤ min a.absorber u := le_min α (by linarith only [su,s0])
  have β : s^3/(512^3*480000) ≤ a.middle := by
    apply le_min
    · change _ ≤ a.absorber
      linarith only [α,s3,s0]
    · apply le_min
      · linarith only [sξ,s3,s0]
      · change _ ≤ (min a.absorber u)^3/480000
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ s/512) m 3
        simp only [div_pow] at h
        linarith only [h]
  have l : s^4/(512^3*480000*12) ≤ a.remainder := by
    have h := mul_le_mul β su s0.le (by have := (by positivity : 0 ≤ s^3/(512^3*480000)); linarith only [β,this])
    change _ ≤ a.middle*u/12
    nlinarith only [h]
  have p : s^4/(512^3*480000*96) ≤ a.sample := by
    change _ ≤ a.remainder/8
    linarith only [l]
  have p0 : 0 ≤ a.sample := (by positivity : 0 ≤ s^4/(512^3*480000*96)).trans p
  have px : s^5/(512^3*480000*96) ≤ a.sample*ξ := by
    have h := mul_le_mul p sξ s0.le p0
    nlinarith only [h]
  refine ⟨α,β,l,p,?_,?_⟩
  · apply le_min
    · change _ ≤ a.sample
      linarith only [p,s54,pow_nonneg s0.le 4]
    · change _ ≤ a.sample*ξ/48
      linarith only [px]
  · apply le_min
    · change _ ≤ a.sample*ξ/384
      linarith only [px]
    · linarith only [se,s5,s0]

end KotzigExactRates
