import research.KotzigRegularizedPair

/-! # Nearly perfect cyclic matchings for dependent vertex and colour samples

This module specializes the regularization and nibble estimates to matching
up to floor(r n) arbitrary sources. Reservoirs have densities r/2 and r.
-/
namespace KotzigMiddleReservoir
open Finset Filter KotzigReservoir KotzigCyclicPrescribed KotzigShiftEnergy KotzigReservoirCounts
open KotzigCyclicRegularity KotzigRegularizedPair KotzigRegularizedMatching KotzigFinishingLaw

private theorem size_of_regular {n : ℕ} (w : Host n → Bool) (p κ τ : ℝ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (κ0 : 0 ≤ κ) (τ0 : 0 < τ) (good : Regular id p κ w) (h : ℕ)
    (bound : ((2*n+1:ℕ):ℝ)*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2) ≤ h*τ^2) (small : h < 2*n+1) :
    |((bitSet w).card:ℝ)-p*(2*n+1)| < τ := by
  classical
  let B := exceptions univ id w p τ
  have bs := exc_small univ id w p κ τ p0 p1 κ0 τ0 good h bound
  obtain ⟨j,_,out⟩ := exists_mem_notMem_of_card_lt_card (s:=B) (t:=univ) (by simpa only [card_univ,Host,Fintype.card_fin,B] using bs.trans_lt small)
  have val' : |∑ x : Host n, centred p (w (x+j))| < τ :=
    lt_of_not_ge (fun e => out (mem_filter.mpr ⟨mem_univ _,e⟩))
  have shift : (∑ x : Host n, centred p (w (x+j))) = ∑ x, centred p (w x) :=
    Equiv.sum_comp (Equiv.addRight j) (fun x => centred p (w x))
  have sum := centred_sum (univ : Finset (Host n)) id w p 0
  simp [Host] at sum
  rw [shift] at val'
  simpa [bitSet,sum,Host] using val'

private theorem big (a y : ℝ) (a0 : 0 < a) : ∀ᶠ n : ℕ in atTop, y ≤ a*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (y/a)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (div_le_iff₀' a0).mp (hN.le.trans (Nat.cast_le.mpr hn))

/-- At any fixed positive densities r/2 and r with r<1 and any positive
deficit β, shift regularity alone guarantees the full middle matching event. -/
theorem from_regular (r β : ℝ) (r0 : 0 < r) (r1 : r < 1) (β0 : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ (w : Host n → Bool) (v : Fin n → Bool),
      Regular id (r/2) κ w → Regular (offset hn) r κ v →
      middle hn (bitSet w) (bitSet v) ⌊r*n⌋₊ ⌊β*n⌋₊ := by
  let p := r^2/5
  let ε := β/20
  have p0 : 0 < p := by dsimp [p]; positivity
  have ε0 : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨γ,N₀,γ0,γp,solve⟩ := cyclic_middle p ε p0 ε0
  let η := min (1/8:ℝ) (min (γ/20) (min (β/10) ((1-r)/2)))
  have η0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by linarith)))
  have η1 : η ≤ 1/8 := min_le_left ..
  have ηγ : η ≤ γ/20 := (min_le_right ..).trans (min_le_left ..)
  have ηβ : η ≤ β/10 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have ηr : η ≤ (1-r)/2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  let κ := η^3/54
  have κ0 : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ,κ0,?_,?_⟩
  · have := pow_le_one₀ η0.le (show η ≤ 1 by linarith) (n:=3); dsimp [κ]; linarith
  filter_upwards [eventually_ge_atTop (max 1 N₀),big η 10 η0,big (η^3) 18 (pow_pos η0 _)] with n nN room cubic
  intro hn w v vr cr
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
  apply solve hn (bitSet w) (bitSet v) q h _ (by omega) _ _ pair
  · have total := card_compl (bitSet w)
    simp [Host] at total
    have can : (q:ℝ)+(bitSet w).card ≤ 2*n+1 := by linarith [qU,zhi,τr,r1.le,room]
    have nat : q+(bitSet w).card ≤ 2*n+1 := by exact_mod_cast can
    omega
  · have f := Nat.lt_floor_add_one (β*n)
    dsimp [ε]
    nlinarith only [f,hU,τβ,nr,room,mul_le_mul_of_nonneg_left nr β0.le]

open KotzigCoupling

/-- MPS 3.19 for fixed interior densities on the cyclic host. For any joint
law with Bernoulli vertex and colour marginals the failure probability is
exponentially small. Requests can depend on both reservoirs. -/
theorem failure (r β : ℝ) (r0 : 0 < r) (r1 : r < 1) (β0 : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ ω, 0 ≤ ρ ω) →
      ∀ (Z : Ω → Host n → Bool) (D : Ω → Fin n → Bool),
      HasLaw ρ Z (fun _ => r/2) → HasLaw ρ D (fun _ => r) →
      prob ρ (fun ω => ¬middle hn (bitSet (Z ω)) (bitSet (D ω)) ⌊r*n⌋₊ ⌊β*n⌋₊) ≤
        (2*n+1:ℕ)*(4*Real.exp (κ/96-κ^2*(2*n+1:ℕ)/576)) := by
  obtain ⟨κ,k0,k1,valid⟩ := from_regular r β r0 r1 β0
  refine ⟨κ,k0,k1,?_⟩
  filter_upwards [valid] with n good
  intro hn Ω _ ρ nn Z D zlaw dlaw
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
    have ok := good hn (Z ω) (D ω) (not_not.mp e) (not_not.mp f)
    simp [e,f,ok]
  linarith

open Topology in
/-- The exceptional probability is o(1/n), uniformly over joint laws. -/
theorem middle_o_inv (r β ε : ℝ) (r0 : 0 < r) (r1 : r < 1) (β0 : 0 < β) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ),
      (∀ ω, 0 ≤ ρ ω) → ∀ (Z : Ω → Host n → Bool) (D : Ω → Fin n → Bool),
      HasLaw ρ Z (fun _ => r/2) → HasLaw ρ D (fun _ => r) →
      (n:ℝ)*prob ρ (fun ω => ¬middle hn (bitSet (Z ω)) (bitSet (D ω)) ⌊r*n⌋₊ ⌊β*n⌋₊) < ε := by
  obtain ⟨κ,k0,_,bound⟩ := failure r β r0 r1 β0
  let c := 2*Real.exp (κ/96-κ^2/576)
  have decay := (KotzigDegrees.degrees_rate k0 (show 0 < κ/36 by positivity)).const_mul c
  simp only [mul_zero] at decay
  filter_upwards [bound,decay.eventually_lt_const ep] with n estimate small
  intro hn Ω _ ρ nn Z D zl dl
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (estimate hn ρ nn Z D zl dl) (Nat.cast_nonneg _))
  convert small using 1
  dsimp only [c]
  push_cast
  rw [show κ/96-κ^2*(2*(n:ℝ)+1)/576 = (κ/96-κ^2/576)+(-(κ*(κ/36)*n)/8) by ring,Real.exp_add]
  ring

end KotzigMiddleReservoir
