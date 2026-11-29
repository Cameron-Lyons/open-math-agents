import research.KotzigNibbleScaling

/-! # Existence of an arbitrarily accurate finite nibble schedule -/
namespace KotzigNibbleProfile
open Filter KotzigNibbleIteration KotzigNibbleSchedule KotzigNibbleScaling Finset

private theorem time_scale (ε : ℝ) (ep : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ (Real.exp (-δ))^m+32*m*δ^2 < ε := by
  obtain ⟨K,large⟩ := exists_nat_gt (2/ε)
  obtain ⟨L,fine⟩ := exists_nat_gt (1+64*(K:ℝ)/ε)
  have L0 : 0 < (L:ℝ) := by
    have : 0 ≤ 64*(K:ℝ)/ε := by positivity
    linarith
  have decay : Real.exp (-(K:ℝ)) < ε/2 := by
    rw [Real.exp_neg,inv_eq_one_div,div_lt_iff₀ (Real.exp_pos _)]
    have kj := (div_lt_iff₀ ep).mp large
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K:ℝ)) ep.le]
  have small : 32*(K:ℝ)/L < ε/2 := by
    apply (div_lt_iff₀ L0).mpr
    have := (div_lt_iff₀ ep).mp (show 64*(K:ℝ)/ε < L by linarith)
    linarith
  refine ⟨K*L,1/L,by positivity,?_⟩
  rw [← Real.exp_nat_mul]
  push_cast
  have eq : (K:ℝ)*L*(-(1/(L:ℝ))) = -K := by field_simp
  have eq' : 32*((K:ℝ)*L)*(1/(L:ℝ))^2 = 32*K/L := by field_simp
  rw [eq,eq']; linarith

/-- For fixed positive degree density and any loss tolerance, sufficiently
regular dense three-graphs admit a schedule with total loss at most εN. -/
theorem profile (k : ℕ) (c ε : ℝ) (c0 : 0 < c) (ep : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < c ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (m : ℕ) (st : ℕ → State) (r : ℕ → Rates),
        (∀ j < m, Admissible N k (st (j+1)) (st j) (r j)) ∧
        (st m).cap = ⌈(c+γ)*N⌉₊ ∧ (st m).low = ⌊(c-γ)*N⌋₊ ∧
        (st m).sources = N ∧ (st 0).sources + ∑ j ∈ range m, ((r j).a+(r j).b) ≤ ε*N := by
  obtain ⟨m,δ,δ0,stop⟩ := time_scale ε ep
  let u := Real.exp (-2*δ)
  let q := Real.exp (-δ)
  have u0 : 0 < u := Real.exp_pos _
  have q0 : 0 < q := Real.exp_pos _
  have u1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have q1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let K : ℝ := k+4
  have K4 : 4 ≤ K := by dsimp [K]; linarith [(show (0:ℝ) ≤ k by positivity)]
  have Kpos : 0 < K := by linarith
  let C := c*u^m
  have C0 : 0 < C := by dsimp [C]; positivity
  let slack := ε-(q^m+32*m*δ^2)
  have slack0 : 0 < slack := sub_pos.mpr stop
  let room := min 1 (min C (min (δ*C) slack))
  have pos : 0 < room := lt_min (by norm_num) (lt_min C0 (lt_min (mul_pos δ0 C0) slack0))
  let ζ := room/(4*((m:ℝ)+1)*K)
  have den : 0 < 4*((m:ℝ)+1)*K := by positivity
  have ζ0 : 0 < ζ := div_pos pos den
  have eq : 4*((m:ℝ)+1)*K*ζ = room := by dsimp [ζ]; field_simp
  have R1 : room ≤ 1 := min_le_left .. 
  have RC : room ≤ C := (min_le_right ..).trans (min_le_left ..)
  have Rδ : room ≤ δ*C := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have Rs : room ≤ slack := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  let margin (i : ℕ) := ((i:ℝ)+1)*K*ζ
  let d (i : ℕ) := c*u^i+margin i
  let l (i : ℕ) := c*u^i-margin i
  let H (i : ℕ) := q^i+i*ζ
  have mu0 (i : ℕ) : 0 < margin i := by dsimp [margin]; positivity
  have ke : ζ ≤ K*ζ := by nlinarith [mul_nonneg (show 0 ≤ K-1 by linarith) ζ0.le]
  have part (i : ℕ) (hi : i ≤ m) : 4*margin i ≤ room := by
    rw [← eq]
    dsimp [margin]
    have : ((i:ℝ)+1)*K*ζ ≤ ((m:ℝ)+1)*K*ζ := by gcongr
    linarith
  have small (i : ℕ) (hi : i ≤ m) : (i:ℝ)*ζ ≤ margin i := by
    dsimp [margin]
    nlinarith [mul_le_mul_of_nonneg_left ke (Nat.cast_nonneg i)]
  have minc (i) (hi : i ≤ m) : C ≤ c*u^i := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0.le u1 hi) c0.le
  have low (i) (hi : i ≤ m) : 0 ≤ l i := by
    dsimp [l]; linarith [part i hi,minc i hi,mu0 i]
  have oldpos (i) : 0 < d i := add_pos (mul_pos c0 (pow_pos u0 _)) (mu0 i)
  have H0 (i) : 0 ≤ H i := by dsimp [H]; positivity
  have H2 (i) (hi : i ≤ m) : H i ≤ 2 := by
    dsimp [H]; linarith [small i hi,part i hi,pow_le_one₀ q0.le q1 (n:=i),mu0 i]
  have step (i) (hi : i < m) := transition_eventually k (d i) (l i) (H i) (d (i+1)) (l (i+1)) (H (i+1))
    δ ζ (32*δ^2) ζ ζ (oldpos i) (low i hi.le) (low _ hi) (by dsimp [l,d]; linarith [mu0 i])
    (H0 i) δ0 ζ0 (by positivity) ζ0 ζ0 (by
      have h := part i hi.le
      have cmp := mul_le_mul_of_nonneg_left (minc i hi.le) δ0.le
      dsimp [d,l]; nlinarith [mul_nonneg δ0.le (mu0 i).le]) (by
      nlinarith [mul_le_mul_of_nonneg_right (H2 i hi.le) (sq_nonneg δ)]) (by
      change d i*u+2*ζ ≤ d (i+1)
      have prod := mul_le_mul_of_nonneg_left u1 (mu0 i).le
      have kζ := mul_le_mul_of_nonneg_right K4 ζ0.le
      dsimp only [d,margin] at prod ⊢
      push_cast; rw [pow_succ]; linarith) (by
      change l (i+1)+2*ζ+ζ*k ≤ l i*u
      have prod := mul_le_mul_of_nonneg_left u1 (mu0 i).le
      dsimp only [l,margin] at prod ⊢
      rw [pow_succ,Nat.cast_succ]; dsimp [K] at *; linarith) (by
      change H i*q+ζ ≤ H (i+1)
      have p := mul_le_mul_of_nonneg_left q1 (show 0 ≤ (i:ℝ)*ζ by positivity)
      dsimp [H]; rw [pow_succ,Nat.cast_succ]; linarith)
  have all := (eventually_all_finset (range m)).mpr (fun i hi => step i (mem_range.mp hi))
  refine ⟨margin 0,mu0 0,?_,?_⟩
  · have cmp := minc 0 (Nat.zero_le _)
    simp only [pow_zero,mul_one] at cmp
    linarith [part 0 (Nat.zero_le _),mu0 0]
  filter_upwards [all] with N valid
  let st (j : ℕ) := scaled N (d (m-j)) (l (m-j)) (H (m-j))
  let r (j : ℕ) := rates (st (j+1)).cap δ (ζ*N) ((32*δ^2)*N) (ζ*N) (ζ*N)
  refine ⟨m,st,r,?_,by simp [st,scaled,d],by simp [st,scaled,l],by simp [st,scaled,H],?_⟩
  · intro j hj
    have index : m-(j+1)+1 = m-j := by omega
    have h := valid (m-(j+1)) (mem_range.mpr (by omega))
    simpa only [st,r,index] using h
  · change H (m-0)*N+(∑ _j ∈ range m, ((32*δ^2)*N+ζ*N)) ≤ ε*N
    simp only [Nat.sub_zero,sum_const,card_range,nsmul_eq_mul]
    have loss : H m + (m:ℝ)*(32*δ^2+ζ) ≤ ε := by
      dsimp only [H]
      dsimp only [slack] at Rs
      linarith [small m le_rfl,part m le_rfl,mu0 m]
    linarith [mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg N)]

end KotzigNibbleProfile
