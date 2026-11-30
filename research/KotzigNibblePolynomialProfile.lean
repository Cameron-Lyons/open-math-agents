import research.KotzigNibblePolynomialMargin
import research.KotzigNibbleFinite

/-! # A polynomial host-size gate for the matching nibble
The tolerance is explicit, so the theorem applies when density and error
tolerance vary with the size of the host. -/
namespace KotzigNibblePolynomialProfile
open KotzigNibblePolynomialMargin KotzigNibbleIteration Finset

theorem profile (N k : ℕ) (c ε : ℝ) (c0 : 0 < c) (c1 : c ≤ 1)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (large : 72*((k:ℝ)+4)^4 ≤ (tolerance c ε)^3*N) :
    0 < tolerance c ε ∧ tolerance c ε < c ∧
    ∃ (m : ℕ) (st : ℕ → State) (r : ℕ → Rates),
      (∀ j < m, Admissible N k (st (j+1)) (st j) (r j)) ∧
      (st m).cap = ⌈(c+tolerance c ε)*N⌉₊ ∧
      (st m).low = ⌊(c-tolerance c ε)*N⌋₊ ∧
      (st m).sources = N ∧
      (st 0).sources + ∑ j ∈ range m, ((r j).a+(r j).b) ≤ ε*N := by
  obtain ⟨m,δ,ζ,δ0,δ1,ζ0,ζ1,zeq,loss,budget⟩ := parameters k c ε c0 c1 ε0 ε1
  let K : ℝ := k+4
  have K4 : 4 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have K0 : 0 < K := by linarith
  have gate : 72*K ≤ ζ^3*N := by
    apply (mul_le_mul_iff_right₀ (pow_pos K0 3)).mp
    rw [← zeq] at large
    change 72*K^4 ≤ (K*ζ)^3*N at large
    nlinarith only [large]
  have N0 : 0 < N := by
    by_contra h
    have nz : N=0 := by omega
    simp only [nz,Nat.cast_zero,mul_zero] at gate
    linarith
  have higher : ζ^3 ≤ ζ^2 := pow_le_pow_of_le_one ζ0.le ζ1 (by norm_num)
  have lower : ζ^2 ≤ ζ := by simpa using pow_le_pow_of_le_one ζ0.le ζ1 (show 1 ≤ 2 by norm_num)
  have gate2 : 72*K ≤ ζ^2*N := gate.trans (mul_le_mul_of_nonneg_right higher (Nat.cast_nonneg N))
  have gate1 : 72*K ≤ ζ*N := gate2.trans (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg N))
  have rounding : 4 ≤ δ*(c*(Real.exp (-2*δ))^m)*N := by
    have drift := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp budget).2).2).1
    have factor : 1 ≤ 4*((m:ℝ)+1)*K := by
      have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (m:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) m]) K0.le
      nlinarith only [h,K4]
    have h := mul_le_mul_of_nonneg_right factor ζ0.le
    have h' := mul_le_mul_of_nonneg_right (le_trans (by simpa using h) drift) (Nat.cast_nonneg N)
    nlinarith only [h',gate1,K4]
  have room : 1+3*k*δ ≤ ζ*N := by
    have h := mul_le_mul_of_nonneg_left δ1 (show (0:ℝ) ≤ 3*k by positivity)
    dsimp [K] at gate1
    nlinarith only [h,gate1,show (0:ℝ) ≤ k by positivity]
  have variance : 24*k*δ*(c+2) ≤ ζ^3*N := by
    have h : 24*k*δ*(c+2) ≤ 24*(k:ℝ)*3 := by
      have hδ : 24*(k:ℝ)*δ ≤ 24*k := by
        simpa using mul_le_mul_of_nonneg_left δ1 (show (0:ℝ) ≤ 24*k by positivity)
      exact mul_le_mul hδ (show c+2 ≤ 3 by linarith) (by linarith) (by positivity)
    dsimp [K] at gate
    linarith
  have sources : 24*δ ≤ ζ^2*N := by linarith
  obtain ⟨pos,lt,st,r,valid,cap,low,start,finish⟩ := KotzigNibbleFinite.profile N k m c ε δ ζ
    c0 ε0 δ0 ζ0 loss budget N0 rounding room variance sources
  rw [zeq] at pos lt cap low
  exact ⟨pos,lt,m,st,r,valid,cap,low,start,finish⟩

end KotzigNibblePolynomialProfile
