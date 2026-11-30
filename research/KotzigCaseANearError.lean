import research.KotzigCaseANearScales
import research.KotzigThresholdTails
import research.KotzigAnchoredCompletionFinite

/-! # Vanishing of the complete finite near-embedding error -/
namespace KotzigCaseANearError
open Filter Topology KotzigThreshold KotzigCaseANearScales KotzigAnchoredCompletionFinite

noncomputable def error (n : ℕ) : ℝ :=
  (14*(n:ℝ)+4)*Real.exp (-(q n)^2*n/(131072*(d n:ℝ)^12))+
  (2*Real.exp (-((beta n)^2/1048576)^2*n)+n*Real.exp (-(beta n/16)^2*d n))+
  2*matchingError n ((d n)^8) (q n)+(2*(n:ℝ)+1)^2*Real.exp (1-(q n)^5*n/64)

theorem matching_error :
    Tendsto (fun n => matchingError n ((d n)^8) (q n)) atTop (𝓝 0) := by
  have c0 : 0 < coefficient := by dsimp [coefficient]; positivity
  have reg := KotzigThresholdTails.regularity 56376 1024 (coefficient^3/54) (by positivity)
  have res := KotzigThresholdTails.linear_concentration 2088 1024 (1/8) (by norm_num)
  have total := (reg.const_mul 4).add (res.const_mul 2)
  simp only [mul_zero,add_zero] at total
  apply total.congr
  intro n
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have κ : (KotzigMatchingScale.scale (q n/((d n)^8:ℕ)))^3/54=
      (coefficient^3/54)/(scale n:ℝ)^56376 := by
    rw [matching_scale]
    simp only [div_pow,← pow_mul]
    ring
  have reserve : -((q n/((d n)^8:ℕ))*(q n/((d n)^8:ℕ))*n)/8=
      -(1/8:ℝ)*n/(scale n:ℝ)^2088 := by
    rw [(identities n).2.2.1]
    field_simp
    <;> ring
  unfold matchingError
  simp only [κ,reserve]
  simp only [d,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,← pow_mul]
  ring

theorem exponents (n : ℕ) :
    -(q n)^2*n/(131072*(d n:ℝ)^12)=-(1/131072:ℝ)*n/(scale n:ℝ)^1576 ∧
    -((beta n)^2/1048576)^2*n=-(1/(1048576^2):ℝ)*n/(scale n:ℝ)^32 ∧
    -(beta n/16)^2*d n=-(1/256:ℝ)*(scale n:ℝ)^112 ∧
    1-(q n)^5*n/64=1-(1/64:ℝ)*n/(scale n:ℝ)^100 := by
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  dsimp [q,beta,d]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- Every term of the finite near-embedding bound tends to zero for the
explicit catalogue-scale choices d=D^128, q=D^-20, beta=D^-8. -/
theorem tendsto_error : Tendsto error atTop (𝓝 0) := by
  have s1 := KotzigThresholdDecay.concentration 1576 1 (1/131072) (by norm_num)
  have s0 := KotzigThresholdDecay.concentration 1576 0 (1/131072) (by norm_num)
  have small := (s1.const_mul 14).add (s0.const_mul 4)
  have star := KotzigThresholdDecay.concentration 32 0 (1/(1048576^2)) (by norm_num)
  have leaves := KotzigThresholdTails.stars 112 1 (by decide) (1/256) (by norm_num)
  have p2 := KotzigThresholdDecay.concentration 100 2 (1/64) (by norm_num)
  have p1 := KotzigThresholdDecay.concentration 100 1 (1/64) (by norm_num)
  have p0 := KotzigThresholdDecay.concentration 100 0 (1/64) (by norm_num)
  have path := (((p2.const_mul 4).add (p1.const_mul 4)).add p0).const_mul (Real.exp 1)
  have total := ((small.add ((star.const_mul 2).add leaves)).add (matching_error.const_mul 2)).add path
  simp only [mul_zero,add_zero] at total
  apply total.congr
  intro n
  unfold error
  rw [(exponents n).1,(exponents n).2.1,(exponents n).2.2.1,(exponents n).2.2.2]
  have pathid : Real.exp (1-(1/64:ℝ)*n/(scale n:ℝ)^100) =
      Real.exp 1*Real.exp (-(1/64:ℝ)*n/(scale n:ℝ)^100) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [pathid]
  simp only [pow_zero,pow_one,one_mul]
  ring

end KotzigCaseANearError
