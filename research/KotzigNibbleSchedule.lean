import research.KotzigNibbleIteration

/-! # Scalar parameters for the rainbow matching nibble

Survive each coin with probability exp(-δ/D). The probability of retaining
a vertex is then exp(-δ), independently of the current maximum degree D.
The regular degree trajectory has multiplier exp(-2δ). The error budget
below has no large powers or implicit probability terms.
-/
namespace KotzigNibbleSchedule
open KotzigNibbleIteration

noncomputable def rates (D : ℕ) (δ z a b t : ℝ) : Rates :=
  ⟨Real.exp (-δ/D),z,a,b,t⟩

theorem admissible (v k : ℕ) (old new : State) (Dpos : 0 < old.cap)
    (δ z a b t : ℝ) (δ0 : 0 ≤ δ) (z0 : 0 < z) (a0 : 0 < a) (b0 : 0 < b) (t0 : 0 < t)
    (ord : old.low ≤ old.cap) (H : 0 ≤ old.sources)
    (budget : old.sources*(((old.cap:ℝ)-old.low)*(δ/old.cap)+3*δ^2)/a +
      v*(6*k*δ*old.cap/z^2)/b + 3*δ*old.sources/t^2 < 1)
    (upper : (old.cap:ℝ)*Real.exp (-2*δ)+(z+3*k*δ) ≤ new.cap)
    (lower : (new.low:ℝ)+(z+3*k*δ)+b*k ≤ old.low*Real.exp (-2*δ))
    (size : old.sources*Real.exp (-δ)+t ≤ new.sources) :
    Admissible v k old new (rates old.cap δ z a b t) := by
  let D : ℝ := old.cap
  let s := Real.exp (-δ/D)
  have d0 : 0 < D := by dsimp [D]; exact_mod_cast Dpos
  have s0 : 0 ≤ s := (Real.exp_pos _).le
  have s1 : s ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) d0.le)
  have gap : 1-s ≤ δ/D := by dsimp [s]; rw [neg_div]; linarith [Real.add_one_le_exp (-(δ/D))]
  have prod : (1-s)*D ≤ δ := (le_div_iff₀ d0).mp gap
  have sp : 0 ≤ 1-s := sub_nonneg.mpr s1
  have survival : s^old.cap = Real.exp (-δ) := by
    dsimp [s]
    rw [← Real.exp_nat_mul]
    congr 1
    change D*(-δ/D) = -δ
    field_simp
  have drift : s^(2*old.cap) = Real.exp (-2*δ) := by
    rw [Nat.mul_comm,pow_mul,survival,← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have err : (1-s)*(3*k)*D ≤ 3*k*δ := by
    linarith [mul_le_mul_of_nonneg_left prod (show 0 ≤ (3:ℝ)*k by positivity)]
  refine ⟨s0,s1,z0,a0,b0,t0,ord,?_,?_,?_,?_⟩
  · change old.sources*((D-old.low)*(1-s)+3*D^2*(1-s)^2)/a +
      v*((1-s)*(3*k)*(D*(2*D))/z^2)/b + (1-s)*3*(old.sources*D)/t^2 < 1
    apply lt_of_le_of_lt _ budget
    have dlow : 0 ≤ D-old.low := sub_nonneg.mpr (Nat.cast_le.mpr ord)
    have x₁ := mul_le_mul_of_nonneg_left gap dlow
    have x₂ := pow_le_pow_left₀ (mul_nonneg sp d0.le) prod 2
    have aa : (D-old.low)*(1-s)+3*D^2*(1-s)^2 ≤ (D-old.low)*(δ/D)+3*δ^2 := by
      linarith
    have bb : (1-s)*(3*k)*(D*(2*D)) ≤ 6*k*δ*D := by
      linarith [mul_le_mul_of_nonneg_left prod (show 0 ≤ (6:ℝ)*k*D by positivity)]
    have cc : (1-s)*3*(old.sources*D) ≤ 3*δ*old.sources := by
      linarith [mul_le_mul_of_nonneg_left prod (show 0 ≤ 3*old.sources by positivity)]
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left aa H) a0.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bb (sq_nonneg z))
        (Nat.cast_nonneg _)) b0.le)) (div_le_div_of_nonneg_right cc (sq_nonneg t))
  · change D*s^(2*old.cap)+(z+(1-s)*(3*k)*D) ≤ _
    rw [drift]; dsimp only [D] at *; linarith
  · change (new.low:ℝ)+(z+(1-s)*(3*k)*D)+b*k ≤ old.low*s^(2*old.cap)
    rw [drift]; dsimp only [D] at *; linarith
  · change old.sources*s^old.cap+t ≤ _
    rwa [survival]

end KotzigNibbleSchedule
