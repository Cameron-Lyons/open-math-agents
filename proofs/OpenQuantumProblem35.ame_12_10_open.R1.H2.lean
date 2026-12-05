import OMAReductions.R_OpenQuantumProblem35_ame_12_10_open_R1

/-!
# Heisenberg–Weyl character criterion for maximally mixed reductions

We prove hypothesis `H2` of reduction `OpenQuantumProblem35.ame_12_10_open.R1`:
if a normalized `n`-qudit state `ψ` of local dimension `d ≥ 2` has vanishing expectation value
for every nontrivial Heisenberg–Weyl operator `X^a Z^b` supported on the first `m ≤ n` parties,
then its reduced density matrix `reducedDensityFirst m hm ψ` is maximally mixed.

The proof splits `Config n d ≃ Config m d × Config (n - m) d` via `combineFirst`, rewrites each
Heisenberg–Weyl expectation as a finite Fourier transform of a diagonal of `reducedDensityFirst`,
and applies character orthogonality on `Fin m → Fin d` to recover every matrix entry directly.
-/

namespace OMA.Proof_OpenQuantumProblem35_ame_12_10_open_R1_H2

open scoped BigOperators
open OpenQuantumProblem35

private def splitConfigEquiv {n d m : ℕ} (hm : m ≤ n) :
    Config m d × Config (n - m) d ≃ Config n d where
  toFun p := combineFirst (n := n) (d := d) m hm p.1 p.2
  invFun x := (fun i => x (leftIndex hm i), fun j => x (rightIndex hm j))
  left_inv p :=
    Prod.ext (funext fun i => combineFirst_leftIndex hm p.1 p.2 i)
      (funext fun j => combineFirst_rightIndex hm p.1 p.2 j)
  right_inv x := by
    funext i
    simp only [combineFirst]
    by_cases hi : i.1 < m
    · simp only [hi, dite_true, leftIndex]
    · simp only [hi, dite_false, rightIndex]
      congr 1
      apply Fin.ext
      dsimp
      omega

private def shiftConfig {m d : ℕ} (hd : 0 < d) (a y : Config m d) : Config m d :=
  fun i => ⟨((y i).1 + (a i).1) % d, Nat.mod_lt _ hd⟩

private lemma combineFirst_shift {n d m : ℕ} (hd : 0 < d) (hm : m ≤ n)
    (a y : Config m d) (z : Config (n - m) d) :
    (fun j : Fin n =>
      if hj : j.1 < m then
        ⟨((combineFirst (n := n) (d := d) m hm y z j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd⟩
      else combineFirst (n := n) (d := d) m hm y z j) =
    combineFirst (n := n) (d := d) m hm (shiftConfig hd a y) z := by
  funext j
  simp only [combineFirst, shiftConfig]
  by_cases hj : j.1 < m <;> simp [hj]

private lemma root_of_unity_sum {d : ℕ} (hd : 0 < d) (y v : Fin d) :
    (∑ c : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * (((c.1 * y.1 : ℕ) : ℂ)) / (d : ℂ)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (((c.1 * v.1 : ℕ) : ℂ)) / (d : ℂ)))) =
    if y = v then (d : ℂ) else 0 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  by_cases hyv : y = v
  · subst hyv
    rw [if_pos rfl]
    have h1 : ∀ c : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * (((c.1 * y.1 : ℕ) : ℂ)) / (d : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (((c.1 * y.1 : ℕ) : ℂ)) / (d : ℂ))) = 1 := by
      intro c
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp_rw [h1]
    simp
  · rw [if_neg hyv]
    let r : ℤ := (y.1 : ℤ) - (v.1 : ℤ)
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (d : ℂ))
    have hterm : ∀ c : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * (((c.1 * y.1 : ℕ) : ℂ)) / (d : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (((c.1 * v.1 : ℕ) : ℂ)) / (d : ℂ))) =
        ζ ^ c.1 := by
      intro c
      rw [← Complex.exp_add]
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      dsimp only [r]
      push_cast
      ring
    simp_rw [hterm]
    have hζd : ζ ^ d = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : (d : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) / (d : ℂ)) =
          (r : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hd0]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I r
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (r : ℂ) = (k : ℂ) * (d : ℂ) := by
        have h1' : 2 * Real.pi * Complex.I * (r : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := by
          exact (div_eq_iff hd0).mp hk
        have h2' : 2 * Real.pi * Complex.I * (r : ℂ) =
            2 * Real.pi * Complex.I * ((k : ℂ) * (d : ℂ)) := by
          calc 2 * Real.pi * Complex.I * (r : ℂ)
              = (k : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := h1'
            _ = 2 * Real.pi * Complex.I * ((k : ℂ) * (d : ℂ)) := by ring
        exact mul_left_cancel₀ h2pi h2'
      have hr_eq : r = k * (d : ℤ) := by exact_mod_cast hmul
      have hy_lt : (y.1 : ℤ) < d := Int.ofNat_lt.mpr y.2
      have hv_lt : (v.1 : ℤ) < d := Int.ofNat_lt.mpr v.2
      have hr_ne : r ≠ 0 := by
        intro h0
        apply hyv
        apply Fin.ext
        dsimp only [r] at h0
        omega
      have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0, zero_mul] at hr_eq
        exact hr_ne hr_eq
      have habs : |(r : ℤ)| < (d : ℤ) := by
        rw [abs_lt]
        dsimp only [r]
        constructor <;> omega
      have hkd : (d : ℤ) ≤ |k * (d : ℤ)| := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast hd : (0 : ℤ) < (d : ℤ))]
        have hk1 : 1 ≤ |k| := Int.one_le_abs hk_ne
        nlinarith
      rw [hr_eq] at habs
      omega
    have hgeom : (∑ c : Fin d, ζ ^ c.1) * (ζ - 1) = ζ ^ d - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun c => ζ ^ c)]
      exact geom_sum_mul ζ d
    rw [hζd, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

private lemma character_ortho {m d : ℕ} (hd : 0 < d) (y v : Config m d) :
    (∑ b : Config m d,
      (∏ i : Fin m,
        Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (v i).1 : ℕ) : ℂ) / (d : ℂ)))) *
      (∏ i : Fin m,
        Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)))) =
    if y = v then (d : ℂ) ^ m else 0 := by
  have hcombine : ∀ b : Config m d,
      (∏ i : Fin m,
        Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (v i).1 : ℕ) : ℂ) / (d : ℂ)))) *
      (∏ i : Fin m,
        Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ))) =
      ∏ i : Fin m,
        (Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)) *
         Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (v i).1 : ℕ) : ℂ) / (d : ℂ)))) := by
    intro b
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => mul_comm _ _
  simp_rw [hcombine]
  rw [← Fintype.prod_sum (fun (i : Fin m) (c : Fin d) =>
    Complex.exp (2 * Real.pi * Complex.I * (((c.1 * (y i).1 : ℕ) : ℂ)) / (d : ℂ)) *
    Complex.exp (-(2 * Real.pi * Complex.I * (((c.1 * (v i).1 : ℕ) : ℂ)) / (d : ℂ))))]
  simp_rw [root_of_unity_sum hd]
  by_cases hyv : y = v
  · subst hyv
    simp
  · rw [if_neg hyv]
    have hex : ∃ i : Fin m, y i ≠ v i := by
      by_contra hall
      push Not at hall
      exact hyv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    simp [hi₀]

private lemma norm_sq_sum_eq_one {n d : ℕ} {ψ : StateVector n d} (hψ : IsNormalized ψ) :
    (∑ x : Config n d, star (ψ x) * ψ x) = 1 := by
  have hnorm : ‖ψ‖ ^ 2 = 1 := (isNormalized_iff_norm_sq_eq_one ψ).mp hψ
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  have hterm : ∀ x : Config n d, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

end OMA.Proof_OpenQuantumProblem35_ame_12_10_open_R1_H2

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_12_10_open_R1.H2 := by
  open OpenQuantumProblem35 OMA.Proof_OpenQuantumProblem35_ame_12_10_open_R1_H2 in
  intro n d m hd hm ψ hnorm hweyl
  have hdpos : 0 < d := by omega
  have hdm_ne : ((d : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hdpos.ne')
  unfold HasMaximallyMixedFirstReduction
  ext u v
  rw [maximallyMixed_apply, card_config, Nat.cast_pow]
  let a : Config m d := fun i => ⟨(d + (u i).1 - (v i).1) % d, Nat.mod_lt _ hdpos⟩
  have hshift_uv : shiftConfig hdpos a v = u := by
    funext i
    apply Fin.ext
    dsimp only [shiftConfig, a]
    have hvlt : (v i).1 < d := (v i).2
    have hult : (u i).1 < d := (u i).2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : (v i).1 + (d + (u i).1 - (v i).1) = (u i).1 + d := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hult]
  let E : Config m d → ℂ := fun b =>
    ∑ x : Config n d,
      star (ψ x) *
        (∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I *
            (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
        ψ (fun j =>
          if hj : j.1 < m then
            ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hdpos⟩
          else x j)
  have hE_eq : ∀ b : Config m d,
      E b = ∑ y : Config m d,
        (∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ))) *
        reducedDensityFirst (n := n) (d := d) m hm ψ (shiftConfig hdpos a y) y := by
    intro b
    dsimp only [E]
    rw [← Equiv.sum_comp (splitConfigEquiv (n := n) (d := d) hm)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold reducedDensityFirst
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [splitConfigEquiv, Equiv.coe_fn_mk]
    simp_rw [combineFirst_leftIndex, combineFirst_shift hdpos hm a y z]
    ring
  let phase : Config m d → ℂ := fun b =>
    ∏ i : Fin m,
      Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (v i).1 : ℕ) : ℂ) / (d : ℂ)))
  have hS_inv : (∑ b : Config m d, phase b * E b) =
      (d : ℂ) ^ m * reducedDensityFirst (n := n) (d := d) m hm ψ u v := by
    simp_rw [hE_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ y : Config m d,
        (∑ b : Config m d, phase b *
          ((∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ))) *
            reducedDensityFirst (n := n) (d := d) m hm ψ (shiftConfig hdpos a y) y)) =
        (if y = v then (d : ℂ) ^ m else 0) *
          reducedDensityFirst (n := n) (d := d) m hm ψ (shiftConfig hdpos a y) y := by
      intro y
      have hassoc : ∀ b : Config m d,
          phase b *
            ((∏ i : Fin m,
              Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ))) *
              reducedDensityFirst (n := n) (d := d) m hm ψ (shiftConfig hdpos a y) y) =
          (phase b *
            (∏ i : Fin m,
              Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)))) *
            reducedDensityFirst (n := n) (d := d) m hm ψ (shiftConfig hdpos a y) y :=
        fun b => (mul_assoc _ _ _).symm
      simp_rw [hassoc, ← Finset.sum_mul]
      rw [character_ortho hdpos y v]
    simp_rw [hinner]
    rw [Finset.sum_eq_single v]
    · simp [hshift_uv]
    · intro y _ hyv
      simp [hyv]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  by_cases huv : u = v
  · rw [if_pos huv]
    have ha0 : ∀ i : Fin m, (a i).1 = 0 := by
      intro i
      dsimp only [a]
      rw [huv]
      have : d + (v i).1 - (v i).1 = d := by omega
      rw [this, Nat.mod_self]
    let b0 : Config m d := fun _ => ⟨0, hdpos⟩
    have hS_val : (∑ b : Config m d, phase b * E b) = 1 := by
      rw [Finset.sum_eq_single b0]
      · have hph0 : phase b0 = 1 := by
          dsimp only [phase, b0]
          simp
        have hE0 : E b0 = 1 := by
          dsimp only [E, b0]
          have harg : ∀ x : Config n d,
              (fun j : Fin n =>
                if hj : j.1 < m then
                  ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hdpos⟩
                else x j) = x := by
            intro x
            funext j
            by_cases hj : j.1 < m
            · simp only [hj, dite_true, ha0, add_zero]
              exact Fin.ext (Nat.mod_eq_of_lt (x j).2)
            · simp [hj]
          simp_rw [harg]
          simp only [zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero,
            Finset.prod_const_one, mul_one]
          exact norm_sq_sum_eq_one hnorm
        rw [hph0, hE0, one_mul]
      · intro b _ hbne
        have hex : ∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hbne
          funext i
          exact Fin.ext (hall i).2
        have hEb0 : E b = 0 := hweyl a b hex
        rw [hEb0, mul_zero]
      · intro hb; exact (hb (Finset.mem_univ b0)).elim
    rw [hS_val] at hS_inv
    apply mul_left_cancel₀ hdm_ne
    rw [← hS_inv, mul_inv_cancel₀ hdm_ne]
  · rw [if_neg huv]
    have ha_ne : ∃ i : Fin m, (a i).1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply huv
      rw [← hshift_uv]
      funext i
      apply Fin.ext
      dsimp only [shiftConfig]
      rw [hall i, add_zero, Nat.mod_eq_of_lt (v i).2]
    have hS_zero : (∑ b : Config m d, phase b * E b) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      obtain ⟨i, hi⟩ := ha_ne
      have hEb0 : E b = 0 := hweyl a b ⟨i, Or.inl hi⟩
      rw [hEb0, mul_zero]
    rw [hS_zero] at hS_inv
    exact (mul_eq_zero.mp hS_inv.symm).resolve_left hdm_ne
