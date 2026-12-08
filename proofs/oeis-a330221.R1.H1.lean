import OMAReductions.R_oeis_a330221_R1
import Mathlib

/-!
# Proof of `oeis-a330221.R1.H1`: Prime Ideal Splitting in Imaginary Quadratic Fields

Proves that for any imaginary quadratic number field `K` (`finrank ℚ K = 2`, `discr K < 0`) and any
prime `p` satisfying the Kronecker splitting criterion `Splits (discr K) p`, there exists a prime
ideal `P` of `𝓞 K` with `P.absNorm = p` and `¬ P ^ 2 ≤ Ideal.span {(p : 𝓞 K)}`.

Proof outline:
1. Extract a `ℤ`-basis `b` of `𝓞 K` with `b 0 = 1` and `b 1 = ω` from `NumberField.RingOfIntegers.basis K`
   via Bézout's identity on the coordinates of `1` (which are coprime since `g ∣ 1` in `𝓞 K` implies
   `g^2 ∣ 1` via `Algebra.norm`). Thus `ω^2 - t*ω + n = 0` with `t^2 - 4*n = NumberField.discr K`.
2. From `Splits (discr K) p`, construct two distinct roots `r₁ ≠ r₂` of `X^2 - t*X + n = 0` in
   `ZMod p` (handling `p = 2` via `D % 8 = 1 ⇒ t odd, n even`, and odd `p` via `(t ± x) / 2`).
3. Define surjective ring homomorphisms `φ₁, φ₂ : 𝓞 K →+* ZMod p` sending `a + c*ω ↦ a + c*rᵢ`.
   Set `P := RingHom.ker φ₁`. Then `𝓞 K ⧸ P ≃+* ZMod p` is a field of cardinality `p`, giving
   `P.IsPrime` and `P.absNorm = p`. Lifting `r₁` to `a₁ : ℤ` yields `α := ω - a₁ ∈ P` with
   `φ₂ (α^2) = (r₂ - r₁)^2 ≠ 0`, so `α^2 ∈ P^2 \ (p)`.
-/

namespace OMA_A330221_H1

open OMA.S_oeis_a330221
open scoped NumberField Matrix

private lemma trace_sq_aux {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 2).trace = A.trace ^ 2 - 2 * A.det := by
  simp [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma discr_one_omega {S : Type*} [CommRing S] (b : Module.Basis (Fin 2) ℤ S) (ω : S)
    (hb0 : b 0 = 1) (hb1 : b 1 = ω) :
    Algebra.discr ℤ b = (Algebra.trace ℤ S ω) ^ 2 - 4 * Algebra.norm ℤ ω := by
  have hone : Algebra.trace ℤ S 1 = 2 := by
    simpa [two_nsmul] using Algebra.trace_algebraMap_of_basis b (1 : ℤ)
  have htrace : Algebra.trace ℤ S (ω * ω) =
      (Algebra.trace ℤ S ω) ^ 2 - 2 * Algebra.norm ℤ ω := by
    simp only [Algebra.trace_eq_matrix_trace b, Algebra.norm_eq_matrix_det b, map_mul]
    simpa only [pow_two] using trace_sq_aux (Algebra.leftMulMatrix b ω)
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, hb1, hone, htrace]
  ring

private lemma quad_rel_aux {S : Type*} [CommRing S] (b : Module.Basis (Fin 2) ℤ S) (x : S) :
    x ^ 2 - (Algebra.trace ℤ S x : S) * x + (Algebra.norm ℤ x : S) = 0 := by
  let _ : Module.Free ℤ S := Module.Free.of_basis b
  let _ : Module.Finite ℤ S := Module.Finite.of_basis b
  have h := Algebra.aeval_self_charpoly_lmul (R := ℤ) x
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℤ S x) b, ← Algebra.leftMulMatrix_apply b,
    Matrix.charpoly_fin_two, ← Algebra.trace_eq_matrix_trace b, ← Algebra.norm_eq_matrix_det b] at h
  simpa only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    eq_intCast (algebraMap ℤ S)] using h

/-- Construct a `ℤ`-basis `b` of `𝓞 K` with `b 0 = 1` and `b 1 = ω`. -/
private lemma exists_integral_basis_one (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ (ω : 𝓞 K) (b : Module.Basis (Fin 2) ℤ (𝓞 K)), b 0 = 1 ∧ b 1 = ω := by
  classical
  let b₀ := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_basis b₀, NumberField.RingOfIntegers.rank, hdeg]
  let e : Module.Basis (Fin 2) ℤ (𝓞 K) := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let u : ℤ := e.repr 1 0
  let v : ℤ := e.repr 1 1
  have h1_eq : (1 : 𝓞 K) = u • e 0 + v • e 1 := by
    have h := (e.sum_repr 1).symm
    simpa [Fin.sum_univ_two, u, v] using h
  have hgcd : Int.gcd u v = 1 := by
    set g : ℕ := Int.gcd u v
    obtain ⟨u', hu'⟩ := Int.gcd_dvd_left u v
    obtain ⟨v', hv'⟩ := Int.gcd_dvd_right u v
    let x : 𝓞 K := u' • e 0 + v' • e 1
    have hgx : (g : ℤ) • x = 1 := by
      dsimp only [x]
      rw [smul_add, smul_smul, smul_smul, ← hu', ← hv', ← h1_eq]
    have hnorm : Algebra.norm ℤ ((g : ℤ) • x) = (g : ℤ) ^ 2 * Algebra.norm ℤ x := by
      have hsc : (g : ℤ) • x = algebraMap ℤ (𝓞 K) (g : ℤ) * x := by
        rw [Algebra.smul_def]
      rw [hsc, map_mul]
      have h1 : Algebra.norm ℤ (algebraMap ℤ (𝓞 K) (g : ℤ)) = (g : ℤ) ^ 2 := by
        rw [Algebra.norm_eq_matrix_det e, Matrix.det_fin_two]
        have hcol : ∀ j : Fin 2,
            e.repr ((Algebra.lmul ℤ (𝓞 K) (algebraMap ℤ (𝓞 K) (g : ℤ))) (e j)) = (g : ℤ) • e.repr (e j) := by
          intro j; change e.repr ((algebraMap ℤ (𝓞 K) (g : ℤ)) * e j) = _; rw [← Algebra.smul_def, map_smul]
        simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, hcol]
        simp [sq]
      rw [h1]
    rw [hgx, map_one] at hnorm
    have hgdvd : (g : ℤ) ∣ 1 := ⟨(g : ℤ) * Algebra.norm ℤ x, by linarith⟩
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hgdvd)
  have hbez : (1 : ℤ) = u * Int.gcdA u v + v * Int.gcdB u v := by
    have h := Int.gcd_eq_gcd_ab u v
    rw [hgcd] at h
    simpa using h
  let r : ℤ := -Int.gcdB u v
  let s : ℤ := Int.gcdA u v
  have hdet : u * s - v * r = 1 := by dsimp only [r, s]; linarith
  let ω : 𝓞 K := r • e 0 + s • e 1
  have hω0 : e.repr ω 0 = r := by dsimp only [ω]; rw [map_add, map_smul, map_smul]; simp
  have hω1 : e.repr ω 1 = s := by dsimp only [ω]; rw [map_add, map_smul, map_smul]; simp
  let eqv : 𝓞 K ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun x => ![s * e.repr x 0 - r * e.repr x 1, -v * e.repr x 0 + u * e.repr x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [map_add] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> (dsimp; rw [map_smul]; simp; ring)
      invFun := fun c => c 0 • (1 : 𝓞 K) + c 1 • ω
      left_inv := fun x => by
        have hx : x = e.repr x 0 • e 0 + e.repr x 1 • e 1 := by
          simpa [Fin.sum_univ_two] using (e.sum_repr x).symm
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [h1_eq]
        dsimp only [ω]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h0 : (s * e.repr x 0 - r * e.repr x 1) * u + (-v * e.repr x 0 + u * e.repr x 1) * r =
            e.repr x 0 := by linear_combination e.repr x 0 * hdet
        have h1' : (s * e.repr x 0 - r * e.repr x 1) * v + (-v * e.repr x 0 + u * e.repr x 1) * s =
            e.repr x 1 := by linear_combination e.repr x 1 * hdet
        calc ((s * e.repr x 0 - r * e.repr x 1) * u) • e 0 +
              ((s * e.repr x 0 - r * e.repr x 1) * v) • e 1 +
              (((-v * e.repr x 0 + u * e.repr x 1) * r) • e 0 +
               ((-v * e.repr x 0 + u * e.repr x 1) * s) • e 1)
            = ((s * e.repr x 0 - r * e.repr x 1) * u + (-v * e.repr x 0 + u * e.repr x 1) * r) • e 0 +
              ((s * e.repr x 0 - r * e.repr x 1) * v + (-v * e.repr x 0 + u * e.repr x 1) * s) • e 1 := by
                rw [add_smul, add_smul]; abel
          _ = e.repr x 0 • e 0 + e.repr x 1 • e 1 := by rw [h0, h1']
          _ = x := hx.symm
      right_inv := fun c => by
        have h0 : e.repr (c 0 • (1 : 𝓞 K) + c 1 • ω) 0 = c 0 * u + c 1 * r := by
          rw [map_add, map_smul, map_smul]; simp [hω0, u]
        have h1' : e.repr (c 0 • (1 : 𝓞 K) + c 1 • ω) 1 = c 0 * v + c 1 * s := by
          rw [map_add, map_smul, map_smul]; simp [hω1, v]
        ext i; fin_cases i
        · change s * e.repr (c 0 • (1 : 𝓞 K) + c 1 • ω) 0 - r * e.repr (c 0 • (1 : 𝓞 K) + c 1 • ω) 1 = c 0
          rw [h0, h1']; linear_combination c 0 * hdet
        · change -v * e.repr (c 0 • (1 : 𝓞 K) + c 1 • ω) 0 + u * e.repr (c 0 • (1 : 𝓞 K) + c 1 • ω) 1 = c 1
          rw [h0, h1']; linear_combination c 1 * hdet }
  let b : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.Basis.ofEquivFun eqv
  refine ⟨ω, b, ?_, ?_⟩
  · apply eqv.injective
    ext i
    rw [← Module.Basis.ofEquivFun_repr_apply, Module.Basis.repr_self]
    fin_cases i
    · simp [eqv, u, v]; linear_combination -hdet
    · simp [eqv, u, v]; ring
  · apply eqv.injective
    ext i
    rw [← Module.Basis.ofEquivFun_repr_apply, Module.Basis.repr_self]
    fin_cases i
    · simp [eqv, hω0, hω1]; ring
    · simp [eqv, hω0, hω1]; linear_combination -hdet

/-- From `Splits (t^2 - 4*n) p`, construct two distinct roots of `X^2 - t*X + n` in `ZMod p`. -/
private lemma exists_two_roots {t n : ℤ} {p : ℕ} (hp : p.Prime)
    (hsplit : Splits (t ^ 2 - 4 * n) p) :
    ∃ r₁ r₂ : ZMod p, r₁ ≠ r₂ ∧
      r₁ ^ 2 - (t : ZMod p) * r₁ + (n : ZMod p) = 0 ∧
      r₂ ^ 2 - (t : ZMod p) * r₂ + (n : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold Splits at hsplit
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos rfl] at hsplit
    have ht_odd : t % 2 = 1 := by
      by_contra h
      have ht0 : t % 2 = 0 := by omega
      have hsq : t ^ 2 % 4 = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
        rw [hk, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
      omega
    have ht_sq : t ^ 2 % 8 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
      have heven : 2 ∣ k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (k + 1), by rw [hm]; ring⟩
        · exact ⟨k * (m + 1), by rw [hm]; ring⟩
      obtain ⟨m, hm⟩ := heven
      have h1 : t ^ 2 = 8 * m + 1 := by rw [hk]; linear_combination 4 * hm
      omega
    have hn_even : n % 2 = 0 := by omega
    have htZ : (t : ZMod 2) = 1 := by
      rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from Int.cast_one.symm, ZMod.intCast_eq_intCast_iff']
      omega
    have hnZ : (n : ZMod 2) = 0 := by
      rw [show (0 : ZMod 2) = ((0 : ℤ) : ZMod 2) from Int.cast_zero.symm, ZMod.intCast_eq_intCast_iff']
      omega
    refine ⟨0, 1, zero_ne_one, ?_, ?_⟩
    · simp [htZ, hnZ]
    · simp [htZ, hnZ]
  · rw [if_neg hp2] at hsplit
    obtain ⟨x, hx0, hxsq⟩ := hsplit
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2z
      have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
      have := (Nat.prime_two.eq_one_or_self_of_dvd p h2dvd).resolve_left hp.ne_one
      exact hp2 this
    let r₁ : ZMod p := ((t : ZMod p) + x) / 2
    let r₂ : ZMod p := ((t : ZMod p) - x) / 2
    have hne : r₁ ≠ r₂ := by
      intro hEq
      have hsub : r₁ - r₂ = 0 := sub_eq_zero.mpr hEq
      have hdiff : r₁ - r₂ = x := by
        dsimp only [r₁, r₂]
        field_simp [h2ne]
        ring
      exact hx0 (hdiff.symm.trans hsub)
    have hxsq' : x ^ 2 = (t : ZMod p) ^ 2 - 4 * (n : ZMod p) := by
      simpa using hxsq
    refine ⟨r₁, r₂, hne, ?_, ?_⟩
    · dsimp only [r₁]
      field_simp [h2ne]
      linear_combination hxsq'
    · dsimp only [r₂]
      field_simp [h2ne]
      linear_combination hxsq'

/-- Build a ring homomorphism `𝓞 K →+* ZMod p` from a `ℤ`-basis `(1, ω)` and a root `r` of
the minimal quadratic relation of `ω`. -/
private noncomputable def evalHom {S : Type*} [CommRing S] (b : Module.Basis (Fin 2) ℤ S)
    {ω : S} (hb0 : b 0 = 1) (hb1 : b 1 = ω) {t n : ℤ}
    (hquad : ω ^ 2 - (t : S) * ω + (n : S) = 0)
    {p : ℕ} (r : ZMod p) (hr : r ^ 2 - (t : ZMod p) * r + (n : ZMod p) = 0) :
    S →+* ZMod p where
  toFun x := (b.repr x 0 : ZMod p) + (b.repr x 1 : ZMod p) * r
  map_one' := by
    have h0 : b.repr 1 0 = 1 := by rw [← hb0, b.repr_self]; simp
    have h1 : b.repr 1 1 = 0 := by rw [← hb0, b.repr_self]; simp
    simp [h0, h1]
  map_zero' := by simp
  map_add' x y := by simp [map_add]; ring
  map_mul' x y := by
    have hx : x = (b.repr x 0 : S) + (b.repr x 1 : S) * ω := by
      have h := (b.sum_repr x).symm
      simpa [Fin.sum_univ_two, hb0, hb1, zsmul_eq_mul] using h
    have hy : y = (b.repr y 0 : S) + (b.repr y 1 : S) * ω := by
      have h := (b.sum_repr y).symm
      simpa [Fin.sum_univ_two, hb0, hb1, zsmul_eq_mul] using h
    have hω2 : ω ^ 2 = (t : S) * ω - (n : S) := by linear_combination hquad
    have hxy : x * y = ((b.repr x 0 * b.repr y 0 - b.repr x 1 * b.repr y 1 * n : ℤ) • b 0) +
        ((b.repr x 0 * b.repr y 1 + b.repr x 1 * b.repr y 0 + b.repr x 1 * b.repr y 1 * t : ℤ) • b 1) := by
      rw [hb0, hb1, zsmul_eq_mul, zsmul_eq_mul, mul_one]
      nth_rw 1 [hx, hy]
      push_cast
      linear_combination (b.repr x 1 : S) * (b.repr y 1 : S) * hω2
    have h0 : b.repr (x * y) 0 = b.repr x 0 * b.repr y 0 - b.repr x 1 * b.repr y 1 * n := by
      rw [hxy, map_add, map_smul, map_smul]; simp
    have h1 : b.repr (x * y) 1 =
        b.repr x 0 * b.repr y 1 + b.repr x 1 * b.repr y 0 + b.repr x 1 * b.repr y 1 * t := by
      rw [hxy, map_add, map_smul, map_smul]; simp
    rw [h0, h1]
    push_cast
    linear_combination -(b.repr x 1 : ZMod p) * (b.repr y 1 : ZMod p) * hr

lemma main_H1 : OMA.R_oeis_a330221_R1.H1 := by
  intro K _ _ hdeg _ p hp hsplit
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ω, b, hb0, hb1⟩ := exists_integral_basis_one K hdeg
  let t : ℤ := Algebra.trace ℤ (𝓞 K) ω
  let n : ℤ := Algebra.norm ℤ ω
  have hdisc : NumberField.discr K = t ^ 2 - 4 * n := by
    rw [← NumberField.discr_eq_discr K b]
    exact discr_one_omega b ω hb0 hb1
  have hquad : ω ^ 2 - (t : 𝓞 K) * ω + (n : 𝓞 K) = 0 := quad_rel_aux b ω
  rw [hdisc] at hsplit
  obtain ⟨r₁, r₂, hne, hr₁, hr₂⟩ := exists_two_roots hp hsplit
  let φ₁ : 𝓞 K →+* ZMod p := evalHom b hb0 hb1 hquad r₁ hr₁
  let φ₂ : 𝓞 K →+* ZMod p := evalHom b hb0 hb1 hquad r₂ hr₂
  have hφ₁_surj : Function.Surjective φ₁ := by
    intro z
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    refine ⟨(a : 𝓞 K), ?_⟩
    have ha : (a : 𝓞 K) = a • b 0 := by rw [hb0, zsmul_eq_mul, mul_one]
    change (b.repr (a : 𝓞 K) 0 : ZMod p) + (b.repr (a : 𝓞 K) 1 : ZMod p) * r₁ = (a : ZMod p)
    rw [ha, map_smul]; simp
  let P : Ideal (𝓞 K) := RingHom.ker φ₁
  have hP_prime : P.IsPrime := RingHom.ker_isPrime φ₁
  have hP_norm : P.absNorm = p := by
    rw [Ideal.absNorm_apply]
    have heqv : (𝓞 K ⧸ P) ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hφ₁_surj
    change Nat.card (𝓞 K ⧸ P) = p
    rw [Nat.card_congr heqv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hP_not : ¬ P ^ 2 ≤ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := by
    intro hle
    obtain ⟨a₁, ha₁⟩ := ZMod.intCast_surjective r₁
    let α : 𝓞 K := ω - (a₁ : 𝓞 K)
    have hφ₁_ω : φ₁ ω = r₁ := by
      change (b.repr ω 0 : ZMod p) + (b.repr ω 1 : ZMod p) * r₁ = r₁
      rw [← hb1]; simp
    have hφ₂_ω : φ₂ ω = r₂ := by
      change (b.repr ω 0 : ZMod p) + (b.repr ω 1 : ZMod p) * r₂ = r₂
      rw [← hb1]; simp
    have hαP : α ∈ P := by
      show φ₁ α = 0
      dsimp only [α]
      rw [map_sub, hφ₁_ω, map_intCast, ha₁, sub_self]
    have hα2P : α ^ 2 ∈ P ^ 2 := by
      rw [pow_two, pow_two]
      exact Ideal.mul_mem_mul hαP hαP
    have hα2_span : α ^ 2 ∈ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := hle hα2P
    rw [Ideal.mem_span_singleton] at hα2_span
    obtain ⟨β, hβ⟩ := hα2_span
    have hφ₂_zero : φ₂ (α ^ 2) = 0 := by
      rw [hβ, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hφ₂_val : φ₂ (α ^ 2) = (r₂ - r₁) ^ 2 := by
      rw [map_pow]
      dsimp only [α]
      rw [map_sub, hφ₂_ω, map_intCast, ha₁]
    have hsq0 : (r₂ - r₁) ^ 2 = 0 := hφ₂_val.symm.trans hφ₂_zero
    exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
  exact ⟨P, hP_prime, hP_norm, hP_not⟩

end OMA_A330221_H1

theorem OMA.solution : OMA.R_oeis_a330221_R1.H1 := OMA_A330221_H1.main_H1
