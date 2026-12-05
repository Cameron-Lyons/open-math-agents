import OMAReductions.R_mo_512692_R1

/-!
# Proof of `mo-512692.R1.H1`

Over `ZMod p` with `p` an odd prime, completing the square `y ↦ y - h(x, z) / 2` transforms any
smooth genus-two model `y^2 + h(x, z) y = f_0(x, z)` into an isomorphic smooth normalized model
`y^2 = f(x, z)` with `f = f_0 + (h / 2)^2`.

We define the explicit degree-6 polynomial square `sqForm r` of `r = 2⁻¹ • M.h`, verify the
evaluation and partial-derivative product rules `evalForm (sqForm r) = (evalForm r)^2` and
`∂(sqForm r) = 2 * evalForm r * ∂r`, and deduce both `Isomorphic M ⟨0, f⟩` and `IsSmooth ⟨0, f⟩`.
-/

namespace OMA.Proof_mo_512692_R1_H1

open OMA.S_mo_512692

/-- Square of a binary cubic form as a binary sextic form. -/
private def sqForm {K : Type*} [CommRing K] (r : BinaryForm K 3) : BinaryForm K 6 :=
  fun k =>
    match k.val with
    | 0 => r 0 * r 0
    | 1 => 2 * r 0 * r 1
    | 2 => 2 * r 0 * r 2 + r 1 * r 1
    | 3 => 2 * r 0 * r 3 + 2 * r 1 * r 2
    | 4 => 2 * r 1 * r 3 + r 2 * r 2
    | 5 => 2 * r 2 * r 3
    | _ => r 3 * r 3

private lemma evalForm_zero {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L) (x z : L) :
    evalForm ι (0 : BinaryForm K d) x z = 0 := by
  simp [evalForm]

private lemma derivativeX_zero {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L) (x z : L) :
    derivativeX ι (0 : BinaryForm K d) x z = 0 := by
  simp [derivativeX]

private lemma derivativeZ_zero {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L) (x z : L) :
    derivativeZ ι (0 : BinaryForm K d) x z = 0 := by
  simp [derivativeZ]

private lemma evalForm_add {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (f g : BinaryForm K d) (x z : L) :
    evalForm ι (fun j => f j + g j) x z = evalForm ι f x z + evalForm ι g x z := by
  simp only [evalForm, map_add, add_mul, Finset.sum_add_distrib]

private lemma derivativeX_add {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (f g : BinaryForm K d) (x z : L) :
    derivativeX ι (fun j => f j + g j) x z = derivativeX ι f x z + derivativeX ι g x z := by
  simp only [derivativeX, map_add, mul_add, add_mul, Finset.sum_add_distrib]

private lemma derivativeZ_add {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (f g : BinaryForm K d) (x z : L) :
    derivativeZ ι (fun j => f j + g j) x z = derivativeZ ι f x z + derivativeZ ι g x z := by
  simp only [derivativeZ, map_add, mul_add, add_mul, Finset.sum_add_distrib]

private lemma evalForm_sqForm {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (r : BinaryForm K 3) (x z : L) :
    evalForm ι (sqForm r) x z = (evalForm ι r x z) ^ 2 := by
  simp [evalForm, sqForm, Fin.sum_univ_seven, Fin.sum_univ_four]
  rw [map_ofNat]
  ring

private lemma derivativeX_sqForm {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (r : BinaryForm K 3) (x : L) :
    derivativeX ι (sqForm r) x 1 = 2 * evalForm ι r x 1 * derivativeX ι r x 1 := by
  simp [derivativeX, evalForm, sqForm, Fin.sum_univ_seven, Fin.sum_univ_four]
  rw [map_ofNat]
  ring

private lemma derivativeZ_sqForm {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (r : BinaryForm K 3) (z : L) :
    derivativeZ ι (sqForm r) 1 z = 2 * evalForm ι r 1 z * derivativeZ ι r 1 z := by
  simp [derivativeZ, evalForm, sqForm, Fin.sum_univ_seven, Fin.sum_univ_four]
  rw [map_ofNat]
  ring

private lemma evalForm_smul {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (c : K) (f : BinaryForm K d) (x z : L) :
    evalForm ι (fun j => c * f j) x z = ι c * evalForm ι f x z := by
  simp only [evalForm, map_mul, Finset.mul_sum, mul_assoc]

private lemma derivativeX_smul {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (c : K) (f : BinaryForm K d) (x z : L) :
    derivativeX ι (fun j => c * f j) x z = ι c * derivativeX ι f x z := by
  simp only [derivativeX, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma derivativeZ_smul {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (c : K) (f : BinaryForm K d) (x z : L) :
    derivativeZ ι (fun j => c * f j) x z = ι c * derivativeZ ι f x z := by
  simp only [derivativeZ, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

end OMA.Proof_mo_512692_R1_H1

open OMA.S_mo_512692 OMA.Proof_mo_512692_R1_H1

theorem OMA.solution : OMA.R_mo_512692_R1.H1 := by
  intro p hp hp2 M hM
  have hpPrime : p.Prime := hp.out
  have h2_ne_zmod : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdvd with h1 | h2
    · exact hpPrime.ne_one h1
    · exact hp2 h2
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have h2_ne_L : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have hmap : ι (2 : ZMod p) = (2 : AlgebraicClosure (ZMod p)) := map_ofNat ι 2
    rw [← hmap]
    exact fun h => h2_ne_zmod (ι.injective (by simpa using h))
  let r : BinaryForm (ZMod p) 3 := fun j => (2 : ZMod p)⁻¹ * M.h j
  let f : BinaryForm (ZMod p) 6 := fun k => M.f k + sqForm r k
  have h2r_eval : ∀ x z : AlgebraicClosure (ZMod p),
      2 * evalForm ι r x z = evalForm ι M.h x z := fun x z => by
    have hsm : evalForm ι r x z = ι (2 : ZMod p)⁻¹ * evalForm ι M.h x z := evalForm_smul ι _ M.h x z
    rw [hsm, ← mul_assoc, ← map_ofNat ι 2, ← map_mul, mul_inv_cancel₀ h2_ne_zmod, map_one, one_mul]
  have h2r_dx : ∀ x : AlgebraicClosure (ZMod p),
      2 * derivativeX ι r x 1 = derivativeX ι M.h x 1 := fun x => by
    have hsm : derivativeX ι r x 1 = ι (2 : ZMod p)⁻¹ * derivativeX ι M.h x 1 :=
      derivativeX_smul ι _ M.h x 1
    rw [hsm, ← mul_assoc, ← map_ofNat ι 2, ← map_mul, mul_inv_cancel₀ h2_ne_zmod, map_one, one_mul]
  have h2r_dz : ∀ z : AlgebraicClosure (ZMod p),
      2 * derivativeZ ι r 1 z = derivativeZ ι M.h 1 z := fun z => by
    have hsm : derivativeZ ι r 1 z = ι (2 : ZMod p)⁻¹ * derivativeZ ι M.h 1 z :=
      derivativeZ_smul ι _ M.h 1 z
    rw [hsm, ← mul_assoc, ← map_ofNat ι 2, ← map_mul, mul_inv_cancel₀ h2_ne_zmod, map_one, one_mul]
  have hf_eval : ∀ x z : AlgebraicClosure (ZMod p),
      evalForm ι f x z = evalForm ι M.f x z + (evalForm ι r x z) ^ 2 := fun x z => by
    rw [evalForm_add, evalForm_sqForm]
  have hf_dx : ∀ x : AlgebraicClosure (ZMod p),
      derivativeX ι f x 1 =
        derivativeX ι M.f x 1 + 2 * evalForm ι r x 1 * derivativeX ι r x 1 := fun x => by
    rw [derivativeX_add, derivativeX_sqForm]
  have hf_dz : ∀ z : AlgebraicClosure (ZMod p),
      derivativeZ ι f 1 z =
        derivativeZ ι M.f 1 z + 2 * evalForm ι r 1 z * derivativeZ ι r 1 z := fun z => by
    rw [derivativeZ_add, derivativeZ_sqForm]
  refine ⟨f, ?_, ?_⟩
  · -- Smoothness of ⟨0, f⟩
    constructor
    · intro x y' heq
      set s := evalForm ι r x 1
      let y := y' - s
      have heqM : equation ι M x 1 y = 0 := by
        simp only [equation, evalForm_zero, zero_mul, add_zero] at heq
        simp only [equation]
        have hh := h2r_eval x 1
        have hf' := hf_eval x 1
        linear_combination heq + hf' - y * hh
      rcases hM.1 x y heqM with h1 | h2
      · left
        rw [evalForm_zero, add_zero]
        have hh := h2r_eval x 1
        have : 2 * y + evalForm ι M.h x 1 = 2 * y' := by linear_combination -hh
        rwa [this] at h1
      · by_cases hy' : 2 * y' + evalForm ι (0 : BinaryForm (ZMod p) 3) x 1 = 0
        · right
          rw [evalForm_zero, add_zero] at hy'
          have hy0 : y' = 0 := (mul_eq_zero.mp hy').resolve_left h2_ne_L
          have hy_eq : y = -s := by dsimp [y]; rw [hy0, zero_sub]
          rw [derivativeX_zero, zero_mul, zero_sub]
          intro hneg
          have hf0 : derivativeX ι f x 1 = 0 := neg_eq_zero.mp hneg
          apply h2
          have hdx_h := h2r_dx x
          have hdx_f := hf_dx x
          change derivativeX ι M.h x 1 * y - derivativeX ι M.f x 1 = 0
          rw [hy_eq, ← hdx_h]
          linear_combination hdx_f - hf0
        · exact Or.inl hy'
    · intro z y' heq
      set s := evalForm ι r 1 z
      let y := y' - s
      have heqM : equation ι M 1 z y = 0 := by
        simp only [equation, evalForm_zero, zero_mul, add_zero] at heq
        simp only [equation]
        have hh := h2r_eval 1 z
        have hf' := hf_eval 1 z
        linear_combination heq + hf' - y * hh
      rcases hM.2 z y heqM with h1 | h2
      · left
        rw [evalForm_zero, add_zero]
        have hh := h2r_eval 1 z
        have : 2 * y + evalForm ι M.h 1 z = 2 * y' := by linear_combination -hh
        rwa [this] at h1
      · by_cases hy' : 2 * y' + evalForm ι (0 : BinaryForm (ZMod p) 3) 1 z = 0
        · right
          rw [evalForm_zero, add_zero] at hy'
          have hy0 : y' = 0 := (mul_eq_zero.mp hy').resolve_left h2_ne_L
          have hy_eq : y = -s := by dsimp [y]; rw [hy0, zero_sub]
          rw [derivativeZ_zero, zero_mul, zero_sub]
          intro hneg
          have hf0 : derivativeZ ι f 1 z = 0 := neg_eq_zero.mp hneg
          apply h2
          have hdz_h := h2r_dz z
          have hdz_f := hf_dz z
          change derivativeZ ι M.h 1 z * y - derivativeZ ι M.f 1 z = 0
          rw [hy_eq, ← hdz_h]
          linear_combination hdz_f - hf0
        · exact Or.inl hy'
  · -- Isomorphism M ≃ ⟨0, f⟩
    refine ⟨1, 0, 0, 1, 1, by simp, by simp, r, fun x z => ?_⟩
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, one_pow, evalForm_zero]
    constructor
    · have hh := h2r_eval x z
      linear_combination hh
    · exact hf_eval x z
