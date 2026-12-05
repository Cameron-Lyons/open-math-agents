import OMAReductions.R_oeis_a171749_R1

-- Step oeis-a171749.R1.H2: hypothesis H2 of reduction oeis-a171749.R1
-- Credit: @Cameron-Lyons
-- H2 := Irreducible (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X])

namespace OeisA171749H2Proof

open Polynomial

private noncomputable def f : ℤ[X] := C (4 : ℤ) * X ^ 2 + C 7 * X + C 2

private lemma f_coeff_zero : f.coeff 0 = 2 := by
  simp [f, coeff_X, coeff_C]

private lemma f_coeff_one : f.coeff 1 = 7 := by
  simp [f, coeff_X, coeff_C]

private lemma f_coeff_two : f.coeff 2 = 4 := by
  simp [f, coeff_X, coeff_C]

private lemma f_natDegree : f.natDegree = 2 := by
  unfold f
  rw [Polynomial.natDegree_quadratic (by norm_num : (4 : ℤ) ≠ 0)]

private lemma f_ne_zero : f ≠ 0 := by
  intro h
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp [f_coeff_zero] at this

private lemma eq_linear_of_natDegree_eq_one {p : ℤ[X]} (hp : p.natDegree = 1) :
    p = C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  match n with
  | 0 =>
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  | 1 =>
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  | n + 2 =>
    have hgt : p.natDegree < n + 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    have h1 : (1 : ℕ) ≠ n + 2 := by omega
    have h2 : n + 2 ≠ 0 := by omega
    simp [h1, h2]

private lemma unit_of_mul_eq_f_of_natDegree_zero {a b : ℤ[X]}
    (hab : f = a * b) (ha0 : a.natDegree = 0) : IsUnit a := by
  have haC : a = C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0
  let c : ℤ := a.coeff 0
  have hc0 : c ∣ 2 := by
    refine ⟨b.coeff 0, ?_⟩
    have h := congrArg (fun p : ℤ[X] => p.coeff 0) hab
    rw [f_coeff_zero, haC] at h
    simpa [c] using h
  have hc1 : c ∣ 7 := by
    refine ⟨b.coeff 1, ?_⟩
    have h := congrArg (fun p : ℤ[X] => p.coeff 1) hab
    rw [f_coeff_one, haC] at h
    simpa [c] using h
  have hc_one : c ∣ 1 := by
    have hsub := dvd_sub hc1 (dvd_mul_of_dvd_right hc0 3)
    simpa using hsub
  rw [haC]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_dvd_one.mpr hc_one)

private lemma sq_ne_seventeen (d : ℤ) : d ^ 2 ≠ 17 := by
  intro h
  rcases le_or_gt d 4 with hle | hgt
  · rcases le_or_gt (-4) d with hge | hlt
    · nlinarith
    · nlinarith
  · nlinarith

end OeisA171749H2Proof

theorem OMA.solution : OMA.R_oeis_a171749_R1.H2 := by
  open Polynomial OeisA171749H2Proof in
  change Irreducible f
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [f_natDegree] at h0
    omega
  · intro a b hab
    have ha_ne : a ≠ 0 := by
      rintro rfl
      simp [f_ne_zero] at hab
    have hb_ne : b ≠ 0 := by
      rintro rfl
      simp [f_ne_zero] at hab
    have hdeg : a.natDegree + b.natDegree = 2 := by
      have h := congrArg Polynomial.natDegree hab
      rw [f_natDegree, Polynomial.natDegree_mul ha_ne hb_ne] at h
      exact h.symm
    by_cases ha0 : a.natDegree = 0
    · exact Or.inl (unit_of_mul_eq_f_of_natDegree_zero hab ha0)
    · by_cases hb0 : b.natDegree = 0
      · exact Or.inr (unit_of_mul_eq_f_of_natDegree_zero (hab.trans (mul_comm a b)) hb0)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hb1 : b.natDegree = 1 := by omega
        have haL := eq_linear_of_natDegree_eq_one ha1
        have hbL := eq_linear_of_natDegree_eq_one hb1
        set a₁ : ℤ := a.coeff 1
        set a₀ : ℤ := a.coeff 0
        set b₁ : ℤ := b.coeff 1
        set b₀ : ℤ := b.coeff 0
        have hmul : f = C (a₁ * b₁) * X ^ 2 + C (a₁ * b₀ + a₀ * b₁) * X + C (a₀ * b₀) := by
          rw [hab, haL, hbL]
          simp only [map_mul, map_add]
          ring
        have h2 : a₁ * b₁ = 4 := by
          have h := congrArg (fun p : ℤ[X] => p.coeff 2) hmul
          rw [f_coeff_two] at h
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
          norm_num at h
          linarith
        have h1 : a₁ * b₀ + a₀ * b₁ = 7 := by
          have h := congrArg (fun p : ℤ[X] => p.coeff 1) hmul
          rw [f_coeff_one] at h
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
          norm_num at h
          linarith
        have h0 : a₀ * b₀ = 2 := by
          have h := congrArg (fun p : ℤ[X] => p.coeff 0) hmul
          rw [f_coeff_zero] at h
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
          norm_num at h
          linarith
        have hdisc : (a₁ * b₀ - a₀ * b₁) ^ 2 = 17 := by
          calc
            (a₁ * b₀ - a₀ * b₁) ^ 2 = (a₁ * b₀ + a₀ * b₁) ^ 2 - 4 * (a₁ * b₁) * (a₀ * b₀) := by
              ring
            _ = 7 ^ 2 - 4 * 4 * 2 := by rw [h1, h2, h0]
            _ = 17 := by norm_num
        exact sq_ne_seventeen (a₁ * b₀ - a₀ * b₁) hdisc
