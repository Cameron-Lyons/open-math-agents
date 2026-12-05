import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

/-!
# Parameterization of split cubics with square discriminant

We prove hypothesis `H1` of reduction `ABC.abc.variants.lt_constant_mul.R1.H2.R1`.
Given integers `r, s, t` with `r + s + t = 0`, `r * s + s * t + t * r = -3 * X`,
`r * s * t = Y`, and `Y ^ 2 + 27 * z ^ 2 = 4 * X ^ 3` with `0 < z` and `X.Coprime z`,
we sort the three roots as `u ≤ v ≤ w`, show `3 ∣ v - u` and `3 ∣ w - v`, and set
`a = (v - u) / 3` and `b = (w - v) / 3`. Then `X = a ^ 2 + a * b + b ^ 2`,
`z = a * b * (a + b)`, `0 < a`, `0 < b`, and `a.Coprime b`.
-/

namespace OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H1

private lemma sort3 (r s t : ℤ) :
    ∃ u v w : ℤ, u ≤ v ∧ v ≤ w ∧
      u + v + w = r + s + t ∧
      u * v + v * w + w * u = r * s + s * t + t * r ∧
      u * v * w = r * s * t := by
  rcases le_total r s with hrs | hsr
  · rcases le_total s t with hst | hts
    · exact ⟨r, s, t, hrs, hst, by ring, by ring, by ring⟩
    · rcases le_total r t with hrt | htr
      · exact ⟨r, t, s, hrt, hts, by ring, by ring, by ring⟩
      · exact ⟨t, r, s, htr, hrs, by ring, by ring, by ring⟩
  · rcases le_total r t with hrt | htr
    · exact ⟨s, r, t, hsr, hrt, by ring, by ring, by ring⟩
    · rcases le_total s t with hst | hts
      · exact ⟨s, t, r, hst, htr, by ring, by ring, by ring⟩
      · exact ⟨t, s, r, hts, hsr, by ring, by ring, by ring⟩

private lemma dvd_three_of_sq_eq_mul_three {d k : ℤ} (h : d ^ 2 = 3 * k) : (3 : ℤ) ∣ d := by
  have hdiv : d = 3 * (d / 3) + d % 3 := by omega
  have h0 : 0 ≤ d % 3 := Int.emod_nonneg d (by decide)
  have h3 : d % 3 < 3 := Int.emod_lt_of_pos d (by decide)
  have hrem : d % 3 = 0 := by
    have hcases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hcases with hr | hr | hr
    · exact hr
    · exfalso
      rw [hr] at hdiv
      have hsq : d ^ 2 = 3 * (3 * (d / 3) ^ 2 + 2 * (d / 3)) + 1 := by
        linear_combination (d + 3 * (d / 3) + 1) * hdiv
      omega
    · exfalso
      rw [hr] at hdiv
      have hsq : d ^ 2 = 3 * (3 * (d / 3) ^ 2 + 4 * (d / 3) + 1) + 1 := by
        linear_combination (d + 3 * (d / 3) + 2) * hdiv
      omega
  exact Int.dvd_of_emod_eq_zero hrem

end OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H1 := by
  intro X z Y hz hXz hdisc ⟨r, s, t, hsum0, hpair0, hprod0⟩
  obtain ⟨u, v, w, huv, hvw, hsum1, hpair1, hprod1⟩ :=
    OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H1.sort3 r s t
  have hsum : u + v + w = 0 := hsum1.trans hsum0
  have hpair : u * v + v * w + w * u = -3 * (X : ℤ) := hpair1.trans hpair0
  have hprod : u * v * w = Y := hprod1.trans hprod0
  have hvu_sq : (v - u) ^ 2 = 3 * ((X : ℤ) - u * v) := by
    linear_combination (v + u) * hsum - hpair
  have hwv_sq : (w - v) ^ 2 = 3 * ((X : ℤ) - v * w) := by
    linear_combination (w + v) * hsum - hpair
  obtain ⟨aZ, haZ⟩ :=
    OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H1.dvd_three_of_sq_eq_mul_three hvu_sq
  obtain ⟨bZ, hbZ⟩ :=
    OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H1.dvd_three_of_sq_eq_mul_three hwv_sq
  have ha0 : 0 ≤ aZ := by omega
  have hb0 : 0 ≤ bZ := by omega
  let a : ℕ := aZ.toNat
  let b : ℕ := bZ.toNat
  have ha_cast : (a : ℤ) = aZ := Int.toNat_of_nonneg ha0
  have hb_cast : (b : ℤ) = bZ := Int.toNat_of_nonneg hb0
  have hu : u = -2 * (a : ℤ) - (b : ℤ) := by omega
  have hv : v = (a : ℤ) - (b : ℤ) := by omega
  have hw : w = (a : ℤ) + 2 * (b : ℤ) := by omega
  have hXZ : (X : ℤ) = (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 := by
    have h3 : -3 * (X : ℤ) = -3 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) := by
      rw [← hpair, hu, hv, hw]
      ring
    linarith
  have hX : X = a ^ 2 + a * b + b ^ 2 := by exact_mod_cast hXZ
  have hY : Y = (-2 * (a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ)) * ((a : ℤ) + 2 * (b : ℤ)) := by
    rw [← hprod, hu, hv, hw]
  have hz_sq : (z : ℤ) ^ 2 = ((a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ))) ^ 2 := by
    have h27 : 27 * (z : ℤ) ^ 2 = 27 * ((a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ))) ^ 2 := by
      have hid : 4 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) ^ 3 -
          ((-2 * (a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ)) * ((a : ℤ) + 2 * (b : ℤ))) ^ 2 =
          27 * ((a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ))) ^ 2 := by ring
      linarith [hdisc, hXZ ▸ hdisc, hY ▸ hdisc, hid]
    linarith
  have hzZ : (z : ℤ) = (a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ)) := by
    have hnn1 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg z
    have hnn2 : (0 : ℤ) ≤ (a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ)) := by positivity
    nlinarith only [hz_sq, hnn1, hnn2]
  have hz_eq : z = a * b * (a + b) := by exact_mod_cast hzZ
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0' : a = 0 := by omega
    rw [ha0'] at hz_eq
    omega
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0' : b = 0 := by omega
    rw [hb0'] at hz_eq
    omega
  have hcop : a.Coprime b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdX : a.gcd b ∣ X := by
      rw [hX]
      exact dvd_add (dvd_add (dvd_pow (Nat.gcd_dvd_left a b) (by decide))
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b))
        (dvd_pow (Nat.gcd_dvd_right a b) (by decide))
    have hdz : a.gcd b ∣ z := by
      rw [hz_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b) (a + b)
    exact Nat.dvd_one.mp (hXz.gcd_eq_one ▸ Nat.dvd_gcd hdX hdz)
  exact ⟨a, b, ha_pos, hb_pos, hcop, hX, hz_eq⟩
