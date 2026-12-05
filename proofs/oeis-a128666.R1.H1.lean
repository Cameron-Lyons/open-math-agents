import OMAReductions.R_oeis_a128666_R1

-- Step oeis-a128666.R1.H1: hypothesis H1 of reduction oeis-a128666.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ∃ p : ℕ, IsGenWilsonPrime n p

open OMA.S_oeis_a128666

private def prodModTree (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => if n = 0 then 1 else a % m
  | d + 1, a, n =>
    if n = 0 then 1
    else if n = 1 then a % m
    else
      let h := n / 2
      (prodModTree m d a h * prodModTree m d (a + h) (n - h)) % m

private lemma prodModTree_modEq (m : ℕ) :
    ∀ d a n : ℕ, n ≤ 2 ^ d →
      prodModTree m d a n ≡ ∏ i ∈ Finset.Ico a (a + n), i [MOD m] := by
  intro d
  induction d with
  | zero =>
    intro a n hn
    have h01 : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases h01 with rfl | rfl
    · simp [prodModTree, Nat.ModEq]
    · simp [prodModTree, Nat.ModEq]
  | succ d ih =>
    intro a n hn
    by_cases h0 : n = 0
    · subst h0; simp [prodModTree, Nat.ModEq]
    by_cases h1 : n = 1
    · subst h1; simp [prodModTree, Nat.ModEq]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hh1 : n / 2 ≤ 2 ^ d := by omega
    have hh2 : n - n / 2 ≤ 2 ^ d := by omega
    have hl := ih a (n / 2) hh1
    have hr := ih (a + n / 2) (n - n / 2) hh2
    have hmul := hl.mul hr
    have hsplit :
        (∏ i ∈ Finset.Ico a (a + n / 2), i) *
          (∏ i ∈ Finset.Ico (a + n / 2) (a + n / 2 + (n - n / 2)), i) =
        ∏ i ∈ Finset.Ico a (a + n), i := by
      rw [show a + n / 2 + (n - n / 2) = a + n by omega]
      exact Finset.prod_Ico_consecutive (fun i => i) (by omega) (by omega)
    rw [hsplit] at hmul
    unfold prodModTree
    simp only [h0, h1, ↓reduceIte]
    exact (Nat.mod_modEq _ m).trans hmul

private lemma factorial_eq_prod_Ico (n : ℕ) :
    n.factorial = ∏ i ∈ Finset.Ico 1 (1 + n), i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, ih, show 1 + (n + 1) = (1 + n) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega)]
    ring

private lemma int_dvd_of_mod_eq_one {m c F : ℕ} (h : (c * F) % m = 1) :
    (m : ℤ) ∣ (c : ℤ) * (F : ℤ) - 1 := by
  have hdiv : c * F = m * (c * F / m) + 1 := by
    have := Nat.div_add_mod (c * F) m
    omega
  refine ⟨(c * F / m : ℕ), ?_⟩
  have hint : (c : ℤ) * (F : ℤ) = (m : ℤ) * (c * F / m : ℕ) + 1 := by exact_mod_cast hdiv
  linarith

private lemma step_chunk {m a b n acc r acc' : ℕ}
    (ha : 1 ≤ a) (hb : b = a + n) (hn : n ≤ 2 ^ 9)
    (hacc : (∏ i ∈ Finset.Ico 1 a, i) ≡ acc [MOD m])
    (hr : prodModTree m 9 a n = r)
    (hnext : (acc * r) % m = acc') :
    (∏ i ∈ Finset.Ico 1 b, i) ≡ acc' [MOD m] := by
  subst hb
  have hsplit :
      (∏ i ∈ Finset.Ico 1 (a + n), i) =
        (∏ i ∈ Finset.Ico 1 a, i) * (∏ i ∈ Finset.Ico a (a + n), i) :=
    (Finset.prod_Ico_consecutive (fun i => i) ha (by omega)).symm
  rw [hsplit]
  have hseg : (∏ i ∈ Finset.Ico a (a + n), i) ≡ r [MOD m] :=
    hr ▸ (prodModTree_modEq m 9 a n hn).symm
  have hmul : (∏ i ∈ Finset.Ico 1 a, i) * (∏ i ∈ Finset.Ico a (a + n), i) ≡
      acc * r [MOD m] := hacc.mul hseg
  exact hmul.trans (hnext ▸ (Nat.mod_modEq (acc * r) m).symm)

private lemma wilson_four_finish (F : ℕ) (hF : F ≡ 90636701 [MOD 108764041]) :
    ((10429 : ℕ) : ℤ) ^ 2 ∣ (((4 - 1).factorial * F : ℕ) : ℤ) - (-1 : ℤ) ^ 4 := by
  have h6 : (6 * F) % 108764041 = 1 := by
    have hmul := hF.mul_left 6
    change (6 * F) % 108764041 = (6 * 90636701) % 108764041 at hmul
    exact hmul.trans (by decide)
  have hdvd : ((108764041 : ℕ) : ℤ) ∣ (6 : ℤ) * (F : ℤ) - 1 := int_dvd_of_mod_eq_one h6
  have hsq : ((10429 : ℕ) : ℤ) ^ 2 = ((108764041 : ℕ) : ℤ) := by norm_num
  have hf3 : ((4 - 1).factorial : ℤ) = (6 : ℤ) := by norm_num
  have hpow : (-1 : ℤ) ^ 4 = (1 : ℤ) := by norm_num
  rw [Nat.cast_mul, hsq, hf3, hpow]
  exact hdvd

private lemma wilson_four : IsGenWilsonPrime 4 10429 := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h0 : (∏ i ∈ Finset.Ico 1 1, i) ≡ 1 [MOD 108764041] := by simp [Nat.ModEq]
  have h1 := step_chunk (b := 501) (n := 500) (by decide) (by decide) (by decide) h0 (r := 36998716) rfl (acc' := 36998716) rfl
  have h2 := step_chunk (b := 1001) (n := 500) (by decide) (by decide) (by decide) h1 (r := 58524752) rfl (acc' := 21453504) rfl
  have h3 := step_chunk (b := 1501) (n := 500) (by decide) (by decide) (by decide) h2 (r := 88566467) rfl (acc' := 26317998) rfl
  have h4 := step_chunk (b := 2001) (n := 500) (by decide) (by decide) (by decide) h3 (r := 108407601) rfl (acc' := 2565089) rfl
  have h5 := step_chunk (b := 2501) (n := 500) (by decide) (by decide) (by decide) h4 (r := 106021629) rfl (acc' := 1025089) rfl
  have h6 := step_chunk (b := 3001) (n := 500) (by decide) (by decide) (by decide) h5 (r := 62423003) rfl (acc' := 94244778) rfl
  have h7 := step_chunk (b := 3501) (n := 500) (by decide) (by decide) (by decide) h6 (r := 72827887) rfl (acc' := 24435949) rfl
  have h8 := step_chunk (b := 4001) (n := 500) (by decide) (by decide) (by decide) h7 (r := 71594100) rfl (acc' := 68051859) rfl
  have h9 := step_chunk (b := 4501) (n := 500) (by decide) (by decide) (by decide) h8 (r := 81841398) rfl (acc' := 21031795) rfl
  have h10 := step_chunk (b := 5001) (n := 500) (by decide) (by decide) (by decide) h9 (r := 81229051) rfl (acc' := 64556015) rfl
  have h11 := step_chunk (b := 5501) (n := 500) (by decide) (by decide) (by decide) h10 (r := 378324) rfl (acc' := 15648269) rfl
  have h12 := step_chunk (b := 6001) (n := 500) (by decide) (by decide) (by decide) h11 (r := 76807815) rfl (acc' := 25015102) rfl
  have h13 := step_chunk (b := 6501) (n := 500) (by decide) (by decide) (by decide) h12 (r := 81895613) rfl (acc' := 60539288) rfl
  have h14 := step_chunk (b := 7001) (n := 500) (by decide) (by decide) (by decide) h13 (r := 25734159) rfl (acc' := 23449990) rfl
  have h15 := step_chunk (b := 7501) (n := 500) (by decide) (by decide) (by decide) h14 (r := 66909215) rfl (acc' := 47191499) rfl
  have h16 := step_chunk (b := 8001) (n := 500) (by decide) (by decide) (by decide) h15 (r := 55745994) rfl (acc' := 35046964) rfl
  have h17 := step_chunk (b := 8501) (n := 500) (by decide) (by decide) (by decide) h16 (r := 13135081) rfl (acc' := 37299256) rfl
  have h18 := step_chunk (b := 9001) (n := 500) (by decide) (by decide) (by decide) h17 (r := 33425400) rfl (acc' := 35810821) rfl
  have h19 := step_chunk (b := 9501) (n := 500) (by decide) (by decide) (by decide) h18 (r := 43761872) rfl (acc' := 18496171) rfl
  have h20 := step_chunk (b := 10001) (n := 500) (by decide) (by decide) (by decide) h19 (r := 98452343) rfl (acc' := 61328627) rfl
  have h21 := step_chunk (b := 10426) (n := 425) (by decide) (by decide) (by decide) h20 (r := 92782248) rfl (acc' := 90636701) rfl
  have hfact : (10425).factorial ≡ 90636701 [MOD 108764041] := by
    rw [factorial_eq_prod_Ico]
    exact h21
  have hsub : 10429 - 4 = 10425 := rfl
  rw [hsub]
  generalize (10425).factorial = F at hfact ⊢
  simpa using wilson_four_finish F hfact

theorem OMA.solution : OMA.R_oeis_a128666_R1.H1 := by
  intro n hn1 hn7
  interval_cases n
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide⟩
  · exact ⟨10429, wilson_four⟩
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide⟩
