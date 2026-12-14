import OMAStatements.S_mo_425165
import Mathlib

namespace OMA.S_mo_425165

noncomputable def T (t : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x 0 + t * x 1 - t ^ 2 / 2 * x 2, x 1 - t * x 2, x 2]
  map_add' x y := by
    funext i
    fin_cases i
    · show (x 0 + y 0) + t * (x 1 + y 1) - t ^ 2 / 2 * (x 2 + y 2)
        = (x 0 + t * x 1 - t ^ 2 / 2 * x 2) + (y 0 + t * y 1 - t ^ 2 / 2 * y 2)
      ring
    · show (x 1 + y 1) - t * (x 2 + y 2) = (x 1 - t * x 2) + (y 1 - t * y 2)
      ring
    · show x 2 + y 2 = x 2 + y 2
      rfl
  map_smul' c x := by
    funext i
    fin_cases i
    · show c * x 0 + t * (c * x 1) - t ^ 2 / 2 * (c * x 2)
        = c * (x 0 + t * x 1 - t ^ 2 / 2 * x 2)
      ring
    · show c * x 1 - t * (c * x 2) = c * (x 1 - t * x 2)
      ring
    · show c * x 2 = c * x 2
      rfl

theorem T0 (t : ℝ) (x : Fin 3 → ℝ) : T t x 0 = x 0 + t * x 1 - t ^ 2 / 2 * x 2 := rfl
theorem T1 (t : ℝ) (x : Fin 3 → ℝ) : T t x 1 = x 1 - t * x 2 := rfl
theorem T2 (t : ℝ) (x : Fin 3 → ℝ) : T t x 2 = x 2 := rfl

theorem vec3_ext {x y : Fin 3 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem stepA (W : Submodule ℝ (Fin 3 → ℝ)) (hinv : ∀ t, ∀ v ∈ W, T t v ∈ W)
    (u : Fin 3 → ℝ) (hu : u ∈ W) (hu2 : u 2 ≠ 0) : W = ⊤ := by
  have hd1 : T 1 u - u ∈ W := W.sub_mem (hinv 1 u hu) hu
  have hd2 : T (-1) u - u ∈ W := W.sub_mem (hinv (-1) u hu) hu
  rw [eq_top_iff]
  intro x _
  have hx : x = ((x 2 / u 2 * u 0 + (x 2 / u 2 * u 1 - x 1) / u 2 * (u 1 - u 2 / 2) - x 0) / u 2)
        • ((T 1 u - u) + (T (-1) u - u))
      + ((x 2 / u 2 * u 1 - x 1) / u 2) • (T 1 u - u) + (x 2 / u 2) • u := by
    apply vec3_ext
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, T0, T1, T2]
      field_simp
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, T0, T1, T2]
      field_simp
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, T0, T1, T2]
      field_simp
      ring
  rw [hx]
  exact W.add_mem (W.add_mem (W.smul_mem _ (W.add_mem hd1 hd2)) (W.smul_mem _ hd1))
    (W.smul_mem _ hu)

theorem part2 :
    ∃ T : ℝ → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      (∀ t x y, lorentzForm (T t x) (T t y) = lorentzForm x y) ∧
      (T 0 = LinearMap.id ∧ ∀ s t, T (s + t) = (T s).comp (T t)) ∧
      (∃ L : Submodule ℝ (Fin 3 → ℝ),
        L ≠ ⊥ ∧ L ≠ ⊤ ∧ (∀ t, ∀ v ∈ L, T t v ∈ L) ∧ (∀ v ∈ L, lorentzForm v v = 0)) ∧
      (∀ W : Submodule ℝ (Fin 3 → ℝ),
        (∀ t, ∀ v ∈ W, T t v ∈ W) → IsNondegenerateOn lorentzForm W → W ≠ ⊥ → W = ⊤) := by
  refine ⟨T, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t x y
    simp only [lorentzForm, T0, T1, T2]
    ring
  · refine LinearMap.ext fun x => vec3_ext ?_ ?_ ?_
    · show T 0 x 0 = x 0
      rw [T0]
      ring
    · show T 0 x 1 = x 1
      rw [T1]
      ring
    · show T 0 x 2 = x 2
      rw [T2]
  · intro s t
    refine LinearMap.ext fun x => vec3_ext ?_ ?_ ?_
    · show T (s + t) x 0 = T s (T t x) 0
      simp only [T0, T1, T2]
      ring
    · show T (s + t) x 1 = T s (T t x) 1
      simp only [T0, T1, T2]
      ring
    · show T (s + t) x 2 = T s (T t x) 2
      simp only [T0, T1, T2]
  · let L : Submodule ℝ (Fin 3 → ℝ) :=
      { carrier := {v | v 1 = 0 ∧ v 2 = 0}
        add_mem' := by
          rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
          refine ⟨?_, ?_⟩
          · show a 1 + b 1 = 0
            rw [ha1, hb1, add_zero]
          · show a 2 + b 2 = 0
            rw [ha2, hb2, add_zero]
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := by
          rintro c a ⟨ha1, ha2⟩
          refine ⟨?_, ?_⟩
          · show c * a 1 = 0
            rw [ha1, mul_zero]
          · show c * a 2 = 0
            rw [ha2, mul_zero] }
    refine ⟨L, ?_, ?_, ?_, ?_⟩
    · intro h
      have hm : (![1, 0, 0] : Fin 3 → ℝ) ∈ L := ⟨rfl, rfl⟩
      rw [h, Submodule.mem_bot] at hm
      have h0 := congrFun hm 0
      have h0' : (1 : ℝ) = 0 := h0
      exact one_ne_zero h0'
    · intro h
      have hm : (![0, 1, 0] : Fin 3 → ℝ) ∈ L := by
        rw [h]
        exact Submodule.mem_top
      have h1 : (1 : ℝ) = 0 := hm.1
      exact one_ne_zero h1
    · intro t v hv
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨?_, ?_⟩
      · show T t v 1 = 0
        rw [T1, hv1, hv2]
        ring
      · show T t v 2 = 0
        rw [T2, hv2]
    · intro v hv
      obtain ⟨hv1, hv2⟩ := hv
      show v 0 * v 2 + v 2 * v 0 + v 1 * v 1 = 0
      rw [hv1, hv2]
      ring
  · intro W hinv hnd hne
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    by_cases h2 : w 2 = 0
    · have hz : ∃ z ∈ W, z ≠ 0 ∧ z 1 = 0 ∧ z 2 = 0 := by
        by_cases h1 : w 1 = 0
        · exact ⟨w, hw, hw0, h1, h2⟩
        · refine ⟨T 1 w - w, W.sub_mem (hinv 1 w hw) hw, ?_, ?_, ?_⟩
          · intro h
            apply h1
            have h' : T 1 w 0 - w 0 = 0 := congrFun h 0
            rw [T0, h2] at h'
            linarith
          · show T 1 w 1 - w 1 = 0
            rw [T1, h2]
            ring
          · show T 1 w 2 - w 2 = 0
            rw [T2]
            ring
      obtain ⟨z, hz, hz0, hz1, hz2⟩ := hz
      by_contra hcon
      apply hz0
      apply hnd z hz
      intro u hu
      have hu2 : u 2 = 0 := by
        by_contra h
        exact hcon (stepA W hinv u hu h)
      show z 0 * u 2 + z 2 * u 0 + z 1 * u 1 = 0
      rw [hu2, hz1, hz2]
      ring
    · exact stepA W hinv w hw h2

end OMA.S_mo_425165

theorem OMA.solution : type_of% @OMA.S_mo_425165.main := by
  refine ⟨?_, OMA.S_mo_425165.part2⟩
  intro V _ _ B hB W w hw h
  by_contra hne
  have h1 := hB w hne
  have h0 := h w hw
  linarith
