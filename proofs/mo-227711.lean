import OMAStatements.S_mo_227711

/-!
A map injective on the sign vectors assigns every output the same probability.
The matrix below has kernel generated over the rationals by (1,1,1,1,2).
-/
-- Credit: @Cameron-Lyons

open OMA.S_mo_227711

private theorem entropy_of_injOn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hinj : Set.InjOn M.mulVec (signs n)) : entropy M = n := by
  classical
  have card : (signs n).card = 2 ^ n := by
    simp [signs, show (-1 : ℤ) ≠ 1 by decide]
  have hp (v : Fin n → ℤ) (hv : v ∈ signs n) : prob M (M.mulVec v) = (2 ^ n : ℝ)⁻¹ := by
    have fiber : (signs n).filter (fun w => M.mulVec w = M.mulVec v) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hw, he⟩ => hinj hw hv he, by rintro rfl; exact ⟨hv, rfl⟩⟩
    simp [prob, fiber]
  unfold entropy
  rw [Finset.sum_image hinj]
  have hsum : (∑ v ∈ signs n, prob M (M.mulVec v) * Real.logb 2 (prob M (M.mulVec v))) =
      ∑ _v ∈ signs n, (2 ^ n : ℝ)⁻¹ * Real.logb 2 (2 ^ n : ℝ)⁻¹ :=
    Finset.sum_congr rfl (fun v hv => by rw [hp v hv])
  rw [hsum]
  simp [card, Real.logb_inv, Real.logb_pow]

theorem OMA.solution : type_of% @OMA.S_mo_227711.main := by
  constructor
  · intro n M _ hdet
    exact entropy_of_injOn M (Matrix.mulVec_injective_of_det_ne_zero hdet).injOn
  · let M : Matrix (Fin 5) (Fin 5) ℤ :=
      !![-1,1,1,1,-1; 1,-1,1,1,-1; 1,1,-1,1,-1; 1,1,1,-1,-1; -1,1,1,1,-1]
    refine ⟨M, ?_, Matrix.det_zero_of_row_eq (by decide : (0 : Fin 5) ≠ 4) rfl, entropy_of_injOn M ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro x hx y hy hxy
      have val {v : Fin 5 → ℤ} (hv : v ∈ signs 5) (i : Fin 5) : v i = -1 ∨ v i = 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using Fintype.mem_piFinset.mp hv i
      have hx0 := val hx 0
      have hy0 := val hy 0
      have hx4 := val hx 4
      have hy4 := val hy 4
      have h0 := congrFun hxy 0
      have h1 := congrFun hxy 1
      have h2 := congrFun hxy 2
      have h3 := congrFun hxy 3
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
      funext i
      fin_cases i
      · change x 0 = y 0
        omega
      · change x 1 = y 1
        omega
      · change x 2 = y 2
        omega
      · change x 3 = y 3
        omega
      · change x 4 = y 4
        omega
