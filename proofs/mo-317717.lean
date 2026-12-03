import OMAStatements.S_mo_317717

open OMA.S_mo_317717 MeasureTheory Set
open scoped Function

namespace SquareMatching

private theorem cost_cont {n : ℕ} : Continuous (@cost n) := by
  unfold cost
  apply Continuous.finset_inf'_apply
  intro p _
  unfold route vehicle rider
  simp_rw [← Complex.re_add_im ({re := _, im := _} : ℂ)]
  fun_prop

private theorem route_shift {n : ℕ} {x y : Sample n} {h : ℝ}
    (hc : ∀ j, |x j - y j| ≤ h) (p : Equiv.Perm (Fin n)) :
    |route x p - route y p| ≤ 4 * n * h := by
  unfold route
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, (4*h) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (abs_norm_sub_norm_le _ _).trans
      rw [show vehicle x (p i) - rider x i - (vehicle y (p i) - rider y i) =
        (vehicle x (p i) - vehicle y (p i)) - (rider x i - rider y i) by abel]
      apply (norm_sub_le _ _).trans
      have hv := Complex.norm_le_abs_re_add_abs_im (vehicle x (p i) - vehicle y (p i))
      have hr := Complex.norm_le_abs_re_add_abs_im (rider x i - rider y i)
      simp only [Complex.sub_re, Complex.sub_im, vehicle, rider] at hv hr
      unfold vehicle rider
      linarith [hc (p i,0), hc (p i,1), hc (i,2), hc (i,3)]
    _ = _ := by simp; ring

private theorem cost_shift {n : ℕ} {x y : Sample n} {h : ℝ}
    (hc : ∀ j, |x j - y j| ≤ h) : |cost x - cost y| ≤ 4 * n * h := by
  classical
  obtain ⟨p, hp, ep⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty (route x)
  obtain ⟨q, hq, eq⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty (route y)
  change cost x = _ at ep
  change cost y = _ at eq
  have hx : cost x ≤ route x q := Finset.inf'_le _ hq
  have hy : cost y ≤ route y p := Finset.inf'_le _ hp
  have h₁ := abs_le.mp (route_shift hc p)
  have h₂ := abs_le.mp (route_shift hc q)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def cell {n m : ℕ} (a : Coord n → Fin m) : Set (Sample n) :=
  pi univ fun i => Ico (((a i).val : ℝ) / m) ((((a i).val : ℝ)+1) / m)

private theorem digit {n m : ℕ} {a : Coord n → Fin m} (hm : 0 < m)
    {x : Sample n} (hx : x ∈ cell a) (j : Coord n) :
    ⌊x j * m⌋₊ = (a j).val := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj := hx j (mem_univ _)
  exact Nat.floor_eq_on_Ico _ _ ⟨(div_le_iff₀ hm').mp hj.1, (lt_div_iff₀ hm').mp hj.2⟩

private theorem cells_disjoint {n m : ℕ} (hm : 0 < m) :
    Pairwise (Disjoint on (@cell n m)) := by
  intro a b hab
  refine disjoint_left.mpr fun x hx hy => hab ?_
  funext i
  exact Fin.ext ((digit hm hx i).symm.trans (digit hm hy i))

private theorem union_cells {n m : ℕ} (hm : 0 < m) :
    cube n = ⋃ a : Coord n → Fin m, cell a := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  ext x
  constructor
  · intro hx
    have hb (i : Coord n) : ⌊x i * m⌋₊ < m := by
      apply (Nat.floor_lt (mul_nonneg (hx i (mem_univ _)).1 hm'.le)).mpr
      simpa using mul_lt_mul_of_pos_right (hx i (mem_univ _)).2 hm'
    let a (i : Coord n) : Fin m := ⟨_, hb i⟩
    refine mem_iUnion.mpr ⟨a, fun i _ => ?_⟩
    exact ⟨(div_le_iff₀ hm').mpr (Nat.floor_le (mul_nonneg (hx i (mem_univ _)).1 hm'.le)),
      (lt_div_iff₀ hm').mpr (Nat.lt_floor_add_one _)⟩
  · intro hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    intro j _
    have h := ha j (mem_univ _)
    have hj : ((a j).val : ℝ) + 1 ≤ m := by exact_mod_cast (a j).isLt
    exact ⟨le_trans (div_nonneg (by positivity) hm'.le) h.1,
      h.2.trans_le ((div_le_iff₀ hm').mpr (by simpa using hj))⟩

private theorem cell_meas {n m : ℕ} (a : Coord n → Fin m) : MeasurableSet (cell a) :=
  MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ico

private theorem cell_volume {n m : ℕ} (a : Coord n → Fin m) (hm : 0 < m) :
    volume.real (cell a) = (1/(m:ℝ)) ^ (4*n) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold cell Measure.real
  rw [Real.volume_pi_Ico_toReal (by intro i; exact div_le_div_of_nonneg_right (by linarith) hm'.le)]
  simp only [← sub_div, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Nat.mul_comm n 4]

private theorem inside {n m : ℕ} (a : Coord n → Fin m) :
    cell a ⊆ Icc (fun _ => (0:ℝ)) (fun _ => 1) := by
  by_cases hm : 0 < m
  · refine fun x hx => ⟨fun i => ?_, fun i => ?_⟩
    · have hc : x ∈ cube n := (union_cells hm).symm ▸ mem_iUnion_of_mem a hx
      exact (hc i (mem_univ _)).1
    · have hc : x ∈ cube n := (union_cells hm).symm ▸ mem_iUnion_of_mem a hx
      exact (hc i (mem_univ _)).2.le
  · have h0 : m = 0 := by omega
    subst m
    intro x hx
    exact ⟨fun i => (a i).elim0, fun i => (a i).elim0⟩

private theorem cell_error {n m : ℕ} (a : Coord n → Fin m) (hm : 0 < m) :
    |(∫ x in cell a, cost x) - cost (corner a) * (1/(m:ℝ))^(4*n)| ≤
      (4*n/m) * (1/(m:ℝ))^(4*n) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hf : volume (cell a) < ⊤ := (measure_mono (inside a)).trans_lt isCompact_Icc.measure_lt_top
  have hi : IntegrableOn cost (cell a) volume := cost_cont.integrableOn_Icc.mono_set (inside a)
  have he := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun x => cost x - cost (corner a)) (C := 4*n/(m:ℝ)) hf (by
      intro x hx
      rw [Real.norm_eq_abs, div_eq_mul_inv]
      apply cost_shift
      intro j
      have hj := hx j (mem_univ _)
      dsimp [corner] at *
      have lo := (div_le_iff₀ hm').mp hj.1
      have hu := (lt_div_iff₀ hm').mp hj.2
      rw [abs_of_nonneg (sub_nonneg.mpr hj.1)]
      rw [← one_div]
      apply (le_div_iff₀ hm').mpr
      rw [sub_mul, div_mul_cancel₀ _ hm'.ne']
      linarith)
  rw [integral_sub hi (integrableOn_const hf.ne), setIntegral_const, Real.norm_eq_abs,
    smul_eq_mul, cell_volume a hm, mul_comm _ (cost (corner a))] at he
  exact he

theorem result (n m : ℕ) (hm : 0 < m) :
    |expected n - gridMean n m| ≤ 4 * n / m := by
  classical
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let v : ℝ := (1/(m:ℝ))^(4*n)
  have he : expected n = ∑ a : Coord n → Fin m, ∫ x in cell a, cost x := by
    rw [expected, union_cells hm]
    exact integral_iUnion_fintype cell_meas (cells_disjoint hm)
      fun a => cost_cont.integrableOn_Icc.mono_set (inside a)
  have hg : gridMean n m = ∑ a : Coord n → Fin m, cost (corner a)*v := by
    rw [← Finset.sum_mul, gridMean]
    simp [v, div_eq_mul_inv]
  rw [he, hg, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : Coord n → Fin m, (4*n/m : ℝ)*v :=
      Finset.sum_le_sum fun a _ => cell_error a hm
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_prod, nsmul_eq_mul, Nat.cast_pow, Nat.mul_comm n 4, v]
      rw [one_div, inv_pow]
      field_simp

end SquareMatching

theorem OMA.solution : type_of% @OMA.S_mo_317717.main := SquareMatching.result
