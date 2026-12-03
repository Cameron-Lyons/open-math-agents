import OMAStatements.S_mo_446097

open OMA.S_mo_446097

private abbrev Labels (k q m : ℕ) := Fin k ⊕ (Fin q ⊕ Fin m)

private def config {k q m : ℕ} (f : Fin k → Fin m → Fin q) : Labels k q m → Vec k
  | .inl i => (0, fun j => if i=j then 1 else 0)
  | .inr (.inl t) => (1, fun _ => (t.val : ℝ))
  | .inr (.inr x) => (1, fun j => ((f j x).val : ℝ))

private def probe {k q m : ℕ} (i : Fin k) (t : Fin q) : Set (Labels k q m)
  | .inl j => j ≠ i
  | .inr (.inl a) => a = t
  | .inr (.inr _) => False

private lemma decode {k q m : ℕ} (f : Fin k → Fin m → Fin q)
    (i : Fin k) (t : Fin q) (x : Fin m) :
    linearClosure (config f) (probe i t) (.inr (.inr x)) ↔ f i x = t := by
  constructor
  · intro h
    let a : Vec k := (-(t.val : ℝ), fun j => if j=i then 1 else 0)
    have hpair (y : Fin k → ℝ) : pairing a (1,y) = -(t.val : ℝ) + y i := by
      simp [a, pairing, ite_mul]
    have hax (j : Fin k) : pairing a (config f (.inl j)) = if j=i then 1 else 0 := by
      simp [a, pairing, config, mul_ite]
    have hh := h a (by
      rintro (j | (b | z)) hj
      · simpa [hax] using (if_neg hj : (if j=i then (1:ℝ) else 0) = 0)
      · change b=t at hj
        subst b
        simp [config, hpair]
      · exact hj.elim)
    change pairing a (1, fun j => ((f j x).val : ℝ)) = 0 at hh
    rw [hpair] at hh
    apply Fin.ext
    exact_mod_cast (by linarith : ((f i x).val : ℝ) = t.val)
  · intro eq a h
    have hzero (j : Fin k) (hj : j ≠ i) : a.2 j = 0 := by
      have hh := h (.inl j) hj
      simpa [pairing, config, mul_ite] using hh
    have eval (y : Fin k → ℝ) : pairing a (1,y) = a.1 + a.2 i * y i := by
      simp only [pairing, mul_one]
      congr 1
      apply Fintype.sum_eq_single i
      intro j hj
      simp [hzero j hj]
    have hh := h (.inr (.inl t)) rfl
    simpa [config, eval, eq] using hh

private lemma real_lower (k q m : ℕ) : q^(k*m) ≤ (realMatroids (k+q+m)).ncard := by
  classical
  let e : Fin (k+q+m) ≃ Labels k q m := Fintype.equivOfCardEq (by simp [Labels]; omega)
  let F (f : Fin k → Fin m → Fin q) : Closure (Fin (k+q+m)) := linearClosure (config f ∘ e)
  have decr (f : Fin k → Fin m → Fin q) (i : Fin k) (t : Fin q) (x : Fin m) :
      F f (e ⁻¹' probe i t) (e.symm (.inr (.inr x))) ↔ f i x = t := by
    rw [← decode f i t x]
    simp only [F, linearClosure, Function.comp_apply, Equiv.apply_symm_apply, Set.mem_preimage]
    constructor <;> intro h a ha
    · apply h a
      intro w hw
      exact ha (e w) hw
    · apply h a
      intro w hw
      simpa using ha (e.symm w) (by simpa using hw)
  have inj : Function.Injective F := by
    intro f g eq
    funext i x
    have hh := (decr f i (f i x) x).mpr rfl
    rw [eq] at hh
    exact ((decr g i (f i x) x).mp hh).symm
  have sub : Set.range F ⊆ realMatroids (k+q+m) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨k, _, rfl⟩
  have hh := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card] at hh
  simpa [← pow_mul, Nat.mul_comm] using hh

private lemma trans_upper (n : ℕ) : (transversalMatroids n).ncard ≤ 2^(n*n) := by
  classical
  have hh := Set.ncard_image_le (s := Set.univ) (f := @transversalClosure n)
  simpa [transversalMatroids, Nat.card_eq_fintype_card, ← pow_mul] using hh

private lemma eventual_bound : ∀ᶠ n : ℕ in Filter.atTop,
    2^n * (transversalMatroids n).ncard ≤ (realMatroids n).ncard := by
  filter_upwards [Filter.eventually_ge_atTop (3 * 2^20 : ℕ)] with n hn
  let k := n/3
  let m := n-2*k
  have hk : 2^20 ≤ k := by dsimp [k]; omega
  have hsum : k+k+m=n := by dsimp [m,k]; omega
  have hm : k ≤ m := by dsimp [m,k]; omega
  have hn4 : n ≤ 4*k := by dsimp [k]; omega
  have hn2 : n*n ≤ (4*k)*(4*k) := Nat.mul_self_le_mul_self hn4
  have hexp : n+n*n ≤ 20*(k*m) := by
    have hkm := Nat.mul_le_mul_left k hm
    have hkk : k ≤ k*k := Nat.le_mul_self _
    nlinarith
  calc
    2^n * (transversalMatroids n).ncard ≤ 2^n * 2^(n*n) := Nat.mul_le_mul_left _ (trans_upper n)
    _ = 2^(n+n*n) := (pow_add _ _ _).symm
    _ ≤ 2^(20*(k*m)) := Nat.pow_le_pow_right (by decide) hexp
    _ = (2^20)^(k*m) := pow_mul _ _ _
    _ ≤ k^(k*m) := Nat.pow_le_pow_left hk _
    _ ≤ (realMatroids n).ncard := hsum ▸ real_lower k k m

theorem OMA.solution : type_of% @OMA.S_mo_446097.main := by
  refine ⟨real_lower, trans_upper, eventual_bound, ?_⟩
  apply squeeze_zero' (g := fun n : ℕ => (1 / 2 : ℝ)^n)
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventual_bound] with n hn
    have hp : 0 < (2:ℝ)^n := by positivity
    by_cases hR : (realMatroids n).ncard = 0
    · simp [hR]
    · have hpos : (0:ℝ) < (realMatroids n).ncard := by exact_mod_cast Nat.pos_of_ne_zero hR
      rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ hpos hp, one_mul, mul_comm]
      exact_mod_cast hn
  · apply tendsto_pow_atTop_nhds_zero_of_lt_one <;> norm_num
