import OMAStatements.S_mo_173600
import Mathlib

open Polynomial Finset

namespace OMA.S_mo_173600

theorem p1 (k : Type) [Field k] (a b : Polynomial k × Polynomial k) :
    qf1Diff k (qf1Mul k a b) =
        ( (qf1Diff k a).1 * b.1 + a.1 * (qf1Diff k b).1, 0 ) := by
  have h : (X : Polynomial k) ^ 2 * (a.1 * b.2 + b.1 * a.2)
      = X ^ 2 * a.2 * b.1 + a.1 * (X ^ 2 * b.2) := by ring
  exact Prod.ext h rfl

theorem p2 (k : Type) [Field k] (q : Polynomial k) (h : (qf1Diff k (0, q)).1 = 0) : q = 0 := by
  have h' : (X : Polynomial k) ^ 2 * q = 0 := h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact absurd h1 (pow_ne_zero 2 Polynomial.X_ne_zero)
  · exact h1

theorem p3 (k : Type) [Field k] (p : Polynomial k) :
    (∃ q : Polynomial k, (qf1Diff k (0, q)).1 = p) ↔ p.eval 0 = 0 ∧ p.coeff 1 = 0 := by
  have key : (∃ q : Polynomial k, (qf1Diff k (0, q)).1 = p) ↔ (X : Polynomial k) ^ 2 ∣ p := by
    constructor
    · rintro ⟨q, hq⟩
      exact Dvd.intro q hq
    · rintro ⟨q, hq⟩
      exact ⟨q, hq.symm⟩
  rw [key, Polynomial.X_pow_dvd_iff, ← Polynomial.coeff_zero_eq_eval_zero]
  constructor
  · intro h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num)⟩
  · rintro ⟨h0, h1⟩ d hd
    interval_cases d
    · exact h0
    · exact h1

theorem p4 (k : Type) [Field k] {s : ℕ} (hs : s < 3) (a b c : Fin s → k) :
    ∃ t0 t1 t2 : k, ∀ lam : Fin s → k,
        ¬ ((∑ i : Fin s, lam i * a i) = t0 ∧
           (∑ i : Fin s, lam i * b i) = t1 ∧
           (∑ i : Fin s, lam i * c i) = t2) := by
  by_contra hcon
  push_neg at hcon
  let L : (Fin s → k) →ₗ[k] (Fin 3 → k) :=
    { toFun := fun lam => ![∑ i, lam i * a i, ∑ i, lam i * b i, ∑ i, lam i * c i]
      map_add' := by
        intro x y
        funext j
        fin_cases j <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext j
        fin_cases j <;> simp [Finset.mul_sum, mul_assoc] }
  have hsurj : Function.Surjective L := by
    intro t
    obtain ⟨lam, h0, h1, h2⟩ := hcon (t 0) (t 1) (t 2)
    refine ⟨lam, ?_⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have h3 := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h3
  omega

theorem p5 (k : Type) [Field k] {s : ℕ} (hs : 3 ≤ s) (a b c : Fin s → k) :
    ∃ α : Fin s → k × k, α ≠ 0 ∧ syzygyMap a b c α = 0 := by
  let L : (Fin s → k × k) →ₗ[k] (Fin 4 → k) :=
    { toFun := fun α => syzygyMap a b c α
      map_add' := by
        intro x y
        funext j
        fin_cases j
        all_goals
          simp only [syzygyMap, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      map_smul' := by
        intro r x
        funext j
        fin_cases j
        all_goals
          simp only [syzygyMap, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring }
  have h2 : Module.finrank k (k × k) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have h3 : Module.finrank k (Fin s → k × k) = s * 2 := by
    rw [Module.finrank_pi_fintype]
    simp [h2]
  have h4 : Module.finrank k (Fin 4 → k) = 4 := Module.finrank_fin_fun k
  have hlt : Module.finrank k (Fin 4 → k) < Module.finrank k (Fin s → k × k) := by
    rw [h3, h4]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt
  obtain ⟨α, hα, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨α, hne, LinearMap.mem_ker.mp hα⟩

theorem p6 (C d : ℕ) : ∃ n : ℕ, C * (n + 1) ^ d < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / (2 * ((C : ℝ) + 1)) := by positivity
  have h2 := h.eventually (gt_mem_nhds hpos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h2
  refine ⟨N, ?_⟩
  have h3 := hN (N + 1) (Nat.le_succ N)
  have h4 : (((N + 1 : ℕ) : ℝ)) ^ d * (2 * ((C : ℝ) + 1)) < 2 ^ (N + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h3
    linarith
  have h5 : ((C * (N + 1) ^ d : ℕ) : ℝ) < ((2 ^ N : ℕ) : ℝ) := by
    push_cast
    have h6 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ d := by positivity
    have h7 : ((2 : ℝ)) ^ (N + 1) = 2 * 2 ^ N := by ring
    push_cast at h4
    nlinarith [h4, h6, h7]
  exact_mod_cast h5

theorem p7 (R : Type) [CommRing R] (f g : R) (h : IsRegularPair f g) :
    (∀ z : R, koszulD2 f g z = 0 → z = 0) ∧
      (∀ p : R × R, koszulD1 f g p = 0 ↔ ∃ z : R, koszulD2 f g z = p) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro z hz
    have hz' : f * z = 0 := congrArg Prod.snd hz
    exact h1 z hz'
  · intro p
    constructor
    · intro hp
      have hp' : f * p.1 + g * p.2 = 0 := hp
      have hq : f * p.1 = g * (-p.2) := by linear_combination hp'
      obtain ⟨z, hz1, hz2⟩ := h2 p.1 (-p.2) hq
      refine ⟨-z, ?_⟩
      apply Prod.ext
      · show -g * -z = p.1
        linear_combination (-1 : R) * hz1
      · show f * -z = p.2
        linear_combination hz2
    · rintro ⟨z, rfl⟩
      show f * (-g * z) + g * (f * z) = 0
      ring

end OMA.S_mo_173600

theorem OMA.solution : type_of% @OMA.S_mo_173600.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ a b
    exact OMA.S_mo_173600.p1 k a b
  · intro k _ q h
    exact OMA.S_mo_173600.p2 k q h
  · intro k _ p
    exact OMA.S_mo_173600.p3 k p
  · intro k _ s hs a b c
    exact OMA.S_mo_173600.p4 k hs a b c
  · intro k _ s hs a b c
    exact OMA.S_mo_173600.p5 k hs a b c
  · intro C d
    exact OMA.S_mo_173600.p6 C d
  · intro R _ f g h
    exact OMA.S_mo_173600.p7 R f g h
