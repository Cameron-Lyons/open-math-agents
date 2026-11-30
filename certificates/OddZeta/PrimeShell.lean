import EulerRows
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-! The reduced Euler approximant has a forced large-prime denominator.
For N/2 < p ≤ N all terms except (r,j)=(p-1,p-1) have strictly smaller
p-adic norm. This isolates the obstruction after all rational cancellation. -/
namespace OddZetaEuler
open Finset

private theorem choose_dvd {p r : ℕ} (hp : p.Prime) (lo : p ≤ r) (hi : r+1 < 2*p) :
    p ∣ r.choose (p-1) := by
  have eq := Nat.choose_succ_right_eq r (p-1)
  rw [show p-1+1=p by have := hp.pos; omega] at eq
  have dvd : p ∣ r.choose (p-1) * (r-(p-1)) := eq ▸ dvd_mul_left p _
  apply (hp.dvd_mul.mp dvd).resolve_right
  intro h
  have L := Nat.le_of_dvd (by omega : 0<r-(p-1)) h
  omega

private theorem unit_norm {p a : ℕ} [Fact p.Prime] (h : ¬p ∣ a) : padicNorm p (a:ℚ) = 1 := by
  apply (padicNorm.int_eq_one_iff (p:=p) (a:ℤ)).mpr
  exact_mod_cast h

private theorem norm_entry {p : ℕ} [Fact p.Prime] (odd : 2 < p) (s r j : ℕ) :
    padicNorm p (entry s r j) = padicNorm p (r.choose j : ℚ) / padicNorm p ((j+1:ℕ):ℚ)^s := by
  have two : padicNorm p (2:ℚ) = 1 := unit_norm (a:=2) (Nat.not_dvd_of_pos_of_lt (by decide) odd)
  unfold entry coefficient
  simp only [padicNorm.div,padicNorm.mul,IsAbsoluteValue.abv_pow, padicNorm.neg,padicNorm.one,
    one_pow,one_mul,two,div_one,Nat.cast_add,Nat.cast_one]

theorem prime_shell_norm (s N p : ℕ) (hs : 0 < s) (hp : p.Prime) (odd : 2 < p)
    (lo : p ≤ N) (hi : N < 2*p) : padicNorm p (eulerQ s N) = (p:ℚ)^s := by
  letI : Fact p.Prime := ⟨hp⟩
  let S := (range N).sigma (fun r => range (r+1))
  let k : Σ _ : ℕ, ℕ := ⟨p-1,p-1⟩
  let L (t : Σ _ : ℕ, ℕ) := entry s t.1 t.2
  have pk : p-1+1=p := by omega
  have peak : padicNorm p (L k) = (p:ℚ)^s := by
    dsimp only [L,k]
    rw [norm_entry odd,Nat.choose_self,pk, Nat.cast_one,padicNorm.one,padicNorm.padicNorm_p_of_prime]
    simp
  have pos : (0:ℚ)<p := by exact_mod_cast hp.pos
  have major : (1:ℚ) < (p:ℚ)^s := one_lt_pow₀ (by exact_mod_cast hp.one_lt) hs.ne'
  have unique (t : Σ _ : ℕ, ℕ) (ht : t ∈ S) (hne : t ≠ k) :
      padicNorm p (L t) < padicNorm p (L k) := by
    obtain ⟨r,j⟩ := t
    obtain ⟨hr,hj⟩ := mem_sigma.mp ht
    have hr' : r < N := mem_range.mp hr
    have hj' : j < r+1 := mem_range.mp hj
    rw [peak]
    change padicNorm p (entry s r j) < _
    rw [norm_entry odd]
    have intle : padicNorm p ((r.choose j:ℕ):ℚ) ≤ 1 := padicNorm.of_int (r.choose j : ℤ)
    by_cases e : j+1 = p
    · have ej : j=p-1 := by omega
      have er : p ≤ r := by
        by_contra! H
        have same : r=p-1 := by omega
        exact hne (by simp [k,same,ej])
      have dvd : p ∣ r.choose j := ej ▸ choose_dvd hp er (by omega)
      have lt : padicNorm p ((r.choose j:ℕ):ℚ) < 1 := by
        apply lt_of_le_of_ne intle
        intro one
        exact (padicNorm.int_eq_one_iff (p:=p) (r.choose j:ℤ)).mp one (by exact_mod_cast dvd)
      rw [e,padicNorm.padicNorm_p_of_prime,inv_pow,div_inv_eq_mul]
      simpa using mul_lt_mul_of_pos_right lt (pow_pos pos s)
    · have hnd : ¬p ∣ j+1 := by
        rintro ⟨v,hv⟩
        rcases v with _|_|v
        · omega
        · simp at hv; exact e hv
        · rw [Nat.mul_succ,Nat.mul_succ] at hv; omega
      rw [unit_norm hnd,one_pow,div_one]
      exact lt_of_le_of_lt intle major
  have hk : k ∈ S := mem_sigma.mpr ⟨mem_range.mpr (by dsimp [k]; omega),mem_range.mpr (by dsimp [k]; omega)⟩
  have na : IsNonarchimedean (padicNorm p) := fun _ _ => padicNorm.nonarchimedean
  have H := na.apply_sum_eq_of_lt (fun a => (padicNorm.neg a).symm) hk unique
  rw [peak] at H
  simpa [eulerQ,S,L,Finset.sum_sigma'] using H

#print axioms choose_dvd
#print axioms prime_shell_norm
end OddZetaEuler
