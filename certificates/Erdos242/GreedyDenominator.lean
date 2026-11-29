import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic
namespace SchinzelGreedyConverse

private lemma exists_prime_three (d : ℕ) (hd : d % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ q % 4 = 3 := by
  induction d using Nat.recOnMul with
  | zero | one => omega
  | prime q hq => exact ⟨q,hq,dvd_refl _,hd⟩
  | mul a b ia ib =>
    rw [Nat.mul_mod] at hd
    have alternatives : a % 4 = 3 ∨ b % 4 = 3 := by
      have aux (i j : ℕ) (hi : i<4) (hj : j<4) (hij : (i*j)%4=3) : i=3 ∨ j=3 := by
        interval_cases i <;> interval_cases j <;> norm_num at *
      exact aux _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hd
    rcases alternatives with h|h
    · obtain ⟨q,hq,hqa,hm⟩ := ia h
      exact ⟨q,hq,hqa.trans (dvd_mul_right _ _),hm⟩
    · obtain ⟨q,hq,hqb,hm⟩ := ib h
      exact ⟨q,hq,hqb.trans (dvd_mul_left _ _),hm⟩

/-- Any solution of 4/m=1/y+1/z with m ≡ 1 modulo 4 forces a prime
3 modulo 4 in m. The divisor 4y-m has the required residue and divides m². -/
theorem prime_of_two {m y z : ℕ} (hm : m%4=1) (hy : 0<y) (hz : 0<z)
    (h : 4*(y*z)=m*(y+z)) : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q%4=3 := by
  have hmpos : 0 < m := by omega
  have bound (u v : ℕ) (hu : 0 < u) (heq : 4*(u*v)=m*(u+v)) : m < 4*u := by
    by_contra! hle
    have hb := Nat.mul_le_mul_right v hle
    nlinarith only [hb, heq, Nat.mul_pos hmpos hu]
  have hy' := Nat.sub_add_cancel (bound y z hy h).le
  have hz' := Nat.sub_add_cancel (bound z y hz (by simpa [mul_comm y z, add_comm y z] using h)).le
  let d := 4*y-m
  let e := 4*z-m
  change d+m=4*y at hy'
  change e+m=4*z at hz'
  have hprod : (d+m)*(e+m) = (4*y)*(4*z) := by rw [hy',hz']
  have heq : d*e=m*m := by
    nlinarith only [hprod,h,congrArg (fun n : ℕ => m*n) hy',
      congrArg (fun n : ℕ => m*n) hz']
  obtain ⟨q,hq,hd,hr⟩ := exists_prime_three d (by omega)
  have hd' : d ∣ m*m := ⟨e,heq.symm⟩
  exact ⟨q,hq,(hq.dvd_mul.mp (hd.trans hd')).elim id id,hr⟩

theorem greedy_requires_factor {p x y z : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (hx4 : x%4=1) (hx : 5*x=p+4) (hy : x<y) (hz : y<z)
    (rep : (5/p:ℚ)=1/x+1/y+1/z) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ q % 4 = 3 := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have x0 : x ≠ 0 := by omega
  have hx0 : (x:ℚ) ≠ 0 := by exact_mod_cast x0
  have hy0 : (y:ℚ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
  have hz0 : (z:ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
  have hxq : 5*(x:ℚ)=p+4 := by exact_mod_cast hx
  have sep : (5:ℚ)/p=1/x+4/(p*x) := by field_simp; linarith
  have hh : (4:ℚ)/(p*x) = 1/y+1/z := by linarith only [sep,rep]
  have hi : 4*(y*z)=(p*x)*(y+z) := by
    have hq : 4*((y:ℚ)*z)=((p:ℚ)*x)*(y+z) := by
      field_simp at hh
      linear_combination hh
    exact_mod_cast hq
  obtain ⟨q,hq,hd,hr⟩ := prime_of_two (by rw [Nat.mul_mod,hp4,hx4]) (by omega) (by omega) hi
  rcases hq.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.dvd_prime_two_le hp hq.two_le).mp h
    omega
  · exact ⟨q,hq,h,hr⟩
end SchinzelGreedyConverse
#print axioms SchinzelGreedyConverse.greedy_requires_factor
