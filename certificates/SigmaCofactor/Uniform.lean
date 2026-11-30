import Cofactor

namespace SigmaCofactor
open ArithmeticFunction

/-- Omitting the nondivisor m−1 from the triangular sum already suffices. -/
theorem sigma_bound {m : ℕ} (hm : 3 ≤ m) : 2*sigma 1 m < m*m := by
  have hn : m-1 ∉ m.divisors := by
    intro h
    have hd := Nat.dvd_of_mem_divisors h
    have h1 : m-1 ∣ 1 := by
      have hd' : m-1 ∣ (m-1)+1 := by simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hd
      exact Nat.dvd_add_self_left.mp hd'
    have := Nat.dvd_one.mp h1
    omega
  have sub : insert (m-1) m.divisors ⊆ Finset.range (m+1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hd
    · apply Finset.mem_range.mpr; omega
    · exact Finset.mem_range.mpr (by have := Nat.divisor_le hd; omega)
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => i) sub (by intros; omega)
  rw [Finset.sum_insert hn, ← sigma_one_apply] at le
  have hsum := Finset.sum_range_id_mul_two (m+1)
  simp only [Nat.add_sub_cancel] at hsum
  have hsub : m-1+1 = m := by omega
  nlinarith

def defect (m q : ℕ) : ℤ :=
  (sigma 1 m : ℕ)*(q-(m:ℤ)) - 3*m*(q-1 : ℤ)

theorem balance {p q m a k : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) :
    (p:ℤ)*((m:ℤ)*k*(q-1 : ℤ)-2*(sigma 1 m : ℕ)*q) = defect m q := by
  let S := sigma 1 m
  let T := ∑ j ∈ Finset.range (a+1), q^j
  have hst : S*T = p*k+3 := by
    rwa [hf, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right a),
      sigma_one_apply_prime_pow hq] at hs
  have s : (S:ℤ)*T = p*k+3 := by exact_mod_cast hst
  have b : (T:ℤ)*q+1 = T+(q:ℤ)^a*q := by
    have h : T*q+1=T+q^a*q := by simpa [pow_succ] using geometric_balance q a
    exact_mod_cast h
  have f : (2:ℤ)*p+1=m*(q:ℤ)^a := by exact_mod_cast hf
  unfold defect
  linear_combination (m:ℤ)*S*b - (m:ℤ)*(q-1 : ℤ)*s - (S:ℤ)*q*f

theorem defect_ne_zero {p q m a k : ℕ} (hp : 0 < p) (hk : 0 < k) (hm : 3 ≤ m)
    (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) : defect m q ≠ 0 := by
  intro hz
  let S := sigma 1 m
  have hq2 := hq.two_le
  have hS : 0 < S := sigma_pos_iff.mpr (by omega)
  have z := balance hq hc hf hs
  rw [hz,mul_eq_zero] at z
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have z' := z.resolve_left hp'
  change (m:ℤ)*k*(q-1 : ℤ)-2*S*q=0 at z'
  change (S:ℤ)*(q-(m:ℤ))-3*m*(q-1 : ℤ) = 0 at hz
  have hm' : (3:ℤ) ≤ m := by exact_mod_cast hm
  have hq' : (2:ℤ) ≤ q := by exact_mod_cast hq2
  have qgt : (m:ℤ) < q := by
    by_contra! h
    have le : (S:ℤ)*(q-(m:ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have pos : (0:ℤ) < 3*m*(q-1 : ℤ) := mul_pos (by omega) (by omega)
    linarith
  have e : m*k*(q-1) = 2*S*q := by
    have eq : (m:ℤ)*k*((q-1:ℕ):ℤ)=2*S*q := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      linarith
    exact_mod_cast eq
  have d : q ∣ m*k*(q-1) := e.symm ▸ dvd_mul_left _ _
  have ndm : ¬q ∣ m := (hq.coprime_iff_not_dvd.mp hc.symm)
  have ndp : ¬q ∣ q-1 := fun hd => by have := Nat.le_of_dvd (show 0 < q-1 by omega) hd; omega
  have dk := ((hq.dvd_mul.mp ((hq.dvd_mul.mp d).resolve_right ndp)).resolve_left ndm)
  have qk := Nat.le_of_dvd hk dk
  have qk' : (q:ℤ) ≤ k := by exact_mod_cast qk
  have kml : (q:ℤ)*m*(q-1 : ℤ) ≤ k*m*(q-1 : ℤ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right qk' (by positivity)) (by linarith)
  have sb : 2*(S:ℤ) < m*m := by exact_mod_cast sigma_bound hm
  have ql : (m:ℤ)*m ≤ m*(q-1 : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have contra := mul_lt_mul_of_pos_right (lt_of_lt_of_le sb ql) (show 0 < (q:ℤ) by omega)
  nlinarith only [contra,kml,z']


def height (m : ℕ) := (sigma 1 m + 3*m)*(m+1)

private theorem bounded_by_multiple {p : ℕ} {r : ℤ}
    (hd : (p:ℤ) ∣ r) (hr : r ≠ 0) : (p:ℤ) ≤ |r| := by
  obtain ⟨t, rfl⟩ := hd
  have ht : t ≠ 0 := fun h => by simp [h] at hr
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
  have h : 1 ≤ |t| := by have := abs_pos.mpr ht; omega
  simpa using mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)

theorem linear_bound {p q m a k : ℕ} (hp : 0 < p) (hk : 0 < k) (hm : 3 ≤ m)
    (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) : p ≤ height m*q := by
  let S := sigma 1 m
  have hpabs := bounded_by_multiple ⟨_,(balance hq hc hf hs).symm⟩
    (defect_ne_zero hp hk hm hq hc hf hs)
  have hq' : (1:ℤ) ≤ q := by have := hq.two_le; omega
  have sm : (0:ℤ) ≤ S*m := by positivity
  have smq := mul_nonneg sm (sub_nonneg.mpr hq')
  have mq := mul_nonneg (Int.natCast_nonneg m) (sub_nonneg.mpr hq')
  have m2q : (0:ℤ) ≤ (m:ℤ)^2*q := by positivity
  have smq0 : (0:ℤ) ≤ (S:ℤ)*m*q := by positivity
  have sq : (0:ℤ) ≤ (S:ℤ)*q := by positivity
  have bound : |defect m q| ≤ (S+3*(m:ℤ))*(m+1)*q := by
    apply abs_le.mpr
    unfold defect
    change -((S+3*(m:ℤ))*(m+1)*q) ≤ S*(q-(m:ℤ))-3*m*(q-1 : ℤ) ∧ _
    change _ ∧ (S:ℤ)*(q-(m:ℤ))-3*m*(q-1 : ℤ) ≤ (S+3*(m:ℤ))*(m+1)*q
    constructor <;> nlinarith
  unfold height
  exact_mod_cast hpabs.trans bound

/-- For each cofactor m the range of candidate p is finite even when both
the removed prime and its exact exponent vary. -/
theorem uniform_bound {p q m a k : ℕ} (hp : 0 < p) (hk : 0 < k) (hm : 3 ≤ m)
    (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) :
    p ≤ height m*(2*height m+1) := by
  let S := sigma 1 m
  have sm : m ≤ S := by
    dsimp [S]
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f:=fun x : ℕ => x) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors_self m (by omega))
  have bm : m ≤ height m := by
    unfold height
    change m ≤ (S+3*m)*(m+1)
    nlinarith
  have bb : height m ≤ height m*(2*height m+1) := by nlinarith [Nat.zero_le ((height m)^2)]
  rcases a with _ | a
  · simp at hf; omega
  rcases a with _ | a
  · change 2*p+1=m*q^1 at hf
    rw [pow_one] at hf
    have z := simple_factor hq hc hf hs
    let c : ℤ := (m+1 : ℤ)*S-3*m
    have lo : 0 < c := by
      dsimp [c]
      have h : (m:ℤ) ≤ S := by exact_mod_cast sm
      have m2 : (3:ℤ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_nonneg (show 0 ≤ (m:ℤ) by positivity) (show (0:ℤ) ≤ S-3 by omega)]
    have hi : c ≤ (height m:ℤ) := by
      unfold c height
      push_cast
      change (m+1 : ℤ)*S-3*m ≤ (S+3*(m:ℤ))*(m+1)
      nlinarith [sq_nonneg (m:ℤ)]
    have hd : (p:ℤ) ∣ c := ⟨_,z.symm⟩
    have bound := bounded_by_multiple hd lo.ne'
    rw [abs_of_pos lo] at bound
    apply le_trans _ bb
    exact_mod_cast bound.trans hi
  · have pb := linear_bound hp hk hm hq hc hf hs
    have qp : q^2 ≤ q^(a+2) := Nat.pow_le_pow_right hq.pos (by omega)
    have mq : q^(a+2) ≤ m*q^(a+2) := Nat.le_mul_of_pos_left _ (by omega)
    have sq : q*q ≤ 2*p+1 := by rw [hf]; simpa [pow_two] using qp.trans mq
    have qbound : q ≤ 2*height m+1 := by
      by_contra! bad
      have h := Nat.mul_le_mul_right q bad.le
      nlinarith [hq.two_le]
    exact pb.trans (Nat.mul_le_mul_left _ qbound)

#print axioms uniform_bound
end SigmaCofactor
