import HyperbolaApprox

namespace LiouvilleSlices
open Finset ArithmeticFunction
noncomputable section

def rough (P lo hi : ℕ) : ℝ := ∑ b ∈ (Ioc lo hi).filter (fun b => b.Coprime P), (liouville b:ℝ)

theorem multiples (p lo hi : ℕ) (hp : 0<p) (f : ℕ → ℝ) :
    ∑ b∈(Ioc lo hi).filter (fun b => p∣b), f b =
      ∑ t∈Ioc (lo/p) (hi/p), f (p*t) := by
  symm
  apply sum_bij (fun t _ => p*t)
  · intro t ht
    have ⟨L,H⟩ := mem_Ioc.mp ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp).mp L,
      by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp H⟩,dvd_mul_right _ _⟩
  · intro t _ u _ e; exact Nat.eq_of_mul_eq_mul_left hp e
  · intro b hb
    obtain ⟨hm,⟨t,rfl⟩⟩ := mem_filter.mp hb
    obtain ⟨L,H⟩ := mem_Ioc.mp hm
    exact ⟨t,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using L),
      (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using H)⟩,rfl⟩
  · intros; rfl

private def term (P b : ℕ) : ℝ := if b.Coprime P then (liouville b:ℝ) else 0
private theorem rough_sum (P lo hi : ℕ) : rough P lo hi = ∑ b∈Ioc lo hi, term P b := by
  rw [rough,sum_filter]; rfl

theorem sieve_prime (p P lo hi : ℕ) (hp : p.Prime) (cop : p.Coprime P) :
    rough (P*p) lo hi = rough P lo hi + rough P (lo/p) (hi/p) := by
  have val : (liouville p : ℝ) = -1 := by
    rw [liouville_apply hp.ne_zero,cardFactors_apply_prime hp]; norm_num
  have fac (t : ℕ) : term P (p*t) = -term P t := by
    by_cases ct : t.Coprime P
    · have both : (p*t).Coprime P := Nat.coprime_mul_iff_left.mpr ⟨cop,ct⟩
      rw [term,if_pos both,term,if_pos ct,liouville_apply_mul,Int.cast_mul,val,neg_one_mul]
    · have neither : ¬(p*t).Coprime P := fun h => ct (Nat.coprime_mul_iff_left.mp h).2
      rw [term,if_neg neither,term,if_neg ct,neg_zero]
  have sub (b : ℕ) : term (P*p) b = term P b - (if p∣b then term P b else 0) := by
    have iff : b.Coprime p ↔ ¬p∣b := by rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd
    simp only [term,Nat.coprime_mul_iff_right,iff]
    split_ifs <;> simp_all
  rw [rough_sum,rough_sum,rough_sum]
  simp_rw [sub,sum_sub_distrib,←sum_filter,multiples p lo hi hp.pos,fac,sum_neg_distrib,sub_neg_eq_add]

def plain (lo hi d : ℕ) : ℝ := ∑ b∈Ioc (lo/d) (hi/d), (liouville b:ℝ)

/-- Removing the primes 2,3,5 leaves eight ordinary Liouville interval sums.
Their signs are all positive by complete multiplicativity. -/
theorem rough30 (lo hi : ℕ) : rough 30 lo hi = ∑ d∈(30:ℕ).divisors, plain lo hi d := by
  have a (l h : ℕ) : rough 1 l h = ∑ b∈Ioc l h, (liouville b:ℝ) := by simp [rough]
  have b (l h : ℕ) := sieve_prime 2 1 l h (by decide) (by decide)
  have c (l h : ℕ) := sieve_prime 3 2 l h (by decide) (by decide)
  have d := sieve_prime 5 6 lo hi (by decide) (by decide)
  norm_num only [Nat.reduceMul] at b c d
  rw [d,c,c]; simp_rw [b,a,Nat.div_div_eq_div_mul]
  have ds : (30:ℕ).divisors = {1,2,3,5,6,10,15,30} := by decide
  rw [ds]; norm_num [plain,Finset.sum_insert, Nat.div_one]
  <;> ring

theorem signed_plain (N a : ℕ) : signedSlice N a =
    ∑ d∈(30:ℕ).divisors, plain (N^2) (N^2+2*N) (a*d) := by
  change rough 30 _ _ = _
  rw [rough30]
  simp only [plain,Nat.div_div_eq_div_mul]

#print axioms sieve_prime
#print axioms signed_plain
end
end LiouvilleSlices
