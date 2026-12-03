import OMAReductions.R_oeis_a269904_R1

/-!
For every order divisible by four we construct a normal magic square on the
indices 0,…,n²−1. Partition the row-major array into 4-by-4 blocks. On both
diagonals of each block replace each entry by its complement to n²−1.
This is the classical doubly even construction. The prime progression and
the singly even orders remain independent tasks for the parent step.

Source: https://oeis.org/A269904
Construction: Edward Brumgnach, Magic Squares of Even Orders,
https://www.qcc.cuny.edu/engtech/ET_Faculty/Brumgnach/Magic_Squares/Gamma_plus_two_method_for_odd_magic_squares.pdf
-/

namespace OMA.R_oeis_a269904_R1_H2_R1

open OMA.S_oeis_a269904

private theorem paired_sum {n t : ℕ} (f : Fin n → ℕ) (e : Equiv.Perm (Fin n))
    (h : ∀ i, f i + f (e i) = t) : 2*(∑ i,f i) = n*t := by
  calc
    2*(∑ i,f i) = (∑ i,f i)+(∑ i,f (e i)) := by rw [Equiv.sum_comp e f, two_mul]
    _ = ∑ i,(f i+f (e i)) := Finset.sum_add_distrib.symm
    _ = n*t := by simp [h]

private theorem weighted_sum {n total : ℕ} (hi lo : Fin n → ℕ)
    (hhi : 2*(∑ i,hi i)=total) (hlo : 2*(∑ i,lo i)=total) :
    (∑ i,(lo i + n*hi i)) = (total+n*total)/2 := by
  rw [Finset.sum_add_distrib, ←Finset.mul_sum]
  have h : 2*((∑ i,lo i)+n*(∑ i,hi i)) = total+n*total := by
    calc 2*((∑ i,lo i)+n*(∑ i,hi i)) =
      2*(∑ i,lo i)+n*(2*(∑ i,hi i)) := by ring
         _ = _ := by rw [hhi,hlo]
  omega

/-- The diagonal complement construction in every doubly even order. -/
theorem doubly_even_square (n : ℕ) (h4 : 4 ∣ n) :
    ∃ N : Fin n → Fin n → ℕ, ∃ s : ℕ,
      (∀ i j, N i j < n^2) ∧ Function.Injective (fun c : Fin n × Fin n => N c.1 c.2) ∧
      IsMagic n N s := by
  let phase (i : Fin n) := (i.val/2+i.val)%2
  let flip (i : Fin n) : Fin n :=
    ⟨if i.val%2=0 then i.val+1 else i.val-1, by have := i.isLt; split <;> omega⟩
  have flip_flip (i : Fin n) : flip (flip i)=i := by
    apply Fin.ext
    dsimp [flip]; split_ifs <;> omega
  let adjacent : Equiv.Perm (Fin n) := ⟨flip,flip,flip_flip,flip_flip⟩
  have phase_rev (i : Fin n) : phase (Fin.rev i)=phase i := by
    have := i.isLt
    dsimp [phase,Fin.rev]
    omega
  have phase_flip (i : Fin n) : phase (adjacent i) = 1-phase i := by
    dsimp [phase,adjacent,flip]
    split_ifs <;> omega
  have phase_lt (i : Fin n) : phase i < 2 := Nat.mod_lt _ (by decide)
  let digit (i j : Fin n) : Fin n := if phase i = phase j then i.rev else i
  let cell (ij : Fin n × Fin n) := (digit ij.1 ij.2,digit ij.2 ij.1)
  have cell_inv : Function.Involutive cell := by
    rintro ⟨i,j⟩
    by_cases h : phase i=phase j
    · simp [cell,digit,h,phase_rev]
    · simp [cell,digit,h,Ne.symm h]
  let N (i j : Fin n) : ℕ := (finProdFinEquiv (cell (i,j))).val
  let total := n*(n-1)
  have fixed_digit (i : Fin n) : 2*(∑ j,(digit i j).val)=total := by
    apply paired_sum _ adjacent
    intro j
    simp only [digit,phase_flip]
    have := phase_lt i
    have := phase_lt j
    have := i.isLt
    split_ifs <;> (try simp only [Fin.val_rev]) <;> omega
  have varying_digit (i : Fin n) : 2*(∑ j,(digit j i).val)=total := by
    apply paired_sum _ Fin.revPerm
    intro j
    change (digit j i).val+(digit j.rev i).val=n-1
    simp only [digit,phase_rev,Fin.rev_rev]
    have := j.isLt
    split_ifs <;> (try simp only [Fin.val_rev]) <;> omega
  have ordinary : 2*(∑ i : Fin n,i.val)=total := by
    apply paired_sum _ Fin.revPerm
    intro i
    change i.val+i.rev.val=n-1
    have := i.isLt
    rw [Fin.val_rev]; omega
  have reversed : 2*(∑ i : Fin n,i.rev.val)=total := by
    rw [←ordinary]
    exact congrArg (2*·) (Equiv.sum_comp Fin.revPerm Fin.val)
  refine ⟨N,(total+n*total)/2,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    simpa [N,sq] using (finProdFinEquiv (cell (i,j))).isLt
  · intro c c' h
    apply cell_inv.injective
    apply finProdFinEquiv.injective
    exact Fin.ext h
  · intro i
    exact weighted_sum _ _ (fixed_digit i) (varying_digit i)
  · intro j
    exact weighted_sum _ _ (varying_digit j) (fixed_digit j)
  · change (∑ i : Fin n,((digit i i).val+n*(digit i i).val))=_
    simpa [digit] using (weighted_sum _ _ reversed reversed)
  · change (∑ i : Fin n,((digit i.rev i).val+n*(digit i i.rev).val))=_
    simpa [digit,phase_rev] using (weighted_sum _ _ reversed ordinary)

/-- Arbitrarily long arithmetic progressions of primes (Green–Tao). -/
def H1 : Prop := ∀ L : ℕ, ∃ p d : ℕ, 0 < d ∧ ∀ k < L, (p+k*d).Prime

/-- The remaining normal magic squares have singly even order. -/
def H2 : Prop := ∀ k : ℕ, 0 < k →
  let n := 4*k+2
  ∃ N : Fin n → Fin n → ℕ, ∃ s : ℕ, (∀ i j, N i j < n^2) ∧
    Function.Injective (fun c : Fin n × Fin n => N c.1 c.2) ∧ IsMagic n N s

theorem main : H1 → H2 → OMA.R_oeis_a269904_R1.H2 := by
  intro hp hs
  refine ⟨hp,?_⟩
  intro n hn he
  by_cases h4 : 4 ∣ n
  · exact doubly_even_square n h4
  · obtain ⟨m,hm⟩ := he
    have hform : n=4*(n/4)+2 := by omega
    have hpos : 0<n/4 := by omega
    generalize hk : n/4=k at hform hpos
    rw [hform]
    exact hs k hpos

end OMA.R_oeis_a269904_R1_H2_R1
