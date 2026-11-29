import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity

/-! Necessary shifted prime-pair constraints at an exceptional even integer. -/

namespace GoldbachTwinShift

private theorem prime_residues (q : ℕ) (hq : q.Prime) :
    q = 2 ∨ q = 3 ∨ q % 6 = 1 ∨ q % 6 = 5 := by
  by_cases h2 : q = 2
  · exact Or.inl h2
  by_cases h3 : q = 3
  · exact Or.inr (Or.inl h3)
  have ho := hq.odd_of_ne_two h2
  obtain ⟨k,hk⟩ := ho
  have hnot : ¬ 3 ∣ q := fun h => h3 (((Nat.dvd_prime hq).mp h).resolve_left (by decide)).symm
  omega

/-- A lower twin prime s forces a shifted prime pair in every counterexample
to binary Goldbach satisfying the relaxed assertion. -/
theorem twin_shift (weak : ∀ m : ℕ, 2 < m → Even m →
    ∃ q r : ℕ, (q=1 ∨ q.Prime) ∧ (r=1 ∨ r.Prime) ∧ q+r=m)
    {p s : ℕ} (hp : p%6=5) (hs : s.Prime) (hs' : (s+2).Prime) (hmod : s%6=5)
    (hsize : s+6 < p)
    (missing : ¬ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q+r=p+1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q+r+s=p+2 ∧ q%6=1 ∧ r%6=1 ∧
      ¬ (q+s-1).Prime ∧ ¬ (r+s-1).Prime := by
  have ev : Even (p+2-s) := ⟨(p+2-s)/2, by omega⟩
  obtain ⟨q,r,hq,hr,he⟩ := weak (p+2-s) (by omega) ev
  rcases hq with rfl | hq
  · rcases hr with rfl | hr
    · omega
    · exact (missing ⟨s,r,hs,hr,by omega⟩).elim
  rcases hr with rfl | hr
  · exact (missing ⟨s,q,hs,hq,by omega⟩).elim
  have nq : q ≠ 3 := by
    rintro rfl
    exact missing ⟨s+2,r,hs',hr,by omega⟩
  have nr : r ≠ 3 := by
    rintro rfl
    exact missing ⟨s+2,q,hs',hq,by omega⟩
  have cq := prime_residues q hq
  have cr := prime_residues r hr
  have m : (q+r)%6=2 := by omega
  refine ⟨q,r,hq,hr,by omega,by omega,by omega,?_,?_⟩
  · intro hc
    exact missing ⟨q+s-1,r,hc,hr,by omega⟩
  · intro hc
    exact missing ⟨r+s-1,q,hc,hq,by omega⟩

end GoldbachTwinShift
#print axioms GoldbachTwinShift.twin_shift
