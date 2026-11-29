import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A four-row obstruction that can be cleared in arbitrarily large aligned
windows of width seven. Let z = u+2 and A = (z−1)(z+2). In the window starting at
n = A²−1, each of n, n−1, n−3 and n−4 splits into two factors at most √(2n).
This supplies the required size range for a second base-p digit in those rows. -/
namespace Erdos396FourRows

private theorem prime_bound {p f g H n : ℕ} (hp : p.Prime) (hf : 0 < f) (hg : 0 < g)
    (hfH : f ≤ H) (hgH : g ≤ H) (hH : H^2 ≤ 2*n) (hd : p ∣ f*g) : p^2 ≤ 2*n := by
  have h : p ≤ H := (hp.dvd_mul.mp hd).elim
    (fun h => (Nat.le_of_dvd hf h).trans hfH) (fun h => (Nat.le_of_dvd hg h).trans hgH)
  exact (Nat.pow_le_pow_left h 2).trans hH

set_option maxRecDepth 2048 in
theorem arbitrarily_large (X : ℕ) : ∃ n ≥ X, 210^8 ∣ n+1 ∧
    ∀ i : ℕ, i=0 ∨ i=1 ∨ i=3 ∨ i=4 → ∀ p : ℕ, p.Prime → p ∣ n-i → p^2 ≤ 2*n := by
  let u := 210^4*X+1944809999
  let b := u^2+5*u+3
  let n := b*(b+2)
  let H := u^2+7*u+11
  have hu : 4 ≤ u := by dsimp [u]; omega
  have hXu : X ≤ u := by dsimp [u]; omega
  have hn : X ≤ n := by dsimp [n,b]; nlinarith [Nat.zero_le (u^2), Nat.zero_le (u^3)]
  have hseed : n+1 = ((u+1)*(u+4))^2 := by dsimp [n,b]; ring
  have ha : u+1 = 210^4*(X+1) := by dsimp [u]; ring
  have hcap : H^2 ≤ 2*n := by
    dsimp [H,n,b]
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
    rw [hv]
    ring_nf
    omega
  have hsize {p f g : ℕ} (hp : p.Prime) (hf : 0 < f) (hg : 0 < g)
      (hfH : f ≤ H) (hgH : g ≤ H) (hd : p ∣ f*g) :=
    prime_bound hp hf hg hfH hgH hcap hd
  refine ⟨n,hn,?_,?_⟩
  · rw [hseed,ha]
    exact ⟨((X+1)*(u+4))^2,by ring⟩
  · intro i hi p hp hd
    rcases hi with rfl | rfl | rfl | rfl
    · exact hsize (f:=b) (g:=b+2) hp (by dsimp [b]; omega) (by omega)
        (by dsimp [b,H]; omega) (by dsimp [b,H]; omega) (by simpa only [Nat.sub_zero] using hd)
    · have eqn : n-1 = (u^2+4*u+2)*(u^2+6*u+7) :=
        Nat.sub_eq_of_eq_add (by dsimp [n,b]; ring)
      rw [eqn] at hd
      exact hsize (f:=u^2+4*u+2) (g:=u^2+6*u+7) hp (by omega) (by omega) (by dsimp [H]; omega) (by dsimp [H]; omega) hd
    · have eqn : n-3 = (u^2+5*u+2)*(u^2+5*u+6) :=
        Nat.sub_eq_of_eq_add (by dsimp [n,b]; ring)
      rw [eqn] at hd
      exact hsize (f:=u^2+5*u+2) (g:=u^2+5*u+6) hp (by omega) (by omega) (by dsimp [H]; omega) (by dsimp [H]; omega) hd
    · have eqn : n-4 = (u^2+3*u+1)*(u^2+7*u+11) :=
        Nat.sub_eq_of_eq_add (by dsimp [n,b]; ring)
      rw [eqn] at hd
      exact hsize (f:=u^2+3*u+1) (g:=u^2+7*u+11) hp (by omega) (by omega) (by dsimp [H]; omega) (le_refl _) hd

end Erdos396FourRows
#print axioms Erdos396FourRows.arbitrarily_large
