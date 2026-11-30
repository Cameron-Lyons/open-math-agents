import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! Sharp multiplicative constants in a cofinal comparison of dyadic kernels.
When the two exponential bases agree, the least constant is the full size
of the finite subgroup of elements killed by some power of two. -/
namespace CofinalSharp
variable (A : Type*) [AddCommGroup A]
abbrev Primary := {x : A // ∃ n : ℕ, (2^n:ℕ) • x = 0}
abbrev Kernel (n : ℕ) := {x : A // (2^n:ℕ) • x = 0}

private theorem killed_later {A : Type*} [AddCommGroup A] {x : A} {n m : ℕ}
    (h : (2^n:ℕ) • x=0) (hm : n≤m) : (2^m:ℕ) • x=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,mul_nsmul,h,nsmul_zero]

theorem stable [Finite (Primary A)] :
    ∃ M, ∀ n≥M, Nat.card (Kernel A n)=Nat.card (Primary A) := by
  classical
  let := Fintype.ofFinite (Primary A)
  let k (x : Primary A) := x.property.choose
  let M := Finset.univ.sup k
  refine ⟨M,fun n hn => ?_⟩
  have hall (x : Primary A) : (2^n:ℕ) • x.val=0 :=
    killed_later x.property.choose_spec ((Finset.le_sup (Finset.mem_univ x) : k x ≤ M).trans hn)
  let e : Kernel A n ≃ Primary A :=
    ⟨fun x => ⟨x.val,n,x.property⟩,fun x => ⟨x.val,hall x⟩,fun _ => rfl,fun _ => rfl⟩
  exact Nat.card_congr e

/-- For equal positive exponential bases, a fixed constant works on a cofinal
sequence exactly when it is at least the order of the 2-primary group. -/
theorem bound_iff [Finite (Primary A)] (D C : ℕ) (hD : 0<D) :
    (∀ K : ℕ, ∃ n≥K, D^n*Nat.card (Kernel A n) ≤ C*D^n ∧
      D^n ≤ C*(D^n*Nat.card (Kernel A n))) ↔ Nat.card (Primary A) ≤ C := by
  obtain ⟨M,hM⟩ := stable A
  have : Nonempty (Primary A) := ⟨0,0,by simp⟩
  have hg : 0 < Nat.card (Primary A) := Nat.card_pos
  constructor
  · intro H
    obtain ⟨n,hn,h,_⟩ := H M
    rw [hM n hn,mul_comm (D^n)] at h
    exact Nat.le_of_mul_le_mul_right h (pow_pos hD _)
  · intro h K
    let n := max K M
    refine ⟨n,le_max_left _ _,?_⟩
    rw [hM n (le_max_right _ _)]
    constructor
    · simpa [mul_comm] using Nat.mul_le_mul_left (D^n) h
    · calc
        D^n = 1*D^n := (one_mul _).symm
        _ ≤ (C*Nat.card (Primary A))*D^n :=
          Nat.mul_le_mul_right _ (Nat.mul_pos (hg.trans_le h) hg)
        _ = C*(D^n*Nat.card (Primary A)) := by ring

#print axioms stable
#print axioms bound_iff
end CofinalSharp
