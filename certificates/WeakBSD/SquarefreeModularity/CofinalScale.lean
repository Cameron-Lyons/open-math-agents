import CofinalSharp
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

/-! When the kernels have an eventual geometric rate, the cofinal comparison
determines both the exponential base and the precise admissible constants.
The merged reduction's identify_sha_rate supplies uniqueness of the base. -/
namespace CofinalScale
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

def Window (s : ℕ → ℕ) (D B C : ℕ) : Prop :=
  ∀ K : ℕ, ∃ n≥K, D^n*s n ≤ C*B^n ∧ B^n ≤ C*(D^n*s n)

theorem geometric_iff (s : ℕ → ℕ) (D B C l m : ℕ)
    (hD : 0<D) (hB : 0<B) (hl : 0<l)
    (tail : ∀ n≥m, 0<s n ∧ s (n+1)=l*s n) :
    Window s D B C ↔ D*l=B ∧ s m ≤ C*l^m ∧ l^m ≤ C*s m := by
  have closed (k : ℕ) : s (m+k)=s m*l^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ,(tail (m+k) (by omega)).2,ih,pow_succ]
      ring
  have pointwise (rate : D*l=B) (k : ℕ) :
      (D^(m+k)*s (m+k) ≤ C*B^(m+k) ∧ B^(m+k) ≤ C*(D^(m+k)*s (m+k))) ↔
        (s m ≤ C*l^m ∧ l^m ≤ C*s m) := by
    let z := D^(m+k)*l^k
    have pos : 0<z := mul_pos (pow_pos hD _) (pow_pos hl _)
    have x : D^(m+k)*s (m+k)=s m*z := by rw [closed]; dsimp [z]; ring
    have y : B^(m+k)=l^m*z := by rw [←rate,mul_pow,pow_add l]; dsimp [z]; ring
    rw [x,y,←Nat.mul_assoc C (l^m) z,←Nat.mul_assoc C (s m) z]
    exact and_congr (Nat.mul_le_mul_right_iff pos) (Nat.mul_le_mul_right_iff pos)
  constructor
  · intro w
    have eq := identify_sha_rate hD hB hl tail w
    obtain ⟨n,hn,up,dn⟩ := w m
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨eq,(pointwise eq k).mp ⟨up,dn⟩⟩
  · rintro ⟨eq,up,dn⟩ K
    exact ⟨m+K,by omega,(pointwise eq K).mpr ⟨up,dn⟩⟩

theorem finite_primary_iff (A : Type*) [AddCommGroup A] [Finite (CofinalSharp.Primary A)]
    (D B C : ℕ) (hD : 0<D) (hB : 0<B) :
    Window (fun n => Nat.card (CofinalSharp.Kernel A n)) D B C ↔
      D=B ∧ Nat.card (CofinalSharp.Primary A) ≤ C := by
  obtain ⟨m,hm⟩ := CofinalSharp.stable A
  have : Nonempty (CofinalSharp.Primary A) := ⟨0,0,by simp⟩
  have pos : 0<Nat.card (CofinalSharp.Primary A) := Nat.card_pos
  have tail (n : ℕ) (hn : m≤n) : 0<Nat.card (CofinalSharp.Kernel A n) ∧
      Nat.card (CofinalSharp.Kernel A (n+1))=1*Nat.card (CofinalSharp.Kernel A n) := by
    rw [hm _ hn,hm _ (by omega),one_mul]
    exact ⟨pos,rfl⟩
  constructor
  · intro w
    have eq := identify_sha_rate hD hB (by decide : 0<1) tail w
    rw [mul_one] at eq
    subst B
    exact ⟨rfl,(CofinalSharp.bound_iff A D C hD).mp w⟩
  · rintro ⟨rfl,sz⟩
    exact (CofinalSharp.bound_iff A D C hD).mpr sz

#print axioms geometric_iff
#print axioms finite_primary_iff
end CofinalScale
