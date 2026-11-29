import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
import Mathlib.FieldTheory.Galois.Basic

namespace BSDQuadratic
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem fixed_scalar (s : F ≃ₐ[K] F) (h : s ≠ 1) (deg : (Module.finrank K F).Prime)
    {x : F} (hx : s x=x) : ∃ c : K, algebraMap K F c=x := by
  let U := AlgHom.equalizer s.toAlgHom (AlgHom.id K F)
  have bot : U=⊥ := by
    rcases (Subalgebra.isSimpleOrder_of_finrank_prime K F deg).eq_bot_or_eq_top U with b|t
    · exact b
    · exact (h (by
        ext y
        have hy : y∈U := t ▸ (by simp)
        exact hy)).elim
  have mem : x∈U := hx
  rw [bot,Algebra.mem_bot] at mem
  exact mem

theorem twice [Algebra.IsQuadraticExtension K F] [Algebra.IsSeparable K F] (s : F ≃ₐ[K] F)
    (x : F) : s (s x)=x := by
  have h : s ^ Nat.card (F ≃ₐ[K] F)=1 := pow_card_eq_one'
  rw [IsGalois.card_aut_eq_finrank,Algebra.IsQuadraticExtension.finrank_eq_two,pow_two] at h
  exact congrArg (fun f : F ≃ₐ[K] F => f x) h

#print axioms fixed_scalar
#print axioms twice
end BSDQuadratic
