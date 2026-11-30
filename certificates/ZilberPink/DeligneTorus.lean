import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic

/-! The Deligne torus on points of real algebras, with its splitting over
complex algebras. Pink, "A Combination of the Conjectures of Mordell–Lang and
André–Oort", §2, uses its complexification as the source of every mixed datum.
This is a prerequisite for the mixed Shimura branch of Zilber–Pink. -/
namespace DeligneTorus
open TensorProduct
open scoped TensorProduct ComplexConjugate
noncomputable section

abbrev Points (R : Type*) [CommRing R] [Algebra ℝ R] := (R ⊗[ℝ] ℂ)ˣ

variable (A : Type*) [CommRing A] [Algebra ℂ A]

private def embedding := IsScalarTower.toAlgHom ℝ ℂ A

def splitHom : A ⊗[ℝ] ℂ →ₐ[A] A × A :=
  ((AlgHom.liftEquiv ℝ A ℂ A) (embedding A)).prod
    ((AlgHom.liftEquiv ℝ A ℂ A) ((embedding A).comp Complex.conjAe.toAlgHom))

theorem split_tmul (r : A) (z : ℂ) : splitHom A (r ⊗ₜ[ℝ] z) =
    (r*algebraMap ℂ A z,r*algebraMap ℂ A (conj z)) := rfl

private def repr (u v : A) : A ⊗[ℝ] ℂ := u • (1 ⊗ₜ[ℝ] (1:ℂ)) + v • (1 ⊗ₜ[ℝ] Complex.I)

private theorem all_repr (x : A ⊗[ℝ] ℂ) : ∃ u v : A, repr A u v=x := by
  let b := Complex.basisOneI.baseChange A
  refine ⟨b.repr x 0,b.repr x 1,?_⟩
  have he := b.sum_repr x
  simpa [repr,b,Fin.sum_univ_two] using he

private abbrev j : A := algebraMap ℂ A Complex.I
private abbrev half : A := algebraMap ℂ A (1/2:ℂ)
private theorem j_sq : j A*j A = -1 := by
  rw [j,←map_mul,Complex.I_mul_I,map_neg,map_one]
private theorem two_half : 2*half A = 1 := by
  have h : (2:ℂ)*(1/2)=1 := by norm_num
  simpa only [map_mul,map_ofNat,map_one,half] using congrArg (algebraMap ℂ A) h

private theorem split_repr (u v : A) : splitHom A (repr A u v) = (u+v*j A,u-v*j A) := by
  simp [repr,map_smul,split_tmul,j,sub_eq_add_neg]

private def recover (q : A × A) : A × A :=
  ((q.1+q.2)*half A,(q.2-q.1)*half A*j A)

private theorem recover_split (u v : A) : recover A (splitHom A (repr A u v))=(u,v) := by
  rw [split_repr]
  apply Prod.ext <;> dsimp [recover]
  · linear_combination u * two_half A
  · linear_combination -2*v*(half A)*j_sq A + v*two_half A

private theorem split_recover (q : A × A) : splitHom A (repr A (recover A q).1 (recover A q).2)=q := by
  obtain ⟨u,v⟩ := q
  rw [split_repr]
  apply Prod.ext <;> dsimp [recover]
  · linear_combination (v-u)*half A*j_sq A + u*two_half A
  · linear_combination (u-v)*half A*j_sq A + v*two_half A

def split : A ⊗[ℝ] ℂ ≃ₐ[A] A × A := AlgEquiv.ofBijective (splitHom A) (by
  constructor
  · intro x y he
    obtain ⟨u,v,rfl⟩ := all_repr A x
    obtain ⟨u',v',rfl⟩ := all_repr A y
    have h := congrArg (recover A) he
    rw [recover_split,recover_split] at h
    exact congrArg₂ (repr A) (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro q
    exact ⟨_,split_recover A q⟩)

def splitPoints : Points A ≃* Aˣ × Aˣ :=
  (Units.mapEquiv (split A).toRingEquiv.toMulEquiv).trans MulEquiv.prodUnits

def weight (R : Type*) [CommRing R] [Algebra ℝ R] : Rˣ →* Points R :=
  Units.map (algebraMap R (R ⊗[ℝ] ℂ)).toMonoidHom

theorem split_weight (r : Aˣ) : splitPoints A (weight A r)=(r,r) := by
  apply Prod.ext <;> apply Units.ext
  · change (splitHom A ((r:A) ⊗ₜ[ℝ] (1:ℂ))).1=_
    rw [split_tmul]; simp
  · change (splitHom A ((r:A) ⊗ₜ[ℝ] (1:ℂ))).2=_
    rw [split_tmul]; simp

#print axioms split
#print axioms split_weight
end
end DeligneTorus
