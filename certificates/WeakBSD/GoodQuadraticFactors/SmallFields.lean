import CubicNorm
import PowerFibres
import Mathlib.FieldTheory.Finite.Extension

/-! The quadratic Frobenius trace formula over every finite field, including
2, 3, 4 and 5 elements. Work over a degree-six extension and descend the norm
from the cubic Frobenius. The Hasse bound is used only over the sextic field.

The coordinate and finite-field descent lemmas in QuadraticHasseCount are
from @perturbedmuffin, @theopavlove and @Cameron-Lyons (commit 3d6b6c02d6).
-/
namespace AllQuadraticTraces
open WeierstrassCurve Affine CubicNorm

private theorem fixed_card {A : Type*} [AddCommGroup A] (T : A →+ A) :
    Nat.card (fixed T) = Nat.card {x : A // T x = x} :=
  Nat.card_congr (Equiv.subtypeEquivRight (fixed_iff T))

private theorem anti_card {A : Type*} [AddCommGroup A] (T : A →+ A) :
    Nat.card (anti T) = Nat.card {x : A // T x = -x} :=
  Nat.card_congr (Equiv.subtypeEquivRight (anti_iff T))

section Tower
variable {F L N C : Type*} [Field F] [Fintype F] [Field L] [Fintype L]
    [Field N] [Fintype N] [Field C] [IsAlgClosed C]
    [Algebra F L] [Algebra F N] [Algebra F C] [Algebra L C] [Algebra N C]
    [IsScalarTower F L C] [IsScalarTower F N C] [Algebra.IsAlgebraic F C]
    [DecidableEq F] [DecidableEq L] [DecidableEq N] [DecidableEq C]

include N C in
private theorem tower_trace (E : Affine F) [E.IsElliptic]
    (h2 : Fintype.card L = Fintype.card F ^ 2)
    (h6 : Fintype.card N = Fintype.card F ^ 6) :
    (Fintype.card L:ℤ)+1-Nat.card (E.baseChange L).Point =
      ((Fintype.card F:ℤ)+1-Nat.card E.Point)^2-2*Fintype.card F := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F C
  let f := Point.map (W' := E) σ.toAlgHom
  have spatial (x : C) (n : ℕ) : (σ ^ n) x = x ^ (Fintype.card F ^ n) := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have m3 : cube f = Point.map (W' := E) (σ^3).toAlgHom := by
    apply AddMonoidHom.ext
    intro P; cases P <;> rfl
  have m6 : square (cube f) = Point.map (W' := E) (σ^6).toAlgHom := by
    apply AddMonoidHom.ext
    intro P; cases P <;> rfl
  have m2 : square f = Point.map (W' := E) (σ^2).toAlgHom := by
    apply AddMonoidHom.ext
    intro P; cases P <;> rfl
  have c6 : Nat.card (fixed (square (cube f))) = Nat.card (E.baseChange N).Point := by
    rw [fixed_card,m6]
    apply (QuadraticHasseCount.card_fixed_points_of_image E (σ^6).toAlgHom _).symm
    intro x
    change (σ^6) x = x ↔ _
    rw [spatial,h6.symm]
    exact QuadraticHasseCount.frobenius_fixed_iff
  have c2 : Nat.card (fixed (square f)) = Nat.card (E.baseChange L).Point := by
    rw [fixed_card,m2]
    apply (QuadraticHasseCount.card_fixed_points_of_image E (σ^2).toAlgHom _).symm
    intro x
    change (σ^2) x = x ↔ _
    rw [spatial,h2.symm]
    exact QuadraticHasseCount.frobenius_fixed_iff
  have c1 : Nat.card (fixed f) = Nat.card E.Point := by
    rw [fixed_card]
    exact (QuadraticHasseCount.card_frobenius_fixed (K:=C) E).symm
  have hsum := BSDQuadraticFibre.fixed_anti_count E σ (fun _ => QuadraticHasseCount.frobenius_fixed_iff)
  change Nat.card {P // f P = P} + Nat.card {P // f P = -P} = _ at hsum
  rw [←fixed_card,←anti_card,c1] at hsum
  let Q := Fintype.card F ^ 3
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hQ : 6 ≤ Q := by
    have h := Nat.pow_le_pow_left hq 3
    change 6 ≤ Fintype.card F ^ 3
    omega
  have hh : Nat.card (fixed (cube f)) + Nat.card (anti (cube f)) ≤ 2*(Q+1) := by
    rw [fixed_card,anti_card,m3]
    exact PowerFibres.power_fixed_anti_bound E (σ^3) Q (by omega) (fun x => spatial x 3)
  let _ : (E.baseChange N).IsElliptic := inferInstanceAs (E.map (algebraMap F N)).IsElliptic
  have hasse := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound (E.baseChange N)
  have hn : Fintype.card N = Q^2 := h6.trans (by dsimp [Q]; ring)
  rw [Nat.card_eq_fintype_card, hn, Nat.cast_pow] at hasse
  have lower : ((Q:ℤ)-1)^2 ≤ (Nat.card (fixed (square (cube f))):ℤ) := by
    rw [c6]
    have h := le_of_sq_le_sq (b:=2*(Q:ℤ)) (by nlinarith only [hasse] :
      (((Q:ℤ)^2+1)-Nat.card (E.baseChange N).Point)^2 ≤ (2*(Q:ℤ))^2) (by positivity)
    linarith
  have eqn := card_if_onto f (descend f (onto_of_large (cube f) Q hQ hh lower))
  rw [c2,c1] at eqn
  rw [h2,Nat.cast_pow,eqn,Nat.cast_mul]
  have hs : (Nat.card E.Point:ℤ) + Nat.card (anti f) = 2*((Fintype.card F:ℤ)+1) := by exact_mod_cast hsum
  rw [show (Nat.card (anti f):ℤ) = 2*((Fintype.card F:ℤ)+1)-Nat.card E.Point by linarith]
  ring
end Tower

theorem quadratic_trace {F L : Type*} [Field F] [Fintype F] [Field L] [Fintype L]
    [Algebra F L] [DecidableEq F] [DecidableEq L] (E : Affine F) [E.IsElliptic]
    (hdeg : Module.finrank F L = 2) :
    (Fintype.card L:ℤ)+1-Nat.card (E.baseChange L).Point =
      ((Fintype.card F:ℤ)+1-Nat.card E.Point)^2-2*Fintype.card F := by
  classical
  let p := ringChar L
  let _ : Fact p.Prime := ⟨CharP.char_is_prime L _⟩
  let N := FiniteField.Extension L p 3
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Algebra F N := ((algebraMap L N).comp (algebraMap F L)).toAlgebra
  let _ : IsScalarTower F L N := IsScalarTower.of_algebraMap_eq' rfl
  let C := AlgebraicClosure N
  let _ : Algebra.IsAlgebraic F C := Algebra.IsAlgebraic.trans F N C
  have h2 : Fintype.card L = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K:=F) (V:=L),hdeg]
  have h6 : Fintype.card N = Fintype.card F ^ 6 := by
    rw [Fintype.card_eq_nat_card,FiniteField.natCard_extension, Nat.card_eq_fintype_card,h2]
    ring
  apply tower_trace (N:=N) (C:=C) E h2 h6

#print axioms quadratic_trace
end AllQuadraticTraces
