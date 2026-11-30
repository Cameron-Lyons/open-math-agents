import BSDCongruentPrimeFamily
import CosetTrace

/-! Finite-index restriction on the registered Tate–Shafarevich group. The
comparison with locally trivial cocycles is imported from @kaleidoKurt’s
BSDCongruentPrimeFamily.lean, commit de0b83ccad5f2ae223ac490cd12dbac091baa84c. -/
namespace ShaCubic
open WeierstrassCurve BSDResearch BSDResearch.ShaBridge
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

/-- The index annihilates an actual registered class if any representative
becomes a coboundary on that subgroup of the absolute Galois group. -/
theorem registered_kernel {K : Type*} [Field K] [NumberField K] (E : Affine K)
    (H : Subgroup (Field.absoluteGaloisGroup K)) [Finite (Field.absoluteGaloisGroup K ⧸ H)]
    (x : E.tateShafarevich) (c : locallyTrivialCocycles E)
    (rep : shaMap E x=Quot.mk _ c)
    (triv : ∃ b : Affine.Point (E⁄(AlgebraicClosure K)), ∀ g ∈ H,
      c.val g=Affine.Point.map (W':=E) g.toAlgHom b-b) : H.index • x=0 := by
  classical
  let A := Affine.Point (E⁄(AlgebraicClosure K))
  let G := Field.absoluteGaloisGroup K
  letI : DistribMulAction G A := {
    smul := fun g b => Affine.Point.map (W':=E) g.toAlgHom b
    one_smul := fun b => by cases b <;> rfl
    mul_smul := fun g h b => (Affine.Point.map_map (W':=E) h.toAlgHom g.toAlgHom b).symm
    smul_zero := fun g => map_zero _
    smul_add := fun g b d => map_add _ b d }
  obtain ⟨b,hb⟩ := triv
  obtain ⟨v,hv⟩ := trace_coboundary (A:=A) H c.val c.property.2.1 b hb
  apply shaMap_injective E
  rw [shaMap_nsmul,shaMap_zero,rep]
  apply (sha_eq_iff (multipleCocycle H.index c) (zeroCocycle E)).mpr
  refine ⟨v,fun g => ?_⟩
  change H.index • c.val g-0=Affine.Point.map (W':=E) g.toAlgHom v-v
  rw [sub_zero]
  exact hv g

theorem cubic_kernel_trivial {K : Type*} [Field K] [NumberField K] (E : Affine K)
    (H : Subgroup (Field.absoluteGaloisGroup K)) [Finite (Field.absoluteGaloisGroup K ⧸ H)]
    (deg : H.index=3) (x : E.tateShafarevich) (n : ℕ) (hx : (2^n:ℕ) • x=0)
    (c : locallyTrivialCocycles E) (rep : shaMap E x=Quot.mk _ c)
    (triv : ∃ b : Affine.Point (E⁄(AlgebraicClosure K)), ∀ g ∈ H,
      c.val g=Affine.Point.map (W':=E) g.toAlgHom b-b) : x=0 := by
  have kill := registered_kernel E H x c rep triv
  rw [deg] at kill
  have d := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  have hc : Nat.Coprime 3 (2^n) := (show Nat.Coprime 3 2 by decide).pow_right n
  rw [hc.gcd_eq_one] at d
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp d)

#print axioms registered_kernel
#print axioms cubic_kernel_trivial
end ShaCubic
