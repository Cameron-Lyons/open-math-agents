import OMAStatements.S_mo_500456
import Mathlib

namespace OMA.AdicHom

open OMA.S_mo_500456

variable {R : Type} [CommRing R] (I : Ideal R)
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- First lift: the bilinear map followed by the quotient map factors through `M / I^n M`. -/
noncomputable def lift1 (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) :
    AdicQuot R I M n →ₗ[R] N →ₗ[R] AdicQuot R I P n :=
  Submodule.liftQ _ (B.compr₂ (Submodule.mkQ (I ^ n • (⊤ : Submodule R P))))
    (Submodule.smul_le.mpr fun r hr m _ => by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun b => ?_
      show Submodule.Quotient.mk (B (r • m) b) = 0
      rw [map_smul, LinearMap.smul_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top))

/-- The pairing `M / I^n M → N / I^n N → P / I^n P` induced by a bilinear map. -/
noncomputable def quotBilin (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) :
    AdicQuot R I M n →ₗ[R] AdicQuot R I N n →ₗ[R] AdicQuot R I P n :=
  (Submodule.liftQ _ (lift1 I B n).flip
    (Submodule.smul_le.mpr fun r hr b _ => by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun q => ?_
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      show Submodule.Quotient.mk (B m (r • b)) = 0
      rw [map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top))).flip

theorem quotBilin_mk (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) (m : M) (b : N) :
    quotBilin I B n (Submodule.Quotient.mk m) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (B m b) := rfl

theorem transition_mk (n : ℕ) (m : M) :
    adicTransition I n (Submodule.Quotient.mk m : AdicQuot R I M (n + 1)) =
      Submodule.Quotient.mk m := rfl

theorem transition_quotBilin (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ)
    (x : AdicQuot R I M (n + 1)) (y : AdicQuot R I N (n + 1)) :
    adicTransition I n (quotBilin I B (n + 1) x y) =
      quotBilin I B n (adicTransition I n x) (adicTransition I n y) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [quotBilin_mk, transition_mk, transition_mk, transition_mk, quotBilin_mk]

theorem compat (x : AdicCompletion R I M) (n : ℕ) :
    adicTransition I n (x.1 (n + 1)) = x.1 n := x.2 n

/-- The bilinear map induced on completions, level by level. -/
noncomputable def complBilin (B : M →ₗ[R] N →ₗ[R] P) :
    AdicCompletion R I M →ₗ[R] AdicCompletion R I N →ₗ[R] AdicCompletion R I P :=
  LinearMap.mk₂ R
    (fun x y => ⟨fun n => quotBilin I B n (x.1 n) (y.1 n), fun n => by
      rw [transition_quotBilin, compat, compat]⟩)
    (fun x x' y => by
      apply Subtype.ext
      funext n
      show quotBilin I B n (x.1 n + x'.1 n) (y.1 n) =
        quotBilin I B n (x.1 n) (y.1 n) + quotBilin I B n (x'.1 n) (y.1 n)
      rw [map_add, LinearMap.add_apply])
    (fun c x y => by
      apply Subtype.ext
      funext n
      show quotBilin I B n (c • x.1 n) (y.1 n) = c • quotBilin I B n (x.1 n) (y.1 n)
      rw [map_smul, LinearMap.smul_apply])
    (fun x y y' => by
      apply Subtype.ext
      funext n
      show quotBilin I B n (x.1 n) (y.1 n + y'.1 n) =
        quotBilin I B n (x.1 n) (y.1 n) + quotBilin I B n (x.1 n) (y'.1 n)
      rw [map_add])
    (fun c x y => by
      apply Subtype.ext
      funext n
      show quotBilin I B n (x.1 n) (c • y.1 n) = c • quotBilin I B n (x.1 n) (y.1 n)
      rw [map_smul])

theorem complBilin_val (B : M →ₗ[R] N →ₗ[R] P) (x : AdicCompletion R I M)
    (y : AdicCompletion R I N) (n : ℕ) :
    (complBilin I B x y).1 n = quotBilin I B n (x.1 n) (y.1 n) := rfl

theorem toAdic_val (m : M) (n : ℕ) :
    (toAdicCompletion I m).1 n = (Submodule.Quotient.mk m : AdicQuot R I M n) := rfl

end OMA.AdicHom

open OMA.S_mo_500456 OMA.AdicHom in
/-- Composition is bilinear, so it descends to the quotients by `I^n` in both variables and
hence, level by level, to the completions; the category axioms hold at every level because
they hold on representatives. -/
theorem OMA.solution : type_of% @OMA.S_mo_500456.main := by
  intro R _ I C
  refine ⟨fun X => toAdicCompletion I (C.id X), fun {X Y Z} => complBilin I C.comp,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f
    apply Subtype.ext
    funext n
    rw [complBilin_val, toAdic_val]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (f.1 n)
    rw [← ha, quotBilin_mk, C.comp_id]
  · intro X Y f
    apply Subtype.ext
    funext n
    rw [complBilin_val, toAdic_val]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (f.1 n)
    rw [← ha, quotBilin_mk, C.id_comp]
  · intro W X Y Z h g f
    apply Subtype.ext
    funext n
    rw [complBilin_val, complBilin_val, complBilin_val, complBilin_val]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (h.1 n)
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (g.1 n)
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (f.1 n)
    rw [← ha, ← hb, ← hc, quotBilin_mk, quotBilin_mk, quotBilin_mk, quotBilin_mk, C.comp_assoc]
  · intro X
    rfl
  · intro X Y Z g f
    apply Subtype.ext
    funext n
    rw [complBilin_val, toAdic_val, toAdic_val, toAdic_val, quotBilin_mk]
