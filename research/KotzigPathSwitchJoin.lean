import research.KotzigPathSwitchCores
import research.KotzigPathSwitchTranslation

/-! # Attaching the two outer edges of a Case B switcher -/
namespace KotzigPathSwitchJoin
open Finset KotzigPathSwitchCoordinates KotzigPathSwitchCores

def join {G : Type*} [AddCommGroup G] (u v z : G) (P : Fin 6 → G) : Fin 8 → G :=
  Fin.cons u (Fin.snoc (fun i => z+P i) v)

theorem injective {G : Type*} [AddCommGroup G] (u v z : G) (P : Fin 6 → G)
    (uv : u ≠ v) (inj : Function.Injective P)
    (left : ∀ i, z+P i ≠ u) (right : ∀ i, z+P i ≠ v) :
    Function.Injective (join u v z P) := by
  apply Fin.cons_injective_of_injective
  · simp only [Fin.range_snoc,Set.mem_insert_iff,Set.mem_range,not_or,not_exists]
    exact ⟨uv,left⟩
  · apply Fin.snoc_injective_of_injective
    · intro i j eq
      exact inj (add_left_cancel eq)
    · rintro ⟨i,eq⟩
      exact right i eq

theorem endpoints {G : Type*} [AddCommGroup G] (u v z : G) (P : Fin 6 → G) :
    join u v z P 0=u ∧ join u v z P 7=v := by
  constructor <;> rfl

theorem inner {G : Type*} [AddCommGroup G] (u v z : G) (P : Fin 6 → G) (i : Fin 6) :
    join u v z P i.castSucc.succ = z+P i := by
  simp [join]

theorem increments {G : Type*} [AddCommGroup G] (u v z t : G) (P : Fin 6 → G)
    (start : P 0=0) (finish : P 5=t) :
    (fun i : Fin 7 => join u v z P i.succ-join u v z P i.castSucc) =
      Fin.cons (z-u) (Fin.snoc (fun i : Fin 5 => P i.succ-P i.castSucc) (v-(z+t))) := by
  funext i
  fin_cases i
  · change (z+P 0)-u=z-u
    rw [start,add_zero]
  · change (z+P 1)-(z+P 0)=P 1-P 0
    abel
  · change (z+P 2)-(z+P 1)=P 2-P 1
    abel
  · change (z+P 3)-(z+P 2)=P 3-P 2
    abel
  · change (z+P 4)-(z+P 3)=P 4-P 3
    abel
  · change (z+P 5)-(z+P 4)=P 5-P 4
    abel
  · change v-(z+P 5)=v-(z+t)
    rw [finish]

end KotzigPathSwitchJoin
