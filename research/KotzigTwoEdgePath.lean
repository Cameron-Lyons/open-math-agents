import research.KotzigPathAppend

/-! # The two-edge path used at an absorber entrance -/
namespace KotzigTwoEdgePath
open Finset

def path {V : Type*} (u w v : V) : Fin 3 → V := ![u,w,v]

theorem injective {V : Type*} (u w v : V) (uw : u ≠ w) (wv : w ≠ v) (uv : u ≠ v) :
    Function.Injective (path u w v) := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [path]

theorem cover {V : Type*} (u w v : V) (i : Fin 3) :
    path u w v i=u ∨ path u w v i=w ∨ path u w v i=v := by
  fin_cases i <;> simp [path]

theorem colours {V K : Type*} (c : V → V → K) (u w v : V) :
    (fun i : Fin 2 => c (path u w v i.castSucc) (path u w v i.succ)) = ![c u w,c w v] := by
  funext i
  fin_cases i <;> rfl

theorem rainbow {V K : Type*} (c : V → V → K) (u w v : V) (ne : c u w ≠ c w v) :
    Function.Injective (fun i : Fin 2 => c (path u w v i.castSucc) (path u w v i.succ)) := by
  rw [colours]
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all

theorem palette {V K : Type*} [DecidableEq K] (c : V → V → K) (u w v : V) :
    univ.image (fun i : Fin 2 => c (path u w v i.castSucc) (path u w v i.succ)) = {c u w,c w v} := by
  rw [colours]
  ext a
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    fin_cases i <;> simp
  · intro h
    rcases mem_insert.mp h with h|h
    · exact mem_image.mpr ⟨0,mem_univ _,h.symm⟩
    · exact mem_image.mpr ⟨1,mem_univ _,(mem_singleton.mp h).symm⟩

end KotzigTwoEdgePath
