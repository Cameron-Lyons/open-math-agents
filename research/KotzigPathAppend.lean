import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! # Concatenating indexed paths at one common endpoint -/
namespace KotzigPathAppend
open Finset
variable {V K : Type*} {l m : ℕ}

def append (P : Fin (l+1) → V) (Q : Fin (m+1) → V) : Fin (l+m+1) → V :=
  fun i => Fin.append (fun j : Fin l => P j.castSucc) Q ⟨i.val,by omega⟩

theorem right (P : Fin (l+1) → V) (Q : Fin (m+1) → V) (i : Fin (m+1)) :
    append P Q ⟨l+i.val,by omega⟩=Q i := by
  exact Fin.append_right (fun j : Fin l => P j.castSucc) Q i

theorem left (P : Fin (l+1) → V) (Q : Fin (m+1) → V)
    (joint : P (Fin.last l)=Q 0) (i : Fin (l+1)) :
    append P Q ⟨i.val,by omega⟩=P i := by
  by_cases h : i.val < l
  · exact Fin.append_left (fun j : Fin l => P j.castSucc) Q ⟨i.val,h⟩
  · have hi : i=Fin.last l := Fin.ext (by simp; omega)
    subst i
    simpa only [Fin.val_last,Fin.val_zero,Nat.add_zero] using (right P Q 0).trans joint.symm

theorem endpoints (P : Fin (l+1) → V) (Q : Fin (m+1) → V)
    (joint : P (Fin.last l)=Q 0) :
    append P Q 0=P 0 ∧ append P Q (Fin.last (l+m))=Q (Fin.last m) := by
  constructor
  · exact left P Q joint 0
  · exact right P Q (Fin.last m)

theorem injective (P : Fin (l+1) → V) (Q : Fin (m+1) → V)
    (p : Function.Injective P) (q : Function.Injective Q)
    (separate : ∀ i : Fin l, ∀ j : Fin (m+1), P i.castSucc ≠ Q j) :
    Function.Injective (append P Q) := by
  have h := Fin.append_injective_iff.mpr ⟨p.comp (Fin.castSucc_injective l),q,separate⟩
  intro i j eq
  exact Fin.ext (congrArg Fin.val (h eq))

theorem support [DecidableEq V] (P : Fin (l+1) → V) (Q : Fin (m+1) → V)
    (joint : P (Fin.last l)=Q 0) (i : Fin (l+m+1)) :
    append P Q i ∈ univ.image P ∪ univ.image Q := by
  by_cases h : i.val < l
  · have eq := left P Q joint (⟨i.val,by omega⟩ : Fin (l+1))
    rw [show append P Q i=P ⟨i.val,by omega⟩ from eq]
    exact mem_union_left _ (mem_image_of_mem P (mem_univ _))
  · let j : Fin (m+1) := ⟨i.val-l,by omega⟩
    have eq : append P Q i=Q j := by
      convert right P Q j using 1
      congr 1
      apply Fin.ext
      dsimp [j]
      omega
    rw [eq]
    exact mem_union_right _ (mem_image_of_mem Q (mem_univ _))

theorem injective_of_intersection (P : Fin (l+1) → V) (Q : Fin (m+1) → V)
    (p : Function.Injective P) (q : Function.Injective Q)
    (intersect : ∀ i j, P i=Q j → i=Fin.last l) :
    Function.Injective (append P Q) := by
  apply injective P Q p q
  intro i j eq
  have h := congrArg Fin.val (intersect i.castSucc j eq)
  simp only [Fin.val_castSucc,Fin.val_last] at h
  omega

theorem colours (c : V → V → K) (P : Fin (l+1) → V) (Q : Fin (m+1) → V)
    (joint : P (Fin.last l)=Q 0) :
    (fun i : Fin (l+m) => c (append P Q i.castSucc) (append P Q i.succ)) =
      Fin.append (fun i : Fin l => c (P i.castSucc) (P i.succ))
        (fun i : Fin m => c (Q i.castSucc) (Q i.succ)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    have a := left P Q joint j.castSucc
    have b := left P Q joint j.succ
    simp only [Fin.val_castSucc,Fin.val_succ] at a b
    change c (append P Q ⟨j.val,by omega⟩) (append P Q ⟨j.val+1,by omega⟩)=_
    rw [a,b]
  · rw [Fin.append_right]
    have a := right P Q j.castSucc
    have b := right P Q j.succ
    simp only [Fin.val_castSucc,Fin.val_succ] at a b
    change c (append P Q ⟨l+j.val,by omega⟩) (append P Q ⟨l+j.val+1,by omega⟩)=_
    rw [a]
    simpa only [Nat.add_assoc] using congrArg (c (Q j.castSucc)) b

theorem colour_image [DecidableEq K] (c : V → V → K)
    (P : Fin (l+1) → V) (Q : Fin (m+1) → V) (joint : P (Fin.last l)=Q 0) :
    univ.image (fun i : Fin (l+m) => c (append P Q i.castSucc) (append P Q i.succ)) =
      univ.image (fun i : Fin l => c (P i.castSucc) (P i.succ)) ∪
      univ.image (fun i : Fin m => c (Q i.castSucc) (Q i.succ)) := by
  rw [colours c P Q joint]
  ext a
  simp only [mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,eq⟩
    revert eq
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro eq; exact Or.inl ⟨j,by simpa using eq⟩
    · intro eq; exact Or.inr ⟨j,by simpa using eq⟩
  · rintro (⟨i,eq⟩|⟨i,eq⟩)
    · exact ⟨i.castAdd m,by simpa using eq⟩
    · exact ⟨i.natAdd l,by simpa using eq⟩

theorem rainbow (c : V → V → K) (P : Fin (l+1) → V) (Q : Fin (m+1) → V)
    (joint : P (Fin.last l)=Q 0)
    (p : Function.Injective (fun i : Fin l => c (P i.castSucc) (P i.succ)))
    (q : Function.Injective (fun i : Fin m => c (Q i.castSucc) (Q i.succ)))
    (separate : ∀ i : Fin l, ∀ j : Fin m, c (P i.castSucc) (P i.succ) ≠ c (Q j.castSucc) (Q j.succ)) :
    Function.Injective (fun i : Fin (l+m) => c (append P Q i.castSucc) (append P Q i.succ)) := by
  rw [colours c P Q joint]
  exact Fin.append_injective_iff.mpr ⟨p,q,separate⟩

end KotzigPathAppend
