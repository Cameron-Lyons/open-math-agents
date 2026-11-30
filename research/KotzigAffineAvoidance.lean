import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Finite avoidance of affine constraints for the Case B path switcher

The length-seven switcher of Montgomery--Pokrovskiy--Sudakov, Lemma 5.2,
uses three freely chosen increments. Every forbidden equality fixes one
increment once the other two are fixed. These finite counting lemmas allow
that coordinate to vary between constraints.
-/
namespace KotzigAffineAvoidance
open Finset
variable {G : Type*} [Fintype G] [DecidableEq G]

theorem first (f : G × G × G → G)
    (inj : ∀ b c, Function.Injective (fun a => f (a,b,c))) (v : G) :
    (univ.filter (fun x => f x=v)).card ≤ (Fintype.card G)^2 := by
  have h := card_le_card_of_injOn (s := univ.filter (fun x => f x=v))
    (t := (univ : Finset (G × G))) Prod.snd (fun _ _ => mem_univ _) (by
      intro x hx y hy eq
      rcases x with ⟨a,b,c⟩
      rcases y with ⟨a',b',c'⟩
      have eb : b=b' := congrArg Prod.fst eq
      have ec : c=c' := congrArg Prod.snd eq
      subst b'; subst c'
      have ea := inj b c ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      exact Prod.ext ea rfl)
  simpa [Fintype.card_prod,pow_two] using h

theorem second (f : G × G × G → G)
    (inj : ∀ a c, Function.Injective (fun b => f (a,b,c))) (v : G) :
    (univ.filter (fun x => f x=v)).card ≤ (Fintype.card G)^2 := by
  have h := card_le_card_of_injOn (s := univ.filter (fun x => f x=v))
    (t := (univ : Finset (G × G))) (fun x => (x.1,x.2.2))
    (fun _ _ => mem_univ _) (by
      intro x hx y hy eq
      rcases x with ⟨a,b,c⟩
      rcases y with ⟨a',b',c'⟩
      have ea : a=a' := congrArg Prod.fst eq
      have ec : c=c' := congrArg Prod.snd eq
      subst a'; subst c'
      have eb := inj a c ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      exact Prod.ext rfl (Prod.ext eb rfl))
  simpa [Fintype.card_prod,pow_two] using h

theorem third (f : G × G × G → G)
    (inj : ∀ a b, Function.Injective (fun c => f (a,b,c))) (v : G) :
    (univ.filter (fun x => f x=v)).card ≤ (Fintype.card G)^2 := by
  have h := card_le_card_of_injOn (s := univ.filter (fun x => f x=v))
    (t := (univ : Finset (G × G))) (fun x => (x.1,x.2.1))
    (fun _ _ => mem_univ _) (by
      intro x hx y hy eq
      rcases x with ⟨a,b,c⟩
      rcases y with ⟨a',b',c'⟩
      have ea : a=a' := congrArg Prod.fst eq
      have eb : b=b' := congrArg Prod.snd eq
      subst a'; subst b'
      have ec := inj a b ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      exact Prod.ext rfl (Prod.ext rfl ec))
  simpa [Fintype.card_prod,pow_two] using h

theorem avoid {I : Type*} [Fintype I] (f : I → G × G × G → G) (v : I → G)
    (small : ∀ i, (univ.filter (fun x => f i x=v i)).card ≤ (Fintype.card G)^2)
    (room : Fintype.card I < Fintype.card G) :
    ∃ x, ∀ i, f i x ≠ v i := by
  classical
  let bad := univ.biUnion (fun i => univ.filter (fun x => f i x=v i))
  have cap : bad.card ≤ Fintype.card I * (Fintype.card G)^2 := by
    simpa [bad] using card_biUnion_le_card_mul (univ : Finset I)
      (fun i => univ.filter (fun x => f i x=v i)) ((Fintype.card G)^2) (fun i _ => small i)
  have pos : 0 < Fintype.card G := Nat.zero_le _ |>.trans_lt room
  have strict : bad.card < (univ : Finset (G × G × G)).card := by
    apply cap.trans_lt
    simpa [Fintype.card_prod,pow_two,Nat.mul_assoc] using
      Nat.mul_lt_mul_of_pos_right room (show 0 < (Fintype.card G)^2 from Nat.pow_pos pos)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card strict
  refine ⟨x,fun i eq => hx ?_⟩
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,eq⟩⟩

end KotzigAffineAvoidance
