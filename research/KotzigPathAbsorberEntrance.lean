import research.KotzigPathEntranceShift

/-! # Two-edge entrances for a one-of-many colour absorber

All choices share the same endpoint a. Choice i uses the prescribed colour
c i and a new colour d i; the new colours are distinct and avoid the whole
prescribed palette. A chain of two-colour switchers will supply all d j
except d i, leaving a common final palette and the chosen c i.
-/
namespace KotzigPathAbsorberEntrance
open Finset KotzigLeaf KotzigRandomSwitcher KotzigSignedColours KotzigPathSwitchCores

theorem entrance {n m : ℕ} (hn : 0 < n) (c : Fin m ↪ Fin n)
    (u v : Fin (2*n+1)) (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (room : (m+1)*(X.card+2)+m*(2*(m+D.card)+1)+m^2 < 2*n+1) :
    ∃ (a : Fin (2*n+1)) (y : Fin m ↪ Fin (2*n+1)) (d : Fin m ↪ Fin n),
      a ≠ u ∧ a ≠ v ∧ a ∉ X ∧
      (∀ i, y i ≠ u ∧ y i ≠ a ∧ y i ≠ v ∧ y i ∉ X) ∧
      (∀ i, d i ∉ univ.image c ∪ D) ∧
      (∀ i, nd n hn u (y i)=d i ∧ nd n hn (y i) a=c i) := by
  classical
  let s : Fin m → Fin (2*n+1) := fun i => step (c i)
  let B := insert u (insert v X)
  let Y := B.image (fun a => a-u)
  let F := signedPalette (univ.image c ∪ D)
  have yc : Y.card ≤ X.card+2 := by
    have h := card_image_le (s:=B) (f:=fun a => a-u)
    have h₁ := card_insert_le u (insert v X)
    have h₂ := card_insert_le v X
    dsimp only [Y,B] at *
    omega
  have fc : F.card ≤ 2*(m+D.card)+1 := by
    have h := signedPalette_card (univ.image c ∪ D)
    have h₁ := card_union_le (univ.image c) D
    have h₂ := card_image_le (s:=univ) (f:=c)
    simp only [card_univ,Fintype.card_fin] at h₂
    dsimp only [F]
    omega
  have cap : (m+1)*Y.card+m*F.card+m^2 < 2*n+1 := by
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ yc) (Nat.mul_le_mul_left _ fc)) _) room
  obtain ⟨z,free,avoid,opposite⟩ := KotzigPathEntranceShift.choose s Y F cap
  have outside (b : Fin (2*n+1)) (h : b ∉ Y) :
      u+b ≠ u ∧ u+b ≠ v ∧ u+b ∉ X := by
    have hb : u+b ∉ B := by
      intro mem
      exact h (mem_image.mpr ⟨u+b,mem,by abel⟩)
    simpa only [B,mem_insert,not_or] using hb
  have si : Function.Injective s := by
    intro i j eq
    apply c.injective
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))
  have nz (i : Fin m) : z+s i ≠ 0 := (palette_avoid _ _ (avoid i).2).1
  let d : Fin m → Fin n := fun i => label hn (z+s i)
  have di : Function.Injective d := by
    intro i j eq
    have h := (label_signed hn (nz i) (nz j)).mp eq
    rcases h with h|h
    · exact si (add_left_cancel h)
    · exact (opposite i j h).elim
  let y : Fin m → Fin (2*n+1) := fun i => u+(z+s i)
  have yi : Function.Injective y := by
    intro i j eq
    exact si (add_left_cancel (add_left_cancel eq))
  have ya (i : Fin m) : y i ≠ u+z := by
    intro eq
    have h : s i=0 := add_left_cancel (a:=z) (by simpa only [add_zero] using add_left_cancel eq)
    have hv := congrArg Fin.val h
    simp [s,step] at hv
  refine ⟨u+z,⟨y,yi⟩,⟨d,di⟩,(outside z free).1,(outside z free).2.1,
    (outside z free).2.2,?_,?_,?_⟩
  · intro i
    exact ⟨(outside _ (avoid i).1).1,ya i,(outside _ (avoid i).1).2.1,
      (outside _ (avoid i).1).2.2⟩
  · intro i
    exact KotzigSignedColours.avoid hn _ (avoid i).2
  · intro i
    constructor
    · change nd n hn u (u+(z+s i))=label hn (z+s i)
      rw [edge_label hn (outside _ (avoid i).1).1.symm]
      change label hn (u+(z+s i)-u)=label hn (z+s i)
      congr 1
      abel
    · apply (nd_eq_iff hn (ya i) (c i)).mpr
      apply mem_insert_of_mem
      apply mem_singleton.mpr
      change u+z=(u+(z+step (c i)))-step (c i)
      abel

end KotzigPathAbsorberEntrance
