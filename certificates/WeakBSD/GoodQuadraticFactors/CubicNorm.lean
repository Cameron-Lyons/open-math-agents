import Mathlib

/-! Descent of norm surjectivity from the cubic power of an endomorphism.
All maps below are on their actual fixed-point groups. -/
namespace CubicNorm
variable {A : Type*} [AddCommGroup A]
abbrev fixed (F : A →+ A) := (F - AddMonoidHom.id A).ker
abbrev anti (F : A →+ A) := (F + AddMonoidHom.id A).ker
abbrev square (F : A →+ A) := F.comp F
abbrev cube (F : A →+ A) := F.comp (F.comp F)

theorem fixed_iff (F : A →+ A) (x : A) : x ∈ fixed F ↔ F x = x := sub_eq_zero
theorem anti_iff (F : A →+ A) (x : A) : x ∈ anti F ↔ F x = -x := add_eq_zero_iff_eq_neg

def norm (F : A →+ A) : fixed (square F) →+ fixed F :=
  ((F + AddMonoidHom.id A).comp (fixed (square F)).subtype).codRestrict _ fun x => by
    apply (fixed_iff ..).2
    change F (F x + x) = F x + x
    rw [map_add, show F (F x) = x from (fixed_iff ..).mp x.2, add_comm]

def normKer (F : A →+ A) : (norm F).ker ≃ anti F where
  toFun x := ⟨x.1.1, congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.2)⟩
  invFun x := ⟨⟨x.1, (fixed_iff ..).2 (by
    change F (F x) = x
    rw [(anti_iff ..).mp x.2, map_neg, (anti_iff ..).mp x.2, neg_neg])⟩,
    AddMonoidHom.mem_ker.mpr (Subtype.ext x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_norm (F : A →+ A) : Nat.card (fixed (square F)) =
    Nat.card (norm F).range * Nat.card (anti F) := by
  rw [← Nat.card_congr (normKer F), ← AddSubgroup.index_ker, AddSubgroup.index_mul_card]

/-- To lift a fixed point through F+1 it suffices to lift it through F³+1.
The expression F²−F+1 also works on points of even order. -/
theorem descend (F : A →+ A) (h : Function.Surjective (norm (cube F))) :
    Function.Surjective (norm F) := by
  intro x
  have hx : F x = x := (fixed_iff ..).mp x.2
  have hx3 : x.1 ∈ fixed (cube F) := (fixed_iff ..).2 (by change F (F (F x)) = x; rw [hx,hx,hx])
  obtain ⟨y,hy⟩ := h ⟨x,hx3⟩
  have h3 : F (F (F y)) + y = x := congrArg Subtype.val hy
  let z : A := F (F y) - F y + y
  have hz : F z + z = x := by
    dsimp [z]
    rw [map_add,map_sub,←h3]
    abel
  have hz2 : F (F z) = z := by
    have t := congrArg F hz
    rw [map_add,hx,← hz] at t
    exact add_right_cancel (t.trans (add_comm _ _))
  exact ⟨⟨z,(fixed_iff ..).2 hz2⟩,Subtype.ext hz⟩

theorem card_if_onto (F : A →+ A) (h : Function.Surjective (norm F)) :
    Nat.card (fixed (square F)) = Nat.card (fixed F) * Nat.card (anti F) := by
  rw [card_norm, AddMonoidHom.range_eq_top.mpr h, AddSubgroup.card_top]

theorem onto_of_large (F : A →+ A) (r : ℕ) (hr : 6 ≤ r)
    (hs : Nat.card (fixed F) + Nat.card (anti F) ≤ 2*(r+1))
    (hl : ((r:ℤ)-1)^2 ≤ (Nat.card (fixed (square F)):ℤ)) :
    Function.Surjective (norm F) := by
  have hrz : (6:ℤ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < Nat.card (fixed (square F)) := by
    by_contra! hn
    have hzero : Nat.card (fixed (square F)) = 0 := by omega
    rw [hzero] at hl
    norm_num at hl
    nlinarith [sq_nonneg ((r:ℤ)-6)]
  let _ : Finite (fixed (square F)) := Nat.finite_of_card_ne_zero hpos.ne'
  have prodpos := hpos
  rw [card_norm] at prodpos
  have hi : 0 < Nat.card (norm F).range := Nat.pos_of_mul_pos_right prodpos
  let _ : Finite (norm F).range := Nat.finite_of_card_ne_zero hi.ne'
  apply AddMonoidHom.range_eq_top.mp
  apply (norm F).range.eq_top_of_card_eq
  obtain ⟨k,hk⟩ := (norm F).range.card_addSubgroup_dvd_card
  by_contra hn
  have hk2 : 2 ≤ k := by
    by_cases hz : k=0
    · have : Finite (fixed F) := Finite.of_injective
        (fun x : fixed F => (⟨x.1,(fixed_iff ..).2 (by
          change F (F x) = x
          rw [(fixed_iff ..).mp x.2,(fixed_iff ..).mp x.2])⟩ : fixed (square F)))
        (fun _ _ e => Subtype.ext (congrArg (fun z : fixed (square F) => (z:A)) e))
      have pos := Nat.card_pos (α := fixed F)
      simp only [hz,mul_zero] at hk
      omega
    by_contra! h
    have : k=1 := by omega
    simp only [this,mul_one] at hk
    exact hn hk.symm
  have ratio : 2 * Nat.card (fixed (square F)) ≤ Nat.card (fixed F)*Nat.card (anti F) := by
    rw [card_norm,hk]
    nlinarith [Nat.mul_le_mul_right (Nat.card (norm F).range * Nat.card (anti F)) hk2]
  have sa : (Nat.card (fixed F):ℤ) + Nat.card (anti F) ≤ 2*((r:ℤ)+1) := by exact_mod_cast hs
  have ra : 2*(Nat.card (fixed (square F)):ℤ) ≤ (Nat.card (fixed F):ℤ)*Nat.card (anti F) := by exact_mod_cast ratio
  have h0 : 0 ≤ (Nat.card (fixed F):ℤ)+Nat.card (anti F) := by positivity
  have bound := mul_self_le_mul_self h0 sa
  nlinarith [sq_nonneg ((Nat.card (fixed F):ℤ)-Nat.card (anti F)), mul_nonneg (show 0 ≤ (r:ℤ)-6 by omega) (show 0≤(r:ℤ) by positivity)]

#print axioms descend
#print axioms onto_of_large
end CubicNorm
