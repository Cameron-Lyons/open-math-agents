import CofinalHeightIndex

/-! The optimal comparison constant as the size of an intrinsic quotient.
For a group with finite p-torsion, quotient all its p-primary torsion by
the subgroup of its p-primary elements of infinite p-height. Its order is
the eventual normalized size of the dyadic (or general p-power) layers. -/
namespace CofinalReduced
open CofinalHeightIndex OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
noncomputable section
variable (A : Type*) [AddCommGroup A] (p : ℕ)

abbrev R (k : ℕ) := (nsmulAddMonoidHom (α:=A) (p^k)).range
abbrev infiniteRange := ⨅ k : ℕ, R A p k
abbrev deep (n : ℕ) := torsionLayer A p n ⊓ infiniteRange A p
abbrev primary := ⨆ n : ℕ, torsionLayer A p n
abbrev reducedSize := (infiniteRange A p).relIndex (primary A p)

private theorem slice_product (n k : ℕ) :
    Nat.card (torsionLayer A p (n+k)) =
      Nat.card ↥(torsionLayer A p n ⊓ R A p k) * Nat.card (torsionLayer A p k) := by
  let f := (nsmulAddMonoidHom (α:=A) (p^k)).comp (torsionLayer A p (n+k)).subtype
  have hr : f.range=torsionLayer A p n ⊓ R A p k := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨by change p^n • (p^k • y.val)=0; rw [←mul_smul,←pow_add]; exact y.property,⟨y.val,rfl⟩⟩
    · rintro ⟨hx,y,rfl⟩
      exact ⟨⟨y,by change p^(n+k) • y=0; rw [pow_add,mul_smul]; exact hx⟩,rfl⟩
  let e : f.ker ≃ torsionLayer A p k :=
    ⟨fun x => ⟨x.val.val,x.property⟩,fun x => ⟨⟨x.val,by
      change p^(n+k) • x.val=0
      rw [pow_add,mul_smul,show p^k • x.val=0 from x.property,smul_zero]⟩,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [←hr,←Nat.card_congr e,←AddSubgroup.index_ker]
  exact f.ker.index_mul_card.symm

theorem monoT : Monotone (torsionLayer A p) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change p^(n+1) • x=0
  rw [pow_succ',mul_smul,show p^n • x=0 from hx,smul_zero]

theorem deep_depth (hfin : Finite {x:A // p • x=0}) (n : ℕ) :
    ∃ m, torsionLayer A p n ⊓ R A p m = deep A p n ∧
      Nat.card (deep A p n)=Nat.card (allHeights A p)^n := by
  obtain ⟨pos,m,tail⟩ := torsion_growth A p hfin
  let v := Nat.card (allHeights A p)
  let s (j : ℕ) := Nat.card (torsionLayer A p j)
  change ∀ j, 0<s j at pos
  change ∀ j≥m, s (j+1)=v*s j at tail
  let H (k : ℕ) := torsionLayer A p n ⊓ R A p k
  have closed (k : ℕ) (hk : m≤k) (t : ℕ) : s (t+k)=v^t*s k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_add,tail (t+k) (by omega),ih,pow_succ']
      ac_rfl
  have card (k : ℕ) (hk : m≤k) : Nat.card (H k)=v^n := by
    apply Nat.eq_of_mul_eq_mul_right (pos k)
    exact (slice_product A p n k).symm.trans (closed k hk n)
  let : Finite (torsionLayer A p n) := Nat.finite_of_card_ne_zero (pos n).ne'
  have fin (k : ℕ) : Finite (H k) := Finite.of_injective _
    (AddSubgroup.inclusion_injective (show H k ≤ torsionLayer A p n from inf_le_left))
  have anti : Antitone H := antitone_nat_of_succ_le (fun k =>
    inf_le_inf_left _ (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le p k))
  have eqH (k : ℕ) (hk : m≤k) : H k=H m := by
    apply AddSubgroup.eq_of_le_of_card_ge (anti hk)
    rw [card _ hk,card _ le_rfl]
  have inter : H m=⨅ k, H k := by
    apply le_antisymm _ (iInf_le _ m)
    apply le_iInf
    intro k
    exact (eqH (max m k) (le_max_left _ _)).symm.le.trans (anti (le_max_right _ _))
  have canonical : H m=deep A p n := by simpa only [H,deep,infiniteRange,←inf_iInf] using inter
  exact ⟨m,canonical,canonical ▸ card m le_rfl⟩

theorem deep_card (hfin : Finite {x:A // p • x=0}) (n : ℕ) :
    Nat.card (deep A p n)=Nat.card (allHeights A p)^n := by
  obtain ⟨_,_,h⟩ := deep_depth A p hfin n
  exact h

/-- The finite-height quotient is finite, and its cardinal is exactly the
least window constant at the matched growth rate. -/
theorem sharp_quotient (hfin : Finite {x:A // p • x=0}) :
    0 < reducedSize A p ∧
    ∃ m, (∀ n≥m, Nat.card (torsionLayer A p n)=reducedSize A p*(Nat.card (allHeights A p))^n) ∧
      ∀ D B C : ℕ, 0<D → 0<B → (CofinalScale.Window (fun n => Nat.card (torsionLayer A p n)) D B C ↔
        D*Nat.card (allHeights A p)=B ∧ reducedSize A p ≤ C) := by
  obtain ⟨m,hP,stable,iff⟩ := exact_constant A p hfin
  obtain ⟨pos,_,_⟩ := torsion_growth A p hfin
  let v := Nat.card (allHeights A p)
  have hv : 0<v := by
    have hh := pos (m+1)
    change 0<Nat.card (torsionLayer A p (m+1)) at hh
    rw [stable _ (by omega)] at hh
    change 0 < Nat.card (allHeights A p)
    exact Nat.pos_of_ne_zero (fun e => by rw [e,zero_pow (Nat.succ_ne_zero m),Nat.mul_zero] at hh; exact Nat.lt_irrefl _ hh)
  let π := QuotientAddGroup.mk' (infiniteRange A p)
  let I (n : ℕ) := (torsionLayer A p n).map π
  have eqCard (n : ℕ) (hn : m≤n) : Nat.card (I n)=initialLoss A p m := by
    have eq := AddSubgroup.relIndex_mul_relIndex (⊥:AddSubgroup A) (deep A p n) (torsionLayer A p n)
      bot_le inf_le_left
    simp only [AddSubgroup.relIndex_bot_left] at eq
    rw [deep_card A p hfin n,stable n hn,AddSubgroup.inf_relIndex_left] at eq
    have ker : π.ker=infiniteRange A p := QuotientAddGroup.ker_mk' _
    rw [←ker,AddSubgroup.relIndex_ker] at eq
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hv n)
    rw [mul_comm] at eq
    exact eq
  have monoI : Monotone I := fun _ _ h => AddSubgroup.map_mono (monoT A p h)
  have ei (n : ℕ) (hn : m≤n) : I m=I n := by
    let : Finite (I n) := Nat.finite_of_card_ne_zero ((eqCard n hn).trans_ne hP.ne')
    apply AddSubgroup.eq_of_le_of_card_ge (monoI hn)
    rw [eqCard m le_rfl,eqCard n hn]
  have union : (primary A p).map π = I m := by
    rw [primary,AddSubgroup.map_iSup]
    apply le_antisymm _ (le_iSup I m)
    apply iSup_le
    intro n
    exact (monoI (le_max_right m n)).trans ((ei (max m n) (le_max_left m n)).symm.le)
  have hred : reducedSize A p=initialLoss A p m := by
    change (infiniteRange A p).relIndex (primary A p)=_
    rw [←show π.ker=infiniteRange A p from QuotientAddGroup.ker_mk' _,AddSubgroup.relIndex_ker,union]
    exact eqCard m le_rfl
  rw [hred]
  exact ⟨hP,m,stable,iff⟩

#print axioms deep_card
#print axioms sharp_quotient
end
end CofinalReduced
