import CofinalScale

/-! Exact multiplicative loss from the finite-height p-torsion of an abelian
group, allowing nonzero p-divisible corank. The kernel/image argument below
specializes the one in olenzma's torsion_growth, used in the merged R3 reduction.
Its relative indices retain the information in the initial growth levels. -/
namespace CofinalHeightIndex
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
noncomputable section
variable (A : Type*) [AddCommGroup A] (p : ℕ)
abbrev torsionLayer (n : ℕ) := (nsmulAddMonoidHom (α:=A) (p^n)).ker
abbrev height (n : ℕ) := (nsmulAddMonoidHom (α:=A) p).ker ⊓
  (nsmulAddMonoidHom (α:=A) (p^n)).range
abbrev allHeights := (nsmulAddMonoidHom (α:=A) p).ker ⊓
  ⨅ n : ℕ, (nsmulAddMonoidHom (α:=A) (p^n)).range
def initialLoss (n : ℕ) : ℕ := ∏ j ∈ Finset.range n, (allHeights A p).relIndex (height A p j)

/-- Each step has multiplicity equal to the size of the p-torsion image
at that height. This identity of Nat.card also holds without finiteness. -/
theorem step (n : ℕ) : Nat.card (torsionLayer A p (n+1)) =
    Nat.card (height A p n) * Nat.card (torsionLayer A p n) := by
  let f := (nsmulAddMonoidHom (α:=A) (p^n)).comp (torsionLayer A p (n+1)).subtype
  have hr : f.range=height A p n := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨by change p • (p^n • y.val)=0; rw [←mul_smul,←pow_succ']; exact y.property, ⟨y.val,rfl⟩⟩
    · rintro ⟨hx,y,rfl⟩
      refine ⟨⟨y,?_⟩,rfl⟩
      change p^(n+1) • y=0
      rw [pow_succ',mul_smul]
      exact hx
  let e : f.ker ≃ torsionLayer A p n :=
    ⟨fun x => ⟨x.val.val,x.property⟩,
      fun x => ⟨⟨x.val,by change p^(n+1) • x.val=0; rw [pow_succ',mul_smul,show p^n • x.val=0 from x.property,smul_zero]⟩,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [←hr,←Nat.card_congr e,←AddSubgroup.index_ker]
  exact f.ker.index_mul_card.symm

theorem level (n : ℕ) : Nat.card (torsionLayer A p n) = initialLoss A p n*(Nat.card (allHeights A p))^n := by
  induction n with
  | zero =>
    have hz : torsionLayer A p 0=⊥ := by ext x; simp [torsionLayer,AddMonoidHom.mem_ker]
    rw [hz]
    simp [initialLoss]
  | succ n ih =>
    have leH : allHeights A p ≤ height A p n := inf_le_inf_left _ (iInf_le _ n)
    have hi := AddSubgroup.relIndex_mul_relIndex (⊥:AddSubgroup A) (allHeights A p)
      (height A p n) bot_le leH
    simp only [AddSubgroup.relIndex_bot_left] at hi
    rw [step,ih,←hi,pow_succ]
    simp only [initialLoss,Finset.prod_range_succ]
    ac_rfl

/-- At any threshold supplied by torsion growth, the product of the
finite-height relative indices up to that threshold is the least constant. -/
theorem exact_constant (hfin : Finite {x:A // p • x=0}) :
    ∃ m : ℕ, 0 < initialLoss A p m ∧
      (∀ n≥m, Nat.card (torsionLayer A p n)=initialLoss A p m*(Nat.card (allHeights A p))^n) ∧
      ∀ D B C : ℕ, 0<D → 0<B →
        (CofinalScale.Window (fun n => Nat.card (torsionLayer A p n)) D B C ↔
          D*Nat.card (allHeights A p)=B ∧ initialLoss A p m≤C) := by
  obtain ⟨hpos,m,htail⟩ := torsion_growth A p hfin
  change ∀ n, 0<Nat.card (torsionLayer A p n) at hpos
  change ∀ n≥m, Nat.card (torsionLayer A p (n+1))=Nat.card (allHeights A p)*Nat.card (torsionLayer A p n) at htail
  have hp := hpos (m+1)
  rw [htail m le_rfl] at hp
  have hv : 0 < Nat.card (allHeights A p) := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.zero_mul] at hp; exact (Nat.lt_irrefl _ hp))
  have hm := hpos m
  rw [level] at hm
  have hP : 0 < initialLoss A p m := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.zero_mul] at hm; exact (Nat.lt_irrefl _ hm))
  refine ⟨m,hP,?_,?_⟩
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => simpa using level A p m
    | succ k ih =>
      rw [Nat.add_succ,htail (m+k) (by omega),ih,pow_succ]
      ring
  · intro D B C hD hB
    rw [CofinalScale.geometric_iff _ D B C (Nat.card (allHeights A p)) m hD hB hv
      (fun n hn => ⟨hpos n,htail n hn⟩),level A p m]
    have hpow := pow_pos hv m
    constructor
    · rintro ⟨e,up,_⟩
      exact ⟨e,Nat.le_of_mul_le_mul_right up hpow⟩
    · rintro ⟨e,hC⟩
      refine ⟨e,Nat.mul_le_mul_right _ hC,?_⟩
      rw [←Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (hP.trans_le hC) hP)

#print axioms level
#print axioms exact_constant
end
end CofinalHeightIndex
