import research.KotzigPathSwitchAvoidance

/-! # Simple five-edge cores with interchangeable prescribed colours

This is the algebraic part of MPS Lemma 5.2. The two cores have the same
endpoints and four common unsigned colours. Translation and the two common
outer edges are handled separately.
-/
namespace KotzigPathSwitchCores
open Finset KotzigLeaf KotzigPathSwitchCoordinates KotzigPathSwitchAvoidance

theorem choose {n : ℕ} (c₁ c₂ : Fin (2*n+1))
    (c₁0 : c₁ ≠ 0) (c₂0 : c₂ ≠ 0) (different : c₁ ≠ c₂) (opposite : c₁ ≠ -c₂)
    (F : Finset (Fin (2*n+1))) (room : 27+4*F.card < 2*n+1) :
    ∃ k x, c₂=c₁+k+k ∧ Function.Injective (path c₁ k x) ∧
      Function.Injective (alternative c₁ k x) ∧
      (∀ i, increments k x i ∉ F) ∧
      (∀ i j, i ≠ j → increments k x i ≠ increments k x j ∧
        increments k x i ≠ -increments k x j) := by
  obtain ⟨k,hk⟩ := midpoint c₁ c₂
  have k0 : k ≠ 0 := by
    intro eq
    rw [eq,add_zero,add_zero] at hk
    exact different hk.symm
  have end0 : c₁+k ≠ 0 := by
    intro eq
    apply opposite
    apply eq_neg_iff_add_eq_zero.mpr
    calc c₁+c₂ = (c₁+k)+(c₁+k) := by rw [hk]; abel
         _ = 0 := by rw [eq]; simp
  obtain ⟨x,h,avoid⟩ := KotzigPathSwitchAvoidance.choose c₁ k F (by simpa using room)
  refine ⟨k,x,hk,path_simple c₁ k x c₁0 k0 end0 h,?_,avoid,?_⟩
  · apply alternative_simple c₁ k x _ k0 end0 h
    rwa [← hk]
  · exact signed_distinct c₁ k x h

def signedPalette {n : ℕ} (D : Finset (Fin n)) : Finset (Fin (2*n+1)) :=
  insert 0 (D.image step ∪ D.image (fun i => -step i))

theorem signedPalette_card {n : ℕ} (D : Finset (Fin n)) :
    (signedPalette D).card ≤ 2*D.card+1 := by
  have h := card_insert_le (0 : Fin (2*n+1)) (D.image step ∪ D.image (fun i => -step i))
  have u := card_union_le (D.image step) (D.image (fun i => -step i))
  have p := card_image_le (f:=@step n) (s:=D)
  have m := card_image_le (f:=fun i : Fin n => -step i) (s:=D)
  dsimp [signedPalette]; omega

theorem palette_avoid {n : ℕ} (D : Finset (Fin n)) (z : Fin (2*n+1))
    (h : z ∉ signedPalette D) :
    z ≠ 0 ∧ ∀ i ∈ D, z ≠ step i ∧ z ≠ -step i := by
  constructor
  · intro eq; exact h (eq ▸ mem_insert_self _ _)
  · intro i hi
    constructor
    · intro eq; apply h
      exact mem_insert_of_mem (mem_union_left _ (eq ▸ mem_image_of_mem step hi))
    · intro eq; apply h
      exact mem_insert_of_mem (mem_union_right _ (eq ▸ mem_image_of_mem (fun i => -step i) hi))

theorem orient {n : ℕ} (c₁ c₂ t : Fin (2*n+1)) (nonself : c₂ ≠ -c₂) :
    ∃ c k, (c=c₂ ∨ c= -c₂) ∧ c=c₁+k+k ∧ c₁+k ≠ t := by
  obtain ⟨k,hk⟩ := midpoint c₁ c₂
  by_cases free : c₁+k ≠ t
  · exact ⟨c₂,k,Or.inl rfl,hk,free⟩
  obtain ⟨l,hl⟩ := midpoint c₁ (-c₂)
  refine ⟨-c₂,l,Or.inr rfl,hl,?_⟩
  intro bad
  have eq : k=l := add_left_cancel ((not_ne_iff.mp free).trans bad.symm)
  apply nonself
  calc c₂ = c₁+k+k := hk
       _ = c₁+l+l := by rw [eq]
       _ = -c₂ := hl.symm

theorem coloured {n : ℕ} (c₁ c₂ : Fin n) (different : c₁ ≠ c₂)
    (t : Fin (2*n+1)) (D : Finset (Fin n)) (room : 47+8*D.card < 2*n+1) :
    ∃ c k x, (c=step c₂ ∨ c= -step c₂) ∧ c=step c₁+k+k ∧ step c₁+k ≠ t ∧
      Function.Injective (path (step c₁) k x) ∧
      Function.Injective (alternative (step c₁) k x) ∧
      (∀ i, increments k x i ∉ signedPalette (insert c₁ (insert c₂ D))) ∧
      (∀ i j, i ≠ j → increments k x i ≠ increments k x j ∧
        increments k x i ≠ -increments k x j) := by
  have positive (c : Fin n) : step c ≠ 0 := by
    intro eq
    have hv := congrArg Fin.val eq
    simp [step] at hv
  have distinct : step c₁ ≠ step c₂ := by
    intro eq
    apply different
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))
  obtain ⟨c,k,sign,hk,free⟩ := orient (step c₁) (step c₂) t (step_ne_neg c₂ c₂)
  have nonzero : c ≠ 0 := by rcases sign with rfl|rfl <;> simpa using positive c₂
  have same : step c₁ ≠ c := by
    rcases sign with rfl|rfl
    · exact distinct
    · exact step_ne_neg c₁ c₂
  have opposite : step c₁ ≠ -c := by
    rcases sign with rfl|rfl
    · exact step_ne_neg c₁ c₂
    · simpa using distinct
  let F := signedPalette (insert c₁ (insert c₂ D))
  have cap : F.card ≤ 2*D.card+5 := by
    have h := signedPalette_card (insert c₁ (insert c₂ D))
    have h₁ := card_insert_le c₁ (insert c₂ D)
    have h₂ := card_insert_le c₂ D
    dsimp [F]; omega
  obtain ⟨l,x,hl,p,q,avoid,rainbow⟩ := choose (step c₁) c (positive c₁) nonzero same opposite F
    (by omega)
  have eq : l=k := KotzigLeaf.midpoint_injective (by
    apply add_left_cancel (a:=step c₁)
    simpa only [add_assoc] using hl.symm.trans hk)
  subst l
  exact ⟨c,k,x,sign,hk,free,p,q,avoid,rainbow⟩

end KotzigPathSwitchCores
