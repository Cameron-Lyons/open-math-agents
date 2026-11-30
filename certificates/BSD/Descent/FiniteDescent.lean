import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

/-! The image/kernel argument for the exact multiplier is adapted from
@olenzma's torsion_growth (desk note #485751), as credited by the merged parent.
The cofinal comparison, its attained minimum, and the pre-stabilization
one-level obstruction below use that multiplier at every level. -/
namespace BSDMinimum
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
variable (A : Type*) [AddCommGroup A] (p : ℕ)
noncomputable def size (n : ℕ) := Nat.card {x : A // p^n • x = 0}
def imageLevel (n : ℕ) := (nsmulAddMonoidHom (α := A) p).ker ⊓
  (nsmulAddMonoidHom (α := A) (p^n)).range
noncomputable def multiplier (n : ℕ) := Nat.card (imageLevel A p n)

theorem exact_step (n : ℕ) : size A p (n+1) = multiplier A p n * size A p n := by
  let T (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).ker
  let K (n : ℕ) := (nsmulAddMonoidHom (α := A) p).ker ⊓
    (nsmulAddMonoidHom (α := A) (p^n)).range
  let g (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).comp (T (n+1)).subtype
  have hrange n : (g n).range = K n := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ⟨y.1, rfl⟩⟩
      change p • ((p^n) • y.val) = 0
      rw [← mul_smul, ← pow_succ']
      exact y.property
    · rintro ⟨hx, y, rfl⟩
      refine ⟨⟨y, ?_⟩, rfl⟩
      change p^(n+1) • y = 0
      rw [pow_succ', mul_smul]
      exact hx
  have hker (n : ℕ) : (g n).ker ≃ T n :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, by
        change p^(n+1) • x.val = 0
        rw [pow_succ', mul_smul, show p^n • x.val = 0 from x.property, smul_zero]⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have step n : Nat.card (T (n+1)) = Nat.card (K n) * Nat.card (T n) := by
    rw [← hrange, ← Nat.card_congr (hker n), ← AddSubgroup.index_ker]
    exact (g n).ker.index_mul_card.symm
  exact step n

theorem decreases (hfin : Finite {x : A // p • x = 0}) : Antitone (multiplier A p) := by
  let : Finite (nsmulAddMonoidHom (α := A) p).ker := hfin
  let fin (n : ℕ) : Finite (imageLevel A p n) := Finite.of_injective _
    (AddSubgroup.inclusion_injective (show imageLevel A p n ≤ (nsmulAddMonoidHom (α:=A) p).ker from inf_le_left))
  have anti : Antitone (fun n : ℕ => (nsmulAddMonoidHom (α := A) (p^n)).range) :=
    antitone_nat_of_succ_le (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le (A:=A) p)
  intro i j hij
  exact Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective
    (show imageLevel A p j ≤ imageLevel A p i from inf_le_inf_left _ (anti hij)))

def Window (s : ℕ → ℕ) (D B : ℕ) :=
  ∃ C : ℕ, ∀ K, ∃ n ≥ K, D^n*s n ≤ C*B^n ∧ B^n ≤ C*(D^n*s n)

/-- The comparison base is the attained minimum of the finite-level bases. -/
theorem window_iff_least (hfin : Finite {x : A // p • x = 0}) {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B) : Window (size A p) D B ↔
    IsLeast (Set.range (fun n => D * multiplier A p n)) B := by
  have pos : ∀ n, 0 < size A p n := (torsion_growth A p hfin).1
  obtain ⟨m,hm⟩ := Nat.sInf_mem (Set.range_nonempty (multiplier A p))
  have min (n : ℕ) : multiplier A p m ≤ multiplier A p n := by
    rw [hm]; exact Nat.sInf_le ⟨n,rfl⟩
  have tail (n : ℕ) (hn : m ≤ n) : 0 < size A p n ∧
      size A p (n+1) = multiplier A p m * size A p n := by
    have eq := le_antisymm (decreases A p hfin hn) (min n)
    exact ⟨pos n, by rw [exact_step,eq]⟩
  have mpos : 0 < multiplier A p m := by
    have z := pos (m+1)
    rw [exact_step] at z
    exact Nat.pos_of_mul_pos_right z
  have least : IsLeast (Set.range (fun n => D * multiplier A p n)) (D*multiplier A p m) :=
    ⟨⟨m,rfl⟩, fun _ ⟨n,he⟩ => he ▸ Nat.mul_le_mul_left D (min n)⟩
  constructor
  · rintro ⟨C,win⟩
    have eq := identify_sha_rate hD hB mpos tail win
    exact eq ▸ least
  · intro h
    exact window_of_rate hD hB tail (least.unique h)

/-- A single descent can exclude an analytic-order candidate even before
any torsion stabilization index is known. -/
theorem one_level_excludes (hfin : Finite {x : A // p • x = 0}) {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B) (m : ℕ)
    (bad : D * size A p (m+1) < B * size A p m) : ¬ Window (size A p) D B := by
  intro window
  have le := ((window_iff_least A p hfin hD hB).mp window).2 ⟨m,rfl⟩
  have z := Nat.mul_le_mul_right (size A p m) le
  rw [exact_step,←Nat.mul_assoc] at bad
  exact bad.not_ge z

#print axioms exact_step
#print axioms window_iff_least
#print axioms one_level_excludes
end BSDMinimum
