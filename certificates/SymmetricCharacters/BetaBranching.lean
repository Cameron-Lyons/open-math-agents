import SupportObstruction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Counting possible predecessors under fixed-length beta-number moves
and extracting a large entry of a sparse character column. -/
namespace CharacterSupport.Beta

/-- A reverse rim-hook move increments one beta number. Including collisions
only enlarges the set of potential predecessors. -/
def moves (h : ℕ) (s : Finset ℕ) : Finset (Finset ℕ) :=
  s.image (fun b => insert (b+h) (s.erase b))

def reachable (R : Finset (Finset ℕ)) : List ℕ → Finset (Finset ℕ)
  | [] => R
  | h :: hs => (reachable R hs).biUnion (moves h)

theorem size_bound (R : Finset (Finset ℕ)) (n : ℕ) (hR : ∀ s ∈ R, s.card ≤ n)
    (hs : List ℕ) :
    (∀ s ∈ reachable R hs, s.card ≤ n) ∧
    (reachable R hs).card ≤ R.card * n ^ hs.length := by
  induction hs with
  | nil => exact ⟨hR,by simp [reachable]⟩
  | cons h hs ih =>
    constructor
    · intro s hmem
      obtain ⟨t,ht,hm⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      have hi := Finset.card_insert_le (b+h) (t.erase b)
      have he := Finset.card_erase_add_one hb
      exact hi.trans (he ▸ ih.1 t ht)
    · calc (reachable R (h::hs)).card ≤ ∑ t ∈ reachable R hs, (moves h t).card := Finset.card_biUnion_le
           _ ≤ ∑ _t ∈ reachable R hs, n :=
             Finset.sum_le_sum (fun t ht => Finset.card_image_le.trans (ih.1 t ht))
           _ = (reachable R hs).card * n := by simp
           _ ≤ (R.card * n ^ hs.length) * n := Nat.mul_le_mul_right _ ih.2
           _ = R.card * n ^ (h::hs).length := by simp [pow_succ,mul_assoc]

/-- Orthogonality specifies Z as a column sum of squares. A nonzero entry
must unwind to one of the represented beta sets. -/
theorem sparse_column (A R : Finset (Finset ℕ)) (n : ℕ) (hs : List ℕ)
    (hR : ∀ s ∈ R, s.card ≤ n) (q : Finset ℕ → ℝ) (hq : ∀ s ∈ A, 0 ≤ q s)
    (hsupp : ∀ s ∈ A, q s ≠ 0 → s ∈ reachable R hs)
    {Z d : ℝ} (hZ : 0 < Z) (hcol : ∑ s ∈ A, (q s)^2 = Z)
    (hsmall : ((R.card * n ^ hs.length : ℕ) : ℝ) < Real.exp (2*d)) :
    ∃ s ∈ A, Real.sqrt Z * Real.exp (-d) < q s := by
  classical
  let S := A.filter (fun s => q s ≠ 0)
  have hsub : S ⊆ reachable R hs := by
    intro s h
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp h
    exact hsupp s ha hn
  have hS := (Finset.card_le_card hsub).trans (size_bound R n hR hs).2
  have hS' : (S.card : ℝ) < Real.exp (2*d) :=
    lt_of_le_of_lt (by exact_mod_cast hS) hsmall
  let B := Real.sqrt Z * Real.exp (-d)
  have hsquares : ∑ s ∈ S, (q s)^2 = Z := by
    rw [← hcol]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s ha hs
    have hz : q s = 0 := by
      by_contra hn
      exact hs (Finset.mem_filter.mpr ⟨ha,hn⟩)
    simp [hz]
  by_contra! hn
  have hle : Z ≤ (S.card : ℝ) * B^2 := by
    rw [← hsquares, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s h
    have ha := (Finset.mem_filter.mp h).1
    exact pow_le_pow_left₀ (hq _ ha) (hn _ ha) 2
  have hcancel : Real.exp (2*d) * (Real.exp (-d))^2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp
  have hpos : 0 < B^2 := by dsimp [B]; positivity
  have hlt := hle.trans_lt (mul_lt_mul_of_pos_right hS' hpos)
  have heq : Real.exp (2*d) * B^2 = Z := by
    dsimp [B]
    rw [mul_pow,Real.sq_sqrt hZ.le]
    calc Real.exp (2*d) * (Z * Real.exp (-d)^2) = Z * (Real.exp (2*d)*Real.exp (-d)^2) := by ring
         _ = Z := by rw [hcancel,mul_one]
  exact (lt_irrefl Z) (heq ▸ hlt)

#print axioms size_bound
#print axioms sparse_column
end CharacterSupport.Beta
