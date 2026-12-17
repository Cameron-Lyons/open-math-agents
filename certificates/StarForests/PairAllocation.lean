import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Splitting units over paired columns

Theorem 'pairAllocation' below is the finite interval argument of Lemma 9.1.
Each pair receives one unit, and the two colours have specified totals.
The cost in each colour is the sum of positive parts above its raw capacities.
-/

namespace DyadicSupport

variable {ι : Type*}

/-- Every value between the sums of the endpoints is a sum of choices
from the individual closed intervals. -/
theorem fillIntervals (s : Finset ι) (l h : ι → ℝ) (t : ℝ)
    (ordered : ∀ i ∈ s, l i ≤ h i)
    (ltot : ∑ i ∈ s, l i ≤ t) (htot : t ≤ ∑ i ∈ s, h i) :
    ∃ x : ι → ℝ, (∀ i ∈ s, l i ≤ x i ∧ x i ≤ h i) ∧
      ∑ i ∈ s, x i = t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.sum_empty] at ltot htot
    exact ⟨l, by simp, by rw [Finset.sum_empty]; exact le_antisymm ltot htot⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at ltot htot
    have hla := ordered a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, l i ≤ h i := fun i hi => ordered i (Finset.mem_insert_of_mem hi)
    have hsum := Finset.sum_le_sum hs
    let u := max (l a) (t - ∑ i ∈ s, h i)
    have hlu : l a ≤ u := le_max_left _ _
    have hhu : u ≤ h a := max_le hla (by linarith)
    have hlt : ∑ i ∈ s, l i ≤ t - u := by
      have : u ≤ t - ∑ i ∈ s, l i := max_le (by linarith) (by linarith)
      linarith
    have hht : t - u ≤ ∑ i ∈ s, h i := by
      have : t - ∑ i ∈ s, h i ≤ u := le_max_right _ _
      linarith
    obtain ⟨y, hy, hty⟩ := ih (t-u) hs hlt hht
    let x : ι → ℝ := fun i => if i = a then u else y i
    have xs : ∀ i ∈ s, x i = y i := by
      intro i hi
      have : i ≠ a := by rintro rfl; contradiction
      exact if_neg this
    refine ⟨x, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hin
      · simpa [x] using And.intro hlu hhu
      · rw [xs i hin]
        exact hy i hin
    · have xa : x a = u := if_pos rfl
      rw [Finset.sum_insert ha, xa, Finset.sum_congr rfl xs, hty]
      linarith

/-- On any finite set of pairs, the nonnegative shares for colour A
sum to 'total'.  The complementary shares belong to colour B. -/
def Achievable (s : Finset ι) (a b : ι → ℝ) (total wa wb : ℝ) : Prop :=
  ∃ x : ι → ℝ, (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) ∧
    (∑ i ∈ s, x i) = total ∧
    (∑ i ∈ s, max 0 (x i - a i)) ≤ wa ∧
    (∑ i ∈ s, max 0 (1 - x i - b i)) ≤ wb

/-- The two colour budgets must cover every forced shortage, and the
total for each colour must fit its capacity plus its own budget. -/
theorem necessary (s : Finset ι) (a b : ι → ℝ) (total wa wb : ℝ)
    (h : Achievable s a b total wa wb) :
    (∑ i ∈ s, max 0 (1 - a i - b i)) ≤ wa + wb ∧
    total - (∑ i ∈ s, a i) ≤ wa ∧
    (∑ i ∈ s, (1 - b i)) - total ≤ wb := by
  obtain ⟨x, _, he, hA, hB⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans _ (add_le_add hA hB)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply max_le
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · linarith [le_max_right (0:ℝ) (x i - a i), le_max_right (0:ℝ) (1-x i-b i)]
  · apply le_trans _ hA
    rw [← he, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => le_max_right _ _
  · apply le_trans _ hB
    rw [← he, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith [le_max_right (0:ℝ) (1-x i-b i)]

/-- The sufficient direction in Lemma 9.1, for real inputs. -/
theorem pairAllocation (s : Finset ι) (a b : ι → ℝ) (total wa wb : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    (hta : 0 ≤ total) (htb : total ≤ ∑ _i ∈ s, (1:ℝ))
    (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (hM : (∑ i ∈ s, max 0 (1 - a i - b i)) ≤ wa + wb)
    (hA : total - (∑ i ∈ s, a i) ≤ wa)
    (hB : (∑ i ∈ s, (1-b i)) - total ≤ wb) :
    Achievable s a b total wa wb := by
  let g : ι → ℝ := fun i => max 0 (1-a i-b i)
  let l : ι → ℝ := fun i => 1-b i-g i
  have gn (i : ι) : 0 ≤ g i := le_max_left _ _
  have ls (i : ι) (hi : i ∈ s) : 0 ≤ l i ∧ l i ≤ a i ∧ a i + g i ≤ 1 := by
    have hg : g i ≤ 1-b i := max_le (by linarith [(hb i hi).2]) (by linarith [(ha i hi).1])
    have hg' : 1-a i-b i ≤ g i := le_max_right _ _
    have hg'' : g i ≤ 1-a i := max_le (by linarith [(ha i hi).2]) (by linarith [(hb i hi).1])
    dsimp [l]
    exact ⟨by linarith, by linarith, by linarith⟩
  let L := ∑ i ∈ s, l i
  let A := ∑ i ∈ s, a i
  let M := ∑ i ∈ s, g i
  have LA : L ≤ A := Finset.sum_le_sum (fun i hi => (ls i hi).2.1)
  have M0 : 0 ≤ M := Finset.sum_nonneg (fun i _ => gn i)
  have MB : L + M = ∑ i ∈ s, (1-b i) := by
    dsimp [L, l, M]
    rw [Finset.sum_sub_distrib, sub_add_cancel]
  change M ≤ wa + wb at hM
  change total - A ≤ wa at hA
  rw [← MB] at hB
  by_cases hlo : total ≤ L
  · -- All positive cost can be taken in B.
    obtain ⟨x, hx, he⟩ := fillIntervals s (fun _ => 0) l total
      (fun i hi => (ls i hi).1) (by simpa using hta) hlo
    refine ⟨x, ?_, he, ?_, ?_⟩
    · intro i hi
      exact ⟨(hx i hi).1, ((hx i hi).2.trans (ls i hi).2.1).trans (ha i hi).2⟩
    · refine le_trans (b := ∑ _i ∈ s, (0:ℝ)) ?_ (by simpa using hwa)
      exact Finset.sum_le_sum fun i hi =>
        max_le le_rfl (sub_nonpos.mpr ((hx i hi).2.trans (ls i hi).2.1))
    · rw [MB, ← he, ← Finset.sum_sub_distrib] at hB
      refine le_trans ?_ hB
      apply Finset.sum_le_sum
      intro i hi
      have hu : x i ≤ 1-b i-g i := (hx i hi).2
      apply max_le <;> linarith [gn i]
  by_cases hhi : A + M ≤ total
  · -- All positive cost can be taken in A.
    obtain ⟨x, hx, he⟩ := fillIntervals s (fun i => a i + g i) (fun _ => 1) total
      (fun i hi => (ls i hi).2.2) (by rw [Finset.sum_add_distrib]; exact hhi) htb
    refine ⟨x, ?_, he, ?_, ?_⟩
    · intro i hi
      have hli : a i + g i ≤ x i := (hx i hi).1
      exact ⟨by linarith [(ha i hi).1, gn i], (hx i hi).2⟩
    · dsimp [A] at hA
      rw [← he, ← Finset.sum_sub_distrib] at hA
      refine le_trans ?_ hA
      apply Finset.sum_le_sum
      intro i hi
      have hli : a i + g i ≤ x i := (hx i hi).1
      exact max_le (by linarith [gn i]) le_rfl
    · refine le_trans (b := ∑ _i ∈ s, (0:ℝ)) ?_ (by simpa using hwb)
      apply Finset.sum_le_sum
      intro i hi
      have hli : a i + g i ≤ x i := (hx i hi).1
      have hg : 1-a i-b i ≤ g i := le_max_right _ _
      exact max_le le_rfl (by linarith)
  -- Choose how much of the total shortage is paid by A.
  let U := max 0 (max (M-wb) (total-A))
  have U0 : 0 ≤ U := le_max_left _ _
  have UB : M-wb ≤ U := le_trans (le_max_left _ _) (le_max_right _ _)
  have UT : total-A ≤ U := le_trans (le_max_right _ _) (le_max_right _ _)
  have U1 : U ≤ M := max_le M0 (max_le (by linarith) (by linarith))
  have UA : U ≤ wa := max_le hwa (max_le (by linarith) hA)
  have UL : U ≤ total-L := max_le (by linarith) (max_le (by linarith) (by linarith))
  obtain ⟨u, hu, heu⟩ := fillIntervals s (fun _ => 0) g U
    (fun i _ => gn i) (by simpa using U0) U1
  -- Once this payment has been divided, fill the intervals of free choices.
  obtain ⟨x, hx, he⟩ := fillIntervals s (fun i => l i + u i) (fun i => a i + u i) total
    (fun i hi => add_le_add (ls i hi).2.1 le_rfl)
    (by rw [Finset.sum_add_distrib, heu]; change L + U ≤ total; linarith)
    (by rw [Finset.sum_add_distrib, heu]; change total ≤ A + U; linarith)
  refine ⟨x, ?_, he, ?_, ?_⟩
  · intro i hi
    have xl : l i + u i ≤ x i := (hx i hi).1
    have xu : x i ≤ a i + u i := (hx i hi).2
    have ul : 0 ≤ u i := (hu i hi).1
    have uu := (hu i hi).2
    constructor <;> linarith [(ls i hi).1, (ls i hi).2.2]
  · refine le_trans ?_ (le_trans (le_of_eq heu) UA)
    apply Finset.sum_le_sum
    intro i hi
    have xu : x i ≤ a i + u i := (hx i hi).2
    exact max_le (hu i hi).1 (by linarith)
  · have ht : (∑ i ∈ s, (g i - u i)) ≤ wb := by
      rw [Finset.sum_sub_distrib, heu]
      change M - U ≤ wb
      linarith
    refine le_trans ?_ ht
    apply Finset.sum_le_sum
    intro i hi
    have xl : 1-b i-g i + u i ≤ x i := (hx i hi).1
    exact max_le (sub_nonneg.mpr (hu i hi).2) (by linarith)

end DyadicSupport

#print axioms DyadicSupport.pairAllocation

#print axioms DyadicSupport.fillIntervals
#print axioms DyadicSupport.necessary
