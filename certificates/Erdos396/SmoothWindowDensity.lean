import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Comparing endpoint smoothness with strict square-root smooth runs -/

namespace SmoothWindowDensity
open Finset

theorem prime_dvd_window_iff {n w p : ℕ} (hp : p.Prime) :
    p ∣ n.descFactorial w ↔ ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => simp [hp.not_dvd_one]
  | succ w ih =>
    rw [Nat.descFactorial_succ, hp.dvd_mul, ih]
    constructor
    · rintro (hd | ⟨i, hi, hd⟩)
      · exact ⟨w, Nat.lt_succ_self _, hd⟩
      · exact ⟨i, by omega, hd⟩
    · rintro ⟨i, hi, hd⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Or.inr ⟨i, h, hd⟩
      · exact Or.inl hd

/-- Beyond a width-dependent initial segment, using the common endpoint
in the weak square-root cutoff gives precisely the individual weak cutoffs. -/
theorem endpoint_to_individual {n w i p : ℕ} (hn : w^2+w ≤ n) (hi : i < w)
    (hd : p ∣ n-i) (h : p^2 ≤ n) : p^2 ≤ n-i := by
  by_contra! hlt
  have hdiff : p ∣ p^2-(n-i) := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) hd
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiff
  have hpi : p ≤ w := by omega
  have hsq := Nat.pow_le_pow_left hpi 2
  omega

def weak (w n : ℕ) : Prop :=
  w ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n.descFactorial w → p^2 ≤ n

def strict (w n : ℕ) : Prop :=
  w ≤ n ∧ ∀ i < w, ∀ p : ℕ, p.Prime → p ∣ n-i → p^2 < n-i

theorem strict_implies_weak {w n : ℕ} (h : strict w n) : weak w n := by
  refine ⟨h.1,?_⟩
  intro p hp hd
  obtain ⟨i,hi,hd⟩ := (prime_dvd_window_iff hp).mp hd
  exact (h.2 i hi p hp hd).le.trans (Nat.sub_le _ _)

/-- Each sufficiently large discrepant window must contain a prime square. -/
theorem discrepancy {w n : ℕ} (hn : w^2+w ≤ n) (hw : weak w n) (hs : ¬ strict w n) :
    ∃ p i : ℕ, p.Prime ∧ i < w ∧ p^2+i = n := by
  classical
  by_contra none
  apply hs
  refine ⟨hw.1,?_⟩
  intro i hi p hp hd
  have h := hw.2 p hp ((prime_dvd_window_iff hp).mpr ⟨i,hi,hd⟩)
  have bound := endpoint_to_individual hn hi hd h
  apply lt_of_le_of_ne bound
  intro eq
  exact none ⟨p,i,hp,hi,by omega⟩

/-- The error is at most w²+w plus w times the number of possible square
roots below the cutoff. This gives a square-root error for fixed width. -/
theorem count_comparison (w N : ℕ) :
    letI := Classical.propDecidable
    ((range N).filter (strict w)).card ≤ ((range N).filter (weak w)).card ∧
    ((range N).filter (weak w)).card ≤
      ((range N).filter (strict w)).card + (w^2+w) + (N.sqrt+1)*w := by
  classical
  constructor
  · exact card_le_card (fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, strict_implies_weak (mem_filter.mp hn).2⟩)
  · let A := (range N).filter (strict w)
    let B := range (w^2+w)
    let P := (range (N.sqrt+1)).product (range w)
    let E := P.image (fun x : ℕ × ℕ => x.1^2+x.2)
    have sub : (range N).filter (weak w) ⊆ (A ∪ B) ∪ E := by
      intro n hn
      obtain ⟨hnN, hw⟩ := mem_filter.mp hn
      by_cases hs : strict w n
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnN,hs⟩))
      by_cases small : n < w^2+w
      · exact mem_union_left _ (mem_union_right _ (mem_range.mpr small))
      obtain ⟨p,i,_,hi,eq⟩ := discrepancy (Nat.le_of_not_lt small) hw hs
      have hp : p ≤ N.sqrt := Nat.le_sqrt.mpr (by have := mem_range.mp hnN; nlinarith)
      exact mem_union_right _ (mem_image.mpr ⟨(p,i),
        mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr hi⟩,eq⟩)
    have hE : E.card ≤ (N.sqrt+1)*w := by
      calc E.card ≤ P.card := card_image_le
           _ = _ := by simp [P]
    calc _ ≤ ((A ∪ B) ∪ E).card := card_le_card sub
         _ ≤ (A ∪ B).card + E.card := card_union_le _ _
         _ ≤ (A.card + B.card) + ((N.sqrt+1)*w) := Nat.add_le_add (card_union_le _ _) hE
         _ = _ := by simp [A,B]

open scoped Classical in
/-- The cofinal positive-density formulation used by the desk. -/
def positiveUpper (P : ℕ → Prop) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ L : ℕ, ∃ N ≥ L, N < D * ((range N).filter P).card

/-- Uniformly for every fixed width, the desk's density question is equivalent
to positive upper density of runs in the ordinary strict-smooth sequence. -/
theorem positiveUpper_iff (w : ℕ) : positiveUpper (weak w) ↔ positiveUpper (strict w) := by
  classical
  constructor
  · rintro ⟨D,hD,cofinal⟩
    refine ⟨2*D, by omega, ?_⟩
    intro L
    let T := 2*D*(w^2+3*w+1)
    obtain ⟨N,hNL,hN⟩ := cofinal (max L (T*T))
    have hT : T ≤ N.sqrt := Nat.le_sqrt.mpr ((le_max_right _ _).trans hNL)
    have hTpos : 0 < T := by dsimp [T]; positivity
    have hr : 1 ≤ N.sqrt := hTpos.trans_le hT
    have haux := Nat.mul_le_mul_left (w^2+2*w) hr
    have h1 : w^2+w+(N.sqrt+1)*w ≤ (w^2+3*w+1)*N.sqrt := by nlinarith
    have h2 : 2*D*(w^2+w+(N.sqrt+1)*w) ≤ N := by
      calc _ ≤ 2*D*((w^2+3*w+1)*N.sqrt) := Nat.mul_le_mul_left _ h1
           _ = T*N.sqrt := by dsimp [T]; ring
           _ ≤ N.sqrt*N.sqrt := Nat.mul_le_mul_right _ hT
           _ ≤ N := Nat.sqrt_le N
    obtain ⟨_,hc⟩ := count_comparison w N
    rw [Nat.add_assoc] at hc
    have hm := Nat.mul_le_mul_left D hc
    rw [Nat.mul_add] at hm
    refine ⟨N,(le_max_left _ _).trans hNL,?_⟩
    rw [Nat.mul_assoc] at h2 ⊢
    omega
  · rintro ⟨D,hD,cofinal⟩
    refine ⟨D,hD,?_⟩
    intro L
    obtain ⟨N,hN,h⟩ := cofinal L
    exact ⟨N,hN,h.trans_le (Nat.mul_le_mul_left _ (count_comparison w N).1)⟩

end SmoothWindowDensity
#print axioms SmoothWindowDensity.positiveUpper_iff
