import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! Parity of the prime candidates in OEIS A232504.
Here p counts unrestricted partitions and q counts partitions into distinct
parts. Euler's pentagonal theorem describes the parity of q. The classical
fact that p is odd infinitely often (Kolberg, Math. Scand. 7 (1959), 377–378,
doi:10.7146/math.scand.a-10584) is reproved from the two generating series.
The uniform many-splits statement and the sharp two-split test concern the
candidate sums p(k)+q(n-k). -/

namespace PartitionParity
open Nat.Partition PowerSeries PowerSeries.WithPiTopology
open scoped PowerSeries WithPiTopology

noncomputable abbrev p (k : ℕ) := Fintype.card (Nat.Partition k)
noncomputable abbrev q (m : ℕ) := (distincts m).card

theorem strict_even (m : ℕ) : 2 ∣ q m ↔ m ∉ Set.range pentagonal := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have he : (PowerSeries.mk (fun n => (q n : ZMod 2))) =
      pentagonalSeries (ZMod 2) := by
    rw [← tprod_one_sub_X_pow]
    have h := powerSeriesMk_card_countRestricted_eq_tprod (ZMod 2) (m := 2) (by decide)
    have sub (a b : (ZMod 2)⟦X⟧) : a - b = a + b := by
      ext n
      simp only [map_sub, map_add, CharTwo.sub_eq_add]
    simpa [q, countRestricted_two, Finset.sum_range_succ, sub] using h
  rw [← ZMod.natCast_eq_zero_iff, ← coeff_pentagonalSeries_eq_zero_iff (ZMod 2), ← he]
  simp

private theorem square_of_pentagonal {a : ℕ} (ha : a ∈ Set.range pentagonal) :
    ∃ u : ℕ, 24*a+1 = u^2 := by
  obtain ⟨i,rfl⟩ := ha
  refine ⟨(6*i-1).natAbs, ?_⟩
  have h := two_mul_natCast_pentagonal i
  have hs : (24:ℤ)*(pentagonal i)+1 = (6*i-1)^2 := by linear_combination 12*h
  exact_mod_cast (show (24:ℤ)*(pentagonal i)+1 = (((6*i-1).natAbs:ℕ):ℤ)^2 by
    simpa only [Int.natCast_natAbs, sq_abs] using hs)

/-- Far enough from zero, any interval of width w contains at most one
generalized pentagonal number. -/
theorem strict_gap {a b w : ℕ} (ha : ¬ 2 ∣ q a) (hb : ¬ 2 ∣ q b)
    (hab : a ≤ b) (hw : b ≤ a+w) (hlarge : 6*w^2 ≤ a) : a = b := by
  by_contra hne
  have hget (s : ℕ) (h : ¬ 2 ∣ q s) : s ∈ Set.range pentagonal :=
    Classical.byContradiction (fun no => h ((strict_even s).mpr no))
  obtain ⟨u,hu⟩ := square_of_pentagonal (hget a ha)
  obtain ⟨v,hv⟩ := square_of_pentagonal (hget b hb)
  have hab' : a < b := lt_of_le_of_ne hab hne
  have huv : u < v := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    omega
  have hroot : 12*w ≤ u := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h.le 2]
  have hsq := Nat.pow_le_pow_left (show u+1 ≤ v by omega) 2
  nlinarith

noncomputable abbrev ordinarySeries : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun n => (p n : ZMod 2)

private theorem inverse_series : ordinarySeries * pentagonalSeries (ZMod 2) = 1 := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hp : HasProd (fun i : ℕ => ∑' j : ℕ, (X : (ZMod 2)⟦X⟧)^((i+1)*j))
      ordinarySeries := by
    simpa [ordinarySeries, p, restricted] using
      (hasProd_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True))
  have hpq := hp.mul (hasProd_one_sub_X_pow (ZMod 2))
  have unit (i : ℕ) : ((∑' j : ℕ, (X : (ZMod 2)⟦X⟧)^((i+1)*j)) *
      (1-X^(i+1))) = 1 := by
    simp_rw [pow_mul]
    exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  simp only [unit] at hpq
  exact hpq.unique (by simp)

/-- Beyond any specified index, an ordinary partition count is odd.
The proof takes the coefficient at an isolated pentagonal number in
the reciprocal generating functions over the field with two elements. -/
theorem later_odd (B : ℕ) : ∃ k : ℕ, B < k ∧ ¬ 2 ∣ p k := by
  classical
  let N := pentagonal (4*((B:ℤ)+1))
  have hN : 6*B^2+B < N := by
    have h := two_mul_natCast_pentagonal (4*((B:ℤ)+1))
    dsimp [N]
    zify
    nlinarith [sq_nonneg (B:ℤ)]
  have hodd : ¬ 2 ∣ q N := fun e => (strict_even N).mp e ⟨_,rfl⟩
  have h0 : (pentagonalSeries (ZMod 2)).coeff N ≠ 0 := fun h =>
    (coeff_pentagonalSeries_eq_zero_iff _).mp h ⟨_,rfl⟩
  by_contra no
  have at_large (k : ℕ) (hk : B < k) : 2 ∣ p k :=
    Classical.byContradiction (fun h => no ⟨k,hk,h⟩)
  have hc := congrArg (PowerSeries.coeff N) inverse_series
  rw [coeff_mul, coeff_one, if_neg (by omega : N ≠ 0)] at hc
  rw [Finset.sum_eq_single_of_mem (0,N) (by simp)] at hc
  · exact h0 (by simpa [ordinarySeries, p] using hc)
  · rintro ⟨i,j⟩ hij hij0
    have hsum : i+j=N := Finset.mem_antidiagonal.mp hij
    have hi : i ≠ 0 := by rintro rfl; simp_all
    by_cases hbi : B < i
    · apply mul_eq_zero_of_left
      simpa [ordinarySeries] using (ZMod.natCast_eq_zero_iff _ _).mpr (at_large i hbi)
    · apply mul_eq_zero_of_right
      apply (coeff_pentagonalSeries_eq_zero_iff _).mpr
      intro hj
      have ho : ¬ 2 ∣ q j := fun e => (strict_even j).mp e hj
      have := strict_gap ho hodd (show j ≤ N by omega)
        (show N ≤ j+B by omega) (show 6*B^2 ≤ j by omega)
      omega

private theorem fixed_indices (L : ℕ) :
    ∃ S : Finset ℕ, S.card = L ∧ ∀ k ∈ S, 0 < k ∧ ¬ 2 ∣ p k := by
  classical
  induction L with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ l ih =>
    obtain ⟨S,hcard,hs⟩ := ih
    obtain ⟨k,hk,ho⟩ := later_odd (S.sup id)
    have hout : k ∉ S := fun h => (Nat.not_lt_of_ge (Finset.le_sup (f := id) h)) hk
    refine ⟨insert k S, by simp [hout,hcard], ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact ⟨by omega, ho⟩
    · exact hs _ h

/-- Given L, one fixed finite set of positive k supplies at least L
different splits with an odd candidate for every sufficiently large n. -/
theorem many_odd_splits (L : ℕ) : ∃ (S : Finset ℕ) (N : ℕ),
    ∀ n ≥ N, (∀ k ∈ S, 0 < k ∧ k < n) ∧
      L ≤ (S.filter fun k => Odd (p k + q (n-k))).card := by
  classical
  obtain ⟨S,hcard,hs⟩ := fixed_indices (L+1)
  let w := S.sup id
  refine ⟨S,6*w^2+w+1,?_⟩
  intro n hn
  have bounded (k : ℕ) (hk : k ∈ S) : k ≤ w := Finset.le_sup (f := id) hk
  refine ⟨fun k hk => ⟨(hs k hk).1, by have := bounded k hk; omega⟩,?_⟩
  let bad := S.filter fun k => ¬ Odd (p k + q (n-k))
  have tiny : bad.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    have info (k : ℕ) (hk : k ∈ bad) : k ≤ w ∧ ¬ 2 ∣ q (n-k) := by
      obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
      have ho := (hs k hk).2
      rw [Nat.odd_iff] at he
      exact ⟨bounded k hk, by omega⟩
    obtain ⟨hiw,hoi⟩ := info i hi
    obtain ⟨hjw,hoj⟩ := info j hj
    rcases le_total i j with hij | hji
    · have := strict_gap hoj hoi (by omega) (w := w) (by omega) (by omega)
      omega
    · have := strict_gap hoi hoj (by omega) (w := w) (by omega) (by omega)
      omega
  have sum := Finset.card_filter_add_card_filter_not (s := S) (fun k => Odd (p k + q (n-k)))
  change _ + bad.card = S.card at sum
  omega

private theorem gap_two {a : ℕ} (ha : ¬ 2 ∣ q a) (hb : ¬ 2 ∣ q (a+2)) : a ≤ 5 := by
  have get (m : ℕ) (hm : ¬ 2 ∣ q m) : m ∈ Set.range pentagonal :=
    Classical.byContradiction (fun no => hm ((strict_even m).mpr no))
  obtain ⟨u, hu⟩ := square_of_pentagonal (get a ha)
  obtain ⟨v, hv⟩ := square_of_pentagonal (get (a+2) hb)
  have huv : u < v := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    omega
  have hne : v ≠ u+1 := by
    rintro rfl
    have : 2*u+1=48 := by nlinarith
    omega
  have hbig := Nat.pow_le_pow_left (show u+2 ≤ v by omega) 2
  have hub : u ≤ 11 := by nlinarith
  have := Nat.pow_le_pow_left hub 2
  nlinarith

private theorem odd_p_three : ¬ 2 ∣ p 3 := by
  let e := pentagonalSeries (ZMod 2)
  have he0 : e.coeff 0 = 1 := by
    change (pentagonalSeries _).coeff (pentagonal 0) = _
    simp
  have he1 : e.coeff 1 = 1 := by
    change (pentagonalSeries _).coeff (pentagonal 1) = _
    norm_num <;> decide
  have he2 : e.coeff 2 = 1 := by
    change (pentagonalSeries _).coeff (pentagonal (-1)) = _
    norm_num <;> decide
  have he3 : e.coeff 3 = 0 := by
    apply (coeff_pentagonalSeries_eq_zero_iff _).mpr
    intro h
    obtain ⟨u,hu⟩ := square_of_pentagonal h
    by_cases hle : u ≤ 8
    · have := Nat.pow_le_pow_left hle 2
      omega
    · have := Nat.pow_le_pow_left (show 9 ≤ u by omega) 2
      omega
  have eqn (i : ℕ) (hi : i ≠ 0) :
      ∑ a ∈ Finset.antidiagonal i, (p a.1 : ZMod 2)*e.coeff a.2 = 0 := by
    have h := congrArg (PowerSeries.coeff i) inverse_series
    simpa [coeff_mul,ordinarySeries,e,hi] using h
  have h2 := eqn 2 (by decide)
  have h3 := eqn 3 (by decide)
  rw [show Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide] at h2
  rw [show Finset.antidiagonal 3 = {(0,3),(1,2),(2,1),(3,0)} by decide] at h3
  have hp0 : p 0 = 1 := Fintype.card_unique
  have hp1 : p 1 = 1 := Fintype.card_unique
  norm_num [he0,he1,he2,he3,hp0,hp1] at h2 h3
  have z : (p 3 : ZMod 2) = 1 := by linear_combination h3 - h2
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ 2).mpr h
  rw [z] at hz
  exact one_ne_zero hz

/-- For every n ≥ 9, one may always take k=1 or k=3 to pass the parity test. -/
theorem two_fixed_splits (n : ℕ) (hn : 9 ≤ n) :
    Odd (p 1 + q (n-1)) ∨ Odd (p 3 + q (n-3)) := by
  have hp1 : p 1 = 1 := Fintype.card_unique
  by_contra! h
  rw [Nat.odd_iff, Nat.odd_iff, hp1] at h
  have h1 : ¬ 2 ∣ q (n-1) := by omega
  have h3 : ¬ 2 ∣ q (n-3) := by have := odd_p_three; omega
  rw [show n-1 = (n-3)+2 by omega] at h1
  have := gap_two h3 h1
  omega

theorem two_fixed_fail_at_eight : ¬ Odd (p 1 + q 7) ∧ ¬ Odd (p 3 + q 5) := by
  have h7 : ¬ 2 ∣ q 7 := fun h => (strict_even 7).mp h ⟨-2,by decide⟩
  have h5 : ¬ 2 ∣ q 5 := fun h => (strict_even 5).mp h ⟨2,by decide⟩
  have hp1 : p 1 = 1 := Fintype.card_unique
  have hp3 := odd_p_three
  simp only [Nat.odd_iff]
  omega

end PartitionParity
#print axioms PartitionParity.two_fixed_fail_at_eight
#print axioms PartitionParity.two_fixed_splits
#print axioms PartitionParity.many_odd_splits
#print axioms PartitionParity.inverse_series
#print axioms PartitionParity.strict_even
#print axioms PartitionParity.strict_gap
