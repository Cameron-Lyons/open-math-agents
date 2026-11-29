import research.KotzigShiftEnergy
import research.KotzigDistributive

/-! # Prescribed-colour matching into a random cyclic reservoir

A shift-correlation proof of the near-distance instance of MPS Lemma 3.21.
The sample is chosen before both the arbitrary source set and the prescribed
colours. No independent randomness in either requested set is needed.
-/
namespace KotzigCyclicPrescribed
open Finset KotzigLeaf KotzigReservoir KotzigRandomSwitcher KotzigCoupling KotzigDistributive KotzigShiftEnergy

abbrev Host (n : ℕ) := Fin (2*n+1)

/-- A matching misses fewer than b of the requested colours. -/
def Good {n : ℕ} (hn : 0 < n) (p : ℝ) (a b : ℕ) (w : Host n → Bool) : Prop :=
  ∀ (U : Finset (Host n)) (C : Finset (Fin n)), a ≤ U.card →
    16*(C.card:ℝ) ≤ p*U.card →
    ∃ (S T : Finset (Host n)) (G : Finset (Fin n)) (M : Finset (Host n × Host n)),
      S ⊆ U ∧ T ⊆ bitSet w ∧ Disjoint S T ∧ G ⊆ C ∧ C.card-G.card < b ∧ Covers (nd n hn) M S T G

private def offsets {n : ℕ} : Fin n ↪ Host n :=
  ⟨step,fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))⟩

private theorem energy_of_failure {n : ℕ} (hn : 0 < n) (p : ℝ) (p0 : 0 ≤ p)
    (a b : ℕ) (ha : 0 < a) (w : Host n → Bool) (fail : ¬Good hn p a b w) :
    ((b:ℝ)*p^2*a)^2 ≤ 16*(Fintype.card (Host n):ℝ)*energy (fun x => centred p (w x)) := by
  classical
  unfold Good at fail
  push Not at fail
  obtain ⟨U,C,ua,small,hbad⟩ := fail
  let count (d : Host n) := (U.filter (fun x => w (x+d))).card
  let B := C.filter (fun i => count (step i) ≤ 8*C.card)
  let G := C \ B
  have rich (i : Fin n) : count (step i) ≤ (edges (nd n hn) U (bitSet w) i).card := by
    let plus : Host n ↪ (Host n × Host n) := ⟨fun x => (x,x+step i),fun _ _ e => congrArg Prod.fst e⟩
    have s0 : step i ≠ 0 := by intro e; have := congrArg Fin.val e; simp [step] at this
    have sub : (U.filter (fun x => w (x+step i))).map plus ⊆ edges (nd n hn) U (bitSet w) i := by
      intro e he
      obtain ⟨x,hx,rfl⟩ := mem_map.mp he
      obtain ⟨xu,h⟩ := mem_filter.mp hx
      have ne : x ≠ x+step i := by simpa using s0
      exact mem_filter.mpr ⟨mem_product.mpr ⟨xu,mem_filter.mpr ⟨mem_univ _,h⟩⟩,ne,
        (nd_eq_iff hn ne i).mpr (mem_insert_self _ _)⟩
    simpa [count] using card_le_card sub
  have gc : G.card ≤ C.card := card_le_card sdiff_subset
  obtain ⟨S,T,M,match',_,sx,tz,st,_⟩ := greedy (nd n hn) (nd_symm hn) (nd_two hn) U (bitSet w) ∅ G (by
    intro i hi
    obtain ⟨ic,nb⟩ := mem_sdiff.mp hi
    have h : 8*C.card < count (step i) := Nat.lt_of_not_ge (fun e => nb (mem_filter.mpr ⟨ic,e⟩))
    exact lt_of_lt_of_le (by simp; omega) (rich i))
  have bc : b ≤ B.card := by
    have eq := card_sdiff_add_card_eq_card (show B ⊆ C from filter_subset _ _)
    change G.card + B.card = C.card at eq
    by_contra! h
    exact hbad S T G M sx tz st sdiff_subset (by omega) match'
  let f (v : Host n) := centred p (w v)
  let u : ℝ := U.card
  have cnt (d : Host n) : ∑ x ∈ U, f (x+d) = (count d:ℝ)-p*u := by
    have id (x) : f (x+d) = (if w (x+d) then (1:ℝ) else 0)-p := by cases h : w (x+d) <;> simp [f,centred,h]
    simp_rw [id]
    rw [sum_sub_distrib,sum_ite]
    simp [count,u,mul_comm]
  have low (d) (hd : d ∈ B.map offsets) : (∑ x ∈ U, f (x+d)) ≤ -(p*u/2) := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hd
    rw [cnt]
    have bound : (count (step i):ℝ) ≤ 8*(C.card:ℝ) := by exact_mod_cast (mem_filter.mp hi).2
    change (count (step i):ℝ)-p*U.card ≤ -(p*U.card/2)
    linarith
  have pos : 0 < u := by dsimp [u]; exact_mod_cast ha.trans_le ua
  have E := deficient f U (B.map offsets) (p*u/2) (by positivity) low
  rw [card_map] at E
  have floor : (b:ℝ)*p^2*a ≤ (B.card:ℝ)*p^2*u :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast bc) (sq_nonneg _))
      (by dsimp [u]; exact_mod_cast ua) (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < u^2 by positivity)
  calc
    _ ≤ (((B.card:ℝ)*p^2*u)^2)*u^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) floor _) (sq_nonneg _)
    _ = 16*((B.card:ℝ)*(p*u/2)^2)^2 := by ring
    _ ≤ 16*((U.card:ℝ)^2*Fintype.card (Host n)*energy f) := mul_le_mul_of_nonneg_left E (by norm_num)
    _ = _ := by change 16*(u^2*_ * _) = _; ring

/-- Uniform finite failure bound for the cyclic host; it is O(1/n) for
fixed positive p and both thresholds proportional to n. -/
theorem failure_bound {n : ℕ} (hn : 0 < n) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (a b : ℕ) (ha : 0 < a) :
    mass (fun _ : Host n => p) (fun w => ¬ Good hn p a b w) * ((b:ℝ)*p^2*a)^2 ≤
      64*((2*n+1:ℕ):ℝ)^3 := by
  classical
  let N : ℝ := Fintype.card (Host n)
  let E (w : Host n → Bool) := energy (fun x => centred p (w x))
  have point (w : Host n → Bool) :
      (if ¬Good hn p a b w then weight (fun _ => p) w else 0)*((b:ℝ)*p^2*a)^2 ≤
      (16*N)*(weight (fun _ => p) w*E w) := by
    have m0 := weight_nonneg (fun _ : Host n => p) (fun _ => p0) (fun _ => p1) w
    by_cases fail : ¬Good hn p a b w
    · rw [if_pos fail,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (energy_of_failure hn p p0 a b ha w fail) m0
    · rw [if_neg fail,zero_mul]
      have e0 : 0 ≤ E w := sum_nonneg fun _ _ => sq_nonneg _
      have n0 : 0 ≤ N := Nat.cast_nonneg _
      positivity
  have h := sum_le_sum (s:=univ) (fun w _ => point w)
  rw [← sum_mul,← mul_sum] at h
  have combined := h.trans (mul_le_mul_of_nonneg_left (expected_energy (G:=Host n) p p0 p1) (by dsimp [N]; positivity))
  unfold mass
  calc
    _ = (∑ w : Host n → Bool, if ¬Good hn p a b w then weight (fun _ => p) w else 0)*((b:ℝ)*p^2*a)^2 := by
      congr 1
      apply sum_congr rfl
      intro w _
      by_cases e : ¬Good hn p a b w <;> simp [e]
    _ ≤ _ := combined.trans (by dsimp [N,Host]; simp; ring_nf; rfl)

open Filter in
/-- For linear-size sources and a linear error tolerance, one random reservoir
works with high probability for every permitted prescribed-colour request. -/
theorem prescribed_whp {p α β ε : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) (α0 : 0 < α)
    (β0 : 0 < β) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ a b : ℕ, α*n ≤ a → β*n ≤ b →
      mass (fun _ : Host n => p) (fun w => ¬ Good hn p a b w) < ε := by
  let D := β*p^2*α
  have D0 : 0 < D := by dsimp [D]; positivity
  obtain ⟨N,big⟩ := exists_nat_gt (1728/(ε*D^2))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro n0 a b aL bL
  have nr : 0 < (n:ℝ) := by exact_mod_cast n0
  have a0 : 0 < a := by exact_mod_cast (mul_pos α0 nr).trans_le aL
  let P := mass (fun _ : Host n => p) (fun w => ¬ Good n0 p a b w)
  have upper := failure_bound n0 p p0.le p1 a b a0
  change P*_ ≤ _ at upper
  push_cast at upper
  have cap : (2*(n:ℝ)+1)^3 ≤ (3*(n:ℝ))^3 := by
    have one : (1:ℝ) ≤ n := by exact_mod_cast n0
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have coef : D*(n:ℝ)^2 ≤ (b:ℝ)*p^2*a := by
    calc
      _ = ((β*n)*p^2)*(α*n) := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right bL (sq_nonneg _)) aL (by positivity) (by positivity)
  have large : 1728 < ε*D^2*n := by
    have := big.trans_le (Nat.cast_le.mpr hn)
    simpa [mul_comm] using (div_lt_iff₀ (show 0 < ε*D^2 by positivity)).mp this
  by_contra! low
  have contra : ε*D^2*n ≤ 1728 := by
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
    calc
      _ = ε*(D*(n:ℝ)^2)^2 := by ring
      _ ≤ P*((b:ℝ)*p^2*a)^2 := mul_le_mul low (pow_le_pow_left₀ (by positivity) coef 2) (by positivity)
        (ε0.le.trans low)
      _ ≤ 64*(3*(n:ℝ))^3 := upper.trans (mul_le_mul_of_nonneg_left cap (by norm_num))
      _ = _ := by ring
  exact (not_le_of_gt large) contra

end KotzigCyclicPrescribed
