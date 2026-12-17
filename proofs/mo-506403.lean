import OMAStatements.S_mo_506403
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Dedup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Cyclic tables and proper initial segments

The finite estimates prove the rejection bound for independent
samples at four possibly coincident arguments. The construction
splits leaves carrying arithmetic tables. The diagonalization picks
a subfamily of the resulting continuum of generators. It uses the
convex-support observation in Xuanheng Zhao, Order-types of
uncountable models of Peano arithmetic, Proposition 5.2. The perfect
set construction uses our finite-tuple fusion argument for MO 445856.
The category proofs here use elementary cylinder arguments.
-/

namespace OMA.S_mo_506403

open scoped BigOperators Classical

section
variable {A : Type} [Fintype A] {p q r : Prop}

theorem avLE {f g : A → ℚ} (h : ∀ x, f x ≤ g x) : (𝔼 x, f x) ≤ 𝔼 x, g x :=
  Finset.expect_le_expect fun x _ => h x

theorem avPick [Nonempty A] {f : A → ℚ} {c : ℚ} (h : (𝔼 x, f x) < c) : ∃ x, f x < c := by
  obtain ⟨x,_,hx⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h
  exact ⟨x,hx⟩

theorem loss_nonneg (p : Prop) : 0 ≤ loss p := by unfold loss;split <;> norm_num

theorem loss_big (h : ¬p) : loss p = 1 := if_neg h

theorem loss_le_sum (h : p → q → r) : loss r ≤ loss p + loss q := by
  unfold loss
  split_ifs <;> first | (norm_num1; done) | tauto

theorem win_three (h : loss p + loss q + loss r < 1) : p ∧ q ∧ r := by
  have a := loss_nonneg p
  have b := loss_nonneg q
  have c := loss_nonneg r
  exact ⟨by_contra fun no => by linarith [loss_big no],
    by_contra fun no => by linarith [loss_big no],
    by_contra fun no => by linarith [loss_big no]⟩

theorem win_two (h : loss p + loss q < 1) : p ∧ q := by
  exact ⟨by_contra fun no => by linarith [loss_big no,loss_nonneg q],
    by_contra fun no => by linarith [loss_big no,loss_nonneg p]⟩

end

section
variable {G H S : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
  [Fintype S] [Nonempty S] (F : G → S → H)

def diff (a x : G) (i j : S) := F (x+a) j - F x i

noncomputable def err (x : G) (i : S) (y : G) (j k : S) : ℚ :=
  loss (F x i + F y j = F (x+y) k)

omit [Fintype G] [Fintype S] [Nonempty S] in
theorem collision (a x y : G) (i j k l t : S) :
    loss (diff F a y k l = diff F a x i j) ≤
      err F (x+a) j y k t + err F x i (y+a) l t := by
  apply loss_le_sum
  intro h1 h2
  rw [add_right_comm x a y,add_assoc] at h1
  have e := h1.trans h2.symm
  unfold diff
  rw [sub_eq_sub_iff_add_eq_add,add_comm (F (y+a) l),add_comm (F (x+a) j)]
  exact e.symm.trans (add_comm _ _)

theorem shift (a : G) (f : G → ℚ) : (𝔼 x, f (x+a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ f fun _ => rfl

noncomputable def rowErr (x : G) (i : S) (y : G) : ℚ :=
  𝔼 j, 𝔼 k, err F x i y j k

noncomputable def slopeErr (a : G) (b : H) : ℚ :=
  𝔼 y, 𝔼 k, 𝔼 l, loss (diff F a y k l = b)

set_option maxHeartbeats 600000 in
theorem avgCollision (a : G) :
    (𝔼 x, 𝔼 i, 𝔼 j, slopeErr F a (diff F a x i j)) ≤ addLoss F + addLoss F := by
  have e := avLE fun x => avLE fun i => avLE fun j => avLE fun y =>
    avLE fun k => avLE fun l => avLE fun t => collision F a x y i j k l t
  simp only [Finset.expect_add_distrib,Fintype.expect_const] at e
  let w x := 𝔼 i, 𝔼 y, rowErr F x i y
  change _ ≤ (𝔼 x, w (x+a)) + (𝔼 x, 𝔼 i, 𝔼 y, rowErr F x i (y+a)) at e
  simp_rw [shift a w,show ∀ x i, (𝔼 y, rowErr F x i (y+a)) = 𝔼 y, rowErr F x i y
    from fun x i => shift a (rowErr F x i)] at e
  exact e

theorem correctSlope (a : G) (h : addLoss F < 1/6) :
    ∃ b, slopeErr F a b < 1/3 := by
  have e := avgCollision F a
  have lt : addLoss F + addLoss F < 1/3 := by linarith
  obtain ⟨x,hx⟩ := avPick (e.trans_lt lt)
  obtain ⟨i,hi⟩ := avPick hx
  obtain ⟨j,hj⟩ := avPick hi
  exact ⟨_,hj⟩


set_option maxHeartbeats 500000 in
theorem addSlopes (a b : G) (p q r : H)
    (ha : slopeErr F a p < 1/3) (hb : slopeErr F b q < 1/3)
    (hc : slopeErr F (a+b) r < 1/3) : r = p + q := by
  let f x := 𝔼 i, 𝔼 j, loss (diff F b x i j = q)
  have e : (𝔼 x, 𝔼 i, 𝔼 j, 𝔼 k, (loss (diff F a x i j = p) +
      loss (diff F b (x+a) j k = q) + loss (diff F (a+b) x i k = r))) < 1 := by
    simp only [Finset.expect_add_distrib,Fintype.expect_const]
    change slopeErr F a p + (𝔼 x, f (x+a)) + slopeErr F (a+b) r < 1
    rw [shift a f]
    change slopeErr F a p + slopeErr F b q + slopeErr F (a+b) r < 1
    linarith
  obtain ⟨x,hx⟩ := avPick e
  obtain ⟨i,hi⟩ := avPick hx
  obtain ⟨j,hj⟩ := avPick hi
  obtain ⟨k,hk⟩ := avPick hj
  obtain ⟨a1,b1,c1⟩ := win_three hk
  rw [← a1,← b1,← c1,diff,diff,diff,add_assoc]
  abel

theorem pinSlope (e : G) (u p : H) (he : slopeErr F e p < 1/3)
    (hu : stepLoss F e u < 1/6) : p = u := by
  have h : (𝔼 x, 𝔼 i, 𝔼 j, (loss (diff F e x i j = p) +
      loss (F x i + u = F (x+e) j))) < 1 := by
    simp only [Finset.expect_add_distrib]
    change slopeErr F e p + stepLoss F e u < 1
    linarith
  obtain ⟨x,hx⟩ := avPick h
  obtain ⟨i,hi⟩ := avPick hx
  obtain ⟨j,hj⟩ := avPick hi
  obtain ⟨eq,ht⟩ := win_two hj
  rw [← eq,diff,← ht,add_sub_cancel_left]

end

theorem finiteTest : FiniteTest := by
  intro G H S _ _ _ _ _ F e u no
  by_contra bad
  push Not at bad
  choose h hh using fun a => correctSlope F a bad.1
  have add (a b : G) : h (a+b) = h a + h b :=
    addSlopes F a b _ _ _ (hh a) (hh b) (hh _)
  exact no (AddMonoidHom.mk' h add) (pinSlope F e u (h e) (hh e) bad.2)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped BigOperators Classical
open Finset (univ)

section
variable {J Z G : Type} [Fintype J] [Fintype Z] [Fintype G]
  [Nonempty G] [Nonempty Z]
  {x : J → Z → G} {C : Z → ℚ} {p : J → G → ℚ}

omit [Fintype J] [Nonempty G] [Nonempty Z] in
theorem meanMeans (h : SectionMeans x C p) (i : J) : (𝔼 a, p i a) = 𝔼 z, C z := by
  simpa only [mul_one] using (h i (fun _ => 1)).symm

omit [Fintype J] [Nonempty Z] in
theorem dotMeans (h : SectionMeans x C p) (i : J) :
    (𝔼 z, C z * (p i (x i z) - (𝔼 z, C z))) = spread (𝔼 z, C z) (p i) := by
  let m := 𝔼 z, C z
  rw [h i (fun a => p i a - m)]
  have e : (𝔼 a, (p i a - m)) = 0 := by
    rw [Finset.expect_sub_distrib,Fintype.expect_const,meanMeans h i]
    exact sub_self _
  have z : (𝔼 a, m * (p i a - m)) = 0 := by rw [← Finset.mul_expect,e,mul_zero]
  have same (a) : p i a * (p i a - m) = (p i a - m)^2 + m * (p i a - m) := by ring
  simp_rw [same]
  rw [Finset.expect_add_distrib,z,add_zero]
  rfl

omit [Fintype J] [Nonempty Z] in
theorem rowSquare (hx : Independent x) (h : SectionMeans x C p) (i j : J) :
    (𝔼 z, (p i (x i z) - (𝔼 z, C z)) * (p j (x j z) - (𝔼 z, C z))) =
      if i = j then spread (𝔼 z, C z) (p i) else 0 := by
  let m := 𝔼 z, C z
  split
  next e =>
    subst j
    simp only [← sq]
    exact hx.1 i (fun a => (p i a - m)^2)
  next ne =>
    rw [hx.2 i j ne (fun a => p i a - m) (fun a => p j a - m),
      Finset.expect_sub_distrib,Fintype.expect_const,meanMeans h i]
    change (m-m) * _ = _
    rw [sub_self,zero_mul]

set_option maxHeartbeats 500000 in
theorem varianceSum (hx : Independent x) (hC : ∀ z, C z = 0 ∨ C z = 1)
    (h : SectionMeans x C p) : (∑ i, spread (𝔼 z, C z) (p i)) ≤ 1 := by
  let m := 𝔼 z, C z
  let y (z : Z) := ∑ i, (p i (x i z) - m)
  let B := ∑ i, spread m (p i)
  have dot : (𝔼 z, C z * y z) = B := by
    simp only [y,Finset.mul_sum,Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun i _ => dotMeans h i
  have norm : (𝔼 z, (y z)^2) = B := by
    simp only [y,sq,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    have t := fun j => rowSquare hx h j i
    change (∑ j, 𝔼 z, (p j (x j z) - m) * (p i (x i z) - m)) = spread m (p i)
    exact (Finset.sum_congr rfl (fun j _ => t j)).trans (by simp [m])
  have cc : (𝔼 z, (C z)^2) ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro z _
    rcases hC z with hz|hz <;> simp [hz]
  have pos : 0 ≤ B := by
    rw [← norm]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _
  have le := Finset.expect_mul_sq_le_sq_mul_sq univ C y
  rw [dot,norm] at le
  change B ≤ 1
  nlinarith [mul_le_mul_of_nonneg_right cc pos]

end

theorem spreadBound : SpreadBound := by
  intro J U Z G _ _ _ _ _ _ _ x C p hx hc h
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun u _ => varianceSum hx (hc u) (h u)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped BigOperators Classical
open Finset (univ)

theorem penaltySmall {m a : ℚ} (hm : 0 ≤ m) (mo : m ≤ 1) (ha : a < m/2) :
    m^4 / 16 ≤ (a-m)^2 := by
  have p : m^2 ≤ 1 := by nlinarith
  have h₁ : m^4 ≤ m^2 := by nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg m)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hm)]

set_option maxHeartbeats 500000 in
theorem weightBound {m a b c d z : ℚ} (hm : 0 ≤ m) (mo : m ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : 0 ≤ z) (ho : z ≤ 1) :
    m^4 / 16 * z ≤ (a*b*c*d)*z +
      ((a-m)^2 + (b-m)^2 + (c-m)^2 + (d-m)^2) := by
  have cap : m^4 / 16 * z ≤ m^4 / 16 :=
    mul_le_of_le_one_right (div_nonneg (pow_nonneg hm 4) (by norm_num)) ho
  have lower : 0 ≤ a*b*c*d*z := by positivity
  have p1 := sq_nonneg (a-m)
  have p2 := sq_nonneg (b-m)
  have p3 := sq_nonneg (c-m)
  have p4 := sq_nonneg (d-m)
  by_cases aa : a < m/2
  · linarith [penaltySmall hm mo aa]
  by_cases bb : b < m/2
  · linarith [penaltySmall hm mo bb]
  by_cases cc : c < m/2
  · linarith [penaltySmall hm mo cc]
  by_cases dd : d < m/2
  · linarith [penaltySmall hm mo dd]
  have big : m^4 / 16 ≤ a*b*c*d := by
    rw [show m^4 / 16 = m/2 * (m/2) * (m/2) * (m/2) from by ring]
    have q := div_nonneg hm (show (0:ℚ) ≤ 2 by norm_num)
    exact mul_le_mul (mul_le_mul (mul_le_mul (le_of_not_gt aa) (le_of_not_gt bb) q ha)
      (le_of_not_gt cc) q (mul_nonneg ha hb)) (le_of_not_gt dd) q (by positivity)
  linarith [mul_le_mul_of_nonneg_right big hz]

section
variable {G H S : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype S] [Nonempty S]
  (F : G → S → H) (e : G) (u : H)

noncomputable def faults (a b : G) : ℚ :=
  𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, loss (F a i + F b j = F (a+b) k ∧ F a i + u = F (a+e) l)

omit [Fintype G] in
theorem faultBounds (a b : G) : 0 ≤ faults F e u a b ∧ faults F e u a b ≤ 1 := by
  constructor
  · unfold faults
    repeat' (apply Finset.expect_nonneg;intro _ _)
    exact loss_nonneg _
  · unfold faults
    repeat' (apply Finset.expect_le Finset.univ_nonempty;intro _ _)
    unfold loss
    split <;> norm_num

theorem weakenLoss {p q : Prop} (h : q → p) : loss p ≤ loss q := by
  unfold loss
  split_ifs <;> first | (norm_num1;done) | tauto

set_option maxHeartbeats 600000 in
theorem frequent (no : ∀ f : G →+ H, f e ≠ u) :
    1/6 ≤ 𝔼 a, 𝔼 b, faults F e u a b := by
  rcases finiteTest F e u no with add|step
  · have le (a b : G) : (𝔼 i, 𝔼 j, 𝔼 k, err F a i b j k) ≤ faults F e u a b := by
      unfold faults
      refine avLE fun i => avLE fun j => avLE fun k => ?_
      apply Finset.le_expect Finset.univ_nonempty
      exact fun _ _ => weakenLoss And.left
    apply add.trans
    refine avLE fun a => ?_
    rw [Finset.expect_comm]
    exact avLE (le a)
  · apply step.trans
    refine avLE fun a => ?_
    apply Finset.le_expect Finset.univ_nonempty
    intro b _
    unfold faults
    refine avLE fun i => ?_
    apply Finset.le_expect Finset.univ_nonempty
    intro j _
    apply Finset.le_expect Finset.univ_nonempty
    intro k _
    exact avLE fun _ => weakenLoss And.right

theorem penaltyAvg (p : G → ℚ) (m : ℚ) :
    (𝔼 a, 𝔼 b, ((p a - m)^2 + (p b - m)^2 + (p (a+b) - m)^2 +
      (p (a+e) - m)^2)) = 4 * spread m p := by
  let D (a) := (p a-m)^2
  have h (a : G) : (𝔼 b, (p (a+b)-m)^2) = spread m p :=
    Fintype.expect_equiv (Equiv.addLeft a) _ D fun _ => rfl
  simp only [Finset.expect_add_distrib,h,Fintype.expect_const]
  have eq : (𝔼 a, (p (a+e) - m)^2) = spread m p := shift e D
  rw [eq]
  unfold spread
  ring

end

set_option maxHeartbeats 600000 in
theorem splitBound : SplitBound := by
  intro G H S _ _ _ _ _ F e u no p m hm mo hp
  have h := avLE fun a => avLE fun b => weightBound hm mo
    (hp a) (hp b) (hp (a+b)) (hp (a+e)) (faultBounds F e u a b).1 (faultBounds F e u a b).2
  simp only [← Finset.mul_expect,Finset.expect_add_distrib] at h
  have est := penaltyAvg e p m
  simp only [Finset.expect_add_distrib] at est
  have le := mul_le_mul_of_nonneg_left (frequent F e u no) (show 0 ≤ m^4 / 16 from div_nonneg (pow_nonneg hm 4) (by norm_num))
  unfold mass
  unfold faults at h le
  linarith only [h,le,est]

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped BigOperators Classical
open Finset (univ)

theorem powerMinorant {d m : ℚ} (hd : 0 < d) (hm : 0 ≤ m) :
    (d/2)^3 / 96 * (m-d/2) ≤ m^4 / 96 := by
  by_cases h : m < d/2
  · have k := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ d/2 by linarith) 3)
      (sub_nonpos.mpr h.le)
    linarith [pow_nonneg hm 4]
  · have k := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ d/2 by linarith) (le_of_not_gt h) 3) hm
    linarith [pow_nonneg hd.le 4]

theorem meanFourth {U : Type} [Fintype U] [Nonempty U] (m : U → ℚ)
    (h : ∀ u, 0 ≤ m u) {d : ℚ} (hd : 0 < d) (le : d ≤ 𝔼 u, m u) :
    d^4 / 1536 ≤ 𝔼 u, m u ^ 4 / 96 := by
  have e := avLE fun u => powerMinorant hd (h u)
  rw [← Finset.mul_expect,Finset.expect_sub_distrib,Fintype.expect_const] at e
  have emp := mul_le_mul_of_nonneg_left le (pow_nonneg hd.le 3)
  linarith

theorem changeAverage {A B : Type} [Fintype A] [Fintype B] (f : A → B → B → ℚ) :
    (𝔼 u, 𝔼 a, 𝔼 b, f u a b) = 𝔼 a, 𝔼 b, 𝔼 u, f u a b := by
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _

set_option maxHeartbeats 600000 in
theorem selection : Selection := by
  intro J U Z G _ _ _ _ _ _ _ x C p cost d hx hc hp hcost hd den size
  by_contra fail
  let m (u : U) := 𝔼 z, C u z
  have nz (u) : 0 ≤ m u := by
    apply Finset.expect_nonneg
    intro z _
    rcases hc u z with h|h <;> simp [h]
  have low := meanFourth m nz hd den
  have bound (i : J) : d^4 / 3072 ≤ 4 * (𝔼 u, spread (m u) (p u i)) := by
    have e := avLE (hcost i)
    rw [Finset.expect_add_distrib,← Finset.mul_expect,
      changeAverage (fun u a b => cost i a b u)] at e
    have small : (𝔼 a, 𝔼 b, 𝔼 u, cost i a b u) ≤ d^4 / 3072 := by
      apply Finset.expect_le Finset.univ_nonempty
      intro a _
      apply Finset.expect_le Finset.univ_nonempty
      intro b _
      exact (lt_of_not_ge (fun le => fail ⟨i,a,b,le⟩)).le
    unfold m at *
    linarith only [e,low,small]
  have le := Finset.sum_le_sum (s := univ) fun i _ => bound i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at le
  have e : (∑ i, (𝔼 u, spread (m u) (p u i))) ≤ 1 := spreadBound x C p hx hc hp
  linarith only [size,le,e]

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped BigOperators Classical

theorem cyclicObstruction {m : ℕ} [NeZero m] (f : ZMod m →+ ZMod (m+1)) :
    f 1 ≠ 1 := by
  intro h
  have eq := map_nsmul f m 1
  rw [nsmul_one,ZMod.natCast_self,map_zero,h,nsmul_one] at eq
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (Nat.lt_succ_self m)
    ((ZMod.natCast_eq_zero_iff _ _).mp eq.symm)

theorem rejectable : Rejectable laws := by
  intro m _ J U Z S _ _ _ _ _ _ _ x C p F d hx hc hp hn hd hu hj
  apply selection x C p (fun i a b u => survive laws (F i u) (p u i) a b)
    d hx hc hp _ hd hu hj
  intro i u
  have c : ∀ z, 0 ≤ C u z ∧ C u z ≤ 1 := by
    intro z
    rcases hc u z with h|h <;> rw [h] <;> norm_num
  have lo : 0 ≤ 𝔼 z, C u z := Finset.expect_nonneg fun z _ => (c z).1
  have hi : (𝔼 z, C u z) ≤ 1 := by
    simpa using avLE (f := C u) (g := fun _ => 1) fun z => (c z).2
  exact splitBound (F i u) 1 1 cyclicObstruction (p u i) _ lo hi (hn u i)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A : Type} [LinearOrder A] {L : Arithmetic A} {K M : Set A} {f : A → A}

omit [LinearOrder A] in
theorem numeral_mem (hk : closed L K) (n : ℕ) : numeral L n ∈ K := by
  induction n with
  | zero => exact hk.1
  | succ n ih => exact (hk.2.2 _ ih _ hk.2.1).1

theorem elem_val (hf : elementary L K M f) (t : Tm) (v : ℕ → A)
    (hv : ∀ i, v i ∈ K) (h : val L v t ∈ K) :
    f (val L v t) = val L (f ∘ v) t := by
  let w : ℕ → A := fun i => if i = 0 then val L v t else v (i-1)
  have hw : ∀ i, w i ∈ K := by
    intro i
    unfold w
    split
    · exact h
    · exact hv _
  have lift_eq (s : Tm) (g : A → A) : val L (g ∘ w) (liftVar s) = val L (g ∘ v) s := by
    induction s <;> simp_all only [liftVar, val, Function.comp_apply, w, Nat.succ_ne_zero,
      if_false, Nat.add_sub_cancel]
  have h' : val L w (liftVar t) = val L v t := lift_eq t id
  have hh := (hf.2 (.eq (.var 0) (liftVar t)) w hw).mp h'.symm
  change f (val L v t) = val L (f ∘ w) (liftVar t) at hh
  exact hh.trans (lift_eq t _)

theorem elem_two (hf : elementary L K M f) (t : Tm → Tm → Tm) (g : A → A → A)
    (ht : ∀ v, val L v (t (.var 0) (.var 1)) = g (v 0) (v 1))
    {a b} (ha : a ∈ K) (hb : b ∈ K) (h : g a b ∈ K) :
    f (g a b) = g (f a) (f b) := by
  let v := push a fun _ => b
  have hv : ∀ n, v n ∈ K := by intro n; cases n <;> assumption
  have hm : val L v (t (.var 0) (.var 1)) ∈ K := by rw [ht]; exact h
  have e := elem_val hf _ _ hv hm
  rw [ht,ht] at e
  exact e

theorem elem_lt (hf : elementary L K M f) {a b} (ha : a ∈ K) (hb : b ∈ K) :
    a < b ↔ f a < f b := by
  have hv : ∀ n, push a (fun _ => b) n ∈ K := by intro n; cases n <;> assumption
  exact hf.2 (.lt (.var 0) (.var 1)) _ hv

theorem elem_one (hk : closed L K) (hf : elementary L K M f) : f L.one = L.one :=
  elem_val hf .one _ (fun _ => hk.1) hk.2.1

theorem elem_num (hk : closed L K) (hf : elementary L K M f) (n : ℕ) :
    f (numeral L n) = numeral L n := by
  induction n with
  | zero => exact elem_val hf .zero _ (fun _ => hk.1) hk.1
  | succ n ih =>
    rw [numeral, elem_two hf .add L.add (fun _ => rfl) (numeral_mem hk n)
      hk.2.1 (numeral_mem hk (n+1)), ih, elem_one hk hf]

theorem take_preimage (hk : closed L K) (hf : elementary L K M f) {Y : A}
    (hy : Y ∈ M) (hp : ∃ p, ∀ x ∈ M, holds L M p (push x (fun _ => L.zero)) ↔ x = Y) :
    ∃ d ∈ K, f d = Y := by
  obtain ⟨p,hp⟩ := hp
  have z : f L.zero = L.zero := elem_num hk hf 0
  have z' : f ∘ (fun _ : ℕ => L.zero) = fun _ => L.zero := funext fun _ => z
  have h := hf.2 (.ex p) (fun _ => L.zero) (fun _ => hk.1)
  rw [z',holds,holds] at h
  obtain ⟨d,hd,hp'⟩ := h.mpr ⟨Y,hy,(hp _ hy).mpr rfl⟩
  have hv : ∀ i, push d (fun _ => L.zero) i ∈ K := by
    intro i
    cases i
    · exact hd
    · exact hk.1
  have he := (hf.2 _ _ hv).mp hp'
  have heq : f ∘ push d (fun _ => L.zero) = push (f d) (fun _ => L.zero) := by
    funext i
    cases i
    · rfl
    · exact z
  rw [heq] at he
  exact ⟨d,hd,(hp _ (hf.1 hd)).mp he⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A : Type} [LinearOrder A] {L : Arithmetic A} {K M : Set A} {f : A → A}

theorem elem_mod (hk : closed L K) (hf : elementary L K M f) {a b d}
    (ha : a ∈ K) (hb : b ∈ K) (hd : d ∈ K) :
    f (modAdd L d a b) = modAdd L (f d) (f a) (f b) := by
  have hs := (hk.2.2 _ ha _ hb).1
  unfold modAdd
  rw [elem_two hf .rem L.rem (fun _ => rfl) hs hd (hk.2.2 _ hs _ hd).2.2.2.1,
    elem_two hf .add L.add (fun _ => rfl) ha hb hs]

/-- An embedding would lift all the reduced tables at one and
the same layer by one and the same homomorphism. -/
theorem pullback {b : Bases A} (h : arithmeticData L M b)
    (cut : properCut L K M) (hf : elementary L K M f) :
    ∃ l g, respects L b l g ∧ ∀ r, projects L M b l r →
      ∃ w ∈ M, matchesWord L (b.Y l) r g w := by
  obtain ⟨sub,⟨a,ha,na⟩,down,hk⟩ := cut
  obtain ⟨l,_,hl⟩ := h.1 a ha
  obtain ⟨big,hy,hp,hmod⟩ := h.2 l
  obtain ⟨d,hd,eq⟩ := take_preimage hk hf hy hp
  have bd : d ≤ b.B l :=
    (le_of_not_ge (show ¬a ≤ d from fun hu => na (down _ hd _ ha hu))).trans hl
  have nd : large L d := by
    intro n
    apply (elem_lt hf (numeral_mem hk n) hd).mpr
    rw [elem_num hk hf, eq]
    exact big n
  obtain ⟨hr,hu,hs⟩ := hmod d (sub hd) nd bd
  have inside (i) : L.rem (b.sym l i) d ∈ K :=
    down _ hd _ (hr i).1 (hr i).2.le
  refine ⟨l,fun i => f (L.rem (b.sym l i) d),⟨?_,?_⟩,?_⟩
  · dsimp only; rw [hu,elem_one hk hf]
  · intro i j
    dsimp only; rw [hs,elem_mod hk hf (inside i) (inside j) hd,eq]
  · intro r ht
    obtain ⟨z,hz,small,letters⟩ := ht d (sub hd) nd bd
    have power := (hk.2.2 _ hd _ hd).2.2.1
    have hzk := down _ power _ hz small.le
    refine ⟨f z,hf.1 hzk,?_,?_⟩
    · have hw := (elem_lt hf hzk power).mp small
      rw [elem_two hf .pow L.pow (fun _ => rfl) hd hd power,eq] at hw
      exact hw
    · intro n
      have he := elem_two hf (fun x y => .digit x y n) (fun x y => L.digit x y n)
        (fun _ => rfl) hd hzk ((hk.2.2 _ hd _ hzk).2.2.2.2 n)
      rw [eq,letters] at he
      exact he.symm

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A : Type} [LinearOrder A] {L : Arithmetic A} {K M N : Set A}

omit [LinearOrder A] in
theorem dependsTm (L : Arithmetic A) (t : Tm) :
    ∃ k : ℕ, ∀ v w, (∀ i < k, v i = w i) → val L v t = val L w t := by
  induction t with
  | var n => exact ⟨n+1,fun _ _ h => h n (Nat.lt_succ_self n)⟩
  | zero | one => exact ⟨0,fun _ _ _ => rfl⟩
  | add a b i j | mul a b i j | pow a b i j | rem a b i j | digit a b _ i j =>
    obtain ⟨k,h⟩ := i
    obtain ⟨l,g⟩ := j
    refine ⟨max k l,fun v w e => ?_⟩
    rw [val,val,h v w (fun u hu => e _ (lt_of_lt_of_le hu (le_max_left k l))),
      g v w (fun u hu => e _ (lt_of_lt_of_le hu (le_max_right k l)))]

theorem dependsFm (L : Arithmetic A) (M : Set A) (p : Fm) :
    ∃ k : ℕ, ∀ v w, (∀ i < k, v i = w i) → (holds L M p v ↔ holds L M p w) := by
  induction p with
  | eq a b | lt a b =>
    obtain ⟨k,h⟩ := dependsTm L a
    obtain ⟨l,g⟩ := dependsTm L b
    refine ⟨max k l,fun v w e => ?_⟩
    rw [holds,holds,h v w (fun u hu => e _ (lt_of_lt_of_le hu (le_max_left k l))),
      g v w (fun u hu => e _ (lt_of_lt_of_le hu (le_max_right k l)))]
  | neg _ ih =>
    obtain ⟨k,h⟩ := ih
    exact ⟨k,fun v w e => not_congr (h v w e)⟩
  | both _ _ i j =>
    obtain ⟨k,h⟩ := i
    obtain ⟨l,g⟩ := j
    refine ⟨max k l,fun v w e => ?_⟩
    exact and_congr (h v w (fun u hu => e _ (lt_of_lt_of_le hu (le_max_left k l))))
      (g v w (fun u hu => e _ (lt_of_lt_of_le hu (le_max_right k l))))
  | ex _ ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k,fun v w e => ?_⟩
    rw [holds,holds]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    apply h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact e i (lt_trans (Nat.lt_succ_self i) hi)

theorem uniformBox (hk : closed L K) (hsub : K ⊆ M) (v : ℕ → A)
    (hv : ∀ i, v i ∈ below M K) (k : ℕ) :
    ∃ b ∈ K, ∃ w : ℕ → A, (∀ i < k, v i = w i) ∧ ∀ i, w i ∈ M ∧ w i ≤ b := by
  have cut (m : ℕ) : ∃ b ∈ K, ∀ i < m, v i ≤ b := by
    induction m with
    | zero => exact ⟨_,hk.1,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨b,hb,hi⟩ := ih
      obtain ⟨c,hc,hvc⟩ := (hv n).2
      refine ⟨max b c,?_,?_⟩
      · rcases le_total b c with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      · intro i lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hl|rfl
        · exact (hi i hl).trans (le_max_left _ _)
        · exact hvc.trans (le_max_right _ _)
  obtain ⟨b,hb,hi⟩ := cut k
  refine ⟨b,hb,fun i => if i < k then v i else b, fun i h => (if_pos h).symm,fun i => ?_⟩
  dsimp only
  split
  · rename_i h
    exact ⟨(hv i).1,hi i h⟩
  · exact ⟨hsub hb,le_rfl⟩

theorem lowLarger {p : Fm} {i n : ℕ} {s : Bool} (h : Low i s p) (hi : i ≤ n) :
    Low n s p := by
  induction n,hi using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact .up ih

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A : Type} [LinearOrder A] {L : Arithmetic A} {K I M N : Set A} {n : ℕ}

def Witnesses (L : Arithmetic A) (I M : Set A) (n : ℕ) :=
  ∀ s p, Low n s (.ex p) → ∀ v, (∀ i, v i ∈ I) → holds L M (.ex p) v →
    ∃ y ∈ I, holds L M p (push y v)

theorem agree_ex (h : Witnesses L I M n) (sub : I ⊆ M)
    {s p} (low : Low n s (.ex p)) (v) (hv : ∀ i, v i ∈ I)
    (ih : ∀ w, (∀ i, w i ∈ I) → (holds L I p w ↔ holds L M p w)) :
    holds L I (.ex p) v ↔ holds L M (.ex p) v := by
  have H (y) (hy : y ∈ I) : ∀ i, push y v i ∈ I := by
    intro i
    cases i
    · exact hy
    · exact hv _
  constructor
  · rintro ⟨y,hy,hp⟩
    exact ⟨y,sub hy,(ih _ (H _ hy)).mp hp⟩
  · intro hp
    obtain ⟨y,hy,hp⟩ := h s p low v hv hp
    exact ⟨y,hy,(ih _ (H _ hy)).mpr hp⟩

theorem agree_of_witnesses (h : Witnesses L I M n) (sub : I ⊆ M) : agrees L I M n := by
  have claim {i s p} (hp : Low i s p) (le : i ≤ n) :
      ∀ v, (∀ k, v k ∈ I) → (holds L I p v ↔ holds L M p v) := by
    induction hp with
    | eq | lt => exact fun _ _ => Iff.rfl
    | neg _ ih => exact fun _ hv => not_congr (ih le _ hv)
    | both _ _ ih ih' => exact fun _ hv => and_congr (ih le _ hv) (ih' le _ hv)
    | block hx ih =>
      exact fun _ hv => agree_ex h sub (lowLarger (.block hx) le) _ hv (ih le)
    | bound t hx ih =>
      exact fun _ hv => agree_ex h sub (lowLarger (.bound t hx) le) _ hv
        (fun _ hw => and_congr Iff.rfl (ih le _ hw))
    | up _ ih => exact ih (Nat.le_of_succ_le le)
  exact fun _ _ hp => claim hp le_rfl

theorem finiteLevelProof (graphs : CollectionGraphs L M) (cuts : CountableCuts L M)
    (split : Splitting L M) : finiteLevels L M := by
  intro n a ha
  obtain ⟨k,bounds⟩ := graphs n
  obtain ⟨N,K,_,en,hak,⟨sk,⟨d,hd,nd⟩,down,hk⟩,pk,th,an⟩ := cuts a ha k
  have sn : N ⊆ M := fun _ hx => en.1 hx
  have sm := sk.trans sn
  obtain ⟨ek,ck⟩ := split K sm pk
  have sub : below M K ⊆ M := fun _ hx => hx.1
  refine ⟨below M K,⟨ha,a,hak,le_rfl⟩,⟨sub,⟨d,sn hd,?_⟩,?_,ck⟩,?_,
    agree_of_witnesses ?_ sub⟩
  · rintro ⟨_,x,hx,dx⟩
    exact nd (down _ hx _ hd dx)
  · rintro x ⟨_,b,hb,xb⟩ y hy yx
    exact ⟨hy,b,hb,yx.trans xb⟩
  · intro p
    exact (ek.2 p _ (fun _ => hk.1)).symm.trans ((th p).trans (en.2 p _ (fun _ => sk hk.1)))
  · intro s p low v hv hx
    obtain ⟨q,hq,hq',total,control⟩ := bounds s p low
    obtain ⟨m,hm⟩ := dependsFm L M p
    obtain ⟨b,hb,w,eq,hw⟩ := uniformBox hk sm v hv m
    let u := push b fun _ => L.zero
    have hu : ∀ i, u i ∈ K := by
      intro i
      cases i
      · exact hb
      · exact hk.1
    have hex : holds L K (.ex q) u :=
      (an _ _ hq' _ hu).mpr ((en.2 _ _ (fun i => sk (hu i))).mpr (total b (sm hb)))
    obtain ⟨c,hc,ht⟩ := hex
    have hc' : ∀ i, push c u i ∈ K := by
      intro i
      cases i
      · exact hc
      · exact hu _
    have hcm : holds L M q (push c u) :=
      (en.2 _ _ (fun i => sk (hc' i))).mp ((an _ _ hq _ hc').mp ht)
    have eq' (y) : holds L M p (push y v) ↔ holds L M p (push y w) := by
      apply hm
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact eq i (lt_trans (Nat.lt_succ_self i) hi)
    obtain ⟨x,hx,hp⟩ := hx
    have hh := control b (sm hb) c (sm hc) hcm w hw ⟨x,hx,(eq' x).mp hp⟩
    obtain ⟨y,hy,ly,he⟩ := hh
    exact ⟨y,⟨hy,c,hc,ly⟩,(eq' y).mpr he⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {α β : Type}

theorem inNil (S : Set α) : inSet [] S := by simp [inSet]

theorem inCons {x : α} {v : List α} {S : Set α} :
    inSet (x :: v) S ↔ x ∈ S ∧ inSet v S := by simp [inSet]

theorem inMap {v : List α} {f : α → β} {S : Set β} :
    inSet (v.map f) S ↔ ∀ x ∈ v, f x ∈ S := by simp [inSet]

theorem liftList {v : List β} {p : α → Prop} {f : α → β}
    (h : ∀ y ∈ v, ∃ x, p x ∧ f x = y) :
    ∃ u : List α, (∀ x ∈ u, p x) ∧ u.map f = v := by
  induction v with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y v ih =>
    obtain ⟨x,hx,rfl⟩ := h y (by simp)
    obtain ⟨u,hu,rfl⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨x::u,by simpa using And.intro hx hu,rfl⟩

theorem listsCountable {S : Set α} (hS : S.Countable) : {v | inSet v S}.Countable := by
  let := hS.to_subtype
  apply (Set.countable_range (fun v : List S => v.map Subtype.val)).mono
  intro v hv
  obtain ⟨u,_,hu⟩ := liftList (p := fun _ : S => True) (f := Subtype.val)
    (v := v) (fun y hy => ⟨⟨y,hv y hy⟩,trivial,rfl⟩)
  exact ⟨u,hu⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

theorem segEq {n : ℕ} {x y : Tape} :
    seg n x = seg n y ↔ ∀ j, j < n → x j = y j := by
  constructor
  · intro h j hj
    exact congrFun (List.ofFn_injective h) ⟨j,hj⟩
  · intro h
    exact congrArg List.ofFn (funext fun i => h _ i.isLt)

theorem segMono {n m : ℕ} (h : n ≤ m) {x y : Tape} (e : seg m x = seg m y) :
    seg n x = seg n y := segEq.mpr fun i hi => segEq.mp e i (hi.trans_le h)

theorem mapCut {α β γ δ : Type} {f : α → γ} {g : β → γ} {a : α → δ} {b : β → δ}
    {v : List α} {w : List β} (p : ∀ x y, f x = g y → a x = b y)
    (h : v.map f = w.map g) : v.map a = w.map b := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons x v ih =>
    cases w with
    | nil => simp at h
    | cons y w =>
      obtain ⟨e,d⟩ := List.cons.inj h
      exact congrArg₂ List.cons (p x y e) (ih d)

theorem cutMono {n m : ℕ} (h : n ≤ m) {v w : Args} (e : cut m v = cut m w) :
    cut n v = cut n w := mapCut (fun _ _ => segMono h) e

theorem cutLength {n : ℕ} {v w : Args} (e : cut n v = cut n w) :
    v.length = w.length := by simpa [cut] using congrArg List.length e

theorem bound {α : Type} {P : α → ℕ → Prop} {s : Set α} (hs : s.Finite)
    (hm : ∀ x k l, k ≤ l → P x k → P x l) (h : ∀ x ∈ s, ∃ k, P x k) :
    ∃ k, ∀ x ∈ s, P x k := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨k,hk⟩ := h x (Set.mem_insert _ _)
    obtain ⟨l,hl⟩ := ih (fun y hy => h y (Set.mem_insert_of_mem _ hy))
    refine ⟨max k l,?_⟩
    rintro y (rfl | hy)
    · exact hm _ k _ (le_max_left _ _) hk
    · exact hm _ l _ (le_max_right _ _) (hl y hy)

theorem manyAll {ι : Type} [Countable ι] {P : ι → Args → Prop}
    (h : ∀ i, Many (P i)) : Many (fun v => ∀ i, P i v) := by
  unfold Many at h
  choose ds hc hd ht using h
  refine ⟨⋃ i, ds i,Set.countable_iUnion hc,?_,?_⟩
  · intro D hD
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hD
    exact hd i D hi
  · exact fun v hv i => ht i v (fun D hD => hv D (Set.mem_iUnion.mpr ⟨i,hD⟩))

theorem Many.imp {P Q : Args → Prop} (h : Many P) (hPQ : ∀ v, P v → Q v) : Many Q := by
  obtain ⟨ds,hc,hd,ht⟩ := h
  exact ⟨ds,hc,hd,fun v hv => hPQ _ (ht v hv)⟩

theorem Many.both {P Q : Args → Prop} (h : Many P) (g : Many Q) :
    Many (fun v => P v ∧ Q v) := by
  obtain ⟨ds,hc,hd,ht⟩ := h
  obtain ⟨es,gc,gd,gt⟩ := g
  refine ⟨ds ∪ es,hc.union gc,?_,fun v hv =>
    ⟨ht v (fun D hD => hv D (Or.inl hD)),gt v (fun D hD => hv D (Or.inr hD))⟩⟩
  rintro D (hD|hD)
  · exact hd D hD
  · exact gd D hD

theorem manyTrue : Many (fun _ => True) :=
  ⟨∅,Set.countable_empty,by simp,fun _ _ => trivial⟩

theorem manyDense {D : Set Args} (h : DenseTest D) : Many (fun v => v ∈ D) :=
  ⟨{D},Set.countable_singleton _,by simpa using h,fun _ hv => hv D rfl⟩

theorem manyOn {α : Type} {S : Set α} (hc : S.Countable)
    {p : α → Args → Prop} (hp : ∀ f ∈ S, Many (p f)) :
    Many (fun v => ∀ f ∈ S, p f v) := by
  let := hc.to_subtype
  exact (manyAll (P := fun f : S => p f.val) (fun f => hp f f.property)).imp
    (fun _ hv f hf => hv ⟨f,hf⟩)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

theorem cutFn {m n : ℕ} {u v : Fin m → Tape} :
    cut n (List.ofFn u) = cut n (List.ofFn v) ↔ ∀ i, seg n (u i) = seg n (v i) := by
  simp only [cut,List.map_ofFn]
  exact ⟨fun h i => congrFun (List.ofFn_injective h) i,
    fun h => congrArg List.ofFn (funext h)⟩

theorem asFn {m : ℕ} (v : Args) (h : v.length = m) :
    ∃ f : Fin m → Tape, v = List.ofFn f := by
  subst m
  exact ⟨_,(List.ofFn_get v).symm⟩

def Secure {A : Type} {m : ℕ} (D : Set Args) (j : Fin m → A)
    (k : ℕ) (f : A → Tape) : Prop :=
  ∀ u : Fin m → Tape, (∀ i, seg k (u i) = seg k (f (j i))) → List.ofFn u ∈ D

theorem forceOne {A : Type} {m : ℕ} {D : Set Args} (hd : DenseTest D)
    {j : Fin m → A} (hj : Function.Injective j) (k : ℕ) (f : A → Tape) :
    ∃ l g, k ≤ l ∧ (∀ a, seg k (g a) = seg k (f a)) ∧ Secure D j l g := by
  obtain ⟨w,t,hw,ht⟩ := hd (List.ofFn (f ∘ j)) k
  obtain ⟨u,rfl⟩ := asFn (m := m) w (by simpa using cutLength hw)
  let g := Function.extend j u f
  have hg (i : Fin m) : g (j i) = u i := hj.extend_apply _ _ _
  refine ⟨max k t,g,le_max_left _ _,?_,?_⟩
  · intro a
    by_cases ha : ∃ i, j i = a
    · obtain ⟨i,rfl⟩ := ha
      rw [hg]
      exact cutFn.mp hw i
    · rw [show g a = f a from Function.extend_apply' _ _ _ ha]
  · intro v hv
    apply ht
    apply cutFn.mpr
    intro i
    rw [← hg]
    exact segMono (le_max_right _ _) (hv i)

theorem forceFinite {A : Type} {m : ℕ} {D : Set Args} (hd : DenseTest D)
    {J : Set (Fin m → A)} (hJ : J.Finite) (k : ℕ) (f : A → Tape) :
    ∃ l g, k ≤ l ∧ (∀ a, seg k (g a) = seg k (f a)) ∧
      ∀ j ∈ J, Function.Injective j → Secure D j l g := by
  classical
  induction J,hJ using Set.Finite.induction_on generalizing k f with
  | empty => exact ⟨k,f,le_rfl,fun _ => rfl,by simp⟩
  | @insert j J _ _ ih =>
    obtain ⟨l,g,hkl,hg,hh⟩ := ih k f
    by_cases hj : Function.Injective j
    · obtain ⟨r,u,hlr,hu,hs⟩ := forceOne hd hj l g
      refine ⟨r,u,hkl.trans hlr,fun a => (segMono hkl (hu a)).trans (hg a),?_⟩
      rintro i (rfl | hi) hinj
      · exact hs
      · exact fun v hv => hh i hi hinj v (fun b => (segMono hlr (hv b)).trans (hu _))
    · refine ⟨l,g,hkl,hg,?_⟩
      rintro i (rfl | hi) hinj
      · exact (hj hinj).elim
      · exact hh i hi hinj

abbrev Node (n : ℕ) := Fin n → Bool

def stem (n : ℕ) (x : Tape) : Node n := fun i => x i.val
def parent {n : ℕ} (a : Node (n+1)) : Node n := fun i => a i.castSucc

theorem stemEq {n : ℕ} {x y : Tape} :
    stem n x = stem n y ↔ seg n x = seg n y :=
  ⟨fun h => congrArg List.ofFn h, fun h => List.ofFn_injective h⟩

structure Level (n : ℕ) where
  k : ℕ
  f : Node n → Tape
  big : n ≤ k
  sep : Function.Injective (fun a => seg k (f a))

def Below {n : ℕ} (L : Level n) (M : Level (n+1)) : Prop :=
  L.k ≤ M.k ∧ ∀ a, seg L.k (M.f a) = seg L.k (L.f (parent a))

theorem grow {n : ℕ} (L : Level n) (m : ℕ) {D : Set Args} (hd : DenseTest D) :
    ∃ M : Level (n+1), Below L M ∧
      ∀ j : Fin m → Node (n+1), Function.Injective j → Secure D j M.k M.f := by
  let f := fun (a : Node (n+1)) (i : ℕ) =>
    if i = L.k then a (Fin.last n) else L.f (parent a) i
  have old (a) : seg L.k (f a) = seg L.k (L.f (parent a)) :=
    segEq.mpr fun i hi => if_neg hi.ne
  have sep : Function.Injective (fun a => seg (L.k+1) (f a)) := by
    intro a b hab
    have ep : parent a = parent b :=
      L.sep ((old a).symm.trans ((segMono (Nat.le_succ _) hab).trans (old b)))
    have last := segEq.mp hab L.k (Nat.lt_succ_self _)
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun ep j) i
    simpa [f] using last
  obtain ⟨k,g,hk,hg,hs⟩ := forceFinite hd
    (Set.finite_univ : (Set.univ : Set (Fin m → Node (n+1))).Finite) (L.k+1) f
  have sg : Function.Injective (fun a => seg k (g a)) :=
    fun a b h => sep ((hg a).symm.trans ((segMono hk h).trans (hg b)))
  exact ⟨⟨k,g,(Nat.succ_le_succ L.big).trans hk,sg⟩,
    ⟨(Nat.le_succ _).trans hk,fun a => (segMono (Nat.le_succ _) (hg a)).trans (old a)⟩,
    fun j => hs j (Set.mem_univ j)⟩

def first : Level 0 :=
  ⟨0,fun _ => blank false,le_rfl,fun _ _ _ => Subsingleton.elim _ _⟩

def approx (L : ∀ n, Level n) (n : ℕ) (x : Tape) := (L n).f (stem n x)
def limitMap (L : ∀ n, Level n) (x : Tape) : Tape := fun i => approx L (i+1) x i

theorem follows {L : ∀ n, Level n} (hb : ∀ n, Below (L n) (L (n+1)))
    (n : ℕ) (x : Tape) :
    seg (L n).k (limitMap L x) = seg (L n).k (approx L n x) := by
  have hm : Monotone (fun j => (L j).k) := monotone_nat_of_le_succ fun j => (hb j).1
  have h : ∀ a b, a ≤ b → seg (L a).k (approx L b x) = seg (L a).k (approx L a x) := by
    intro a b hab
    induction b,hab using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact (segMono (hm hj) ((hb j).2 (stem (j+1) x))).trans ih
  apply segEq.mpr
  intro i hi
  rcases le_total n (i+1) with hle|hle
  · exact segEq.mp (h _ _ hle) i hi
  · exact (segEq.mp (h _ _ hle) i (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (L (i+1)).big)).symm

structure Embeds (e : Tape → Tape) : Prop where
  forward : ∀ k x y, seg k x = seg k y → seg k (e x) = seg k (e y)
  inverse : ∀ k, ∃ l, ∀ x y, seg l (e x) = seg l (e y) → seg k x = seg k y

theorem Embeds.inj {e : Tape → Tape} (he : Embeds e) : Function.Injective e := by
  intro x y h
  funext i
  obtain ⟨l,hl⟩ := he.inverse (i+1)
  exact segEq.mp (hl x y (congrArg _ h)) i (Nat.lt_succ_self _)

theorem isEmbedding {L : ∀ n, Level n} (hb : ∀ n, Below (L n) (L (n+1))) :
    Embeds (limitMap L) := by
  constructor
  · intro k x y h
    apply segMono (L k).big
    rw [follows hb k x,follows hb k y,approx,approx,stemEq.mpr h]
  · intro k
    refine ⟨(L k).k,fun x y h => ?_⟩
    rw [follows hb k x,follows hb k y] at h
    exact stemEq.mp ((L k).sep h)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

theorem eventuallySeparate {m : ℕ} {v : Fin m → Tape} (hv : Function.Injective v) :
    ∃ k, ∀ l, k ≤ l → Function.Injective (stem l ∘ v) := by
  classical
  let sep := fun (ij : Fin m × Fin m) (k : ℕ) =>
    seg k (v ij.1) = seg k (v ij.2) → ij.1 = ij.2
  have h : ∀ ij ∈ Set.univ, ∃ k, sep ij k := by
    intro ij _
    by_contra! hn
    apply hn 0
    intro _
    apply hv
    funext i
    by_contra he
    exact hn (i+1) (fun hseg => (he (segEq.mp hseg i (Nat.lt_succ_self _))).elim)
  obtain ⟨k,hk⟩ := bound (P := sep) Set.finite_univ
    (fun _ _ _ hle hs he => hs (segMono hle he)) h
  exact ⟨k,fun l hl i j he => hk (i,j) (Set.mem_univ _)
    (segMono hl (stemEq.mp he))⟩

def req (n : ℕ) := n.unpair.1.unpair.1
def arity (n : ℕ) := n.unpair.1.unpair.2

theorem schedule (a m k : ℕ) : ∃ n, k ≤ n+1 ∧ req n = a ∧ arity n = m := by
  exact ⟨Nat.pair (Nat.pair a m) k,(Nat.right_le_pair _ _).trans (Nat.le_succ _),
    by simp [req],by simp [arity]⟩

/-- Simultaneous perfect-set fusion for countably many requirements
in every finite arity, with explicit continuity in both directions. -/
theorem perfect {P : Args → Prop} (h : Many P) :
    ∃ e, Embeds e ∧ ∀ v : Args, v.Nodup → P (v.map e) := by
  obtain ⟨ds,hc,hd,hp⟩ := h
  obtain ⟨D,he⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have hD (i) : DenseTest (D i) := by
    have hi : D i ∈ insert Set.univ ds := he.symm ▸ (Set.mem_range_self i : D i ∈ Set.range D)
    rcases hi with hi|hi
    · rw [hi]
      exact fun v k => ⟨v,k,rfl,fun _ _ => Set.mem_univ _⟩
    · exact hd _ hi
  choose step hs ht using
    fun (n : ℕ) (L : Level n) => grow L (arity n) (hD (req n))
  let L : ∀ n, Level n := Nat.rec first step
  have hb (n) : Below (L n) (L (n+1)) := hs n (L n)
  refine ⟨limitMap L,isEmbedding hb,?_⟩
  intro v hv
  apply hp
  intro d hd'
  have hr : d ∈ Set.range D := he ▸ Set.mem_insert_of_mem Set.univ hd'
  obtain ⟨a,rfl⟩ := hr
  obtain ⟨u,hu⟩ := asFn (m := v.length) v rfl
  have hin : Function.Injective u := List.nodup_ofFn.mp (hu ▸ hv)
  obtain ⟨k,hk⟩ := eventuallySeparate hin
  obtain ⟨n,hn,hna,hnm⟩ := schedule a v.length k
  have hall : ∀ j : Fin (arity n) → Node (n+1), Function.Injective j →
      Secure (D (req n)) j (L (n+1)).k (L (n+1)).f := ht n (L n)
  rw [hna,hnm] at hall
  have good := hall _ (hk _ hn) (limitMap L ∘ u) (fun i => follows hb (n+1) (u i))
  rw [hu,List.map_ofFn]
  exact good

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped Classical

theorem Same.mono {i k : ℕ} {x y} (h : Same k x y) (he : i ≤ k) : Same i x y :=
  ⟨h.1,segMono he h.2⟩

theorem countableDense : ∃ D, densePaths D := by
  let f : (Path × ℕ) → ℕ × List Bool := fun z => (z.1.1,seg z.2 z.1.2)
  -- Include the length explicitly to recover the prefix in the fiber.
  have h (z : Set.range f) : ∃ x : Path, x.1 = z.val.1 ∧ seg z.val.2.length x.2 = z.val.2 := by
    obtain ⟨⟨x,k⟩,e⟩ := z.property
    rw [← e]
    exact ⟨x,rfl,by simp [f,seg]⟩
  choose d hd using h
  refine ⟨Set.range d,Set.countable_range _,fun x k => ?_⟩
  let z : Set.range f := ⟨f (x,k),_,rfl⟩
  have e : z.val.2.length = k := by simp [z,f,seg]
  have h' := (hd z).2
  rw [e] at h'
  exact ⟨d z,Set.mem_range_self _,(hd z).1,h'⟩

variable {A : Type} [LinearOrder A] {E : System A} {l : ℕ} {g : ℕ → A}

theorem measurableTerms (h : Sound E) (l : ℕ) (g : ℕ → A) (e : ℕ) :
    Meas (E.tests l g e) := by
  have letters (n : ℕ) :
      Meas (fun x v => E.output l e n x v = g (E.raw x n)) := by
    have eq : (fun x v => E.output l e n x v = g (E.raw x n)) =
        (fun x v => ∃ i, E.raw x n = i ∧ E.output l e n x v = g i) := by
      funext x v
      simp
    rw [eq]
    exact .some fun i => .conj (.basic (h.rawDigit n i)) (.basic (h.outputDigit l e n (g i)))
  exact .conj (.basic (h.inRange l e)) (.all letters)

theorem hit_iff (h : Sound E) {x : Path} {S : Set Path} :
    hit (E.tests l g) x S ↔
      ∃ w ∈ E.hull (insert x S), E.interval l g x w := by
  constructor
  · rintro ⟨e,v,hv,hw⟩
    exact ⟨_,⟨e,x :: v,inCons.mpr ⟨Set.mem_insert _ _,fun z hz =>
      Set.mem_insert_of_mem _ (hv z hz)⟩,rfl⟩,hw⟩
  · rintro ⟨w,hw,hx⟩
    obtain ⟨e,v,hv,rfl⟩ := h.rearrange x S w hw
    exact ⟨e,v,hv,hx⟩

theorem smaller {R : Matches} {D : Set Path} {x : Path} {F : Finset Path}
    (h : hit R x (D ∪ ↑F)) : ∃ H ⊆ F, minimal R D x H := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases min : minimal R D x F
    · exact ⟨F,Finset.Subset.refl _,min⟩
    have ex : ∃ H : Finset Path, H ⊂ F ∧ hit R x (D ∪ ↑H) := by
      by_contra! hn
      exact min ⟨h,hn⟩
    obtain ⟨H,hf,he⟩ := ex
    obtain ⟨G,hg,m⟩ := ih H hf he
    exact ⟨G,hg.trans hf.1,m⟩

theorem min_eq {R : Matches} {D : Set Path} {x : Path} {F H : Finset Path}
    (h : minimal R D x F) (j : minimal R D x H) (sub : F ⊆ H) : F = H := by
  by_contra ne
  exact j.2 F (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) h.1

theorem minimal_omits (h : Sound E) {D : Set Path} {x : Path} {F : Finset Path}
    (m : minimal (E.tests l g) D x F) {z} (hz : z ∈ F) : z ∉ insert x D := by
  intro he
  apply m.2 _ (Finset.erase_ssubset hz)
  obtain ⟨w,⟨e,v,hv,rfl⟩,hw⟩ := (hit_iff h).mp m.1
  refine (hit_iff h).mpr ⟨_,⟨e,v,?_,rfl⟩,hw⟩
  intro y hy
  rcases hv y hy with hy|hy|hy
  · exact Or.inl hy
  · exact Or.inr (Or.inl hy)
  · by_cases eq : y = z
    · subst y
      exact he.imp_right Or.inl
    · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨eq,hy⟩))

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped Classical

variable {A : Type} [LinearOrder A] {E : System A} {l : ℕ} {g : ℕ → A} {D : Set Path}
  {x : Path}

def attains (E : System A) (l : ℕ) (g : ℕ → A) (D : Set Path) (x : Path)
    (F : Finset Path) (w : A) :=
  w ∈ E.hull (insert x (D ∪ ↑F)) ∧ E.interval l g x w

/-- In the notation of the question about inputs to a Skolem term,
a generator used only in the middle can be moved into the dense set.
This is the key support argument of Zhao, Proposition 5.2. -/
theorem between (h : Sound E) (d : densePaths D)
    {F H G : Finset Path} (m : minimal (E.tests l g) D x H)
    {a b c} (ha : attains E l g D x F a) (hb : attains E l g D x H b)
    (hc : attains E l g D x G c) (ab : a ≤ b) (bc : b ≤ c) :
    H ⊆ F ∪ G := by
  obtain ⟨⟨i,u,hu,rfl⟩,ha⟩ := ha
  obtain ⟨⟨j,v,hv,rfl⟩,_⟩ := hb
  obtain ⟨⟨k,w,hw,rfl⟩,hc⟩ := hc
  intro z hz
  by_contra miss
  have no := minimal_omits h m hz
  obtain ⟨r,hr⟩ := h.compare i j u v
  obtain ⟨s,hs⟩ := h.compare j k v w
  obtain ⟨t,ht,close⟩ := d.2 z (max r s)
  let f : Path → Path := fun y => if y = z then t else y
  have near (y : Path) : Same (max r s) (f y) y := by
    by_cases eq : y = z
    · subst y
      simpa [f] using close
    · rw [show f y = y from if_neg eq]
      exact ⟨rfl,rfl⟩
  have same {L : Finset Path} {p : List Path} (hp : inSet p (insert x (D ∪ ↑L)))
      (hn : z ∉ L) : p.map f = p := by
    refine (List.map_congr_left ?_).trans (List.map_id p)
    intro y hy
    apply if_neg
    rintro rfl
    rcases hp _ hy with hy|hy|hy
    · exact no (Or.inl hy)
    · exact no (Or.inr hy)
    · exact hn hy
  have lo := hr f (fun y => (near y).mono (le_max_left _ _)) ab
  have hi := hs f (fun y => (near y).mono (le_max_right _ _)) bc
  rw [same hu (fun he => miss (Finset.mem_union_left _ he))] at lo
  rw [same hw (fun he => miss (Finset.mem_union_right _ he))] at hi
  apply m.2 _ (Finset.erase_ssubset hz)
  refine (hit_iff h).mpr ⟨_,⟨j,v.map f,?_,rfl⟩,h.convex _ _ _ _ _ _ lo hi ha hc⟩
  apply inMap.mpr
  intro y hy
  by_cases e : y = z
  · rw [show f y = t from if_pos e]
    exact Or.inr (Or.inl ht)
  · rw [show f y = y from if_neg e]
    rcases hv _ hy with hy|hy|hy
    · exact Or.inl hy
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨e,hy⟩))

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped Classical

variable {A : Type} [LinearOrder A] {E : System A} {D : Set Path}

theorem finiteSupports (h : Sound E) (d : densePaths D) (l : ℕ) (g : ℕ → A) (x : Path) :
    (supports (E.tests l g) D x).Finite := by
  let T := {F | minimal (E.tests l g) D x F}
  have small : T.Finite := by
    rcases T.eq_empty_or_nonempty with eq|⟨U,mem⟩
    · rw [eq]
      exact Set.finite_empty
    let u : T := ⟨U,mem⟩
    have ex (F : T) : ∃ w, attains E l g D x F.val w :=
      (hit_iff h).mp F.property.1
    choose y hy using ex
    have merge (F G : T) (eq : F.val ∩ U = G.val ∩ U)
        (incl : F.val ⊆ U ∪ G.val) : F = G := by
      apply Subtype.ext
      apply min_eq F.property G.property
      intro z hz
      rcases Finset.mem_union.mp (incl hz) with h'|h'
      · have hz' : z ∈ F.val ∩ U := Finset.mem_inter.mpr ⟨hz,h'⟩
        rw [eq] at hz'
        exact (Finset.mem_inter.mp hz').1
      · exact h'
    have inj (F G : T) (eq : F.val ∩ U = G.val ∩ U)
        (side : y u ≤ y F ↔ y u ≤ y G) (fg : y F ≤ y G) : F = G := by
      by_cases hF : y u ≤ y F
      · exact merge F G eq (between h d F.property (hy u) (hy F) (hy G) hF fg)
      · have sub := between h d G.property (hy F) (hy G) (hy u) fg
          (le_of_not_ge (fun he => hF (side.mpr he)))
        rw [Finset.union_comm] at sub
        exact (merge G F eq.symm sub).symm
    let key : T → Bool × (↑U.powerset : Type) :=
      fun F => (decide (y u ≤ y F),⟨F.val ∩ U,Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
    apply Set.finite_coe_iff.mp
    apply Finite.of_injective key
    intro F G he
    have eq : F.val ∩ U = G.val ∩ U := congrArg (fun p => p.2.val) he
    have side : y u ≤ y F ↔ y u ≤ y G := by
      simpa [key] using congrArg Prod.fst he
    rcases le_total (y F) (y G) with lt|lt
    · exact inj F G eq side lt
    · exact (inj G F eq.symm side.symm lt).symm
  apply (small.biUnion (t := fun F => (F : Set Path)) fun i _ => i.finite_toSet).subset
  rintro z ⟨F,hF,hz⟩
  exact Set.mem_iUnion₂.mpr ⟨F,hF,hz⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A P : Type} [LinearOrder A] [Preorder P] {t : Test}

def Everywhere (E : System A) (t : Test) :=
  ∀ j v, Eligible j v → splitAt E t j v

end OMA.S_mo_506403

namespace OMA.S_mo_506403

theorem hole (x : Tape) (k : ℕ) (v : List Path) :
    ∃ y m, k ≤ m ∧ seg k y = seg k x ∧ ∀ z ∈ v, seg m z.2 ≠ seg m y := by
  induction v with
  | nil => exact ⟨x,k,le_rfl,rfl,by simp⟩
  | cons z v ih =>
    obtain ⟨y,m,le,eq,ne⟩ := ih
    let t : Tape := fun i => if i = m then !(z.2 m) else y i
    have same : seg m t = seg m y := segEq.mpr fun _ hi => if_neg hi.ne
    refine ⟨t,m+1,le.trans (Nat.le_succ _),(segMono le same).trans eq,?_⟩
    intro w hw e
    rcases List.mem_cons.mp hw with rfl|hw
    · have bad := segEq.mp e m (Nat.lt_succ_self _)
      simp [t] at bad
    · exact ne w hw ((segMono (Nat.le_succ m) e).trans same)

theorem resolution (v : List Path) :
    ∃ m, (∀ z ∈ v, z.1 ≤ m) ∧ ∀ z ∈ v, ∀ w ∈ v, Same m z w → z = w := by
  let P := fun p : Path × Path => fun k => p.1.1 ≤ k ∧ (Same k p.1 p.2 → p.1 = p.2)
  have ex (x y : Path) : ∃ k, P (x,y) k := by
    by_cases e : x = y
    · exact ⟨x.1,le_rfl,fun _ => e⟩
    by_contra! hn
    have all (i) : Same (max x.1 i) x y := by
      by_contra h
      exact hn _ ⟨le_max_left _ i,fun he => (h he).elim⟩
    exact e (Prod.ext (all 0).1 (funext fun i =>
      segEq.mp (all (i+1)).2 i ((Nat.lt_succ_self i).trans_le (le_max_right _ _))))
  obtain ⟨m,h⟩ := bound (P := P) (v.finite_toSet.prod v.finite_toSet)
    (fun _ _ _ le ok => ⟨ok.1.trans le,fun he => ok.2 (he.mono le)⟩)
    (fun p _ => ex p.1 p.2)
  exact ⟨m,fun z hz => (h (z,z) ⟨hz,hz⟩).1,fun z hz w hw => (h (z,w) ⟨hz,hw⟩).2⟩

variable {A : Type} [LinearOrder A] {E : System A} {l : ℕ} {g : ℕ → A}

theorem inconsistent (hg : respects E.L E.base l g)
    {e n v x} (fail : failure E laws l e v n x)
    (all : ∀ i, E.tests l g e (row l (x i)) v) : False := by
  obtain ⟨add,unit,no⟩ := fail
  dsimp only at add unit
  have word (i) : E.output l e n (row l (x i)) v = g (E.raw (row l (x i)) n) :=
    (all i).2 n
  apply no
  constructor
  · change modAdd _ _ (E.output ..) (E.output ..) = E.output ..
    rw [word,word,word,add,hg.2]
  · change modAdd _ _ (E.output ..) E.L.one = E.output ..
    rw [word,word,unit,hg.2,hg.1]

theorem sparseTerm (jobs : Everywhere E laws) (hg : respects E.L E.base l g)
    (e : ℕ) (v : List Path) (x : Tape) (k : ℕ) :
    ∃ y n, seg k y = seg k x ∧ ∀ z, seg n z = seg n y → ¬E.tests l g e (row l z) v := by
  obtain ⟨w,m,le,eq,ne⟩ := hole x k v
  obtain ⟨r,hr,rr⟩ := resolution v
  let j : Job := (l,seg m w,v.length,r,e)
  have eligible : Eligible j v := by
    refine ⟨rfl,fun z hz => Or.inr ?_,hr,rr⟩
    simpa [j,Cylinder,seg] using ne z hz
  obtain ⟨u,b,n,hu,fail⟩ := jobs j v eligible
  have inside (i) : seg k (u i) = seg k x := by
    have hv : seg m (u i) = seg m w := by simpa [Cylinder,j,seg] using hu i
    exact (segMono le hv).trans eq
  by_contra! h
  have find (i) : ∃ z, seg b z = seg b (u i) ∧ E.tests l g e (row l z) v :=
    h (u i) b (inside i)
  choose a ha hit using find
  exact inconsistent hg (fail a ha) hit

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped Classical

variable {A : Type} [LinearOrder A] {E : System A} {D : Set Path} {l : ℕ} {g : ℕ → A}

/-- With the tail fixed, even the full union of its supports adds
only finitely many parameters to the dense set. -/
theorem avoidSection (h : Sound E) (d : densePaths D) (jobs : Everywhere E laws)
    (hg : respects E.L E.base l g) (v : Args) :
    avoided (fun x => covered (E.tests l g) D l (x :: v)) := by
  let R := E.tests l g
  let S := D ∪ ⋃ y ∈ ({z | z ∈ v} : Set Tape), supports R D (row l y)
  have cnt : S.Countable := d.1.union (v.finite_toSet.biUnion
    (fun y _ => finiteSupports h d l g (row l y))).countable
  let I := {u : List Path | inSet u S}
  let := (listsCountable cnt).to_subtype
  let openSet : ℕ × I → Set Tape := fun p => {x | ¬ R p.1 (row l x) p.2.val}
  refine ⟨Set.range openSet,Set.countable_range _,?_,?_⟩
  · rintro _ ⟨⟨e,u⟩,rfl⟩ x k
    exact sparseTerm jobs hg e u.val x k
  · rintro x good ⟨F,hF,sub⟩
    obtain ⟨e,u,hu,hit⟩ := hF.1
    have included : inSet u S := by
      intro z hz
      rcases hu z hz with hd|hf
      · exact Or.inl hd
      · obtain ⟨y,hy,hs⟩ := sub z hf
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨y,hy,hs⟩)
    exact good _ (Set.mem_range_self (f := openSet) (e,⟨u,included⟩)) hit

theorem avoidAll (cat : AnalyticFubini) (h : Sound E) (d : densePaths D)
    (jobs : Everywhere E laws) (hg : respects E.L E.base l g) :
    ∃ f : Tape → Tape, Function.Injective f ∧
      ∀ v : Args, v.Nodup → ¬covered (E.tests l g) D l (v.map f) := by
  obtain ⟨f,he,hf⟩ := perfect (cat _ _ _ (measurableTerms h l g) d.1
    (avoidSection h d jobs hg))
  exact ⟨f,he.inj,hf⟩

def privatePart (B : Tape → Set Path) (i : Tape) :=
  {z ∈ B i | ∀ j, j ≠ i → z ∉ B j}

theorem contact {R : Matches} {f : Tape → Tape}
    (hf : ∀ v : Args, v.Nodup → ¬covered R D l (v.map f))
    (i : Tape) {F} (m : minimal R D (row l (f i)) F) :
    ∃ z ∈ F, z ∈ privatePart (fun j => supports R D (row l (f j))) i := by
  by_contra! miss
  have ex (z : F) : ∃ j, j ≠ i ∧ z.val ∈ supports R D (row l (f j)) := by
    by_contra! no
    exact miss z.val z.property ⟨⟨F,m,z.property⟩,no⟩
  choose u ne hs using ex
  let V := Finset.univ.image u
  have ni : i ∉ V.toList := by
    intro hi
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hi)
    exact ne z eq
  apply hf (i :: V.toList) (List.nodup_cons.mpr ⟨ni,V.nodup_toList⟩)
  rw [List.map_cons]
  refine ⟨F,m,?_⟩
  intro z hz
  let a : F := ⟨z,hz⟩
  have hm : u a ∈ V.toList := Finset.mem_toList.mpr (Finset.mem_image.mpr
    ⟨a,Finset.mem_univ _,rfl⟩)
  exact ⟨f (u a),List.mem_map_of_mem hm,hs a⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped Classical

variable {A : Type} [LinearOrder A] {E : System A} {D J : Set Path} {l : ℕ} {g : ℕ → A}

theorem trim (h : Sound E) {x : Path} (_hx : x ∈ J)
    {w} (hw : w ∈ E.hull J) (hit : E.interval l g x w) :
    ∃ F : Finset Path, (↑F : Set Path) ⊆ J ∧ minimal (E.tests l g) D x F := by
  obtain ⟨e,v,hv,rfl⟩ := hw
  have ok : OMA.S_mo_506403.hit (E.tests l g) x (D ∪ ↑v.toFinset) := by
    apply (hit_iff h).mpr
    refine ⟨_,⟨e,v,fun z hz => Or.inr (Or.inr (List.mem_toFinset.mpr hz)),rfl⟩,hit⟩
  obtain ⟨F,sub,m⟩ := smaller ok
  exact ⟨F,fun z hz => hv z (List.mem_toFinset.mp (sub hz)),m⟩

def works (E : System A) (l : ℕ) (g : ℕ → A) (x : Path) (H : Set Path) :=
  x.1 = l ∧ x ∉ H ∧ H.Finite ∧
    (respects E.L E.base l g → ∀ J, x ∈ J → (∀ z ∈ J, z ∉ H) →
      ∀ w ∈ E.hull J, ¬E.interval l g x w)

theorem options (cat : AnalyticFubini) (h : Sound E) (jobs : Everywhere E laws)
    (l : ℕ) (g : ℕ → A) :
    ∃ (x : Tape → Path) (H : Tape → Set Path), Function.Injective x ∧
      (∀ i j z, z ∈ H i → z ∈ H j → i = j) ∧ ∀ i, works E l g (x i) (H i) := by
  by_cases hg : respects E.L E.base l g
  · obtain ⟨D,d⟩ := countableDense
    obtain ⟨f,inj,good⟩ := avoidAll cat h d jobs hg
    let B := fun i => supports (E.tests l g) D (row l (f i))
    refine ⟨fun i => row l (f i),privatePart B,fun i j eq =>
      inj (congrArg Prod.snd eq),?_,?_⟩
    · intro i j z hi hj
      by_contra ne
      exact hj.2 i ne hi.1
    · intro i
      refine ⟨rfl,?_,(finiteSupports h d l g _).subset (fun _ hz => hz.1),?_⟩
      · rintro ⟨⟨F,m,hF⟩,_⟩
        exact minimal_omits h m hF (Set.mem_insert _ _)
      · intro _ J hx dis w hw match'
        obtain ⟨F,sub,m⟩ := trim (D := D) h hx hw match'
        obtain ⟨z,hz,own⟩ := contact good i m
        exact dis z (sub hz) own
  · exact ⟨row l,fun _ => ∅,fun _ _ eq => congrArg Prod.snd eq,
      fun _ _ _ hz => hz.elim,fun _ => ⟨rfl,by simp,Set.finite_empty,fun hu => (hg hu).elim⟩⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open Cardinal

section
variable {K : Type} [LinearOrder K] [WellFoundedLT K]

theorem buildSeq {Y : Type} (P : ∀ i : K, (Set.Iio i → Y) → Y → Prop)
    (step : ∀ i g, ∃ y, P i g y) :
    ∃ f : K → Y, ∀ i, P i (fun j => f j.val) (f i) := by
  classical
  let s : ∀ i : K, (∀ j : K, j < i → Y) → Y :=
    fun i g => Classical.choose (step i (fun j => g j.val j.property))
  let f : K → Y := wellFounded_lt.fix (C := fun _ => Y) s
  refine ⟨f,fun i => ?_⟩
  have hi : f i = s i (fun j _ => f j) := wellFounded_lt.fix_eq (C := fun _ => Y) s i
  rw [hi]
  exact Classical.choose_spec (step i (fun j => f j.val))

private theorem skipSmall {Y : Type} {D : Set Y} (h : #D < #Y) : ∃ x : Y, x ∉ D := by
  by_contra! he
  have hd : D = Set.univ := Set.eq_univ_of_forall he
  rw [hd,mk_univ] at h
  exact (lt_irrefl _) h


end

theorem card_tape : #Tape = 𝔠 := by
  rw [mk_arrow,mk_bool,mk_nat,lift_id,lift_id]
  rfl

abbrev Index := Cardinal.continuum.{0}.ord.ToType

theorem earlier (i : Index) : #(Set.Iio i) < 𝔠 := by
  have lt := Cardinal.lt_ord.mp (Ordinal.typein_lt_self i)
  rw [Ordinal.card_typein] at lt
  exact lt

abbrev Mark := Path × {S : Set Path // S.Finite}
def points (m : Mark) := insert m.1 m.2.val

theorem previousSmall (i : Index) (g : Set.Iio i → Mark) : #(⋃ j, points (g j)) < 𝔠 := by
  have small (j) : #(points (g j)) ≤ ℵ₀ :=
    mk_le_aleph0_iff.mpr (((g j).2.property.insert _).countable.to_subtype)
  exact (mk_iUnion_le _).trans_lt (mul_lt_of_lt aleph0_lt_continuum.le
    (earlier i) ((ciSup_le' small).trans_lt aleph0_lt_continuum))

variable {A : Type} [LinearOrder A] {E : System A}

theorem newPoint (cat : AnalyticFubini) (h : Sound E) (jobs : Everywhere E laws)
    (l : ℕ) (g : ℕ → A) (F : Set Path) (small : #F < 𝔠) :
    ∃ m : Mark, works E l g m.1 m.2.val ∧ ∀ z ∈ points m, z ∉ F := by
  obtain ⟨x,H,hx,apart,all⟩ := options cat h jobs l g
  let bad := {i | ∃ z ∈ H i, z ∈ F}
  have ne (i : bad) : ∃ z : F, z.val ∈ H i.val := by
    obtain ⟨z,hz,mem⟩ := i.property
    exact ⟨⟨z,mem⟩,hz⟩
  choose key hk using ne
  have inj : Function.Injective key := by
    intro i j he
    apply Subtype.ext
    have p := hk i
    rw [he] at p
    exact apart _ _ _ p (hk j)
  have sm : #↥(x ⁻¹' F ∪ bad) < #Tape := by
    rw [card_tape]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_lt_continuum.le
      ((mk_preimage_of_injective x F hx).trans_lt small)
      ((mk_le_of_injective inj).trans_lt small))
  obtain ⟨i,hi⟩ := skipSmall sm
  refine ⟨(x i,⟨H i,(all i).2.2.1⟩),all i,?_⟩
  rintro z (rfl|hz) mem
  · exact hi (Or.inl mem)
  · exact hi (Or.inr ⟨_,hz,mem⟩)

abbrev Label (A : Type) := ℕ × (ℕ → A) × Tape

theorem labels (h : Sound E) : ∃ s : Index → Label A, Function.Surjective s := by
  have ha : #(ℕ → A) ≤ 𝔠 := by
    rw [mk_arrow,mk_nat,lift_id,lift_id]
    exact (power_le_power_right h.size).trans continuum_power_aleph0.le
  have hl : #(Label A) ≤ #Index := by
    rw [mk_ord_toType,mk_prod,mk_prod,mk_nat,card_tape,lift_id,lift_id,lift_id,lift_id]
    exact mul_le_of_le aleph0_lt_continuum.le aleph0_lt_continuum.le
      (mul_le_of_le aleph0_lt_continuum.le ha le_rfl)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hl
  let _ : Nonempty A := ⟨E.L.zero⟩
  exact ⟨Function.invFun e,fun z => ⟨e z,Function.leftInverse_invFun e.injective z⟩⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open Cardinal

variable {A : Type} [LinearOrder A] {E : System A}

def plenty (J : Set Path) :=
  ∃ y : Tape → Tape, Function.Injective y ∧ ∀ x, row 0 (y x) ∈ J

theorem thin (cat : AnalyticFubini) (h : Sound E) (jobs : Everywhere E laws) :
    ∃ J : Set Path, plenty J ∧ ∀ l g, respects E.L E.base l g →
      ∃ x ∈ J, x.1 = l ∧ ∀ w ∈ E.hull J, ¬E.interval l g x w := by
  obtain ⟨s,surj⟩ := labels h
  have step (i : Index) (prior : Set.Iio i → Mark) :=
    newPoint cat h jobs (s i).1 (s i).2.1 _ (previousSmall i prior)
  obtain ⟨f,hf⟩ := buildSeq (fun i (prior : Set.Iio i → Mark) m =>
    works E (s i).1 (s i).2.1 m.1 m.2.val ∧ ∀ z ∈ points m, z ∉ ⋃ j, points (prior j)) step
  let J := Set.range fun i => (f i).1
  have apart {j i : Index} (lt : j < i) {z : Path} (hi : z ∈ points (f i))
      (hj : z ∈ points (f j)) : False :=
    (hf i).2 z hi (Set.mem_iUnion.mpr ⟨⟨j,lt⟩,hj⟩)
  have self (i) : (f i).1 ∈ points (f i) := Set.mem_insert _ _
  have inj : Function.Injective (fun i => (f i).1) := by
    intro i j eq
    change (f i).1 = (f j).1 at eq
    rcases lt_trichotomy i j with lt|e|gt
    · exact (apart lt (self j) (eq ▸ self i)).elim
    · exact e
    · exact (apart gt (self i) (eq.symm ▸ self j)).elim
  have dis (i) : ∀ z ∈ J, z ∉ (f i).2.val := by
    rintro _ ⟨j,rfl⟩ hz
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact apart lt (self j) (Or.inr hz)
    · exact (hf i).1.2.1 hz
    · exact apart gt (Or.inr hz) (self j)
  refine ⟨J,?_,?_⟩
  · choose r hr using fun x => surj (0,fun _ => E.L.zero,x)
    have eq (x) : row 0 (f (r x)).1.2 = (f (r x)).1 := by
      have e := (hf (r x)).1.1
      rw [hr] at e
      exact Prod.ext e.symm rfl
    refine ⟨fun x => (f (r x)).1.2,?_,?_⟩
    · intro x y he
      have e : (f (r x)).1 = (f (r y)).1 := (eq x).symm.trans
        ((congrArg (row 0) he).trans (eq y))
      have q := congrArg s (inj e)
      rw [hr,hr] at q
      exact congrArg (fun p => p.2.2) q
    · intro x
      rw [eq]
      exact Set.mem_range_self _
  · intro l g hg
    obtain ⟨i,hi⟩ := surj (l,g,blank false)
    have ok := (hf i).1
    rw [hi] at ok
    exact ⟨_,Set.mem_range_self i,ok.1,ok.2.2.2 hg J (Set.mem_range_self i) (dis i)⟩

theorem noCut (cat : AnalyticFubini) (h : Sound E) (jobs : Everywhere E laws) :
    ∃ J : Set Path, plenty J ∧ noEmbedding E.L (E.hull J) := by
  obtain ⟨J,big,avoid⟩ := thin cat h jobs
  refine ⟨J,big,?_⟩
  intro K cut f hf
  obtain ⟨l,g,hg,all⟩ := pullback (h.models J).2.2 cut hf
  obtain ⟨x,hx,eq,miss⟩ := avoid l g hg
  obtain ⟨w,hw,hit⟩ := all (E.raw x) (eq ▸ h.project J x hx)
  exact miss w hw hit

end OMA.S_mo_506403

namespace OMA.S_mo_506403

/-- Category on the disjoint sum of the finite powers of Cantor space. -/
theorem meetMany {P : Args → Prop} (h : Many P) (v : Args) (k : ℕ) :
    ∃ u, cut k u = cut k v ∧ P u := by
  obtain ⟨sets,cnt,dense,ok⟩ := h
  obtain ⟨ds,enumerate⟩ := (cnt.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have hd (i) : DenseTest (ds i) := by
    have hi : ds i ∈ insert Set.univ sets :=
      enumerate.symm ▸ (Set.mem_range_self i : ds i ∈ Set.range ds)
    rcases hi with hi|hi
    · rw [hi]
      exact fun u n => ⟨u,n,rfl,fun _ _ => Set.mem_univ _⟩
    · exact dense _ hi
  let I := Fin v.length
  let State := ℕ × (I → Tape)
  have next (n : ℕ) (p : State) : ∃ q : State, p.1 < q.1 ∧
      (∀ i, seg p.1 (q.2 i) = seg p.1 (p.2 i)) ∧
      ∀ u, cut q.1 u = cut q.1 (List.ofFn q.2) → u ∈ ds n := by
    obtain ⟨w,l,eq,hw⟩ := hd n (List.ofFn p.2) p.1
    obtain ⟨f,rfl⟩ := asFn (m := v.length) w (by simpa [I] using cutLength eq)
    exact ⟨(max (p.1+1) l,f),Nat.lt_of_succ_le (le_max_left _ _),cutFn.mp eq,fun _ he =>
      hw _ (cutMono (le_max_right _ _) he)⟩
  choose step lt same inside using next
  let p : ℕ → State := Nat.rec (k,v.get) step
  have sm : StrictMono fun i => (p i).1 := strictMono_nat_of_lt_succ fun i => lt i (p i)
  have agree (i : I) (n m : ℕ) (le : n ≤ m) :
      seg (p n).1 ((p m).2 i) = seg (p n).1 ((p n).2 i) := by
    induction m,le using Nat.le_induction with
    | base => rfl
    | succ j le ih => exact (segMono (sm.monotone le) (same j (p j) i)).trans ih
  let f (i : I) : Tape := fun j => (p (j+1)).2 i j
  have limit (n) : cut (p n).1 (List.ofFn f) = cut (p n).1 (List.ofFn (p n).2) := by
    apply cutFn.mpr
    intro i
    apply segEq.mpr
    intro j hj
    rcases le_total n (j+1) with le|le
    · exact segEq.mp (agree i _ _ le) _ hj
    · exact (segEq.mp (agree i _ _ le) j
        ((Nat.lt_succ_self j).trans_le (sm.id_le _))).symm
  refine ⟨List.ofFn f,?_,ok _ ?_⟩
  · have eq : cut k (List.ofFn f) = cut k (List.ofFn v.get) := limit 0
    rwa [List.ofFn_get] at eq
  · intro D hD
    obtain ⟨n,rfl⟩ := show D ∈ Set.range ds from enumerate ▸ Set.mem_insert_of_mem _ hD
    exact inside n (p n) _ (limit (n+1))

def Often (P : Tape → Prop) := avoided fun x => ¬P x

theorem oftenMany {P : Tape → Prop} (h : Often P) :
    Many (fun v => ∀ x, v = [x] → P x) := by
  obtain ⟨D,c,d,ok⟩ := h
  have lift (S : Set Tape) (hs : S ∈ D) :
      DenseTest {v | ∀ x, v = [x] → x ∈ S} := by
    intro v k
    cases v with
    | nil =>
      refine ⟨[],0,rfl,?_⟩
      rintro _ eq x rfl
      simp [cut] at eq
    | cons a v =>
      obtain ⟨y,m,e,f⟩ := d S hs a k
      refine ⟨y::v,m,by simp [cut,e],?_⟩
      rintro _ eq x rfl
      exact f x (List.cons.inj eq).1
  exact (manyOn (p := fun S v => ∀ x, v = [x] → x ∈ S) c
    (fun S hs => manyDense (lift S hs))).imp
      fun v hv x eq => not_not.mp (ok x fun S hs => hv S hs x eq)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

def sectionGoal (D : Set Args) (v : Args) (x : Tape) (k : ℕ) :=
  ∃ y m, seg k y = seg k x ∧ ∀ z, seg m z = seg m y → z :: v ∈ D

theorem denseTail {D : Set Args} (hd : DenseTest D) (x : Tape) (k : ℕ) :
    DenseTest {v | sectionGoal D v x k} := by
  intro v r
  obtain ⟨w,m,e,h⟩ := hd (x :: v) (max k r)
  cases w with
  | nil => simp [cut] at e
  | cons y w =>
    obtain ⟨ey,ew⟩ := List.cons.inj e
    refine ⟨w,m,cutMono (le_max_right _ _) ew,fun u eu =>
      ⟨y,m,segMono (le_max_left _ _) ey,fun z ez => h _ ?_⟩⟩
    exact congrArg₂ List.cons ez eu

theorem denseSlices {D : Set Args} (hd : DenseTest D) :
    Many (fun v => ∀ x k, sectionGoal D v x k) := by
  obtain ⟨S,c,d⟩ := countableDense
  have h := manyOn (p := fun z : Path => fun v => ∀ k, sectionGoal D v z.2 k) c
    (fun z _ => manyAll (P := fun k v => sectionGoal D v z.2 k)
      fun k => manyDense (denseTail hd z.2 k))
  apply h.imp
  intro v hv x k
  obtain ⟨z,hz,e⟩ := d (row 0 x) k
  obtain ⟨y,m,a,b⟩ := hv z hz k
  exact ⟨y,m,a.trans e.2,b⟩

theorem manySlices {P : Args → Prop} (h : Many P) :
    Many (fun v => Often (fun x => P (x :: v))) := by
  obtain ⟨S,c,d,ok⟩ := h
  apply (manyOn (p := fun D v => ∀ x k, sectionGoal D v x k) c
    (fun D hD => denseSlices (d D hD))).imp
  intro v hv
  let f := fun D : Set Args => {x | x :: v ∈ D}
  refine ⟨f '' S,c.image f,?_,?_⟩
  · rintro _ ⟨D,hD,rfl⟩
    exact hv D hD
  · intro x hx
    exact not_not.mpr (ok _ fun D hD => hx _ ⟨D,hD,rfl⟩)

/-- A set with small vertical sections cannot contain the intersection
of a dense G-delta with a nonempty cylinder. -/
theorem noLargeBox {P : Args → Prop} (nil : ¬P [])
    (small : ∀ v, avoided fun x => P (x :: v)) (v : Args) (k : ℕ)
    (big : Many fun u => cut k u = cut k v → P u) : False := by
  cases v with
  | nil =>
    obtain ⟨w,eq,hw⟩ := meetMany big [] k
    have len := cutLength eq
    have e : w = [] := List.length_eq_zero_iff.mp len
    exact nil (e ▸ hw eq)
  | cons x v =>
    obtain ⟨w,ew,hw⟩ := meetMany (manySlices big) v k
    have sm : Often (fun z => ¬P (z :: w)) := by
      simpa [Often] using small w
    obtain ⟨a,eq,h,h'⟩ := meetMany ((oftenMany hw).both (oftenMany sm)) [x] k
    obtain ⟨f,hf⟩ := asFn (m := 1) a (cutLength eq)
    have e : a = [f 0] := by rw [hf,List.ofFn_succ];simp
    rw [e] at eq
    exact h' _ e (h _ e (congrArg₂ List.cons (List.cons.inj eq).1 ew))

end OMA.S_mo_506403

namespace OMA.S_mo_506403

/-- Points at which P is nonmeager in every neighborhood. -/
def kernelAt (P : Args → Prop) (v : Args) :=
  ∀ k, ¬ Many fun u => cut k u = cut k v → ¬P u

theorem inKernel (P : Args → Prop) : Many fun v => P v → kernelAt P v := by
  let cond (z : ℕ × List (List Bool)) (v : Args) :=
    cut z.1 v = z.2 → ¬P v
  have h (z) : Many fun v => Many (cond z) → cond z v := by
    by_cases pos : Many (cond z)
    · exact pos.imp fun _ hv _ => hv
    · exact manyTrue.imp fun _ _ hp => (pos hp).elim
  exact (manyAll h).imp fun v hv hP k bad => hv (k,cut k v) bad rfl hP

theorem kernelBox {P : Args → Prop} {v : Args} {k : ℕ}
    (big : ¬ Many fun u => cut k u = cut k v → ¬P u) :
    ∃ w m, cut k w = cut k v ∧ ∀ u, cut m u = cut m w → kernelAt P u := by
  by_contra! bad
  have h : DenseTest {u | cut k u = cut k v → ¬kernelAt P u} := by
    intro t r
    by_cases eq : cut k t = cut k v
    · obtain ⟨w,ew,h⟩ := bad t (max k r) eq
      unfold kernelAt at h
      push Not at h
      obtain ⟨m,hm⟩ := h
      refine ⟨w,m,cutMono (le_max_right _ _) ew,fun u eu _ core => core m ?_⟩
      rwa [eu]
    · exact ⟨t,k,rfl,fun _ et ev => (eq (et.symm.trans ev)).elim⟩
  exact big (((manyDense h).both (inKernel P)).imp fun _ hv e hp => hv.1 e (hv.2 hp))

theorem splitKernel (P : ℕ → Args → Prop) :
    Many fun v => kernelAt (fun u => ∃ n, P n u) v → ∃ n, kernelAt (P n) v := by
  let D := {v | kernelAt (fun u => ∃ n, P n u) v → ∃ n, kernelAt (P n) v}
  have h : DenseTest D := by
    intro v k
    by_cases some : ∃ n, ¬ Many fun u => cut k u = cut k v → ¬P n u
    · obtain ⟨i,hi⟩ := some
      obtain ⟨w,m,e,hk⟩ := kernelBox hi
      exact ⟨w,m,e,fun u eu _ => ⟨i,hk _ eu⟩⟩
    · push Not at some
      refine ⟨v,k,rfl,fun u eu hu => (hu k ?_).elim⟩
      rw [eu]
      exact (manyAll some).imp fun _ hv eq ⟨n,hn⟩ => hv n eq hn
  exact manyDense h

theorem kernelClose {P : Args → Prop} {v : Args} (h : kernelAt P v) (k : ℕ) :
    ∃ u, cut k u = cut k v ∧ P u := by
  by_contra! no
  exact h k (manyTrue.imp fun u _ => no u)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

abbrev Seq := ℕ → ℕ

def sameSeq (n : ℕ) (a b : Seq) := ∀ i < n, a i = b i

def ClosedGraph (G : Args → Seq → Prop) :=
  ∀ u a, (∀ n, ∃ v b, cut n v = cut n u ∧ sameSeq n b a ∧ G v b) → G u a

def proj (G : Args → Seq → Prop) (u : Args) := ∃ a, G u a

def through (G : Args → Seq → Prop) {n} (s : Fin n → ℕ) (u : Args) :=
  ∃ a, (∀ i : Fin n, a i.val = s i) ∧ G u a

theorem nextDigit (G : Args → Seq → Prop) {n} (s : Fin n → ℕ) :
    through G s = fun u => ∃ i, through G (Fin.snoc s i) u := by
  funext u
  apply propext
  constructor
  · rintro ⟨a,ha,ok⟩
    refine ⟨a n,a,?_,ok⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      exact ha j
  · rintro ⟨i,a,ha,ok⟩
    refine ⟨a,?_,ok⟩
    intro j
    simpa using ha j.castSucc

theorem closedProjection {G} (hc : ClosedGraph G) :
    Many fun u => kernelAt (proj G) u → proj G u := by
  have split (n) (s : Fin n → ℕ) : Many (fun u => kernelAt (through G s) u →
      ∃ i, kernelAt (through G (Fin.snoc s i)) u) := by
    rw [nextDigit G s]
    exact splitKernel _
  apply (manyAll fun n => manyAll (split n)).imp
  intro u hu root
  let V := fun n => {s : Fin n → ℕ // kernelAt (through G s) u}
  have step (n) (s : V n) : ∃ z : V (n+1), ∀ i : Fin n, z.val i.castSucc = s.val i := by
    obtain ⟨b,hb⟩ := hu n s.val s.property
    exact ⟨⟨_,hb⟩,fun i => by simp⟩
  choose advance hpref using step
  have eq : through G (fun _ : Fin 0 => 0) = proj G := by funext z; simp [through,proj]
  let s : ∀ n, V n := Nat.rec (motive := V) ⟨_,eq.symm ▸ root⟩ advance
  let a : Seq := fun i => (s (i+1)).val (Fin.last i)
  have ha (i n) (lt : i < n) : (s n).val ⟨i,lt⟩ = a i := by
    induction n,lt using Nat.le_induction with
    | base => rfl
    | succ j le ih => exact (hpref j (s j) ⟨i,le⟩).trans ih
  refine ⟨a,hc u a ?_⟩
  intro n
  obtain ⟨v,ev,b,eb,h⟩ := kernelClose (s n).property n
  exact ⟨v,b,ev,fun i hi => (eb ⟨i,hi⟩).trans (ha i n hi),h⟩

theorem analyticSections {P : Args → Prop} (nil : ¬P [])
    (small : ∀ v, avoided fun x => P (x :: v))
    (graph : ∃ G, ClosedGraph G ∧ P = proj G) :
    Many fun v => ¬P v := by
  obtain ⟨G,h,rfl⟩ := graph
  by_contra bad
  have pos : ∃ v k, ¬Many fun u => cut k u = cut k v → ¬proj G u := by
    by_contra! hh
    exact bad ((inKernel _).imp fun v hv e => hv e 0 (hh v 0))
  obtain ⟨v,k,big⟩ := pos
  obtain ⟨w,m,_,inside⟩ := kernelBox big
  exact noLargeBox nil small w m ((closedProjection h).imp fun u hu hu' => hu (inside u hu'))

end OMA.S_mo_506403

namespace OMA.S_mo_506403

abbrev Domain := Args × Seq

def Near (k : ℕ) (p q : Domain) := cut k p.1 = cut k q.1 ∧ sameSeq k p.2 q.2

theorem Near.mono {k m p q} (h : Near m p q) (le : k ≤ m) : Near k p q :=
  ⟨cutMono le h.1,fun i hi => h.2 i (hi.trans_le le)⟩

theorem Near.symm {k p q} (h : Near k p q) : Near k q p :=
  ⟨h.1.symm,fun i hi => (h.2 i hi).symm⟩

theorem Near.trans {k p q r} (h : Near k p q) (e : Near k q r) : Near k p r :=
  ⟨h.1.trans e.1,fun i hi => (h.2 i hi).trans (e.2 i hi)⟩

def encodes (P : Domain → Prop) :=
  ∃ T : Domain → Seq → Prop, (∀ p, P p ↔ ∃ a, T p a) ∧
    ∀ p a, (∀ n, ∃ q b, Near n q p ∧ sameSeq n b a ∧ T q b) → T p a

def bi (P : Domain → Prop) := encodes P ∧ encodes (fun p => ¬ P p)

def cls (P : Domain → Prop) := ∀ p, (∀ k, ∃ q, Near k q p ∧ P q) → P p

theorem cls.enc {P} (h : cls P) : encodes P := by
  refine ⟨fun p _ => P p,fun p => ⟨fun h' => ⟨fun _ => 0,h'⟩,fun ⟨_,h'⟩ => h'⟩,?_⟩
  intro p a ha
  apply h
  intro k
  obtain ⟨q,b,ne,_,yes⟩ := ha k
  exact ⟨q,ne,yes⟩

theorem enc_const (p : Prop) : encodes fun _ => p :=
  cls.enc fun _ h => (h 0).choose_spec.2

theorem indexBound (f : ℕ → ℕ) (k : ℕ) : ∃ m, k ≤ m ∧ ∀ i < k, f i < m := by
  induction k with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨m,hm,h⟩ := ih
    refine ⟨max (m+1) (f k+1),(Nat.succ_le_succ hm).trans (le_max_left _ _),fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact (h i lt).trans_le ((Nat.le_succ _).trans (le_max_left _ _))
    · exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)

def pack (f : ℕ → Seq) : Seq := fun i => f i.unpair.1 i.unpair.2
def part (a : Seq) (i : ℕ) : Seq := fun j => a (Nat.pair i j)

theorem part_pack (f : ℕ → Seq) (i : ℕ) : part (pack f) i = f i := by
  ext
  simp [part,pack]

theorem enc_all {P : ℕ → Domain → Prop} (h : ∀ i, encodes (P i)) :
    encodes fun p => ∀ i, P i p := by
  unfold encodes at h
  choose T eq cl using h
  refine ⟨fun p a => ∀ i, T i p (part a i),?_,?_⟩
  · intro p
    constructor
    · intro hp
      choose f hf using fun i => (eq i p).mp (hp i)
      exact ⟨pack f,fun i => by rw [part_pack];exact hf i⟩
    · exact fun ⟨a,ha⟩ i => (eq i p).mpr ⟨_,ha i⟩
  · intro p a ha i
    apply cl
    intro k
    obtain ⟨m,hm,h⟩ := indexBound (Nat.pair i) k
    obtain ⟨q,b,ne,s,yes⟩ := ha m
    exact ⟨q,part b i,ne.mono hm,fun j hj => s _ (h j hj),yes i⟩

theorem enc_some {P : ℕ → Domain → Prop} (h : ∀ i, encodes (P i)) :
    encodes fun p => ∃ i, P i p := by
  unfold encodes at h
  choose T eq cl using h
  refine ⟨fun p a => T (a 0) p (fun i => a (i+1)),?_,?_⟩
  · intro p
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨a,ha⟩ := (eq i p).mp hi
      exact ⟨fun n => Nat.casesOn (motive := fun _ => ℕ) n i a,ha⟩
    · exact fun ⟨a,ha⟩ => ⟨a 0,(eq _ _).mpr ⟨_,ha⟩⟩
  · intro p a ha
    apply cl
    intro k
    obtain ⟨q,b,ne,s,yes⟩ := ha (k+1)
    change T (b 0) q (fun i => b (i+1)) at yes
    rw [s 0 (Nat.zero_lt_succ k)] at yes
    exact ⟨q,fun i => b (i+1),ne.mono (Nat.le_succ _),fun j hj => s _ (Nat.succ_lt_succ hj),yes⟩

theorem cls.bi {P} (h : cls P) : bi P := by
  refine ⟨h.enc,?_⟩
  let miss (k : ℕ) (p : Domain) := ¬∃ q, Near k q p ∧ P q
  have hc (k) : cls (miss k) := by
    rintro p ha ⟨q,nq,hq⟩
    obtain ⟨r,nr,hr⟩ := ha k
    exact hr ⟨q,nq.trans nr.symm,hq⟩
  have e : (fun p => ¬ P p) = fun p => ∃ k, miss k p := by
    ext p
    constructor
    · intro hp
      by_contra! no
      apply hp
      apply h
      intro k
      exact not_not.mp (no k)
    · exact fun ⟨_,hm⟩ yes => hm ⟨p,⟨rfl,fun _ _ => rfl⟩,yes⟩
  rw [e]
  exact enc_some fun k => (hc k).enc

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {I : Type} [Countable I] {P : I → Domain → Prop} {R S : Domain → Prop}

theorem bi_congr (h : bi R) (e : ∀ x, R x ↔ S x) : bi S :=
  (funext (fun x => propext (e x))) ▸ h

theorem bi_const (p : Prop) : bi (fun _ => p) :=
  ⟨enc_const _,enc_const _⟩

theorem bi_neg (h : bi R) : bi fun x => ¬ R x := by
  exact ⟨h.2,by simpa using h.1⟩

theorem bi_all (h : ∀ i, bi (P i)) : bi fun x => ∀ i, P i x := by
  cases isEmpty_or_nonempty I with
  | inl hI =>
    exact bi_congr (bi_const True) fun _ => iff_of_true trivial (fun i => isEmptyElim i)
  | inr hI =>
    obtain ⟨e,onto⟩ := exists_surjective_nat I
    have a : bi fun x => ∀ i, P (e i) x := by
      refine ⟨enc_all (P := P ∘ e) (fun i => (h (e i)).1),?_⟩
      simp only [not_forall]
      exact enc_some (P := fun i x => ¬P (e i) x) fun i => (h (e i)).2
    exact bi_congr a fun _ => ⟨fun hh y => by obtain ⟨j,rfl⟩ := onto y;exact hh j,fun hh k => hh (e k)⟩

theorem bi_ex (h : ∀ i, bi (P i)) : bi fun x => ∃ i, P i x := by
  apply bi_congr (bi_neg (bi_all fun i => bi_neg (h i)))
  simp

theorem bi_and (h : bi R) (j : bi S) : bi fun x => R x ∧ S x := by
  let F : Bool → Domain → Prop := fun b => if b then S else R
  have a : ∀ b, bi (F b) := by intro b; cases b; exact h; exact j
  exact bi_congr (bi_all a) (by simp [F])

theorem bi_imp (h : bi R) (j : bi S) : bi fun x => R x → S x := by
  exact bi_congr (bi_neg (bi_and h (bi_neg j))) (by simp)

theorem projectionGraph (h : encodes R) :
    ∃ G, ClosedGraph G ∧ (fun v => ∃ a, R (v,a)) = proj G := by
  obtain ⟨T,e,cl⟩ := h
  let G : Args → Seq → Prop := fun v a => T (v,part a 0) (part a 1)
  refine ⟨G,?_,?_⟩
  · intro v a ha
    apply cl
    intro k
    obtain ⟨m₀,h₀,j₀⟩ := indexBound (Nat.pair 0) k
    obtain ⟨m₁,_,j₁⟩ := indexBound (Nat.pair 1) k
    obtain ⟨w,b,ne,nb,hb⟩ := ha (max m₀ m₁)
    exact ⟨(w,part b 0),part b 1,⟨cutMono (h₀.trans (le_max_left _ _)) ne,
      fun i hi => nb _ ((j₀ i hi).trans_le (le_max_left _ _))⟩,
      fun i hi => nb _ ((j₁ i hi).trans_le (le_max_right _ _)),hb⟩
  · ext v
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb⟩ := (e _).mp ha
      refine ⟨pack (fun i => if i = 0 then a else b),?_⟩
      simpa [G,part_pack] using hb
    · exact fun ⟨a,ha⟩ => ⟨part a 0,(e _).mpr ⟨_,ha⟩⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

theorem Same.symm {n x y} (h : Same n x y) : Same n y x :=
  ⟨h.1.symm,h.2.symm⟩

theorem Same.trans {n x y z} (h : Same n x y) (j : Same n y z) : Same n x z :=
  ⟨h.1.trans j.1,h.2.trans j.2⟩

theorem same_all {x y} (h : ∀ n, Same n x y) : x = y :=
  Prod.ext (h 0).1 (funext fun i => segEq.mp (h (i+1)).2 _ (Nat.lt_succ_self _))

abbrev Coordinate := Domain → Path

def cont (x : Coordinate) := ∀ p k, ∃ n, ∀ q, Near n q p → Same k (x q) (x p)

theorem const_cont (x : Path) : cont (fun _ => x) :=
  fun _ _ => ⟨0,fun _ _ => ⟨rfl,rfl⟩⟩

def atPoint (L : List Coordinate) (p : Domain) := L.map (fun x => x p)

theorem bi_eq {x y} (a : cont x) (b : cont y) : bi (fun p => x p = y p) := by
  apply cls.bi
  intro p h
  apply same_all
  intro k
  obtain ⟨n,hn⟩ := a p k
  obtain ⟨m,hm⟩ := b p k
  obtain ⟨q,ne,eq⟩ := h (max n m)
  change x q = y q at eq
  have t := hn q (ne.mono (le_max_left _ _))
  rw [eq] at t
  exact t.symm.trans (hm q (ne.mono (le_max_right _ _)))

theorem closeList {L : List Coordinate} (h : ∀ x ∈ L, cont x) (p : Domain) (k : ℕ) :
    ∃ n, ∀ q, Near n q p → ∀ x ∈ L, Same k (x q) (x p) := by
  obtain ⟨n,hn⟩ := bound (P := fun (x : Coordinate) n => ∀ q, Near n q p → Same k (x q) (x p))
    L.finite_toSet (fun _ _ _ le hx q ne => hx q (ne.mono le)) fun x hx => h x hx p k
  exact ⟨n,fun q ne x hx => hn x hx q ne⟩

def allowed (F : Finset Path) (k : ℕ) (f : Path → Path) :=
  (∀ z ∈ F, f z = z) ∧ ∀ z, Same k (f z) z

/-- A small perturbation of the limit tuple can be simulated on
every sufficiently close tuple, including coincidences and pins. -/
theorem simulate {L : List Coordinate} (h : ∀ x ∈ L, cont x)
    (F : Finset Path) (p : Domain) (k : ℕ) :
    ∃ n, ∀ q, Near n q p → ∀ f, allowed F k f →
      ∃ g, allowed F k g ∧ ∀ t ∈ L, g (t q) = f (t p) := by
  classical
  let c : Path → Coordinate := fun z _ => z
  let G := L ++ F.toList.map c
  have cg : ∀ t ∈ G, cont t := by
    intro t ht
    rcases List.mem_append.mp ht with hl|hr
    · exact h t hl
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
      exact const_cont z
  obtain ⟨m,_,sep⟩ := resolution (atPoint G p)
  obtain ⟨n,hn⟩ := closeList cg p (max k m)
  refine ⟨n,fun q ne f hf => ?_⟩
  have close := hn q ne
  let g (y : Path) := if e : ∃ t ∈ G, t q = y then f (e.choose p) else y
  have act (t) (ht : t ∈ G) : g (t q) = f (t p) := by
    have ex : ∃ u ∈ G, u q = t q := ⟨t,ht,rfl⟩
    rw [show g (t q) = f (ex.choose p) from dif_pos ex]
    apply congrArg f
    obtain ⟨hu,eq⟩ := ex.choose_spec
    apply sep _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem ht)
    have e := (close _ hu).mono (le_max_right _ _)
    rw [eq] at e
    exact e.symm.trans ((close _ ht).mono (le_max_right _ _))
  refine ⟨g,⟨?_,?_⟩,fun t ht => act t (List.mem_append_left _ ht)⟩
  · intro z hz
    have mem : c z ∈ G :=
      List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hz))
    exact (act (c z) mem).trans (hf.1 z hz)
  · intro z
    by_cases ex : ∃ t ∈ G, t q = z
    · obtain ⟨t,ht,rfl⟩ := ex
      rw [act _ ht]
      exact (hf.2 _).trans ((close _ ht).mono (le_max_left _ _)).symm
    · rw [show g z = z from dif_neg ex]
      exact ⟨rfl,rfl⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {x : Coordinate} {L : List Coordinate}

theorem nearBi {R} (h : Nearby R) (cx : cont x) (cl : ∀ z ∈ L, cont z) :
    bi fun p => R (x p) (atPoint L p) := by
  obtain ⟨F,localAt⟩ := h
  let W (k : ℕ) (p : Domain) :=
    ∀ f, allowed F k f → R (f (x p)) ((atPoint L p).map f)
  have closed (k) : cls (W k) := by
    intro p hq f hf
    have conts : ∀ z ∈ x :: L, cont z := by simpa using And.intro cx cl
    obtain ⟨n,hn⟩ := simulate conts F p k
    obtain ⟨q,ne,r⟩ := hq n
    obtain ⟨g,hg,act⟩ := hn q ne f hf
    have eq : (atPoint L q).map g = (atPoint L p).map f := by
      rw [atPoint,atPoint,List.map_map,List.map_map]
      exact List.map_congr_left fun z hz => act z (List.mem_cons_of_mem _ hz)
    have u := r g hg
    rw [eq,act _ (List.mem_cons_self ..)] at u
    exact u
  apply bi_congr (bi_ex fun k => (closed k).bi)
  intro p
  constructor
  · rintro ⟨k,hk⟩
    simpa using hk id ⟨fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩
  · intro hr
    obtain ⟨k,he⟩ := localAt (x p) (atPoint L p)
    exact ⟨k,fun f hf => (he f hf.1 hf.2).mp hr⟩

theorem termBi {R} (h : Meas R) (cx : cont x) (cl : ∀ z ∈ L, cont z) :
    bi fun p => R (x p) (atPoint L p) := by
  induction h with
  | basic h => exact nearBi h cx cl
  | conj _ _ i j => exact bi_and i j
  | all _ i => exact bi_all i
  | some _ i => exact bi_ex i

/-- A countable supply of continuous coordinates with measurable
membership. This covers the dense parameters and variable finite sets. -/
structure Named (S : Domain → Set Path) : Prop where
  listed : ∃ U : Set Coordinate, U.Countable ∧ (∀ u ∈ U, cont u) ∧
    ∀ p, ∀ z ∈ S p, ∃ u ∈ U, u p = z
  test : ∀ t, cont t → bi fun p => t p ∈ S p

theorem Named.union {S T} (a : Named S) (b : Named T) : Named fun p => S p ∪ T p := by
  constructor
  · obtain ⟨U,cu,hu,eu⟩ := a.listed
    obtain ⟨V,cv,hv,ev⟩ := b.listed
    refine ⟨U ∪ V,cu.union cv,fun t ht => Or.elim ht (hu t) (hv t),?_⟩
    rintro p z (hs | ht)
    · obtain ⟨u,h,e⟩ := eu p z hs
      exact ⟨u,Or.inl h,e⟩
    · obtain ⟨v,h,e⟩ := ev p z ht
      exact ⟨v,Or.inr h,e⟩
  · intro t ct
    exact bi_congr (bi_imp (bi_neg (a.test t ct)) (b.test t ct)) fun _ =>
      by simp [imp_iff_not_or]

theorem Named.erase {S} (a : Named S) (cx : cont x) : Named fun p => S p \ {x p} := by
  constructor
  · obtain ⟨U,cu,hu,eu⟩ := a.listed
    exact ⟨U,cu,hu,fun p z hz => eu p z hz.1⟩
  · exact fun t ct => bi_and (a.test _ ct) (bi_neg (bi_eq ct cx))

theorem Named.constant {D : Set Path} (d : D.Countable) : Named fun _ => D := by
  constructor
  · let f : Path → Coordinate := fun z _ => z
    exact ⟨f '' D,d.image f,by rintro _ ⟨z,_,rfl⟩;exact const_cont _,fun _ z hz =>
      ⟨f z,⟨z,hz,rfl⟩,rfl⟩⟩
  · intro t ht
    let := d.to_subtype
    apply bi_congr (bi_ex (P := fun z : D => fun p => t p = z.val)
      fun z => bi_eq ht (const_cont _))
    intro p
    exact ⟨fun ⟨z,e⟩ => e.symm ▸ z.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped Classical

theorem bi_overSet {I : Type} {U : Set I} (hu : U.Countable)
    {Q : I → Domain → Prop} (h : ∀ u ∈ U, bi (Q u)) :
    bi fun x => ∃ u ∈ U, Q u x := by
  let := hu.to_subtype
  exact bi_congr (bi_ex (P := fun u : U => Q u.val) (fun u => h u.val u.property))
    (by simp)

theorem bi_every {I : Type} {U : Set I} (hu : U.Countable)
    {Q : I → Domain → Prop} (h : ∀ u ∈ U, bi (Q u)) :
    bi fun x => ∀ u ∈ U, Q u x := by
  let := hu.to_subtype
  exact bi_congr (bi_all (P := fun u : U => Q u.val) (fun u => h u.val u.property))
    (by simp)

variable {R : Matches} {S : Domain → Set Path} {x : Coordinate} {D : Set Path}

theorem hitBi (h : ∀ e, Meas (R e)) (cx : cont x) (a : Named S) :
    bi fun p => hit R (x p) (S p) := by
  obtain ⟨U,cu,hu,eu⟩ := a.listed
  let W := {v : List Coordinate | inSet v U}
  let Q (e : ℕ) (v : List Coordinate) (p : Domain) :=
    (∀ z ∈ v, z p ∈ S p) ∧ R e (x p) (atPoint v p)
  have measurable (e) : bi fun p => ∃ v ∈ W, Q e v p := by
    apply bi_overSet (Q := Q e) (listsCountable cu)
    intro v hv
    have c : ∀ z ∈ v, cont z := fun z hz => hu z (hv z hz)
    exact bi_and (bi_every (Q := fun z p => z p ∈ S p) v.finite_toSet.countable
      (fun z hz => a.test z (c z hz))) (termBi (h e) cx c)
  apply bi_congr (bi_ex measurable)
  intro p
  constructor
  · rintro ⟨e,v,_,ha,hR⟩
    exact ⟨e,_,inMap.mpr ha,hR⟩
  · rintro ⟨e,v,hv,hR⟩
    obtain ⟨w,hw,rfl⟩ := liftList (p := fun t => t ∈ U) (f := fun t : Coordinate => t p)
      (v := v) fun z hz => eu p z (hv z hz)
    exact ⟨e,w,hw,inMap.mp hv,hR⟩

theorem minimal_iff {x : Path} {F : Finset Path} :
    minimal R D x F ↔ hit R x (D ∪ ↑F) ∧
      ∀ z ∈ F, ¬hit R x (D ∪ (↑F \ {z})) := by
  constructor
  · intro m
    refine ⟨m.1,fun z hz => ?_⟩
    rw [← Finset.coe_erase]
    exact m.2 _ (Finset.erase_ssubset hz)
  · rintro ⟨ok,single⟩
    refine ⟨ok,?_⟩
    rintro H sub ⟨e,v,hv,hR⟩
    obtain ⟨z,hz,no⟩ := (Finset.ssubset_iff_of_subset sub.1).mp sub
    apply single z hz
    refine ⟨e,v,?_,hR⟩
    intro y hy
    rcases hv y hy with ha|ha
    · exact Or.inl ha
    · exact Or.inr ⟨sub.1 ha,fun eq => no (Set.mem_singleton_iff.mp eq ▸ ha)⟩

theorem minimalBi {F : Domain → Finset Path} (h : ∀ e, Meas (R e))
    (d : D.Countable) (cx : cont x) (a : Named fun p => ↑(F p)) :
    bi fun p => minimal R D (x p) (F p) := by
  obtain ⟨U,cu,hu,eu⟩ := a.listed
  have const := Named.constant d
  let Q (z : Coordinate) (p : Domain) :=
    z p ∈ F p → ¬ hit R (x p) (D ∪ (↑(F p) \ {z p}))
  have single (z) (hz : z ∈ U) : bi (Q z) :=
    bi_imp (a.test z (hu z hz))
      (bi_neg (hitBi h cx (const.union (a.erase (hu z hz)))))
  apply bi_congr (bi_and (hitBi h cx (const.union a)) (bi_every cu single))
  intro p
  rw [minimal_iff]
  apply and_congr_right
  intro _
  constructor
  · intro all z hz
    obtain ⟨u,hu,rfl⟩ := eu _ z hz
    exact all u hu hz
  · exact fun all z _ => all (z p)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped Classical

def cellOf (p : Domain) (i : ℕ) : Path :=
  ((part p.2 i) 0,fun j => decide (part p.2 i (j+1) = 1))

def storePath (z : Path) : Seq :=
  fun n => Nat.casesOn (motive := fun _ => ℕ) n z.1 (fun j => if z.2 j then 1 else 0)

theorem packCells (u : ℕ → Path) (v : Args) :
    cellOf (v,pack (storePath ∘ u)) = u := by
  funext i
  apply Prod.ext
  · simp [cellOf,part_pack,storePath]
  · funext j
    simp [cellOf,part_pack,storePath]

theorem cellCont (i) : cont fun p => cellOf p i := by
  intro p k
  obtain ⟨m,_,h⟩ := indexBound (Nat.pair i) (k+1)
  refine ⟨m,fun q ne => ⟨ne.2 _ (h _ (Nat.zero_lt_succ _)),segEq.mpr ?_⟩⟩
  intro j hj
  have e : part q.2 i (j+1) = part p.2 i (j+1) := ne.2 _ (h _ (Nat.succ_lt_succ hj))
  simp [cellOf,e]

def arg (l i : ℕ) (p : Domain) := row l (p.1.getD i (blank false))

theorem argCont (l i) : cont (arg l i) := by
  intro p k
  refine ⟨k,fun q ne => ⟨rfl,?_⟩⟩
  have e := congrArg (fun v : List (List Bool) => v[i]?) ne.1
  simp only [cut,List.getElem?_map] at e
  change seg k (q.1.getD i _) = seg k (p.1.getD i _)
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  cases a : q.1[i]? <;> cases b : p.1[i]? <;> simp_all

theorem lengthBi (i : ℕ) : bi (fun p => i < p.1.length) := by
  apply cls.bi
  intro p h
  obtain ⟨q,nq,hq⟩ := h 0
  exact (cutLength nq.1) ▸ hq

noncomputable def pool (s : Finset ℕ) (p : Domain) := s.image (cellOf p)

theorem poolNamed (s : Finset ℕ) : Named (fun p => ↑(pool s p)) := by
  let f : ℕ → Coordinate := fun i p => cellOf p i
  constructor
  · refine ⟨Set.range f,Set.countable_range f,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact cellCont i
    · intro p z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨f i,Set.mem_range_self _,rfl⟩
  · intro t ht
    apply bi_congr (bi_overSet (Q := fun i p => cellOf p i = t p)
      s.finite_toSet.countable fun i _ => bi_eq (cellCont i) ht)
    exact fun _ => Finset.mem_image.symm

theorem readFinite (p : Domain) (F : Finset Path)
    (sub : ∀ z ∈ F, z ∈ Set.range (cellOf p)) : ∃ s, pool s p = F := by
  let g := Function.invFun (cellOf p)
  have e (z) (hz : z ∈ F) : cellOf p (g z) = z := Function.invFun_eq (sub z hz)
  refine ⟨F.image g,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
    rwa [e w hw]
  · intro hz
    exact Finset.mem_image.mpr ⟨g z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,e z hz⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open scoped Classical

def pointsTo (R : Matches) (D : Set Path) (l i : ℕ) (p : Domain) :=
  ∃ j : ℕ, j+1 < p.1.length ∧ ∃ t, minimal R D (arg l (j+1) p) (pool t p) ∧
    cellOf p i ∈ pool t p

def certificate (R : Matches) (D : Set Path) (l : ℕ) (p : Domain) :=
  0 < p.1.length ∧ ∃ s, minimal R D (arg l 0 p) (pool s p) ∧
    ∀ i ∈ s, pointsTo R D l i p

variable {R : Matches} {D : Set Path} {l : ℕ}

theorem certBi (h : ∀ e, Meas (R e)) (d : D.Countable) (l) :
    bi (certificate R D l) := by
  have point (i) : bi (pointsTo R D l i) := by
    unfold pointsTo
    exact bi_ex fun j => bi_and (lengthBi _) (bi_ex fun t =>
      bi_and (minimalBi h d (argCont l (j+1)) (poolNamed t))
        ((poolNamed t).test _ (cellCont i)))
  unfold certificate
  exact bi_and (lengthBi _) (bi_ex fun s =>
    bi_and (minimalBi h d (argCont l 0) (poolNamed s))
      (bi_every (Q := pointsTo R D l) s.finite_toSet.countable fun i _ => point i))

theorem pointsIff {x : Tape} {v : Args} {a : Seq} {i} :
    pointsTo R D l i (x::v,a) ↔ ∃ y ∈ v, ∃ t, minimal R D (row l y) (pool t (x::v,a)) ∧
      cellOf (x::v,a) i ∈ pool t (x::v,a) := by
  have eq (j) (h : j < v.length) : arg l (j+1) (x::v,a) = row l v[j] := by
    simp [arg,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  constructor
  · rintro ⟨j,lt,h⟩
    have hj : j < v.length := Nat.lt_of_succ_lt_succ lt
    rw [eq _ hj] at h
    exact ⟨v[j],List.getElem_mem hj,h⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
    exact ⟨j,Nat.succ_lt_succ hj,by rw [eq _ hj];exact h⟩

theorem certImplies {v : Args} {a : Seq} (ok : certificate R D l (v,a)) :
    covered R D l v := by
  cases v with
  | nil => exact (Nat.lt_irrefl 0 ok.1).elim
  | cons x v =>
    obtain ⟨_,s,m,each⟩ := ok
    refine ⟨_,m,?_⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,t,ht,hz⟩ := pointsIff.mp (each i hi)
    exact ⟨y,hy,_,ht,hz⟩

theorem makeCert {u : Args} (h : covered R D l u) : ∃ a, certificate R D l (u,a) := by
  cases u with
  | nil => exact False.elim h
  | cons x v =>
    obtain ⟨F,m,all⟩ := h
    have ex (z : F) : ∃ y ∈ v, ∃ G, minimal R D (row l y) G ∧ z.val ∈ G :=
      all z.val z.property
    choose y hy G hg inc using ex
    let S := (↑F : Set Path) ∪ ⋃ z : F, (↑(G z) : Set Path)
    have cnt : S.Countable := F.finite_toSet.countable.union
      (Set.countable_iUnion fun z => (G z).finite_toSet.countable)
    obtain ⟨w,sub⟩ := Set.countable_iff_exists_subset_range.mp cnt
    let a := pack (storePath ∘ w)
    let p : Domain := (x::v,a)
    have sp : S ⊆ Set.range (cellOf p) := by
      rw [show cellOf p = w from packCells w _]
      exact sub
    obtain ⟨s,hs⟩ := readFinite p F (fun _ hz => sp (Or.inl hz))
    have mm : minimal R D (arg l 0 p) (pool s p) := by rw [hs];exact m
    refine ⟨a,Nat.zero_lt_succ _,s,mm,?_⟩
    intro i hi
    have mem : cellOf p i ∈ F := hs ▸ Finset.mem_image.mpr ⟨i,hi,rfl⟩
    let z : F := ⟨cellOf p i,mem⟩
    obtain ⟨t,ht⟩ := readFinite p (G z) fun q hq =>
      sp (Or.inr (Set.mem_iUnion.mpr ⟨z,hq⟩))
    apply pointsIff.mpr
    refine ⟨y z,hy z,t,?_⟩
    change minimal R D (row l (y z)) (pool t p) ∧ z.val ∈ pool t p
    rw [ht]
    exact ⟨hg z,inc z⟩

theorem categoryProof : AnalyticFubini := by
  intro R D l measurable cnt small
  have eq : covered R D l = fun v => ∃ a, certificate R D l (v,a) :=
    funext fun _ => propext ⟨makeCert,fun ⟨_,h⟩ => certImplies h⟩
  apply analyticSections (fun h => h) small
  rw [eq]
  exact projectionGraph (certBi measurable cnt l).1

end OMA.S_mo_506403

namespace OMA.S_mo_506403

noncomputable def quad : Bool × Bool ≃ Fin 4 := Fintype.equivOfCardEq (by simp)

noncomputable def pairAt (n : ℕ) (x : Tape) := quad (x n,x (n+1))

theorem twoBits (n : ℕ) (x y : Path) :
    Same (n+2) x y ↔ Same n x y ∧ pairAt n x.2 = pairAt n y.2 := by
  constructor
  · intro h
    exact ⟨h.mono (by omega),congrArg quad (Prod.ext
      (segEq.mp h.2 n (by omega)) (segEq.mp h.2 (n+1) (by omega)))⟩
  · rintro ⟨same,e⟩
    have b := quad.injective e
    refine ⟨same.1,segEq.mpr ?_⟩
    intro i hi
    rcases lt_trichotomy i n with lt|rfl|gt
    · exact segEq.mp same.2 _ lt
    · exact congrArg Prod.fst b
    · have eq : i = n+1 := by omega
      rw [eq]
      exact congrArg Prod.snd b

theorem fourWays (x : Tape) (k : ℕ) (j : Fin 4) :
    ∃ y, seg k y = seg k x ∧ pairAt k y = j := by
  obtain ⟨⟨a,b⟩,rfl⟩ := quad.surjective j
  let y : Tape := fun i => if i = k then a else if i = k+1 then b else x i
  refine ⟨y,segEq.mpr ?_,?_⟩
  · intro i hi
    simp [y,hi.ne,show i ≠ k+1 by omega]
  · simp [pairAt,y]

structure Cells where
  tag : Path → Name
  width : Path → ℕ
  layer : ∀ x, (tag x).1 = x.1
  size : ∀ x y, tag x = tag y → width x = width y
  agree : ∀ x y, tag x = tag y ↔ Same (width x) x y
  finite : ∀ l, (Set.range (fun a => tag (row l a))).Finite

def initialCells : Cells where
  tag x := (x.1,0)
  width _ := 0
  layer _ := rfl
  size _ _ _ := rfl
  agree x y := by simp [Same,seg]
  finite l := by simp [row]

def unused (p : Cells) (x : Path) (c : Fin 4 → Name) :=
  Function.Injective c ∧ ∀ j, (c j).1 = x.1 ∧ ∀ y, c j ≠ p.tag y

noncomputable def sprout (p : Cells) (x : Path) (c : Fin 4 → Name) (free : unused p x c) :
    Cells := by
  let tag (y : Path) :=
    if p.tag y = p.tag x then c (pairAt (p.width x) y.2) else p.tag y
  let w (y : Path) := if p.tag y = p.tag x then p.width x + 2 else p.width y
  have same (y z) : tag y = tag z ↔
      p.tag y = p.tag z ∧ (p.tag y = p.tag x →
        pairAt (p.width x) y.2 = pairAt (p.width x) z.2) := by
    by_cases ey : p.tag y = p.tag x <;> by_cases ez : p.tag z = p.tag x
    · simp [tag,ey,ez,free.1.eq_iff]
    · simp [tag,ey,ez,Ne.symm ez,(free.2 _).2 z]
    · simp [tag,ey,ez,Ne.symm ((free.2 _).2 y)]
    · simp [tag,ey,ez]
  refine ⟨tag,w,?_,?_,?_,?_⟩
  · intro y
    by_cases hy : p.tag y = p.tag x
    · rw [show tag y = _ from if_pos hy,(free.2 _).1]
      exact ((p.agree _ _).mp hy).1.symm
    · rw [show tag y = p.tag y from if_neg hy,p.layer]
  · intro y z e
    have h := ((same _ _).mp e).1
    simp only [w,h,p.size y z h]
  · intro y z
    rw [same,p.agree y z]
    by_cases hy : p.tag y = p.tag x
    · simp only [w,if_pos hy,twoBits,hy,true_implies,p.size y x hy]
    · simp [w,hy]
  · intro l
    apply ((Set.finite_range c).union (p.finite l)).subset
    rintro _ ⟨y,rfl⟩
    dsimp only [tag]
    split
    · exact Or.inl (Set.mem_range_self _)
    · exact Or.inr (Set.mem_range_self _)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}


def separated (g : Cells) (S : Set Path) := Set.InjOn g.tag S

structure Stage (B : Pools W R t) where
  g : Cells
  r : R
  distinguish : ∀ (x y : Path), x.1 = y.1 → g.tag x ≠ g.tag y → ∃ n, ∀ a, B.supports r a →
    W.color x.1 (W.read x.1 (a (g.tag x)) n) ≠ W.color y.1 (W.read y.1 (a (g.tag y)) n)

def start (B : Pools W R t) : Stage B where
  g := initialCells
  r := B.initial
  distinguish _ _ e ne := (ne (Prod.ext e rfl)).elim

/-- Projections of arbitrary separated sets of descendants still
give admissible configurations in the old variables. -/
structure Sub (p q : Stage B) : Prop where
  growth : ∀ x, p.g.width x ≤ q.g.width x
  refines : ∀ x y, q.g.tag x = q.g.tag y → p.g.tag x = p.g.tag y
  project : ∀ S, separated p.g S → ∀ a, B.supports q.r a → ∃ b, B.supports p.r b ∧
    ∀ x ∈ S, b (p.g.tag x) = a (q.g.tag x)

theorem Sub.keep {p q : Stage B} (le : Sub p q) {S} (h : separated p.g S) :
    separated q.g S :=
  fun _ hx _ hy e => h hx hy (le.refines _ _ e)

theorem Sub.refl (p : Stage B) : Sub p p :=
  ⟨fun _ => le_rfl,fun _ _ e => e,fun _ _ a ha => ⟨a,ha,fun _ _ => rfl⟩⟩

theorem Sub.trans {p q r : Stage B} (a : Sub p q) (b : Sub q r) : Sub p r := by
  refine ⟨fun x => (a.growth x).trans (b.growth x),
    fun x y e => a.refines _ _ (b.refines _ _ e),?_⟩
  intro S hs u hu
  obtain ⟨v,hv,ev⟩ := b.project S (a.keep hs) u hu
  obtain ⟨w,hw,ew⟩ := a.project S hs v hv
  exact ⟨w,hw,fun z hz => (ew z hz).trans (ev z hz)⟩

theorem restrictStage (p : Stage B) (r : R) (shr : ∀ a, B.supports r a → B.supports p.r a) :
    ∃ q : Stage B, q.g = p.g ∧ q.r = r ∧ Sub p q := by
  have dist (x y : Path) (e : x.1 = y.1) (ne : p.g.tag x ≠ p.g.tag y) :=
    p.distinguish x y e ne
  let q : Stage B := ⟨p.g,r,fun x y e ne => by
    obtain ⟨n,h⟩ := dist _ _ e ne
    exact ⟨n,fun _ ha => h _ (shr _ ha)⟩⟩
  exact ⟨q,rfl,rfl,fun _ => le_rfl,fun _ _ h => h,
    fun _ _ a ha => ⟨a,shr a ha,fun _ _ => rfl⟩⟩

def visible (p : Cells) (x : Path) : Set Name := Set.range fun u => p.tag (row x.1 u)

theorem reserve (p : Stage B) (x : Path) (e : ℕ) {v : List Name} (hn : p.g.tag x ∉ v) :
    ∃ (r : R) (c : Fin 4 → Name) (n : ℕ), unused p.g x c ∧
      (∀ a, B.supports r a → ∀ j, B.supports p.r (Function.update a (p.g.tag x) (a (c j)))) ∧
      (∀ j k, j ≠ k → ∃ m, ∀ a, B.supports r a →
        W.color x.1 (W.read x.1 (a (c j)) m) ≠ W.color x.1 (W.read x.1 (a (c k)) m)) ∧
      ∀ a, B.supports r a → W.fails t x.1 e n (v.map a) (a ∘ c) := by
  obtain ⟨r,c,n,inj,ok,pr,d,fail⟩ := B.split p.r (p.g.tag x) e v hn _ (p.g.finite x.1)
  rw [p.g.layer] at ok d fail
  refine ⟨r,c,n,⟨inj,fun j => ⟨(ok j).1,?_⟩⟩,pr,d,fail⟩
  intro y eq
  have ey : y.1 = x.1 := (p.g.layer y).symm.trans ((congrArg Prod.fst eq).symm.trans (ok j).1)
  apply (ok j).2
  refine ⟨y.2,?_⟩
  rw [← ey]
  exact eq.symm

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}


section
variable {g : Cells} {x : Path} {c : Fin 4 → Name} (free : unused g x c)

theorem newTag {y : Path} (eq : g.tag y = g.tag x) :
    (sprout g x c free).tag y = c (pairAt (g.width x) y.2) := if_pos eq

theorem oldTag {y : Path} (ne : g.tag y ≠ g.tag x) :
    (sprout g x c free).tag y = g.tag y := if_neg ne

theorem newWidth {y : Path} (eq : g.tag y = g.tag x) :
    (sprout g x c free).width y = g.width x + 2 := if_pos eq

theorem oldWidth {y : Path} (ne : g.tag y ≠ g.tag x) :
    (sprout g x c free).width y = g.width y := if_neg ne

theorem grows (y) : g.width y ≤ (sprout g x c free).width y := by
  by_cases eq : g.tag y = g.tag x
  · rw [newWidth free eq,g.size _ _ eq]
    omega
  · rw [oldWidth free eq]

theorem returns {y z} (eq : (sprout g x c free).tag y = (sprout g x c free).tag z) :
    g.tag y = g.tag z :=
  (g.agree y z).mpr ((((sprout g x c free).agree _ _).mp eq).mono (grows free _))

omit [LinearOrder A] in
theorem projectNames (S : Set Path) (h : separated g S) :
    ∃ j, ∀ a : Name → A, ∀ y ∈ S,
      Function.update a (g.tag x) (a (c j)) (g.tag y) = a ((sprout g x c free).tag y) := by
  by_cases ex : ∃ z ∈ S, g.tag z = g.tag x
  · obtain ⟨z,hz,e⟩ := ex
    refine ⟨pairAt (g.width x) z.2,?_⟩
    intro a y hy
    by_cases eq : g.tag y = g.tag x
    · have yz := h hy hz (eq.trans e.symm)
      subst y
      rw [newTag free e,e,Function.update_self]
    · rw [oldTag free eq,Function.update_of_ne eq]
  · push Not at ex
    refine ⟨0,fun a y hy => ?_⟩
    rw [oldTag free (ex _ hy),Function.update_of_ne (ex _ hy)]

end

theorem separatePair {g : Cells} {x y} (ne : g.tag x ≠ g.tag y) :
    separated g {x,y} := by
  rintro _ (rfl|a) _ (rfl|b) h
  · rfl
  · exact (ne (h.trans (congrArg g.tag (Set.mem_singleton_iff.mp b)))).elim
  · exact (ne (h.symm.trans (congrArg g.tag (Set.mem_singleton_iff.mp a)))).elim
  · exact (Set.mem_singleton_iff.mp a).trans (Set.mem_singleton_iff.mp b).symm

theorem refineLeaf (p : Stage B) (x : Path) (e : ℕ) {v : List Name} (hn : p.g.tag x ∉ v) :
    ∃ (q : Stage B) (c : Fin 4 → Name) (n : ℕ) (free : unused p.g x c),
      q.g = sprout p.g x c free ∧ Sub p q ∧
      ∀ a, B.supports q.r a → W.fails t x.1 e n (v.map a) (a ∘ c) := by
  obtain ⟨r,c,n,free,proj,split,fail⟩ := reserve p x e hn
  let g := sprout p.g x c free
  have project (S) (h : separated p.g S) (a) (ha : B.supports r a) :
      ∃ b, B.supports p.r b ∧ ∀ z ∈ S, b (p.g.tag z) = a (g.tag z) := by
    obtain ⟨j,hj⟩ := projectNames (A := A) free S h
    exact ⟨_,proj a ha j,hj a⟩
  have dist (y z : Path) (eq : y.1 = z.1) (ne : g.tag y ≠ g.tag z) :
      ∃ m, ∀ a, B.supports r a →
        W.color y.1 (W.read y.1 (a (g.tag y)) m) ≠ W.color z.1 (W.read z.1 (a (g.tag z)) m) := by
    by_cases same : p.g.tag y = p.g.tag z
    · have ey : p.g.tag y = p.g.tag x := by
        by_contra no
        exact ne ((oldTag free no).trans (same.trans (oldTag free (same ▸ no)).symm))
      have ez := same.symm.trans ey
      have diff : pairAt (p.g.width x) y.2 ≠ pairAt (p.g.width x) z.2 :=
        fun he => ne ((newTag free ey).trans ((congrArg c he).trans (newTag free ez).symm))
      rw [show g.tag y = _ from newTag free ey,show g.tag z = _ from newTag free ez,
        ((p.g.agree _ _).mp ey).1,((p.g.agree _ _).mp ez).1]
      exact split _ _ diff
    · obtain ⟨m,hd⟩ := p.distinguish y z eq same
      refine ⟨m,fun a ha => ?_⟩
      obtain ⟨b,hb,h⟩ := project _ (separatePair same) a ha
      have d := hd b hb
      rw [h y (by simp),h z (by simp)] at d
      exact d
  exact ⟨⟨g,r,dist⟩,c,n,free,rfl,⟨grows free,fun _ _ => returns free,project⟩,fail⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}



def high (g : Cells) (m k : ℕ) := ∀ x : Path, x.1 ≤ m → k ≤ g.width x

def zone (g : Cells) (m : ℕ) := ⋃ l ∈ Set.Iic m, Set.range fun x => g.tag (row l x)

theorem zoneFinite (g : Cells) (m) : (zone g m).Finite :=
  (Set.finite_Iic _).biUnion (fun l _ => g.finite l)

theorem zoneMem (g : Cells) (m) (x : Path) (h : x.1 ≤ m) : g.tag x ∈ zone g m :=
  Set.mem_iUnion₂.mpr ⟨x.1,h,x.2,rfl⟩

theorem increase (p : Stage B) {m k} (h : high p.g m k) :
    ∃ q, Sub p q ∧ high q.g m (k+1) := by
  have step (S : Set Name) (fin : S.Finite) :
      ∃ q, Sub p q ∧ ∀ x : Path, x.1 ≤ m → p.g.tag x ∈ S → k < q.g.width x := by
    induction S,fin using Set.Finite.induction_on with
    | empty => exact ⟨p,Sub.refl p,by simp⟩
    | @insert i S _ _ ih =>
      obtain ⟨q,le,hq⟩ := ih
      by_cases done : ∀ x : Path, x.1 ≤ m → p.g.tag x = i → k < q.g.width x
      · exact ⟨q,le,fun x hx mem => mem.elim (done x hx) (hq x hx)⟩
      push Not at done
      obtain ⟨x,hx,ex,small⟩ := done
      obtain ⟨r,c,n,free,eq,after,_⟩ := refineLeaf q x 0 (v := []) (by simp)
      refine ⟨r,le.trans after,?_⟩
      intro y hy mem
      rcases mem with ey|hy'
      · have agree := (p.g.agree _ _).mp (ex.trans ey.symm)
        have same := (q.g.agree _ _).mpr (agree.mono (small.trans (h x hx)))
        rw [eq,newWidth free same.symm]
        have a := (h x hx).trans (le.growth x)
        omega
      · exact (hq y hy hy').trans_le (after.growth y)
  obtain ⟨q,le,hq⟩ := step _ (zoneFinite p.g m)
  exact ⟨q,le,fun x hx => hq _ hx (zoneMem p.g m x hx)⟩

theorem deepen (p : Stage B) (m k) : ∃ q, Sub p q ∧ high q.g m k := by
  induction k with
  | zero => exact ⟨p,Sub.refl p,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨q,le,h⟩ := ih
    obtain ⟨r,le',h'⟩ := increase q h
    exact ⟨r,le.trans le',h'⟩

theorem tuplesFinite {I : Type} {S : Set I} (h : S.Finite) (n : ℕ) :
    {v : List I | v.length = n ∧ inSet v S}.Finite := by
  let _ := h.to_subtype
  apply (Set.finite_range (fun f : Fin n → S => List.ofFn fun i => (f i).val)).subset
  rintro v ⟨rfl,hv⟩
  exact ⟨fun i => ⟨v.get i,hv _ (List.get_mem ..)⟩,List.ofFn_get v⟩

theorem labelsFinite (g : Cells) (m n : ℕ) :
    {v : List Name | ∃ u : List Path, u.length = n ∧ (∀ x ∈ u, x.1 ≤ m) ∧ u.map g.tag = v}.Finite := by
  apply (tuplesFinite (zoneFinite g m) n).subset
  rintro _ ⟨u,e,h,rfl⟩
  exact ⟨by rw [List.length_map,e],inMap.mpr fun x hx => zoneMem _ _ _ (h _ hx)⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}


theorem restrictMany {I Y : Type} (p : Stage B) {S : Set I} (fin : S.Finite)
    (claim : I → Y → (Name → A) → Prop)
    (step : ∀ i r, ∃ q y, ∀ a, B.supports q a → B.supports r a ∧ claim i y a) :
    ∃ q, Sub p q ∧ q.g = p.g ∧ ∀ i ∈ S, ∃ y, ∀ a, B.supports q.r a → claim i y a := by
  have main : ∃ r, (∀ a, B.supports r a → B.supports p.r a) ∧
      ∀ i ∈ S, ∃ y, ∀ a, B.supports r a → claim i y a := by
    induction S,fin using Set.Finite.induction_on with
    | empty => exact ⟨p.r,fun _ h => h,by simp⟩
    | @insert i S _ _ ih =>
      obtain ⟨r,sh,ok⟩ := ih
      obtain ⟨q,y,hq⟩ := step i r
      refine ⟨q,fun _ ha => sh _ (hq _ ha).1,?_⟩
      rintro j (rfl|hj)
      · exact ⟨y,fun a ha => (hq a ha).2⟩
      · obtain ⟨z,hz⟩ := ok j hj
        exact ⟨z,fun a ha => hz a (hq a ha).1⟩
  obtain ⟨r,sh,ok⟩ := main
  obtain ⟨q,eq,e,le⟩ := restrictStage p r sh
  exact ⟨q,le,eq,by rwa [e]⟩

def Frozen (p : Stage B) (l n : ℕ) :=
  ∀ x : Path, x.1 = l → ∃ r, ∀ a, B.supports p.r a → W.read l (a (p.g.tag x)) n = r

theorem doFreeze (p : Stage B) (l n : ℕ) : ∃ q, Sub p q ∧ Frozen q l n := by
  obtain ⟨q,le,eq,h⟩ := restrictMany p (p.g.finite l)
    (fun i r a => W.read i.1 (a i) n = r) (fun i r => B.freeze r i n)
  refine ⟨q,le,fun x hx => ?_⟩
  have occ : p.g.tag x ∈ Set.range (fun y => p.g.tag (row l y)) := by
    rw [← hx]
    exact ⟨x.2,rfl⟩
  have ok := h _ occ
  rw [eq]
  simpa only [p.g.layer,hx] using ok

def inRows (m : ℕ) (u : List Path) := ∀ x ∈ u, x.1 ≤ m

def Decided (p : Stage B) (d : Query) (m j k : ℕ) :=
  high p.g m m ∧
    ∀ u v : List Path, u.length = j → v.length = k → inRows m u → inRows m v →
      ∃ P, ∀ a, B.supports p.r a →
        (W.ask d ((u.map p.g.tag).map a) ((v.map p.g.tag).map a) ↔ P)

theorem doDecide (p : Stage B) (d : Query) (m j k : ℕ) :
    ∃ q, Sub p q ∧ Decided q d m j k := by
  obtain ⟨r,le,hi⟩ := deepen p m m
  have pairs := (labelsFinite r.g m j).prod (labelsFinite r.g m k)
  obtain ⟨q,next,eq,h⟩ := restrictMany r pairs
    (fun w P a => W.ask d (w.1.map a) (w.2.map a) ↔ P)
    (fun w s => B.decide s d w.1 w.2)
  refine ⟨q,le.trans next,by rwa [eq],?_⟩
  intro u v hu hv ru rv
  rw [eq]
  exact h (u.map r.g.tag,v.map r.g.tag) ⟨⟨u,hu,ru,rfl⟩,v,hv,rv,rfl⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}


def inside (j : Job) (z : Path) := z.1 = j.1 ∧ Cylinder j.2.1 z.2

def enough (p : Cells) (j : Job) :=
  high p j.2.2.2.1 j.2.2.2.1 ∧ ∀ x, inside j x → j.2.1.length ≤ p.width x

theorem center (j : Job) : ∃ x, inside j x := by
  refine ⟨row j.1 (fun i => j.2.1.getD i false),rfl,?_⟩
  unfold Cylinder seg
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [row,List.getD_eq_getElem?_getD]

theorem enter {j : Job} {g : Cells} {x z : Path} (big : enough g j) (cx : inside j x)
    (e : g.tag z = g.tag x) : inside j z := by
  have eq := (g.agree _ _).mp e.symm
  exact ⟨eq.1.symm.trans cx.1, (segMono (big.2 x cx) eq.2).symm.trans cx.2⟩

theorem aux_ne {j : Job} {g : Cells} {x : Path} (big : enough g j) (cx : inside j x)
    {v} (hv : Eligible j v) {z} (hz : z ∈ v) : g.tag z ≠ g.tag x := by
  intro eq
  obtain ⟨a,b⟩ := enter big cx eq
  exact (hv.2.1 _ hz).elim (fun h => h a) (fun h => h b)

theorem aux_separate {j : Job} {g : Cells} (big : enough g j)
    {v} (hv : Eligible j v) : separated g {z | z ∈ v} := by
  intro x hx y hy e
  exact hv.2.2.2 x hx y hy (((g.agree x y).mp e).mono (big.1 x (hv.2.2.1 _ hx)))

theorem enoughSub {j : Job} {p q : Stage B} (h : Sub p q) (b : enough p.g j) :
    enough q.g j :=
  ⟨fun z hz => (b.1 z hz).trans (h.growth _),fun z hz => (b.2 z hz).trans (h.growth _)⟩

theorem prepare (p : Stage B) (j : Job) : ∃ q, Sub p q ∧ enough q.g j := by
  obtain ⟨q,le,h⟩ := deepen p (max j.1 j.2.2.2.1) (max j.2.1.length j.2.2.2.1)
  exact ⟨q,le,⟨fun z hz => (le_max_right _ _).trans (h z (hz.trans (le_max_right _ _))),
    fun z hz => (le_max_left _ _).trans
      (h _ (hz.1.le.trans (le_max_left _ _)))⟩⟩

theorem disjointNames {j : Job} {g : Cells} {x : Path} (big : enough g j)
    (cx : inside j x) {v} (hv : Eligible j v) : g.tag x ∉ v.map g.tag := by
  intro mem
  obtain ⟨z,hz,e⟩ := List.mem_map.mp mem
  exact aux_ne big cx hv hz e

theorem sepUnion {j : Job} {p q : Stage B} {x : Path} {c : Fin 4 → Name}
    (big : enough p.g j) (cx : inside j x) {v} (hv : Eligible j v)
    (le : Sub p q) (free : unused p.g x c) (spr : q.g = sprout p.g x c free)
    {ys : Fin 4 → Path} (labels : ∀ i, q.g.tag (ys i) = c i) :
    separated q.g ({z | z ∈ v} ∪ Set.range ys) := by
  have outside (z) (hz : z ∈ v) (i) : q.g.tag z ≠ q.g.tag (ys i) := by
    rw [labels,spr,oldTag free (aux_ne big cx hv hz)]
    exact Ne.symm ((free.2 i).2 _)
  intro y hy z hz e
  rcases hy with hy|⟨i,rfl⟩ <;> rcases hz with hz|⟨k,rfl⟩
  · exact le.keep (aux_separate big hv) hy hz e
  · exact (outside y hy k e).elim
  · exact (outside z hz i e.symm).elim
  · rw [labels,labels] at e
    exact congrArg ys (free.1 e)

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}


def locked (p : Stage B) (j : Job) (v : List Path) :=
  ∃ (u : Fin 4 → Tape) (k n : ℕ), (∀ i, Cylinder j.2.1 (u i)) ∧
    ∀ y : Fin 4 → Tape, (∀ i, seg k (y i) = seg k (u i)) →
      ∀ q : Stage B, Sub p q → ∀ a, B.supports q.r a →
        W.fails t j.1 j.2.2.2.2 n (v.map (a ∘ q.g.tag))
          (fun i => a (q.g.tag (row j.1 (y i))))

theorem locked.mono {p q : Stage B} {j v} (h : locked p j v) (le : Sub p q) :
    locked q j v := by
  obtain ⟨u,k,n,hu,h⟩ := h
  exact ⟨u,k,n,hu,fun y hy s hs => h y hy s (le.trans hs)⟩

theorem children {g : Cells} {x : Path} {j : Job}
    (big : enough g j) (cx : inside j x) {c} (free : unused g x c) :
    ∃ (u : Fin 4 → Tape) (k : ℕ), (∀ i, Cylinder j.2.1 (u i)) ∧
      ∀ y : Fin 4 → Tape, (∀ i, seg k (y i) = seg k (u i)) →
        ∀ i, (sprout g x c free).tag (row j.1 (y i)) = c i := by
  choose u same code using fourWays x.2 (g.width x)
  refine ⟨u,g.width x + 2,fun i => (segMono (big.2 x cx) (same i)).trans cx.2,?_⟩
  intro y hy i
  have e : Same (g.width x + 2) (row j.1 (y i)) (row j.1 (u i)) := ⟨rfl,hy i⟩
  obtain ⟨a,b⟩ := (twoBits _ _ _).mp e
  have he := (g.agree _ _).mpr
    (show Same (g.width x) x (row j.1 (y i)) from
      ⟨cx.1,((a.2.trans (same i))).symm⟩)
  rw [newTag free he.symm,b]
  exact congrArg c (code i)

theorem lockOne (p : Stage B) {j : Job} (big : enough p.g j)
    (v : List Name) (ex : ∃ z, Eligible j z ∧ z.map p.g.tag = v) :
    ∃ q, Sub p q ∧ (∀ z : Path, ¬inside j z → q.g.tag z = p.g.tag z) ∧
    ∀ w, Eligible j w → w.map p.g.tag = v → locked q j w := by
  obtain ⟨x,cx⟩ := center j
  obtain ⟨z,hz,rfl⟩ := ex
  obtain ⟨q,c,n,free,spr,le,fail⟩ := refineLeaf p x j.2.2.2.2 (disjointNames big cx hz)
  have out (y) (h : p.g.tag y ≠ p.g.tag x) : q.g.tag y = p.g.tag y := by
    rw [spr,oldTag free h]
  refine ⟨q,le,fun y hy => out y fun eq => hy (enter big cx eq),?_⟩
  intro w hw e
  obtain ⟨u,k,hu,labels⟩ := children big cx free
  refine ⟨u,k,n,hu,?_⟩
  intro y hy s sub a ha
  let ys := fun i => row j.1 (y i)
  have tag (i) : q.g.tag (ys i) = c i := by rw [spr]; exact labels y hy i
  obtain ⟨b,hb,he⟩ := sub.project _ (sepUnion big cx hw le free spr tag) a ha
  have eqv : w.map (a ∘ s.g.tag) = (z.map p.g.tag).map b := by
    rw [← e,List.map_map]
    apply List.map_congr_left
    intro v hv
    rw [Function.comp_apply,Function.comp_apply,← he _ (Or.inl hv),out v (aux_ne big cx hw hv)]
  have eqc : (fun i => a (s.g.tag (ys i))) = b ∘ c := by
    funext i
    rw [← he (ys i) (Or.inr (Set.mem_range_self i)),tag]
    rfl
  rw [eqv,show (fun i => a (s.g.tag (row j.1 (y i)))) = b ∘ c from eqc,← cx.1]
  exact fail b hb

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}


theorem outside {j : Job} {v : List Path} (h : Eligible j v) (z) (hz : z ∈ v) :
    ¬inside j z := fun e => (h.2.1 _ hz).elim (fun hn => hn e.1) (fun hn => hn e.2)

theorem doJob (p : Stage B) (j : Job) : ∃ q, Sub p q ∧ ∀ v, Eligible j v → locked q j v := by
  obtain ⟨r,sub,big⟩ := prepare p j
  let U := {v | ∃ z, Eligible j z ∧ z.map r.g.tag = v}
  have fin : U.Finite := by
    apply (labelsFinite r.g j.2.2.2.1 j.2.2.1).subset
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,hz.2.2.1,rfl⟩
  have induct (S : Set (List Name)) (hs : S.Finite) (incl : S ⊆ U) :
      ∃ q, Sub r q ∧ (∀ v, Eligible j v → v.map q.g.tag = v.map r.g.tag) ∧
      ∀ v, Eligible j v → v.map r.g.tag ∈ S → locked q j v := by
    induction S,hs using Set.Finite.induction_on with
    | empty => exact ⟨r,Sub.refl r,fun _ _ => rfl,by simp⟩
    | @insert v S _ _ ih =>
      obtain ⟨q,le,eq,done⟩ := ih (fun _ hx => incl (Or.inr hx))
      obtain ⟨w,hw,ew⟩ := incl (Set.mem_insert v S)
      obtain ⟨s,le',keep,h⟩ := lockOne q (enoughSub le big) v
        ⟨w,hw,(eq w hw).trans ew⟩
      refine ⟨s,le.trans le',fun z hz =>
        (List.map_congr_left (fun y hy => keep y (outside hz y hy))).trans (eq z hz),?_⟩
      rintro z hz (ez|mem)
      · exact h _ hz ((eq z hz).trans ez)
      · exact (done _ hz mem).mono le'
  obtain ⟨q,le,_,ok⟩ := induct _ fin (Set.Subset.rfl)
  exact ⟨q,sub.trans le,fun v hv => ok _ hv ⟨v,hv,rfl⟩⟩

abbrev Request := (ℕ × ℕ) ⊕ (Query × ℕ × ℕ × ℕ) ⊕ Job

def meets (p : Stage B) : Request → Prop
  | .inl (l,n) => Frozen p l n
  | .inr (.inl (d,m,j,k)) => Decided p d m j k
  | .inr (.inr j) => ∀ v, Eligible j v → locked p j v

theorem doRequest (p : Stage B) (r : Request) : ∃ q, Sub p q ∧ meets q r := by
  rcases r with ⟨l,n⟩ | ⟨d,m,j,k⟩ | j
  · exact doFreeze p l n
  · exact doDecide p d m j k
  · exact doJob p j

structure Run (B : Pools W R t) where
  p : ℕ → Stage B
  a : ℕ → Name → A
  ok : ∀ i, B.supports (p i).r (a i)
  mono : ∀ i j, i ≤ j → Sub (p i) (p j)
  all : ∀ r, ∃ i, meets (p i) r

theorem runExists (B : Pools W R t) : Nonempty (Run B) := by
  obtain ⟨e,he⟩ := exists_surjective_nat Request
  choose step le good using fun i p => doRequest (B := B) p (e i)
  let p : ℕ → Stage B := Nat.rec (start B) step
  choose a ok using fun i => B.inhabited (p i).r
  refine ⟨⟨p,a,ok,?_,?_⟩⟩
  · intro i j hij
    induction j,hij using Nat.le_induction with
    | base => exact Sub.refl _
    | succ k _ ih => exact ih.trans (le k (p k))
  · intro r
    obtain ⟨i,rfl⟩ := he r
    exact ⟨i+1,good i (p i)⟩

def Run.assign (r : Run B) (i : ℕ) := r.a i ∘ (r.p i).g.tag

theorem Run.old (r : Run B) (i) (x) : r.assign i x ∈ W.old x.1 := by
  have h := B.bounded _ _ (r.ok i) ((r.p i).g.tag x)
  rw [(r.p i).g.layer] at h
  exact h

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}


variable {z : Path → A}

theorem single {p q : Stage B} (le : Sub p q) (x : Path) {a} (ha : B.supports q.r a) :
    ∃ b, B.supports p.r b ∧ b (p.g.tag x) = a (q.g.tag x) := by
  have hs : separated p.g {x} := fun _ hx _ hy _ =>
    (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  obtain ⟨b,hb,e⟩ := le.project {x} hs _ ha
  exact ⟨b,hb,e _ (Set.mem_singleton _)⟩

theorem Run.localRead (r : Run B) (x : Path) (n) :
    ∃ k a, ∀ y, Same k y x → eventuallyOn fun j => W.read y.1 (r.assign j y) n = a := by
  obtain ⟨i,ok⟩ := r.all (.inl (x.1,n))
  change Frozen (r.p i) x.1 n at ok
  obtain ⟨a,ha⟩ := ok x rfl
  refine ⟨(r.p i).g.width x,a,fun y near => ⟨i,?_⟩⟩
  intro j le
  have e := ((r.p i).g.agree x y).mpr near.symm
  obtain ⟨b,hb,eq⟩ := single (r.mono i j le) y (r.ok j)
  have ht := ha b hb
  rw [e,eq] at ht
  rw [near.1]
  exact ht

theorem Run.stable (r : Run B) : stabilizes W r.assign := by
  intro x n
  obtain ⟨_,a,h⟩ := r.localRead x n
  exact ⟨a,h x ⟨rfl,rfl⟩⟩

theorem Run.fine (r : Run B) (m) : ∃ i, high (r.p i).g m m := by
  obtain ⟨i,h⟩ := r.all (.inr (.inl ((0,0,0,0,0),m,0,0)))
  exact ⟨i,(show Decided (r.p i) _ _ _ _ from h).1⟩

def record (W : Setting A) (z : Path → A) (x : Tape) : Tape :=
  fun n => W.color 0 (W.read 0 (z (row 0 x)) n)

theorem Run.unique (r : Run B) (lim : LimitFacts W r.assign z) :
    Function.Injective (record W z) := by
  intro x y eq
  apply funext
  intro k
  by_contra ne
  let u := row 0 x
  let v := row 0 y
  obtain ⟨i,h⟩ := r.fine (k+1)
  have diff : (r.p i).g.tag u ≠ (r.p i).g.tag v := fun e => ne
    (segEq.mp (((r.p i).g.agree _ _).mp e).2 k
      ((Nat.lt_succ_self k).trans_le (h u (Nat.zero_le _))))
  obtain ⟨n,distinct⟩ := (r.p i).distinguish u v rfl diff
  obtain ⟨b,hb⟩ := r.stable u n
  obtain ⟨c,hc⟩ := r.stable v n
  have e : W.color u.1 (W.read u.1 (z u) n) = W.color v.1 (W.read v.1 (z v) n) :=
    congrFun eq n
  rw [lim.digits u n _ hb,lim.digits v n _ hc] at e
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k',hk⟩ := hc
  let m := max i (max j k')
  obtain ⟨a,ha,p⟩ := (r.mono i m (le_max_left _ _)).project _
    (separatePair diff) _ (r.ok m)
  have d := distinct _ ha
  have eu : a ((r.p i).g.tag u) = r.assign m u := p u (by simp)
  have ev : a ((r.p i).g.tag v) = r.assign m v := p v (by simp)
  rw [eu,ev,hj m (by unfold m; omega),hk m (by unfold m; omega)] at d
  exact d e

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}


variable {z : Path → A}

theorem Run.localAsk (r : Run B) (lim : LimitFacts W r.assign z) (d) (u v : List Path) :
    ∃ k, ∀ f : Path → Path, (∀ y, Same k (f y) y) →
      (W.ask d (u.map z) (v.map z) ↔ W.ask d ((u.map f).map z) ((v.map f).map z)) := by
  obtain ⟨m,rowBound,sep⟩ := resolution (u ++ v)
  obtain ⟨i,hd⟩ := r.all (.inr (.inl (d,m,u.length,v.length)))
  obtain ⟨hi,can⟩ := (show Decided (r.p i) d m u.length v.length from hd)
  obtain ⟨P,hP⟩ := can u v rfl rfl
    (fun y hy => rowBound _ (List.mem_append_left _ hy))
    (fun y hy => rowBound _ (List.mem_append_right _ hy))
  let g := (r.p i).g
  have distinct : separated g {y | y ∈ u ++ v} :=
    fun x hx y hy eq => sep x hx y hy (((g.agree _ _).mp eq).mono (hi _ (rowBound _ hx)))
  obtain ⟨k,hk⟩ := bound (P := fun x k => g.width x ≤ k)
    (u ++ v).finite_toSet (fun _ _ _ le h => h.trans le) (fun x _ => ⟨_,le_rfl⟩)
  have transfer (f : Path → Path) (ne : ∀ y, Same k (f y) y) :
      W.ask d ((u.map f).map z) ((v.map f).map z) ↔ P := by
    apply lim.atoms
    refine ⟨i,fun j le => ?_⟩
    have kept (x) (hx : x ∈ u ++ v) : g.tag x = g.tag (f x) :=
      (g.agree _ _).mpr ((ne x).symm.mono (hk x hx))
    have hs : separated g (f '' {y | y ∈ u ++ v}) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
      exact congrArg f (distinct hx hy ((kept _ hx).trans (eq.trans (kept _ hy).symm)))
    obtain ⟨a,ha,ea⟩ := (r.mono _ _ le).project _ hs _ (r.ok j)
    have comp (x) (hx : x ∈ u ++ v) : r.assign j (f x) = a (g.tag x) := by
      rw [kept x hx]
      exact (ea _ (Set.mem_image_of_mem _ hx)).symm
    have map (w : List Path) (sub : ∀ x ∈ w, x ∈ u ++ v) :
        (w.map f).map (r.assign j) = (w.map g.tag).map a := by
      rw [List.map_map,List.map_map]
      exact List.map_congr_left fun x hx => comp _ (sub x hx)
    dsimp only; rw [map u (fun x hx => List.mem_append_left _ hx),
      map v (fun x hx => List.mem_append_right _ hx)]
    exact hP _ ha
  have self := transfer id (fun _ => ⟨rfl,rfl⟩)
  rw [List.map_id,List.map_id] at self
  exact ⟨k,fun f hf => self.trans (transfer f hf).symm⟩

theorem Run.comparisons (r : Run B) (lim : LimitFacts W r.assign z) (e j : ℕ) (v u) :
    ∃ k, ∀ f : Path → Path, (∀ y, Same k (f y) y) →
      (W.system z).term e v ≤ (W.system z).term j u →
      (W.system z).term e (v.map f) ≤ (W.system z).term j (u.map f) := by
  obtain ⟨k,h⟩ := r.localAsk lim (0,e,j,0,0) v u
  exact ⟨k,fun f hf => (h f hf).mp⟩

theorem Run.inRange (r : Run B) (lim : LimitFacts W r.assign z) (l e : ℕ) :
    Nearby (fun x v => (W.system z).term e (x :: v) < W.L.pow (W.b.Y l) (W.b.Y l)) := by
  refine ⟨∅,fun x v => ?_⟩
  obtain ⟨k,h⟩ := r.localAsk lim (2,e,0,l,0) (x :: v) []
  exact ⟨k,fun f _ ne => h f ne⟩

theorem Run.raw (r : Run B) (lim : LimitFacts W r.assign z) (n i : ℕ) :
    Nearby (fun x _ => (W.system z).raw x n = i) := by
  refine ⟨∅,fun x _ => ?_⟩
  obtain ⟨k,a,h⟩ := r.localRead x n
  refine ⟨k,fun f _ ne => ?_⟩
  change W.read _ _ _ = i ↔ W.read _ _ _ = i
  rw [lim.digits x n a (h x ⟨rfl,rfl⟩),lim.digits (f x) n a (h _ (ne x))]

theorem Run.output (r : Run B) (lim : LimitFacts W r.assign z) (l e n : ℕ) (a : A) :
    Nearby (fun x v => (W.system z).output l e n x v = a) := by
  classical
  let E := W.system z
  by_cases ex : ∃ y v, E.output l e n y v = a
  · obtain ⟨y,u,rfl⟩ := ex
    refine ⟨(y :: u).toFinset,fun x v => ?_⟩
    obtain ⟨k,h⟩ := r.localAsk lim (1,e,e,l,n) (x::v) (y::u)
    refine ⟨k,fun f fixed ne => ?_⟩
    have eq : (y::u).map f = y::u :=
      (List.map_congr_left (fun w hw => fixed w (List.mem_toFinset.mpr hw))).trans (List.map_id _)
    have he := h f ne
    rw [eq] at he
    exact he
  · push Not at ex
    exact ⟨∅,fun x v => ⟨0,fun f _ _ => iff_of_false (ex x v) (ex (f x) (v.map f))⟩⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

variable {A R : Type} [LinearOrder A] {W : Setting A} {t : Test} {B : Pools W R t}


variable {z : Path → A}

theorem Run.sound (r : Run B) (lim : LimitFacts W r.assign z)
    (size : Cardinal.mk A ≤ Cardinal.continuum) : Sound (W.system z) := by
  have inj := r.unique lim
  let decode := Function.invFun (record W z)
  have back (x) : decode (record W z x) = x := Function.leftInverse_invFun inj _
  refine ⟨size,lim.models,lim.project,?_,?_,lim.rearrange,lim.convex,r.comparisons lim,
    r.raw lim,r.output lim,r.inRange lim⟩
  · intro J
    obtain ⟨read,ok⟩ := lim.traces J
    refine ⟨decode ∘ read,fun x hx => ?_⟩
    obtain ⟨a,ha,e⟩ := ok _ hx
    exact ⟨a,ha,(congrArg decode e).trans (back x)⟩
  · intro J a b ha hb gap
    obtain ⟨read,ok⟩ := lim.packed J a b ha hb gap
    refine ⟨decode ∘ read,fun x hx => ?_⟩
    obtain ⟨w,hw,lo,hi,e⟩ := ok _ hx
    exact ⟨w,hw,lo,hi,(congrArg decode e).trans (back x)⟩

theorem Run.wins (r : Run B) (lim : LimitFacts W r.assign z) :
    Everywhere (W.system z) t := by
  intro j v hv
  obtain ⟨i,h⟩ := r.all (.inr (.inr j))
  obtain ⟨u,k,n,hu,win⟩ := (show ∀ w, Eligible j w → locked (r.p i) j w from h) v hv
  refine ⟨u,k,n,hu,fun y hy => ?_⟩
  exact lim.tests t j.1 j.2.2.2.2 n v y
    ⟨i,fun m le => win y hy (r.p m) (r.mono i m le) _ (r.ok m)⟩

end OMA.S_mo_506403

namespace OMA.S_mo_506403

open Cardinal

theorem fromTraces {A : Type} {M : Set A} {J : Set Path} (h : plenty J) (size : #A ≤ 𝔠)
    {read : A → Tape} (all : ∀ x, row 0 x ∈ J → ∃ w ∈ M, read w = x) :
    #M = 𝔠 := by
  obtain ⟨y,inj,mem⟩ := h
  have ex (x) : ∃ a : M, read a.val = y x := by
    obtain ⟨w,hw,he⟩ := all (y x) (mem x)
    exact ⟨⟨w,hw⟩,he⟩
  choose f hf using ex
  have hi : Function.Injective f := by
    intro a b he
    apply inj
    rw [← hf,← hf,he]
  exact le_antisymm ((mk_subtype_le _).trans size)
    (card_tape ▸ mk_le_of_injective hi)

theorem negative (transfer : PrimeArithmetic) (cat : AnalyticFubini) : counterexample := by
  obtain ⟨A,R,la,W,size,⟨b⟩,ultra⟩ := transfer laws rejectable
  obtain ⟨r⟩ := runExists b
  obtain ⟨z,lim⟩ := ultra r.assign r.old r.stable
  let E := W.system z
  have h : Sound E := r.sound lim size
  have jobs : Everywhere E laws := r.wins lim
  obtain ⟨J,big,no⟩ := noCut cat h jobs
  obtain ⟨model,usual',cof⟩ := h.models J
  obtain ⟨read,hr⟩ := h.traces J
  refine ⟨A,la,E.L,E.hull J,model,usual',⟨_,(cof.2 0).2.1,(cof.2 0).1⟩,
    ⟨E.base.B,cof.1⟩,⟨fromTraces big h.size hr,?_⟩,no⟩
  intro a ha c hc gap
  obtain ⟨decode,hd⟩ := h.packed J a c ha hc gap
  exact fromTraces (M := {x ∈ E.hull J | a < x ∧ x < c}) big h.size (read := decode)
    fun x hx => by
      obtain ⟨w,hw,lo,hi,eq⟩ := hd x hx
      exact ⟨w,⟨hw,lo,hi⟩,eq⟩

end OMA.S_mo_506403

open OMA.S_mo_506403

theorem OMA.solution : type_of% @OMA.S_mo_506403.main := by
  exact ⟨rejectable,fun ht => negative ht categoryProof,fun _ _ _ _ => finiteLevelProof⟩
