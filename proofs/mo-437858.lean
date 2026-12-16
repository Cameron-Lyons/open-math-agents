import OMAStatements.S_mo_437858
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_437858

namespace Rearrange

/- The threshold at step n is the n-th rational approximation of the target.
The two counters record the first unscanned index for each sign. Zero terms
belong to the nonnegative side, so every index is eligible for exactly one
counter. -/

variable {Q : Type} [AddCommGroup Q] [LinearOrder Q]

def bit (a : ℕ → Q) (i : ℕ) : Bool := decide (0 ≤ a i)
def tally (a : ℕ → Q) (b : Bool) : ℕ → Q :=
  sum (fun i => if bit a i = b then a i else 0)

theorem tally_add (a : ℕ → Q) (b : Bool) (i : ℕ) :
    tally a b (i+1) = tally a b i + (if bit a i = b then a i else 0) := rfl

theorem pos_spec {a : ℕ → Q} {i : ℕ} (h : bit a i = true) : 0 ≤ a i :=
  of_decide_eq_true h

theorem neg_spec {a : ℕ → Q} {i : ℕ} (h : bit a i = false) : a i < 0 :=
  lt_of_not_ge (of_decide_eq_false h)

section TailBounds
variable [IsOrderedAddMonoid Q]

theorem decomposed (a : ℕ → Q) (n : ℕ) :
    sum a n + sum (fun i => |a i|) n = tally a true n + tally a true n ∧
    sum a n - sum (fun i => |a i|) n = tally a false n + tally a false n := by
  induction n with
  | zero =>
    change (0 : Q) + 0 = 0 + 0 ∧ (0 : Q) - 0 = 0 + 0
    exact ⟨rfl, by abel⟩
  | succ n ih =>
    rw [sum, sum, tally_add a true, tally_add a false]
    rw [add_add_add_comm (sum a n) (a n), add_sub_add_comm, ih.1, ih.2]
    cases h : bit a n with
    | true =>
      rw [abs_of_nonneg (pos_spec h), if_pos rfl, if_neg (by decide)]
      constructor <;> abel
    | false =>
      rw [abs_of_neg (neg_spec h), if_neg (by decide), if_pos rfl]
      constructor <;> abel

variable [AddLeftStrictMono Q] [AddRightStrictMono Q]

structure Tails (a : ℕ → Q) : Prop where
  pos : ∀ B : Q, ∃ N : ℕ, ∀ n, N ≤ n → B < tally a true n
  neg : ∀ B : Q, ∃ N : ℕ, ∀ n, N ≤ n → tally a false n < B

theorem both_tails {a : ℕ → Q} {e : Q} (ep : 0 < e)
    (hc : cauchy (sum a)) (hd : infiniteMass a) : Tails a := by
  obtain ⟨M, hM⟩ := hc e ep
  constructor
  · intro B
    obtain ⟨N, hN⟩ := hd (B + B - (sum a M - e))
    refine ⟨max M N, fun n hn => ?_⟩
    have h1 : sum a M - e < sum a n :=
      sub_lt_iff_lt_add.mpr (hM M n le_rfl (le_trans (le_max_left _ _) hn))
    have h2 := hN n (le_trans (le_max_right _ _) hn)
    have hh := add_lt_add h1 h2
    rw [(decomposed a n).1, add_sub_cancel] at hh
    exact lt_of_not_ge fun h => (not_le.mpr hh) (add_le_add h h)
  · intro B
    obtain ⟨N, hN⟩ := hd (sum a M + e - (B+B))
    refine ⟨max M N, fun n hn => ?_⟩
    have h1 := hM n M (le_trans (le_max_left _ _) hn) le_rfl
    have h2 := hN n (le_trans (le_max_right _ _) hn)
    have hh : sum a n - sum (fun i => |a i|) n < B + B :=
      sub_lt_iff_lt_add.mpr (lt_trans h1 (sub_lt_iff_lt_add'.mp h2))
    rw [(decomposed a n).2] at hh
    exact lt_of_not_ge fun h => (not_le.mpr hh) (add_le_add h h)

end TailBounds

theorem search {a : ℕ → Q} (h : Tails a) (b : Bool) (i : ℕ) :
    ∃ n, i ≤ n ∧ bit a n = b := by
  have gap : ∀ n, i ≤ n → (∃ j, i ≤ j ∧ bit a j = b) ∨ tally a b n = tally a b i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact Or.inr rfl
    | succ n hn ih =>
      rcases ih with hhit | hsame
      · exact Or.inl hhit
      by_cases hb : bit a n = b
      · exact Or.inl ⟨n, hn, hb⟩
      · exact Or.inr (by rw [tally_add, if_neg hb, add_zero, hsame])
  cases b with
  | true =>
    obtain ⟨m, hm⟩ := h.pos (tally a true i)
    exact (gap (max i m) (le_max_left _ _)).resolve_right
      (ne_of_gt (hm _ (le_max_right _ _)))
  | false =>
    obtain ⟨m, hm⟩ := h.neg (tally a false i)
    exact (gap (max i m) (le_max_left _ _)).resolve_right
      (ne_of_lt (hm _ (le_max_right _ _)))

section Scan

variable {a : ℕ → Q} (h : Tails a) (q : ℕ → Q)

section

def pick (b : Bool) (i : ℕ) := Nat.find (search h b i)

theorem picks (b : Bool) (i : ℕ) :
    i ≤ pick h b i ∧ bit a (pick h b i) = b :=
  Nat.find_spec (search h b i)

theorem pick_add (b : Bool) (i : ℕ) :
    tally a b (pick h b i + 1) = tally a b i + a (pick h b i) := by
  have hs : ∀ n, i ≤ n → n ≤ pick h b i → tally a b n = tally a b i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ n hn ih =>
      intro hn'
      have hnbit : bit a n ≠ b := fun hbit =>
        Nat.find_min (search h b i) hn' ⟨hn,hbit⟩
      rw [tally_add, if_neg hnbit, add_zero, ih (Nat.le_of_succ_le hn')]
  rw [tally_add, if_pos (picks h b i).2, hs _ (picks h b i).1 le_rfl]

def balance (a : ℕ → Q) (s : Bool → ℕ) :=
  tally a true (s true) + tally a false (s false)

def walk : ℕ → Bool → ℕ
  | 0 => fun _ => 0
  | n+1 => fun b =>
    if b = decide (balance a (walk n) ≤ q n)
    then pick h b (walk n b) + 1 else walk n b

def value (n : ℕ) := balance a (walk h q n)
def dir (n : ℕ) := decide (value h q n ≤ q n)
def order (n : ℕ) := pick h (dir h q n) (walk h q n (dir h q n))

theorem step (n : ℕ) (b : Bool) :
    walk h q (n+1) b = if b = dir h q n then order h q n + 1 else walk h q n b := by
  change (if b = dir h q n then pick h b (walk h q n b) + 1 else walk h q n b) = _
  by_cases hb : b = dir h q n
  · rw [hb, if_pos rfl, if_pos rfl]; rfl
  · rw [if_neg hb, if_neg hb]

theorem active (n : ℕ) :
    walk h q n (dir h q n) ≤ order h q n ∧ bit a (order h q n) = dir h q n :=
  picks h _ _

theorem jump (n : ℕ) :
    value h q (n+1) = value h q n + a (order h q n) := by
  unfold value balance
  rw [step, step]
  unfold order
  cases hd : dir h q n with
  | false => rw [if_neg (by decide), if_pos rfl, pick_add, add_assoc]
  | true => rw [if_pos rfl, if_neg (by decide), pick_add, add_right_comm]

theorem moves (n : ℕ) {b : Bool} (hb : b = dir h q n) :
    walk h q n b < walk h q (n+1) b := by
  subst b
  rw [step, if_pos rfl]
  exact Nat.lt_succ_of_le (active h q n).1

theorem forward (b : Bool) {n m : ℕ} (hn : n ≤ m) :
    walk h q n b ≤ walk h q m b := by
  induction m, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    by_cases hm : b = dir h q m
    · exact ih.trans (moves h q m hm).le
    · rw [step, if_neg hm]; exact ih

theorem inject (i j : ℕ) (hij : i < j) : order h q i ≠ order h q j := by
  intro heq
  have hd : dir h q i = dir h q j :=
    (active h q i).2.symm.trans ((congrArg (bit a) heq).trans (active h q j).2)
  have hlt := forward h q (dir h q j) hij
  rw [step, if_pos hd.symm, heq] at hlt
  exact Nat.not_succ_le_self _ (hlt.trans (active h q j).1)

theorem covers (i n : ℕ) (hi : i < walk h q n (bit a i)) :
    ∃ j, order h q j = i := by
  induction n with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rcases Nat.lt_or_ge i (walk h q n (bit a i)) with hlt | hge
    · exact ih hlt
    rw [step] at hi
    by_cases hd : bit a i = dir h q n
    · rw [if_pos hd] at hi
      rw [hd] at hge
      exact ⟨n, Nat.le_antisymm (Nat.find_min' (search h _ _) ⟨hge,hd⟩)
        (Nat.le_of_lt_succ hi)⟩
    · rw [if_neg hd] at hi
      exact (Nat.not_lt_of_ge hge hi).elim

/-- Either there is another step on side b, or after d steps the opposite
counter has reached at least d while this counter has stayed fixed. -/
theorem wait_or_move (b : Bool) (n d : ℕ) :
    (∃ j, n ≤ j ∧ b = dir h q j) ∨
      (walk h q (n+d) b = walk h q n b ∧ d ≤ walk h q (n+d) (!b)) := by
  induction d with
  | zero => exact Or.inr ⟨rfl, Nat.zero_le _⟩
  | succ d ih =>
    rcases ih with hhit | ⟨hsame, hfar⟩
    · exact Or.inl hhit
    by_cases hb : b = dir h q (n+d)
    · exact Or.inl ⟨_, Nat.le_add_right _ _, hb⟩
    have hother : (!b) = dir h q (n+d) := by
      cases b <;> cases hd : dir h q (n+d) <;> first | rfl | exact (hb hd.symm).elim
    refine Or.inr ⟨?_, le_trans (Nat.succ_le_succ hfar) (moves h q _ hother)⟩
    rw [Nat.add_succ, step, if_neg hb, hsame]

end

section
variable [AddLeftStrictMono Q] [AddRightStrictMono Q]

/-- Finite search suffices to see either side again. If the requested
side stays fixed, the opposite sum forces the required comparison. -/
theorem future {e : Q} (ep : 0 < e) (hc : cauchy q) (b : Bool) (n : ℕ) :
    ∃ j, n ≤ j ∧ b = dir h q j := by
  obtain ⟨M, hM⟩ := hc e ep
  cases b with
  | true =>
    obtain ⟨N, hN⟩ := h.neg (q M - e - tally a true (walk h q n true))
    let d := max M N
    rcases wait_or_move h q true n d with hhit | ⟨hsame, hfar⟩
    · exact hhit
    have hbound := hN _ (le_trans (le_max_right M N) hfar)
    have ht := hM M (n+d) le_rfl (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
    have hv : value h q (n+d) < q (n+d) := by
      unfold value balance
      rw [hsame]
      exact lt_trans (lt_sub_iff_add_lt'.mp hbound) (sub_lt_iff_lt_add.mpr ht)
    exact ⟨n+d, Nat.le_add_right _ _, (decide_eq_true hv.le).symm⟩
  | false =>
    obtain ⟨N, hN⟩ := h.pos (q M + e - tally a false (walk h q n false))
    let d := max M N
    rcases wait_or_move h q false n d with hhit | ⟨hsame, hfar⟩
    · exact hhit
    have hbound := hN _ (le_trans (le_max_right M N) hfar)
    have ht := hM (n+d) M (le_trans (le_max_left _ _) (Nat.le_add_left _ _)) le_rfl
    have hv : q (n+d) < value h q (n+d) := by
      unfold value balance
      rw [hsame]
      exact lt_trans ht (sub_lt_iff_lt_add.mp hbound)
    exact ⟨n+d, Nat.le_add_right _ _, (decide_eq_false (not_le.mpr hv)).symm⟩

theorem large {e : Q} (ep : 0 < e) (hc : cauchy q) (b : Bool) (i : ℕ) :
    ∃ n, i ≤ walk h q n b := by
  induction i with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm, hb⟩ := future h q ep hc b n
    exact ⟨m+1, Nat.lt_of_le_of_lt (hn.trans (forward h q b hm)) (moves h q m hb)⟩

theorem bij {e : Q} (ep : 0 < e) (hc : cauchy q) :
    Function.Bijective (order h q) := by
  constructor
  · intro i j heq
    rcases Nat.lt_trichotomy i j with hlt | he | hgt
    · exact (inject h q i j hlt heq).elim
    · exact he
    · exact (inject h q j i hgt heq.symm).elim
  · intro i
    obtain ⟨n, hn⟩ := large h q ep hc (bit a i) (i+1)
    exact covers h q i n hn

end

theorem sum_order (n : ℕ) : sum (a ∘ order h q) n = value h q n := by
  induction n with
  | zero => exact (zero_add 0).symm
  | succ n ih => rw [sum, ih, jump]; rfl

variable [IsOrderedAddMonoid Q] [AddLeftStrictMono Q] [AddRightStrictMono Q]

/-- Each late nonnegative step establishes the upper bound and each late
negative step establishes the lower bound. In either case the bound persists
through all subsequent steps. -/
theorem tracks {e : Q} (ep : 0 < e) (hc : cauchy q) (ha : cauchy (sum a))
    (fine : ∀ ε : Q, 0 < ε → ∃ d : Q, 0 < d ∧ d+d < ε) :
    reaches (a ∘ order h q) q := by
  intro ε he
  obtain ⟨d, hd, hdd⟩ := fine ε he
  obtain ⟨I,hI⟩ := ha d hd
  obtain ⟨N,hN⟩ := hc d hd
  obtain ⟨u,hu⟩ := large h q ep hc true I
  obtain ⟨v,hv⟩ := large h q ep hc false I
  let B := max N (max u v)
  have nq : N ≤ B := le_max_left _ _
  have small (m : ℕ) (hm : B ≤ m) :
      a (order h q m) < d ∧ 0 < a (order h q m) + d := by
    let i := order h q m
    have hi : I ≤ i := by
      apply Nat.le_trans _ (active h q m).1
      cases dir h q m with
      | true => exact hu.trans (forward h q _ ((le_max_left _ _).trans
          ((le_max_right _ _).trans hm)))
      | false => exact hv.trans (forward h q _ ((le_max_right _ _).trans
          ((le_max_right _ _).trans hm)))
    have hsucc := Nat.le_succ_of_le hi
    have hup := hI (i+1) i hsucc hi
    have hlo := hI i (i+1) hi hsucc
    rw [sum] at hup
    rw [sum, add_assoc] at hlo
    exact ⟨lt_of_add_lt_add_left hup, pos_of_lt_add_right hlo⟩
  have upper (m n : ℕ) (hm : B ≤ m) (hn : B ≤ n) (hb : true = dir h q m) :
      value h q (m+1) < q n + ε := by
    have hs : value h q m ≤ q m := of_decide_eq_true hb.symm
    rw [jump]
    calc
      _ < q m + d := add_lt_add_of_le_of_lt hs (small m hm).1
      _ < q n + d + d := add_lt_add_left (hN m n (nq.trans hm) (nq.trans hn)) _
      _ < q n + ε := by rw [add_assoc]; exact add_lt_add_right hdd _
  have lower (m n : ℕ) (hm : B ≤ m) (hn : B ≤ n) (hb : false = dir h q m) :
      q n < value h q (m+1) + ε := by
    have hs : q m < value h q m := lt_of_not_ge (of_decide_eq_false hb.symm)
    have ht : value h q m < value h q (m+1) + d := by
      rw [jump, add_assoc]
      exact lt_add_of_pos_right _ (small m hm).2
    calc
      _ < q m + d := hN n m (nq.trans hn) (nq.trans hm)
      _ < value h q (m+1) + d + d := add_lt_add_left (lt_trans hs ht) _
      _ < value h q (m+1) + ε := by rw [add_assoc]; exact add_lt_add_right hdd _
  obtain ⟨p,hp,hbp⟩ := future h q ep hc true B
  obtain ⟨r,hr,hbr⟩ := future h q ep hc false B
  refine ⟨max (p+1) (r+1), ?_⟩
  intro m n hm hn
  have hpn : p+1 ≤ n := (le_max_left _ _).trans hn
  have hbn := hp.trans (Nat.le_of_succ_le hpn)
  rw [sum_order]
  constructor
  · have hpm : p+1 ≤ m := (le_max_left _ _).trans hm
    clear hm
    induction m, hpm using Nat.le_induction with
    | base => exact upper p n hp hbn hbp
    | succ k hk ih =>
      cases hb : dir h q k with
      | true => exact upper k n (hp.trans (Nat.le_of_succ_le hk)) hbn hb.symm
      | false =>
        rw [jump]
        exact lt_trans (add_lt_of_neg_right _ (neg_spec ((active h q k).2.trans hb))) ih
  · have hrm : r+1 ≤ m := (le_max_right _ _).trans hm
    clear hm
    induction m, hrm using Nat.le_induction with
    | base => exact lower r n hr hbn hbr
    | succ k hk ih =>
      cases hb : dir h q k with
      | false => exact lower k n (hr.trans (Nat.le_of_succ_le hk)) hbn hb.symm
      | true =>
        rw [jump]
        exact lt_of_lt_of_le ih (add_le_add_left
          (le_add_of_nonneg_right (pos_spec ((active h q k).2.trans hb))) _)
end Scan

theorem affirmative : RationalGoal := by
  intro Q _ _ _ _ _ hp fine a q ha hd hq
  obtain ⟨e, he⟩ := hp
  have h := both_tails he ha hd
  exact ⟨order h q, bij h q he hq, tracks h q he hq ha fine⟩


end Rearrange

namespace Rearrange.Twin

theorem parity (i : ℕ) : ∃ j : ℕ, i = 2*j ∨ i = 2*j+1 := by
  refine ⟨i / 2, ?_⟩
  have h := (Nat.div_add_mod i 2).symm
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · rw [h0, Nat.add_zero] at h
    exact Or.inl h
  · rw [h1] at h
    exact Or.inr h

theorem largeParity (i j N : ℕ) (h : 2*N ≤ i)
    (e : i = 2*j ∨ i = 2*j+1) : N ≤ j := by
  have upper : i < 2*(j+1) := by
    rw [Nat.mul_succ]
    rcases e with rfl | rfl
    · exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  rcases Nat.lt_or_ge j N with hj | hj
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ hj) h) upper)
  exact hj

variable {K : Type} [CommRing K]

theorem pairedEven (a : ℕ → K) (j : ℕ) : paired a (2*j) = a j := by
  unfold paired
  rw [if_pos (Nat.mul_mod_right 2 j), Nat.mul_div_cancel_left j (by decide)]

theorem pairedOdd (a : ℕ → K) (j : ℕ) : paired a (2*j+1) = -a j := by
  unfold paired
  rw [Nat.mul_add_mod, if_neg (show 1 % 2 ≠ 0 by decide),
    Nat.mul_add_div (show 2 > 0 by decide)]
  rfl

theorem sumEven (a : ℕ → K) (j : ℕ) : sum (paired a) (2*j) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, sum, sum, pairedOdd, pairedEven, ih, zero_add, add_neg_cancel]

theorem sumAdd (f g : ℕ → K) (n : ℕ) :
    sum (fun j => f j + g j) n = sum f n + sum g n := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => rw [sum, sum, sum, ih, add_add_add_comm]

theorem sumZero (f : ℕ → K) (n : ℕ) (h : ∀ i, i < n → f i = 0) : sum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n), zero_add]

theorem sumAtom (f : ℕ → K) (i n : ℕ) (h : i < n) :
    sum (fun j => if i = j then f j else 0) n = f i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i h)
  | succ n ih =>
    rw [sum]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | rfl
    · rw [ih lt, if_neg (Nat.ne_of_lt lt), add_zero]
    rw [if_pos rfl, sumZero _ _ (fun j hj => if_neg (Nat.ne_of_gt hj)), zero_add]

/-- Contribution of one original index to the first m rearranged terms. -/
def piece (f : ℕ → K) (σ : ℕ → ℕ) (m i : ℕ) : K :=
  sum (fun j => if σ j = i then f i else 0) m

theorem hit (f : ℕ → K) (σ : ℕ → ℕ) (inj : Function.Injective σ)
    (m i j : ℕ) (lt : j < m) (eq : σ j = i) : piece f σ m i = f i := by
  unfold piece
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero j lt)
  | succ m ih =>
    rw [sum]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | rfl
    · have ne : σ m ≠ i := fun he => Nat.ne_of_lt h (inj (eq.trans he.symm))
      rw [ih h, if_neg ne, add_zero]
    rw [if_pos eq, sumZero _ _ (fun k hk =>
      if_neg (fun ek => Nat.ne_of_lt hk (inj (ek.trans eq.symm)))), zero_add]

theorem pieceCases (f : ℕ → K) (σ : ℕ → ℕ) (inj : Function.Injective σ)
    (m i : ℕ) : piece f σ m i = 0 ∨ piece f σ m i = f i := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    by_cases hm : σ m = i
    · exact Or.inr (hit f σ inj _ i m (Nat.lt_succ_self _) hm)
    have eq : piece f σ (m+1) i = piece f σ m i := by
      unfold piece
      rw [sum, if_neg hm, add_zero]
    rw [eq]
    exact ih

theorem regroup (f : ℕ → K) (σ : ℕ → ℕ) (m n : ℕ) (h : ∀ j, j < m → σ j < n) :
    sum (piece f σ m) n = sum (f ∘ σ) m := by
  induction m with
  | zero =>
    exact sumZero _ _ (fun _ _ => rfl)
  | succ m ih =>
    change sum (fun i => piece f σ m i + (if σ m = i then f i else 0)) n = _
    rw [sumAdd, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      sumAtom f (σ m) n (h m (Nat.lt_succ_self m))]
    rfl

theorem covered (σ : ℕ → ℕ) (surj : Function.Surjective σ) (n : ℕ) :
    ∃ M : ℕ, ∀ m, M ≤ m → ∀ i, i < n → ∃ j, j < m ∧ σ j = i := by
  induction n with
  | zero => exact ⟨0, fun _ _ i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨j, hj⟩ := surj n
    refine ⟨max M (j+1), ?_⟩
    intro m hm i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · exact hM m (Nat.le_trans (Nat.le_max_left _ _) hm) i lt
    exact ⟨j, Nat.le_trans (Nat.le_max_right _ _) hm, hj⟩

theorem enclosed (σ : ℕ → ℕ) (m N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ j, j < m → σ j < 2*n := by
  induction m with
  | zero => exact ⟨N, Nat.le_refl _, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨n, hn, h⟩ := ih
    refine ⟨max n (σ m+1), Nat.le_trans hn (Nat.le_max_left _ _), ?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · exact Nat.lt_of_lt_of_le (h j lt) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
    rw [Nat.two_mul]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)


theorem Near.flip [PartialOrder K] {x y b : K} (h : Near x y b) : Near y x b := ⟨h.2, h.1⟩

theorem sumEq (f g : ℕ → K) (n : ℕ) (eq : ∀ j, j < n → f j = g j) :
    sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih (fun j hj => eq j (Nat.lt_succ_of_lt hj)), eq n (Nat.lt_succ_self _)]

theorem rationalPair (Q : K → Prop) (add : ∀ x y, Q x → Q y → Q (x+y))
    (zero : Q 0) (neg : ∀ x, Q x → Q (-x))
    (u : ℕ → K) (uq : ∀ j, Q (u j)) (σ : ℕ → ℕ) (m : ℕ) :
    Q (sum (paired u ∘ σ) m) := by
  induction m with
  | zero => exact zero
  | succ m ih =>
    refine add _ _ ih ?_
    change Q (paired u (σ m))
    unfold paired
    split
    · exact uq _
    · exact neg _ (uq _)

theorem errorIdentity (u c : ℕ → K) (t : K) (σ : ℕ → ℕ) (m : ℕ) :
    sum (paired (fun j => u j * (t*c j - 1)) ∘ σ) m =
      t * sum (paired (fun j => u j * c j) ∘ σ) m - sum (paired u ∘ σ) m := by
  have part (i : ℕ) : paired (fun j => u j * (t*c j - 1)) i =
      t * paired (fun j => u j * c j) i - paired u i := by
    obtain ⟨j, eq⟩ := parity i
    rcases eq with rfl | rfl
    · rw [pairedEven, pairedEven, pairedEven]
      ring
    rw [pairedOdd, pairedOdd, pairedOdd]
    ring
  induction m with
  | zero =>
    rw [sum, sum, sum, mul_zero, sub_zero]
  | succ m ih =>
    rw [sum, sum, sum, ih, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      part (σ m)]
    ring

variable [PartialOrder K] [IsOrderedRing K]

theorem Near.same {x b : K} (h : 0 ≤ b) : Near x x b :=
  ⟨le_add_of_nonneg_right h, le_add_of_nonneg_right h⟩

theorem Near.negative {x y b : K} (h : Near x y b) : Near (-x) (-y) b := by
  constructor
  · exact (sub_le_iff_le_add.mp (by
      rw [show -x - b = -(x+b) by ring]
      exact neg_le_neg h.2))
  · exact (sub_le_iff_le_add.mp (by
      rw [show -y - b = -(y+b) by ring]
      exact neg_le_neg h.1))

theorem Near.add {x y z a b c : K} (h : Near x y a) (g : Near z b c) :
    Near (x+z) (y+b) (a+c) := by
  constructor
  · rw [add_add_add_comm y b a c]
    exact add_le_add h.1 g.1
  · rw [add_add_add_comm x z a c]
    exact add_le_add h.2 g.2

theorem Near.extend {x y a b : K} (h : Near x y a) (le : a ≤ b) : Near x y b :=
  ⟨le_trans h.1 (add_le_add le_rfl le), le_trans h.2 (add_le_add le_rfl le)⟩

theorem Near.join {x y z a b : K} (h : Near x y a) (g : Near y z b) :
    Near x z (a+b) := by
  constructor
  · have t : x ≤ (z+b)+a := le_trans h.1 (add_le_add g.1 le_rfl)
    rw [show (z+b)+a = z+(a+b) by ring] at t
    exact t
  · rw [← add_assoc]
    exact le_trans g.2 (add_le_add h.2 le_rfl)

theorem Near.scale {x y a z : K} (h : Near x y a) (hz : 0 ≤ z) :
    Near (z*x) (z*y) (z*a) := by
  constructor
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h.1 hz
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h.2 hz

theorem Near.contract {x y a z : K} (h : Near x y a) (hz : 0 ≤ z) (hz1 : z ≤ 1) (ha : 0 ≤ a) :
    Near (z*x) (z*y) a :=
  (h.scale hz).extend (le_trans (mul_le_mul_of_nonneg_right hz1 ha) (one_mul a).le)

theorem Near.minus {x y a : K} (h : Near x y a) : Near (x-y) 0 a := by
  have t := h.add (Near.same (x := -y) (le_refl (0 : K)))
  rw [add_neg_cancel, add_zero, ← sub_eq_add_neg] at t
  exact t

theorem Near.ofMinus {x y a : K} (h : Near (x-y) 0 a) : Near x y a := by
  have t := h.add (Near.same (x := y) (le_refl (0 : K)))
  rw [zero_add, add_zero, sub_add_cancel] at t
  exact t


theorem pairBound (e : ℕ → K) (σ : ℕ → ℕ) (inj : Function.Injective σ)
    (m j : ℕ) (b : K) (hb : 0 ≤ b) (he : Near (e j) 0 b) :
    Near (piece (paired e) σ m (2*j) + piece (paired e) σ m (2*j+1)) 0 b := by
  rcases pieceCases (paired e) σ inj m (2*j) with h | h <;>
    rcases pieceCases (paired e) σ inj m (2*j+1) with g | g <;> rw [h, g]
  · rw [zero_add]
    exact Near.same hb
  · rw [zero_add, pairedOdd]
    have t := he.negative
    rw [neg_zero] at t
    exact t
  · rw [add_zero, pairedEven]
    exact he
  · rw [pairedEven, pairedOdd, add_neg_cancel]
    exact Near.same hb

/-- The first N complete pairs cancel. For each subsequent pair there is
only one possible uncancelled contribution of either sign. -/
theorem tailBound (r e : ℕ → K) (dec : ∀ j, r (j+1) ≤ r j)
    (he : ∀ j, Near (e j) 0 (r j - r (j+1))) (σ : ℕ → ℕ)
    (inj : Function.Injective σ) (m N : ℕ)
    (doneN : ∀ i, i < 2*N → ∃ j, j < m ∧ σ j = i) (n : ℕ) (large : N ≤ n) :
    Near (sum (piece (paired e) σ m) (2*n)) 0 (r N - r n) := by
  induction n, large using Nat.le_induction with
  | base =>
    have eq : ∀ i, i < 2*N → piece (paired e) σ m i = paired e i := by
      intro i hi
      obtain ⟨j, hj, eq⟩ := doneN i hi
      exact hit _ _ inj _ _ j hj eq
    rw [sumEq _ _ _ eq, sumEven, sub_self]
    exact Near.same le_rfl
  | succ n _ ih =>
    have hn := pairBound e σ inj m n _ (sub_nonneg.mpr (dec n)) (he n)
    have step := ih.add hn
    rw [zero_add, show r N - r n + (r n - r (n+1)) = r N - r (n+1) by ring] at step
    rw [Nat.mul_succ, sum, sum, add_assoc]
    exact step

theorem vanishes (ε r e : ℕ → K) (nonneg : ∀ j, 0 ≤ r j)
    (dec : ∀ j, r (j+1) ≤ r j) (lim : HasLimit ε r 0)
    (he : ∀ j, Near (e j) 0 (r j - r (j+1))) (σ : ℕ → ℕ)
    (bij : Function.Bijective σ) : HasLimit ε (sum (paired e ∘ σ)) 0 := by
  intro k
  obtain ⟨N, hN⟩ := lim k
  obtain ⟨M, hM⟩ := covered σ bij.2 (2*N)
  refine ⟨M, ?_⟩
  intro m hm
  obtain ⟨n, hn, h⟩ := enclosed σ m N
  have le : r N ≤ ε k := by
    have h' := (hN N le_rfl).1
    rw [zero_add] at h'
    exact h'
  rw [← regroup _ _ _ (2*n) h]
  exact (tailBound r e dec he σ bij.1 m N (hM m hm) n hn).extend
    (le_trans (sub_le_self _ (nonneg n)) le)


theorem cantorPair (Q : K → Prop) (neg : ∀ x, Q x → Q (-x))
    (mul : ∀ x y, Q x → Q y → Q (x*y)) (ε : ℕ → K) (ep : ∀ k, 0 ≤ ε k)
    (u c : ℕ → K) (hu : ∀ j, Q (u j) ∧ 0 ≤ u j ∧ u j ≤ 1)
    (hc : ∀ j, Cantor Q ε (c j)) (i : ℕ) :
    Cantor Q ε (paired (fun j => u j * c j) i) := by
  obtain ⟨j, eq⟩ := parity i
  obtain ⟨q, hq, lim⟩ := hc j
  have h : HasLimit ε (fun n => u j * q n) (u j * c j) := by
    intro k
    obtain ⟨N, hN⟩ := lim k
    exact ⟨N, fun n hn => (hN n hn).contract (hu j).2.1 (hu j).2.2 (ep k)⟩
  rcases eq with rfl | rfl
  · rw [pairedEven]
    exact ⟨_, fun n => mul _ _ (hu j).1 (hq n), h⟩
  rw [pairedOdd]
  refine ⟨fun n => -(u j * q n), fun n => neg _ (mul _ _ (hu j).1 (hq n)), ?_⟩
  intro k
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => (hN n hn).negative⟩

theorem startsZero (ε u c : ℕ → K) (ep : ∀ k, 0 ≤ ε k)
    (half : ∀ k, ε (k+1) + ε (k+1) ≤ ε k)
    (up : ∀ j, 0 ≤ u j) (lim : HasLimit ε u 0)
    (hc : ∀ j, 1 ≤ c j ∧ c j ≤ 1+1) :
    HasLimit ε (sum (paired (fun j => u j * c j))) 0 := by
  intro k
  obtain ⟨N, hN⟩ := lim (k+1)
  refine ⟨2*N, ?_⟩
  intro i hi
  obtain ⟨j, eq⟩ := parity i
  have hj := largeParity _ _ _ hi eq
  rcases eq with rfl | rfl
  · rw [sumEven]
    exact Near.same (ep k)
  rw [sum, sumEven, pairedEven, zero_add]
  have le := (hN j hj).1
  rw [zero_add] at le
  have nn : 0 ≤ u j * c j := mul_nonneg (up j) (le_trans zero_le_one (hc j).1)
  constructor
  · rw [zero_add]
    refine le_trans (mul_le_mul_of_nonneg_left (hc j).2 (up j)) ?_
    rw [mul_add, mul_one]
    exact le_trans (add_le_add le le) (half k)
  exact add_nonneg nn (ep k)

theorem grows (u c : ℕ → K) (up : ∀ j, 0 ≤ u j) (div : Diverges u)
    (hc : ∀ j, 1 ≤ c j) :
    ∃ b : ℕ → K, (∀ i, 0 ≤ b i ∧
      (paired (fun j => u j * c j) i = b i ∨ paired (fun j => u j * c j) i = -b i)) ∧
      Diverges b := by
  let b := fun i => u (i/2) * c (i/2)
  have ub (i : ℕ) : u (i/2) ≤ b i := by
    have h := mul_le_mul_of_nonneg_left (hc (i/2)) (up (i/2))
    rw [mul_one] at h
    exact h
  have nn (i : ℕ) : 0 ≤ b i := le_trans (up _) (ub i)
  refine ⟨b, ?_, ?_⟩
  · intro i
    refine ⟨nn i, ?_⟩
    unfold paired
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have cmp (j : ℕ) : sum u j ≤ sum b (2*j) := by
    induction j with
    | zero => exact le_refl _
    | succ j ih =>
      have h := ub (2*j)
      rw [Nat.mul_div_cancel_left j (by decide)] at h
      rw [Nat.mul_succ, sum, sum, sum]
      exact le_trans (add_le_add ih h) (le_add_of_nonneg_right (nn (2*j+1)))
  intro B
  obtain ⟨N, hN⟩ := div B
  refine ⟨2*N, ?_⟩
  intro i hi
  obtain ⟨j, eq⟩ := parity i
  have h := le_trans (hN j (largeParity _ _ _ hi eq)) (cmp j)
  rcases eq with rfl | rfl
  · exact h
  rw [sum]
  exact le_trans h (le_add_of_nonneg_right (nn _))

theorem negative : NegativeGoal := by
  intro K _ _ _ Q zero add neg mul ε ep half u hu lim div t tp t1 r c rp dec rl hc err
  have up (j : ℕ) := (hu j).2.1
  refine ⟨cantorPair Q neg mul ε ep u c hu (fun j => (hc j).1),
    startsZero ε u c ep half up lim (fun j => (hc j).2),
    grows u c up div (fun j => (hc j).2.1), ?_⟩
  intro σ bij conv
  refine ⟨sum (paired u ∘ σ), rationalPair Q add zero neg u (fun j => (hu j).1) σ, ?_⟩
  have he (j : ℕ) : Near (u j * (t * c j - 1)) 0 (r j - r (j+1)) := by
    have h := (err j).minus.contract (up j) (hu j).2.2 (sub_nonneg.mpr (dec j))
    rw [mul_zero] at h
    exact h
  have hz := vanishes ε r _ rp dec rl he σ bij
  intro k
  obtain ⟨M, hM⟩ := hz (k+1)
  obtain ⟨N, hN⟩ := conv (k+1)
  refine ⟨max M N, ?_⟩
  intro n hn
  have diff := hM n (Nat.le_trans (Nat.le_max_left _ _) hn)
  rw [errorIdentity] at diff
  have main := (hN n (Nat.le_trans (Nat.le_max_right _ _) hn)).contract tp t1 (ep _)
  rw [mul_one] at main
  exact ((Near.ofMinus diff).flip.join main).extend (half k)


end Rearrange.Twin

end OMA.S_mo_437858

theorem OMA.solution : type_of% @OMA.S_mo_437858.main := by
  exact ⟨OMA.S_mo_437858.Rearrange.affirmative, OMA.S_mo_437858.Rearrange.Twin.negative⟩
