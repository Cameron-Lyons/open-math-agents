import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common colours in a random vertex and colour reservoir

A finite route to the common-neighbour input of Montgomery, Pokrovskiy and
Sudakov, *A proof of Ringel's conjecture*, Lemma 3.16. Fix two anchors and one
witness neighbour per colour at each anchor. Injections on each side give a
large subfamily using disjoint physical coins, even if the two witnesses for
one colour happen to coincide.
-/
namespace KotzigReservoir
open Finset

/-- Greedy packing with an upper bound on the number removed at each choice. -/
private theorem packing {I : Type*} [DecidableEq I] (s : Finset I) (R : I → I → Prop)
    [DecidableRel R] (self : ∀ i, R i i) (sym : ∀ i j, R i j → R j i) (b : ℕ)
    (load : ∀ i ∈ s, (s.filter (R i)).card ≤ b) :
    ∃ u ⊆ s, s.card ≤ b*u.card ∧ ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬ R i j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      let B := s.filter (R i)
      let D := s \ B
      have ib : i ∈ B := mem_filter.mpr ⟨hi,self i⟩
      have idn : i ∉ D := fun h => (mem_sdiff.mp h).2 ib
      have ds : D ⊂ s := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset,fun h => idn (h ▸ hi)⟩
      obtain ⟨u,ud,hu,p⟩ := ih D ds (fun j hj => (card_le_card
        (filter_subset_filter _ sdiff_subset)).trans (load j (sdiff_subset hj)))
      have iu : i ∉ u := fun h => idn (ud h)
      have fresh {j} (hj : j ∈ u) : ¬ R i j := fun h =>
        (mem_sdiff.mp (ud hj)).2 (mem_filter.mpr ⟨sdiff_subset (ud hj),h⟩)
      refine ⟨insert i u,insert_subset hi (ud.trans sdiff_subset),?_,?_⟩
      · rw [card_insert_of_notMem iu,Nat.mul_add,Nat.mul_one]
        have he := card_sdiff_add_card_eq_card (filter_subset (R i) s)
        change D.card + B.card = s.card at he
        have hb := load i hi
        change B.card ≤ b at hb
        omega
      · intro j hj k hk ne
        by_cases ej : j = i
        · subst j
          exact fresh ((mem_insert.mp hk).resolve_left (Ne.symm ne))
        · have ju := (mem_insert.mp hj).resolve_left ej
          rcases mem_insert.mp hk with ek|ku
          · subst k; exact fun h => fresh ju (sym _ _ h)
          · exact p _ ju _ ku ne
    · simp_all

/-- The footprints of at least a third of the colours are mutually disjoint.
A colour can collide with at most one different colour in each orientation. -/
theorem disjoint_witnesses {K V : Type*} [DecidableEq K] [DecidableEq V]
    (s : Finset K) (left right : K → V) (hl : Set.InjOn left s) (hr : Set.InjOn right s) :
    ∃ u ⊆ s, s.card ≤ 3*u.card ∧ ∀ i ∈ u, ∀ j ∈ u, i ≠ j →
      Disjoint ({left i,right i} : Finset V) {left j,right j} := by
  classical
  let R (i j : K) := i = j ∨ left i = right j ∨ right i = left j
  have fibre (f : K → V) (hf : Set.InjOn f s) (w : V) :
      (s.filter (fun j => f j = w)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨as,ae⟩ := mem_filter.mp ha
    obtain ⟨bs,be⟩ := mem_filter.mp hb
    exact hf as bs (ae.trans be.symm)
  obtain ⟨u,us,hu,sep⟩ := packing s R (fun i => Or.inl rfl) (by
    rintro i j (h|h|h)
    exacts [Or.inl h.symm,Or.inr (Or.inr h.symm),Or.inr (Or.inl h.symm)]) 3 (by
      intro i _
      let A := s.filter (fun j => right j = left i)
      let B := s.filter (fun j => left j = right i)
      have cover : s.filter (R i) ⊆ insert i (A ∪ B) := by
        intro j hj
        obtain ⟨hs,h⟩ := mem_filter.mp hj
        rcases h with h|h|h
        · exact mem_insert.mpr (Or.inl h.symm)
        · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hs,h.symm⟩))
        · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hs,h.symm⟩))
      have ha : A.card ≤ 1 := fibre _ hr _
      have hb : B.card ≤ 1 := fibre _ hl _
      have h1 := card_insert_le i (A ∪ B)
      have h2 := card_union_le A B
      have h3 := card_le_card cover
      omega)
  refine ⟨u,us,hu,?_⟩
  intro i hi j hj ne
  have h := sep i hi j hj ne
  apply disjoint_left.mpr
  intro w hwi hwj
  simp only [mem_insert,mem_singleton] at hwi hwj
  rcases hwi with hwi|hwi <;> rcases hwj with hwj|hwj
  · exact ne (hl (us hi) (us hj) (hwi.symm.trans hwj))
  · exact h (Or.inr (Or.inl (hwi.symm.trans hwj)))
  · exact h (Or.inr (Or.inr (hwi.symm.trans hwj)))
  · exact ne (hr (us hi) (us hj) (hwi.symm.trans hwj))


/-- Joint inclusion probabilities of independent Bernoulli coordinates in a finite
probability space. The empty cylinder gives total mass one. -/
def Cylinders {Ω A : Type*} [DecidableEq A] (space : Finset Ω) (mass : Ω → ℝ)
    (coins : Ω → Finset A) (p : ℝ) : Prop :=
  ∀ s : Finset A, (∑ w ∈ space, if s ⊆ coins w then mass w else 0) = p^s.card

/-- The probability generating function for all-ones tests on disjoint blocks.
A block of size two or three succeeds with probability p² or p³, respectively. -/
theorem block_transform {Ω A I : Type*} [DecidableEq A] [DecidableEq I]
    (space : Finset Ω) (mass : Ω → ℝ) (coins : Ω → Finset A) (p z : ℝ)
    (iid : Cylinders space mass coins p) (s : Finset I) (block : I → Finset A)
    (sep : (s : Set I).PairwiseDisjoint block) :
    (∑ w ∈ space, mass w * z^((s.filter (fun i => block i ⊆ coins w)).card)) =
      ∏ i ∈ s, (1 + (z-1)*p^(block i).card) := by
  classical
  let h (w : Ω) (i : I) : ℝ := if block i ⊆ coins w then z-1 else 0
  have expand (w) : z^((s.filter (fun i => block i ⊆ coins w)).card) =
      ∑ t ∈ s.powerset, ∏ i ∈ t, h w i := by
    rw [← prod_one_add]
    calc
      _ = ∏ i ∈ s, (if block i ⊆ coins w then z else 1) := by rw [prod_ite]; simp
      _ = _ := by
        apply prod_congr rfl
        intro i _
        by_cases e : block i ⊆ coins w <;> simp [h,e]
  have term (t : Finset I) (w) : (∏ i ∈ t, h w i) =
      if t.biUnion block ⊆ coins w then (z-1)^t.card else 0 := by
    by_cases he : t.biUnion block ⊆ coins w
    · rw [if_pos he,← prod_const]
      apply prod_congr rfl
      intro i hi
      exact if_pos (fun _ hm => he (mem_biUnion.mpr ⟨i,hi,hm⟩))
    · rw [if_neg he]
      obtain ⟨a,ha,hn⟩ := Finset.not_subset.mp he
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
      exact prod_eq_zero hi (if_neg (fun hb => hn (hb ha)))
  simp_rw [expand,mul_sum]
  rw [sum_comm,prod_one_add]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_powerset.mp ht
  have dis : (t : Set I).PairwiseDisjoint block := fun _ hi _ hj ne => sep (ht' hi) (ht' hj) ne
  have card := card_biUnion dis
  calc
    _ = ∑ w ∈ space, (if t.biUnion block ⊆ coins w then mass w else 0) * (z-1)^t.card := by
      apply sum_congr rfl
      intro w _
      rw [term]
      split <;> simp
    _ = (z-1)^t.card * p^(t.biUnion block).card := by rw [← sum_mul,iid,mul_comm]
    _ = _ := by rw [card,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum]

/-- Finite lower-tail bound at any integer threshold, with a uniform block size cap. -/
theorem block_tail {Ω A I : Type*} [DecidableEq A] [DecidableEq I]
    (space : Finset Ω) (mass : Ω → ℝ) (coins : Ω → Finset A) (p : ℝ)
    (hm : ∀ w ∈ space, 0 ≤ mass w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (iid : Cylinders space mass coins p) (s : Finset I) (block : I → Finset A)
    (sep : (s : Set I).PairwiseDisjoint block) {b : ℕ} (size : ∀ i ∈ s, (block i).card ≤ b)
    (k : ℕ) :
    (∑ w ∈ space, if (s.filter (fun i => block i ⊆ coins w)).card ≤ k then mass w else 0) ≤
      2^k * (1-p^b/2)^s.card := by
  classical
  let count w := (s.filter (fun i => block i ⊆ coins w)).card
  have gen := block_transform space mass coins p (1/2) iid s block sep
  have h : (∑ w ∈ space, (if count w ≤ k then mass w else 0)) * (1/2:ℝ)^k ≤
      ∑ w ∈ space, mass w * (1/2:ℝ)^(count w) := by
    rw [sum_mul]
    apply sum_le_sum
    intro w hw
    by_cases h : count w ≤ k
    · rw [if_pos h]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (hm _ hw)
    · rw [if_neg h,zero_mul]
      exact mul_nonneg (hm _ hw) (by positivity)
  have prodBound : (∏ i ∈ s, (1 + ((1:ℝ)/2-1)*p^(block i).card)) ≤ (1-p^b/2)^s.card := by
    rw [← prod_const]
    apply prod_le_prod
    · intro i _
      have hx := pow_le_one₀ hp hp' (n := (block i).card)
      linarith
    · intro i hi
      have hx := pow_le_pow_of_le_one hp hp' (size i hi)
      linarith
  change _ ≤ _ at h
  rw [show (∑ w ∈ space, mass w * (1/2:ℝ)^(count w)) = _ from gen] at h
  have result := mul_le_mul_of_nonneg_left (h.trans prodBound) (show 0 ≤ (2:ℝ)^k by positivity)
  rw [mul_left_comm] at result
  simpa [count,one_div] using result

/-- Coordinates use the disjoint sum of colours and vertices. Only genuine
neighbours count, so the diagonal values of the total colour function are irrelevant. -/
noncomputable def commonColours {K V : Type*} [DecidableEq K] [DecidableEq V] (s : Finset K) (colour : V → V → K)
    (sample : Finset (K ⊕ V)) (x y : V) : Finset K := by
  classical
  exact s.filter (fun d => Sum.inl d ∈ sample ∧
    (∃ v, Sum.inr v ∈ sample ∧ v ≠ x ∧ colour x v = d) ∧
    (∃ v, Sum.inr v ∈ sample ∧ v ≠ y ∧ colour y v = d))

theorem mem_commonColours {K V : Type*} [DecidableEq K] [DecidableEq V] (s : Finset K)
    (colour : V → V → K) (sample : Finset (K ⊕ V)) (x y : V) (d : K) :
    d ∈ commonColours s colour sample x y ↔ d ∈ s ∧ Sum.inl d ∈ sample ∧
      (∃ v, Sum.inr v ∈ sample ∧ v ≠ x ∧ colour x v = d) ∧
      (∃ v, Sum.inr v ∈ sample ∧ v ≠ y ∧ colour y v = d) := by
  classical
  exact mem_filter

/-- A concrete common-colour lower-tail estimate for a single anchor pair.
The bound needs only one incident edge per colour at each anchor. -/
theorem common_pair_tail {Ω K V : Type*} [DecidableEq K] [DecidableEq V]
    (space : Finset Ω) (mass : Ω → ℝ) (coins : Ω → Finset (K ⊕ V)) (p : ℝ)
    (hm : ∀ w ∈ space, 0 ≤ mass w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (iid : Cylinders space mass coins p) (s : Finset K) (colour : V → V → K) (x y : V)
    (incident : ∀ z ∈ ({x,y} : Finset V), ∀ d ∈ s, ∃ v, v ≠ z ∧ colour z v = d) (k : ℕ) :
    (∑ w ∈ space, if (commonColours s colour (coins w) x y).card ≤ k then mass w else 0) ≤
      2^k * (1-p^3/2)^(s.card/3) := by
  classical
  have pick (z : V) (hz : z ∈ ({x,y} : Finset V)) : ∃ f : K → V,
      ∀ d ∈ s, f d ≠ z ∧ colour z (f d) = d := by
    exact ⟨fun d => if h : d ∈ s then (incident z hz d h).choose else z, by
      intro d hd
      simpa [hd] using (incident z hz d hd).choose_spec⟩
  obtain ⟨l,hl⟩ := pick x (by simp)
  obtain ⟨r,hr⟩ := pick y (by simp)
  obtain ⟨u,us,sz,apart⟩ := disjoint_witnesses s l r
    (fun a ha b hb e => (hl a ha).2.symm.trans ((congrArg (colour x) e).trans (hl b hb).2))
    (fun a ha b hb e => (hr a ha).2.symm.trans ((congrArg (colour y) e).trans (hr b hb).2))
  let B (d : K) : Finset (K ⊕ V) := {Sum.inl d, Sum.inr (l d), Sum.inr (r d)}
  have dis : (u : Set K).PairwiseDisjoint B := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro z h1 h2
    cases z with
    | inl d => simp [B] at h1 h2; exact ne (h1.symm.trans h2)
    | inr v =>
      have h := apart i hi j hj ne
      have v1 : v ∈ ({l i,r i} : Finset V) := by simpa [B] using h1
      exact disjoint_left.mp h v1 (by simpa [B] using h2)
  have small (i) (_hi : i ∈ u) : (B i).card ≤ 3 := by
    apply (card_insert_le _ _).trans
    have h := card_insert_le (Sum.inr (l i) : K ⊕ V) {Sum.inr (r i)}
    simp only [card_singleton] at h
    omega
  have sub (w : Ω) : u.filter (fun i => B i ⊆ coins w) ⊆ commonColours s colour (coins w) x y := by
    intro i hi
    obtain ⟨iu,hB⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨us iu,hB (by simp [B]),⟨l i,hB (by simp [B]),hl _ (us iu)⟩,
      ⟨r i,hB (by simp [B]),hr _ (us iu)⟩⟩
  calc
    _ ≤ ∑ w ∈ space, if (u.filter (fun i => B i ⊆ coins w)).card ≤ k then mass w else 0 := by
      apply sum_le_sum
      intro w hw
      by_cases h : (commonColours s colour (coins w) x y).card ≤ k
      · rw [if_pos h,if_pos ((card_le_card (sub w)).trans h)]
      · rw [if_neg h]; split <;> simp [hm _ hw]
    _ ≤ _ := (block_tail space mass coins p hm hp hp' iid u B dis small k).trans (by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have lo := pow_nonneg hp 3
      have up := pow_le_one₀ hp hp' (n:=3)
      apply pow_le_pow_of_le_one (by linarith) (by linarith)
      omega)

/-- Finite union bound for events, allowing the weights to live on any finite support. -/
theorem union_bound {Ω J : Type*} (space : Finset Ω) (mass : Ω → ℝ)
    (hm : ∀ w ∈ space, 0 ≤ mass w) (js : Finset J) (bad : J → Ω → Prop) [∀ j, DecidablePred (bad j)]
    [∀ w, Decidable (∃ j ∈ js, bad j w)] (B : ℝ)
    (hb : ∀ j ∈ js, (∑ w ∈ space, if bad j w then mass w else 0) ≤ B) :
    (∑ w ∈ space, if ∃ j ∈ js, bad j w then mass w else 0) ≤ js.card * B := by
  calc
    _ ≤ ∑ w ∈ space, ∑ j ∈ js, if bad j w then mass w else 0 := by
      apply sum_le_sum
      intro w hw
      have pos j (_ : j ∈ js) : 0 ≤ (if bad j w then mass w else 0) := by split <;> simp [hm _ hw]
      split
      · rename_i h
        obtain ⟨j,hj,e⟩ := h
        simpa [e] using single_le_sum pos hj
      · exact sum_nonneg pos
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum (s:=js) (g:=fun _ => B) hb

/-- Simultaneous common colours, in the finite probability model of MPS Lemma 3.16. -/
theorem all_pairs_tail {Ω K V : Type*} [DecidableEq K] [DecidableEq V]
    (space : Finset Ω) (mass : Ω → ℝ) (coins : Ω → Finset (K ⊕ V)) (p : ℝ)
    (hm : ∀ w ∈ space, 0 ≤ mass w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (iid : Cylinders space mass coins p) (s : Finset K) (colour : V → V → K)
    (pairs : Finset (V × V))
    (incident : ∀ e ∈ pairs, ∀ z ∈ ({e.1,e.2} : Finset V), ∀ d ∈ s, ∃ v, v ≠ z ∧ colour z v = d)
    (k : ℕ) :
    (∑ w ∈ space, if ∃ e ∈ pairs, (commonColours s colour (coins w) e.1 e.2).card ≤ k
      then mass w else 0) ≤ pairs.card * (2^k * (1-p^3/2)^(s.card/3)) :=
  union_bound space mass hm pairs _ _ (fun e he =>
    common_pair_tail space mass coins p hm hp hp' iid s colour _ _ (incident e he) k)


/-- The ordinary independent p-random finite subset, represented by its bit vector. -/
def bitMass {A : Type*} [Fintype A] (p : ℝ) (w : A → Bool) : ℝ :=
  ∏ i, if w i then p else (1-p)

def bitSet {A : Type*} [Fintype A] (w : A → Bool) : Finset A := univ.filter (fun i => w i)

theorem bitMass_nonneg {A : Type*} [Fintype A] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (w : A → Bool) : 0 ≤ bitMass p w := by
  apply prod_nonneg
  intro i _
  split <;> linarith

theorem bit_cylinders {A : Type*} [Fintype A] [DecidableEq A] (p : ℝ) :
    Cylinders (univ : Finset (A → Bool)) (bitMass p) bitSet p := by
  classical
  intro s
  let fac (i : A) (b : Bool) : ℝ := if b then p else if i ∈ s then 0 else 1-p
  have fact (w : A → Bool) :
      (if s ⊆ bitSet w then bitMass p w else 0) = ∏ i, fac i (w i) := by
    by_cases h : s ⊆ bitSet w
    · rw [if_pos h]
      unfold bitMass
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · have hw := (mem_filter.mp (h hi)).2
        simp [fac,hw]
      · simp [fac,hi]
    · rw [if_neg h]
      obtain ⟨i,hi,hw⟩ := Finset.not_subset.mp h
      have hf : w i = false := by simpa [bitSet] using hw
      exact (prod_eq_zero (mem_univ i) (by simp [fac,hf,hi])).symm
  have onebit (i : A) : (∑ b : Bool, fac i b) = if i ∈ s then p else 1 := by
    by_cases hi : i ∈ s <;> simp [fac,hi]
  simp_rw [fact]
  rw [← Fintype.prod_sum]
  simp_rw [onebit]
  rw [prod_ite]
  simp


/-- A simpler exponential bound, uniform in p and n. -/
theorem exp_rate {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (k n : ℕ) (hk : (k:ℝ) ≤ p^3*n/12) :
    (2:ℝ)^k * (1-p^3/2)^(n/3) ≤ Real.exp (1-p^3*n/12) := by
  have p0 := pow_nonneg hp 3
  have p1 := pow_le_one₀ hp hp' (n:=3)
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have mlo : 0 ≤ 1-p^3/2 := by linarith
  have one : 1-p^3/2 ≤ Real.exp (-(p^3/2)) := by linarith [Real.add_one_le_exp (-(p^3/2))]
  have div : n ≤ 3*(n/3)+2 := by omega
  have div' : (n:ℝ) ≤ 3*(↑(n/3):ℝ)+2 := by exact_mod_cast div
  calc
    _ ≤ (Real.exp 1)^k * (Real.exp (-(p^3/2)))^(n/3) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) two _) (pow_le_pow_left₀ mlo one _)
        (pow_nonneg mlo _) (by positivity)
    _ = Real.exp ((k:ℝ) + (↑(n/3):ℝ)*(-(p^3/2))) := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,mul_one]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left div' p0]

open Filter Topology in
/-- For fixed positive density the all-pairs envelope tends to zero on K_(2n+1). -/
theorem all_pairs_rate_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (2*(n:ℝ)+1)^2 * Real.exp (1-p^3*n/12)) atTop (𝓝 0) := by
  let q := Real.exp (-(p^3/12))
  have qlt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have lim (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k (Real.exp_pos _).le qlt
  have h2 := (lim 2).const_mul 4
  have h1 := (lim 1).const_mul 4
  have h0 := lim 0
  have h := ((h2.add h1).add h0).const_mul (Real.exp 1)
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro n
  change Real.exp 1 * ((4*((n:ℝ)^2*q^n) + 4*((n:ℝ)^1*q^n)) + (n:ℝ)^0*q^n) = _
  have e : Real.exp (1-p^3*n/12) = Real.exp 1 * q^n := by
    rw [show (1-p^3*n/12) = 1 + (n:ℝ)*(-(p^3/12)) by ring,Real.exp_add,Real.exp_nat_mul]
  rw [e]
  ring

end KotzigReservoir
