import OMAReductions.R_wpc_jones_unknot_R1

/-!
# The Jones Unknot Theorem for 2- and 3-Strand Closed Braids

We prove `OMA.R_wpc_jones_unknot_R1.H1`: every 2-strand (`n = 1`) or 3-strand (`n = 2`) closed
braid representing a knot with Jones polynomial `1` is Markov-equivalent to the trivial 1-strand
braid `⟨0, []⟩`.

Proof outline:
1. For both `n = 1` and `n = 2`, we compute the Kauffman bracket state-sum directly via an
   inductive boundary-component labeling of the open braid state graph (`Fin 2` planar matchings
   for `TL_2` and `Fin 5` planar matchings for `TL_3`), proving `bracket w = tlTrace (tlEval w)`.
2. For `n = 1`, `TL_2` yields the closed-form identity
   `(-T 2 - T (-2)) * bracket (replicate m (0, true)) = (T 4 + 1 + T (-4)) * T m + (-T (-3)) ^ m`
   (and symmetrically for `false`), showing `jones w ≠ 1` whenever `m = |writhe w| ≥ 3` is odd.
3. For `n = 2`, the 5-dimensional algebra `TL_3` maps to `2 × 2` reduced Burau matrices `B(w)`
   over `LaurentPolynomial ℤ` (in the variable `t = A^{-4}`) via the injective ring hom
   `embedT4 : T k ↦ T (-4 * k)`, giving
   `jones w = embedT4 (T k * (T (-1) + T 1 + tr (B w)))`
   where `2 * k = writhe w` (always even for 3-strand knots).
   This immediately gives invariance of `jones` under `B_3` braid relations, cancellations, and
   cyclic rotations.
4. Writing `B_3` via `x = σ₁ σ₂ σ₁`, `y = σ₁ σ₂`, and the central element `z = x² = y³`,
   free-product cyclic reduction in `B_3 / ⟨z⟩ ≅ ℤ/2ℤ * ℤ/3ℤ` puts every 3-strand braid up to
   conjugacy into Murasugi normal form `z ^ d ++ w₀`, where `w₀` is either `[]`, `x`, `y`, `y²`,
   or a nonempty word in `{σ₁⁺, σ₂⁻}`.
5. Evaluating `tr (B w₀) = T (-6 * d - k₀) - T (1 - 3 * d) - T (-1 - 3 * d)` at `t = -1` sends
   `B (σ₁⁺) ↦ [[1, 1], [0, 1]]` and `B (σ₂⁻) ↦ [[1, 0], [1, 1]]`. Every mixed word in these
   matrices of length `≥ 3` has trace `≥ 4 > 3 ≥ |RHS(-1)|`, leaving only `y` (`d = 0`),
   `y²` (`d = -1`), and `σ₁⁺ σ₂⁻` (`d = 0`), all of which destabilize directly to `⟨0, []⟩`.
-/

namespace OMA.P_wpc_jones_unknot_R1_H1

open OMA.S_wpc_jones_unknot
open OMA.R_wpc_jones_unknot_R1
open scoped BigOperators
open LaurentPolynomial

/- Part 1: `LaurentPolynomial ℤ` evaluation, embedding, and component-count helpers. -/

private noncomputable def delta : LaurentPolynomial ℤ := -T 2 - T (-2)

private lemma of_if_true {p : Prop} [Decidable p] {a b : Prop} (hp : p) (h : if p then a else b) : a := by
  rwa [if_pos hp] at h

private lemma of_if_false {p : Prop} [Decidable p] {a b : Prop} (hp : ¬ p) (h : if p then a else b) : b := by
  rwa [if_neg hp] at h

private lemma matrix2_eq_iff {R : Type*} (A B : Matrix (Fin 2) (Fin 2) R) :
    A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h00, h01, h10, h11⟩
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> assumption

private lemma T_apply_int (k j : ℤ) : (T k : LaurentPolynomial ℤ).coeff j = if k = j then 1 else 0 := by
  change (AddMonoidAlgebra.single k (1 : ℤ)).coeff j = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private noncomputable def embedT4 : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (-4 : ℤ))

private lemma embedT4_T (k : ℤ) : embedT4 (T k) = T (-4 * k) := by
  rw [embedT4, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

private lemma embedT4_injective : Function.Injective embedT4 := by
  intro a b h
  simp only [embedT4, AddMonoidAlgebra.mapDomainRingHom_apply] at h
  exact AddMonoidAlgebra.mapDomain_injective
    (fun x y hxy => by change (-4 : ℤ) * x = (-4 : ℤ) * y at hxy; omega) h

private noncomputable def evalNegOne : LaurentPolynomial ℤ →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ ℤ
    { toFun := fun z => if Even (Multiplicative.toAdd z) then (1 : ℤ) else -1
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul]
        by_cases hx : Even (Multiplicative.toAdd x) <;>
          by_cases hy : Even (Multiplicative.toAdd y)
        · have hxy : Even (Multiplicative.toAdd x + Multiplicative.toAdd y) := hx.add hy
          simp [hx, hy, hxy]
        · have hxy : ¬ Even (Multiplicative.toAdd x + Multiplicative.toAdd y) := by
            intro h; apply hy
            rcases hx with ⟨a, ha⟩; rcases h with ⟨b, hb⟩
            exact ⟨b - a, by omega⟩
          simp [hx, hy, hxy]
        · have hxy : ¬ Even (Multiplicative.toAdd x + Multiplicative.toAdd y) := by
            intro h; apply hx
            rcases hy with ⟨a, ha⟩; rcases h with ⟨b, hb⟩
            exact ⟨b - a, by omega⟩
          simp [hx, hy, hxy]
        · have hxy : Even (Multiplicative.toAdd x + Multiplicative.toAdd y) := by
            rw [Int.not_even_iff_odd] at hx hy
            rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩
            exact ⟨a + b + 1, by omega⟩
          simp [hx, hy, hxy] }).toRingHom

private lemma evalNegOne_T (k : ℤ) : evalNegOne (T k) = if Even k then 1 else -1 := by
  change (AddMonoidAlgebra.lift ℤ ℤ ℤ _) (AddMonoidAlgebra.single k (1 : ℤ)) = _
  rw [AddMonoidAlgebra.lift_single]
  simp

private lemma natCard_connectedComponent_of_label {V : Type*} [Finite V]
    (G : SimpleGraph V) (N : ℕ) (lab : V → Fin N)
    (hsurj : Function.Surjective lab)
    (hadj : ∀ u v, G.Adj u v → lab u = lab v)
    (hreach : ∀ u v, lab u = lab v → G.Reachable u v) :
    Nat.card G.ConnectedComponent = N := by
  let f : G.ConnectedComponent → Fin N :=
    Quot.lift lab (fun u v h => by
      rcases h with ⟨p⟩
      induction p with
      | nil => rfl
      | cons hstep _ ih => exact (hadj _ _ hstep).trans ih)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c1 c2 hc
      induction c1 using Quot.ind with
      | _ u =>
        induction c2 using Quot.ind with
        | _ v =>
          exact SimpleGraph.ConnectedComponent.eq.mpr (hreach u v hc)
    · intro y
      obtain ⟨u, hu⟩ := hsurj y
      exact ⟨G.connectedComponentMk u, hu⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_fin]

/- Part 2: Open state graph infrastructure shared by `n = 1` and `n = 2`. -/

private def openArc {n : ℕ} (w : Word n) (s : Fin w.length → Bool)
    (a b : StateVertex w) : Prop :=
  ∃ k : Fin w.length,
    let i := (w.get k).1.val
    let straight := a.1.val = k.val ∧ b.1.val = k.val + 1 ∧ a.2 = b.2
    if s k then
      (straight ∧ a.2.val ≠ i ∧ a.2.val ≠ i + 1) ∨
      (a.1.val = k.val ∧ b.1.val = k.val ∧ a.2.val = i ∧ b.2.val = i + 1) ∨
      (a.1.val = k.val + 1 ∧ b.1.val = k.val + 1 ∧ a.2.val = i ∧ b.2.val = i + 1)
    else straight

private lemma sum_fin_append_singleton {α β : Type*} [AddCommMonoid β]
    (w : List α) (g : α) (f : Fin (w ++ [g]).length → β) :
    (∑ k : Fin (w ++ [g]).length, f k) =
      (∑ k : Fin w.length, f ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) +
      f ⟨w.length, by simp⟩ := by
  have heq : (w ++ [g]).length = w.length + 1 := by simp
  have h1 : (∑ k : Fin (w ++ [g]).length, f k) =
      ∑ k : Fin (w.length + 1), f ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩ :=
    Fintype.sum_equiv (finCongr heq) f _ (fun k => by congr 1)
  rw [h1, Fin.sum_univ_castSucc]
  rfl

private def openGraph {n : ℕ} (w : Word n) (s : Fin w.length → Bool) :
    SimpleGraph (StateVertex w) where
  Adj a b := a ≠ b ∧ (openArc w s a b ∨ openArc w s b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma openGraph_le_stateGraph {n : ℕ} (w : Word n) (s : Fin w.length → Bool)
    {u v : StateVertex w} (h : (openGraph w s).Reachable u v) :
    (stateGraph w s).Reachable u v := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hstep _ ih =>
    refine (SimpleGraph.Adj.reachable ?_).trans ih
    exact ⟨hstep.1, hstep.2.imp Or.inr Or.inr⟩

private lemma stateGraph_closure_adj {n : ℕ} (w : Word n) (s : Fin w.length → Bool)
    (j : Fin (n + 1)) :
    (stateGraph w s).Reachable (0, j) (Fin.last w.length, j) := by
  by_cases hlen : w.length = 0
  · have h0 : (0 : Fin (w.length + 1)) = Fin.last w.length := by ext; simp [hlen]
    rw [h0]
  · refine SimpleGraph.Adj.reachable ⟨?_, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    intro heq
    have hv := congrArg (fun p : StateVertex w => p.1.val) heq
    simp at hv
    omega

private lemma openGraph_snoc_lift {n : ℕ} (w : Word n) (g : Fin n × Bool)
    (s : Fin (w ++ [g]).length → Bool)
    (s' : Fin w.length → Bool)
    (hs' : ∀ k : Fin w.length, s' k = s ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩)
    {u v : StateVertex w} (h : (openGraph w s').Reachable u v) :
    (openGraph (w ++ [g]) s).Reachable
      (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2)
      (⟨v.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, v.2) := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hstep _ ih =>
    refine (SimpleGraph.Adj.reachable (show (openGraph (w ++ [g]) s).Adj _ _ from ?_)).trans ih
    rename_i a b c _
    have hne : ((⟨a.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, a.2) : StateVertex (w ++ [g])) ≠
        (⟨b.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, b.2) := by
      intro heq
      apply hstep.1
      ext
      · exact congrArg (fun p : StateVertex (w ++ [g]) => p.1.val) heq
      · exact congrArg (fun p : StateVertex (w ++ [g]) => p.2.val) heq
    have harc : ∀ x y : StateVertex w, openArc w s' x y →
        openArc (w ++ [g]) s
          (⟨x.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, x.2)
          (⟨y.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, y.2) := by
      intro x y ⟨k, hk⟩
      refine ⟨⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩, ?_⟩
      have hget : ((w ++ [g]).get ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) = w.get k := by
        simp [List.get_eq_getElem, List.getElem_append_left k.isLt]
      have hsk : s ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩ = s' k := (hs' k).symm
      simpa only [hget, hsk] using hk
    exact ⟨hne, hstep.2.imp (harc a b) (harc b a)⟩

private lemma openGraph_snoc_straight {n : ℕ} (w : Word n) (g : Fin n × Bool)
    (s : Fin (w ++ [g]).length → Bool) (j : Fin (n + 1))
    (hcond : s ⟨w.length, by simp⟩ = false ∨ (j.val ≠ g.1.val ∧ j.val ≠ g.1.val + 1)) :
    (openGraph (w ++ [g]) s).Reachable
      (⟨w.length, by simp⟩, j) (⟨w.length + 1, by simp⟩, j) := by
  refine SimpleGraph.Adj.reachable (show (openGraph (w ++ [g]) s).Adj _ _ from ?_)
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    have hv := congrArg (fun p : StateVertex (w ++ [g]) => p.1.val) heq
    simp at hv
  · refine ⟨⟨w.length, by simp⟩, ?_⟩
    have hget : (w ++ [g]).get ⟨w.length, by simp⟩ = g := by
      simp [List.get_eq_getElem]
    simp only [hget]
    rcases hcond with hfalse | ⟨h1, h2⟩
    · simp [hfalse]
    · by_cases hb : s ⟨w.length, by simp⟩ = true
      · simp [hb, h1, h2]
      · simp [hb]

private lemma openGraph_snoc_cap {n : ℕ} (w : Word n) (g : Fin n × Bool)
    (s : Fin (w ++ [g]).length → Bool) (htrue : s ⟨w.length, by simp⟩ = true) :
    (openGraph (w ++ [g]) s).Reachable
      (⟨w.length, by simp⟩, g.1.castSucc) (⟨w.length, by simp⟩, g.1.succ) := by
  refine SimpleGraph.Adj.reachable (show (openGraph (w ++ [g]) s).Adj _ _ from ?_)
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    have hv := congrArg (fun p : StateVertex (w ++ [g]) => p.2.val) heq
    simp at hv
  · refine ⟨⟨w.length, by simp⟩, ?_⟩
    have hget : (w ++ [g]).get ⟨w.length, by simp⟩ = g := by
      simp [List.get_eq_getElem]
    simp [hget, htrue]

private lemma openGraph_snoc_cup {n : ℕ} (w : Word n) (g : Fin n × Bool)
    (s : Fin (w ++ [g]).length → Bool) (htrue : s ⟨w.length, by simp⟩ = true) :
    (openGraph (w ++ [g]) s).Reachable
      (⟨w.length + 1, by simp⟩, g.1.castSucc) (⟨w.length + 1, by simp⟩, g.1.succ) := by
  refine SimpleGraph.Adj.reachable (show (openGraph (w ++ [g]) s).Adj _ _ from ?_)
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    have hv := congrArg (fun p : StateVertex (w ++ [g]) => p.2.val) heq
    simp at hv
  · refine ⟨⟨w.length, by simp⟩, ?_⟩
    have hget : (w ++ [g]).get ⟨w.length, by simp⟩ = g := by
      simp [List.get_eq_getElem]
    simp [hget, htrue]

private lemma sum_states_snoc {n : ℕ} (w : Word n) (g : Fin n × Bool)
    (F : (Fin (w ++ [g]).length → Bool) → LaurentPolynomial ℤ) :
    ∑ s : Fin (w ++ [g]).length → Bool, F s =
      ∑ s' : Fin w.length → Bool,
        (F (fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else false) +
         F (fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else true)) := by
  let snoc : (Fin w.length → Bool) × Bool → (Fin (w ++ [g]).length → Bool) :=
    fun p k => if hk : k.val < w.length then p.1 ⟨k.val, hk⟩ else p.2
  have hbij : Function.Bijective snoc := by
    constructor
    · rintro ⟨s1, b1⟩ ⟨s2, b2⟩ h
      have h1 : s1 = s2 := by
        funext k
        have hk := congrFun h ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩
        simpa [snoc, k.isLt] using hk
      have h2 : b1 = b2 := by
        have hk := congrFun h ⟨w.length, by simp⟩
        simpa [snoc] using hk
      exact Prod.ext h1 h2
    · intro s
      refine ⟨(fun k => s ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩, s ⟨w.length, by simp⟩), ?_⟩
      funext k
      dsimp [snoc]
      by_cases hk : k.val < w.length
      · simp [hk]
      · have hkeq : k = ⟨w.length, by simp⟩ := by
          ext; dsimp; have hlt := k.isLt; simp at hlt; omega
        simp [hkeq]
  rw [← Fintype.sum_equiv (Equiv.ofBijective snoc hbij) (fun p => F (snoc p)) F (fun _ => rfl),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s' _
  simp [snoc, add_comm]

/- Part 3: `n = 1` (`TL_2`) exact bracket formula and elimination of all odd `m ≥ 3`. -/

private def bdyLab2 (m : Fin 2) (side : Bool) (j : Fin 2) : Fin 2 :=
  match m.val, side, j.val with
  | 0, _, 0 => 0
  | 0, _, _ => 1
  | _, false, _ => 0
  | _, true, _ => 1

private structure OpenState2 (w : Word 1) (s : Fin w.length → Bool) where
  m : Fin 2
  c : ℕ
  lab : StateVertex w → Fin (2 + c)
  hleft : ∀ j : Fin 2, (lab (0, j)).val = (bdyLab2 m false j).val
  hright : ∀ j : Fin 2, (lab (Fin.last w.length, j)).val = (bdyLab2 m true j).val
  hsurj : Function.Surjective lab
  harc : ∀ u v, openArc w s u v → lab u = lab v
  hreach : ∀ u v, lab u = lab v → (openGraph w s).Reachable u v

private def openState2_nil (s : Fin ([] : Word 1).length → Bool) : OpenState2 [] s where
  m := 0
  c := 0
  lab p := p.2
  hleft j := by fin_cases j <;> rfl
  hright j := by fin_cases j <;> rfl
  hsurj y := ⟨(0, y), rfl⟩
  harc _ _ h := by rcases h with ⟨k, _⟩; exact Fin.elim0 k
  hreach u v huv := by
    have hu : u = v := Prod.ext (Fin.ext (by
      have h1 := u.1.isLt; have h2 := v.1.isLt; simp only [List.length_nil] at h1 h2; omega)) huv
    rw [hu]

private def openState2_snoc (w : Word 1) (g : Fin 1 × Bool)
    (s : Fin (w ++ [g]).length → Bool)
    (s' : Fin w.length → Bool)
    (hs' : ∀ k : Fin w.length, s' k = s ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩)
    (st : OpenState2 w s') :
    { st' : OpenState2 (w ++ [g]) s //
      if s ⟨w.length, by simp⟩ then
        if st.m = 0 then st'.m = 1 ∧ st'.c = st.c
        else st'.m = 1 ∧ st'.c = st.c + 1
      else st'.m = st.m ∧ st'.c = st.c } := by
  have hlen : (w ++ [g]).length = w.length + 1 := by simp
  let castOld : StateVertex (w ++ [g]) → StateVertex w := fun p =>
    if hp : p.1.val ≤ w.length then (⟨p.1.val, by omega⟩, p.2) else (Fin.last w.length, p.2)
  have h_old_eq : ∀ (p : StateVertex (w ++ [g])) (hp : p.1.val ≤ w.length),
      (⟨(castOld p).1.val, by rw [List.length_append, List.length_singleton]; omega⟩, (castOld p).2) = p := by
    intro p hp; ext <;> simp [castOld, hp]
  by_cases hb : s ⟨w.length, by simp⟩ = true
  · by_cases hm : st.m = 0
    · -- Merge labels 0 and 1 into 0; new right slice gets label 1.
      let merge01 : Fin (2 + st.c) → Fin (2 + st.c) := fun y =>
        if y.val = 1 then ⟨0, by omega⟩ else y
      let lab' : StateVertex (w ++ [g]) → Fin (2 + st.c) := fun p =>
        if p.1.val ≤ w.length then merge01 (st.lab (castOld p)) else ⟨1, by omega⟩
      have hlab'_old : ∀ (p : StateVertex (w ++ [g])) (hp : p.1.val ≤ w.length),
          lab' p = merge01 (st.lab (castOld p)) := fun p hp => by simp [lab', hp]
      have hlab'_new : ∀ j : Fin 2, lab' (Fin.last (w ++ [g]).length, j) = ⟨1, by omega⟩ := by
        intro j; simp only [lab', Fin.val_last, hlen]; split_ifs with h <;> [omega; rfl]
      have hg0 : g.1 = 0 := Subsingleton.elim g.1 0
      refine ⟨{
        m := 1
        c := st.c
        lab := lab'
        hleft := fun j => by
          rw [hlab'_old (0, j) (Nat.zero_le _)]
          have hc : castOld (0, j) = (0, j) := by ext <;> simp [castOld]
          rw [hc]
          have hl := st.hleft j
          rw [hm] at hl
          dsimp [merge01]
          fin_cases j <;> simp [bdyLab2] at hl ⊢ <;> simp [hl]
        hright := fun j => by rw [hlab'_new j]; fin_cases j <;> rfl
        hsurj := fun y => by
          by_cases hy1 : y.val = 1
          · refine ⟨(Fin.last (w ++ [g]).length, 0), ?_⟩
            ext; rw [hlab'_new]; exact hy1.symm
          · obtain ⟨u, hu⟩ := st.hsurj y
            refine ⟨(⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2), ?_⟩
            rw [hlab'_old _ (Nat.le_of_lt_succ u.1.isLt)]
            have hc : castOld (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2) = u := by
              ext <;> simp [castOld, Nat.le_of_lt_succ u.1.isLt]
            rw [hc, hu]
            dsimp [merge01]; simp [hy1]
        harc := fun u v huv => by
          rcases huv with ⟨k, hk⟩
          by_cases hkw : k.val < w.length
          · have hget : (w ++ [g]).get k = w.get ⟨k.val, hkw⟩ := by
              simp [List.get_eq_getElem, List.getElem_append_left hkw]
            have hsk : s k = s' ⟨k.val, hkw⟩ := by
              rw [hs' ⟨k.val, hkw⟩]
            have hu_le : u.1.val ≤ w.length := by
              simp only [hget, hsk] at hk
              split_ifs at hk
              · rcases hk with ⟨⟨h1, _, _⟩, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> omega
              · rcases hk with ⟨h1, _, _⟩; omega
            have hv_le : v.1.val ≤ w.length := by
              simp only [hget, hsk] at hk
              split_ifs at hk
              · rcases hk with ⟨⟨_, h2, _⟩, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> omega
              · rcases hk with ⟨_, h2, _⟩; omega
            rw [hlab'_old u hu_le, hlab'_old v hv_le]
            congr 1
            apply st.harc
            refine ⟨⟨k.val, hkw⟩, ?_⟩
            simpa only [hget, hsk, castOld, hu_le, hv_le, ↓reduceDIte] using hk
          · have hkeq : k = ⟨w.length, by simp⟩ := by
              ext; dsimp; have hlt := k.isLt; simp at hlt; omega
            have hget : (w ++ [g]).get k = g := by
              rw [hkeq]; simp [List.get_eq_getElem]
            have hsk : s k = true := by rw [hkeq]; exact hb
            rw [hget, hsk] at hk
            simp only [↓reduceIte, hg0, Fin.val_zero, zero_add, hkeq] at hk
            rcases hk with ⟨⟨_, _, _⟩, h1, h2⟩ | ⟨hu1, hv1, hu2, hv2⟩ | ⟨hu1, hv1, hu2, hv2⟩
            · have := u.2.isLt; omega
            · have hule : u.1.val ≤ w.length := by omega
              have hvle : v.1.val ≤ w.length := by omega
              rw [hlab'_old u hule, hlab'_old v hvle]
              have hcu : castOld u = (Fin.last w.length, u.2) := by
                ext <;> simp [castOld, hule, hu1]
              have hcv : castOld v = (Fin.last w.length, v.2) := by
                ext <;> simp [castOld, hvle, hv1]
              rw [hcu, hcv]
              have hru := st.hright u.2
              have hrv := st.hright v.2
              have hu2' : u.2 = 0 := Fin.ext hu2
              have hv2' : v.2 = 1 := Fin.ext hv2
              rw [hm, hu2'] at hru; rw [hm, hv2'] at hrv
              dsimp [bdyLab2] at hru hrv
              rw [hu2', hv2']
              ext; dsimp [merge01]; simp [hru, hrv]
            · simp only [lab', hu1, hv1, Nat.not_succ_le_self, ↓reduceIte]
        hreach := fun u v huv => by
          by_cases hu : u.1.val ≤ w.length <;> by_cases hv : v.1.val ≤ w.length
          · rw [hlab'_old u hu, hlab'_old v hv] at huv
            by_cases heq : st.lab (castOld u) = st.lab (castOld v)
            · have hr := openGraph_snoc_lift w g s s' hs' (st.hreach _ _ heq)
              rwa [h_old_eq u hu, h_old_eq v hv] at hr
            · -- One has label 0, the other has label 1, connected via right cap!
              have hcap := openGraph_snoc_cap w g s hb
              have h0_reach : ∀ x : StateVertex (w ++ [g]), (hx : x.1.val ≤ w.length) →
                  ((st.lab (castOld x)).val = 0 ∨ (st.lab (castOld x)).val = 1) →
                  (openGraph (w ++ [g]) s).Reachable x (⟨w.length, by simp⟩, g.1.castSucc) := by
                intro x hx h01
                rcases h01 with h0 | h1
                · have hlab0 : st.lab (castOld x) = st.lab (Fin.last w.length, g.1.castSucc) := by
                    ext; rw [h0, st.hright, hm, hg0]; rfl
                  have hr := openGraph_snoc_lift w g s s' hs' (st.hreach _ _ hlab0)
                  rw [h_old_eq x hx] at hr; exact hr
                · have hlab1 : st.lab (castOld x) = st.lab (Fin.last w.length, g.1.succ) := by
                    ext; rw [h1, st.hright, hm, hg0]; rfl
                  have hr := openGraph_snoc_lift w g s s' hs' (st.hreach _ _ hlab1)
                  rw [h_old_eq x hx] at hr
                  exact hr.trans hcap.symm
              have hcases : ((st.lab (castOld u)).val = 0 ∨ (st.lab (castOld u)).val = 1) ∧
                  ((st.lab (castOld v)).val = 0 ∨ (st.lab (castOld v)).val = 1) := by
                dsimp [merge01] at huv
                split_ifs at huv with h1 h2 h2
                · exact ⟨Or.inr h1, Or.inr h2⟩
                · exact ⟨Or.inr h1, Or.inl (congrArg Fin.val huv.symm)⟩
                · exact ⟨Or.inl (congrArg Fin.val huv), Or.inr h2⟩
                · exact absurd huv heq
              exact (h0_reach u hu hcases.1).trans (h0_reach v hv hcases.2).symm
          · rw [hlab'_old u hu] at huv
            have hv' : lab' v = ⟨1, by omega⟩ := by simp [lab', hv]
            rw [hv'] at huv
            dsimp [merge01] at huv
            split_ifs at huv with h1
            · have h0 := congrArg Fin.val huv; simp at h0
            · exact absurd (congrArg Fin.val huv) h1
          · rw [hlab'_old v hv] at huv
            have hu' : lab' u = ⟨1, by omega⟩ := by simp [lab', hu]
            rw [hu'] at huv
            dsimp [merge01] at huv
            split_ifs at huv with h1
            · have h0 := congrArg Fin.val huv; simp at h0
            · exact absurd (congrArg Fin.val huv.symm) h1
          · have hu1 : u.1.val = w.length + 1 := by have := u.1.isLt; simp at this; omega
            have hv1 : v.1.val = w.length + 1 := by have := v.1.isLt; simp at this; omega
            have hcup := openGraph_snoc_cup w g s hb
            have hsame : ∀ j : Fin 2, (openGraph (w ++ [g]) s).Reachable
                (⟨w.length + 1, by simp⟩, j) (⟨w.length + 1, by simp⟩, g.1.castSucc) := by
              intro j; fin_cases j
              · rw [hg0]; exact SimpleGraph.Reachable.refl _
              · change (openGraph (w ++ [g]) s).Reachable
                  (⟨w.length + 1, by simp⟩, (0 : Fin 1).succ) (⟨w.length + 1, by simp⟩, g.1.castSucc)
                rw [hg0] at hcup ⊢; exact hcup.symm
            have hueq : u = (⟨w.length + 1, by simp⟩, u.2) := Prod.ext (Fin.ext hu1) rfl
            have hveq : v = (⟨w.length + 1, by simp⟩, v.2) := Prod.ext (Fin.ext hv1) rfl
            rw [hueq, hveq]
            exact (hsame u.2).trans (hsame v.2).symm
      }, by simp [hb, hm]⟩
    · -- Loop case: st.m = 1, closed label 1 moves to 2 + st.c, new cup gets label 1.
      have hm1 : st.m = 1 := by revert hm; generalize st.m = x; fin_cases x <;> decide
      let shift1 : Fin (2 + st.c) → Fin (2 + (st.c + 1)) := fun y =>
        if y.val = 1 then ⟨2 + st.c, by omega⟩ else ⟨y.val, by omega⟩
      let lab' : StateVertex (w ++ [g]) → Fin (2 + (st.c + 1)) := fun p =>
        if p.1.val ≤ w.length then shift1 (st.lab (castOld p)) else ⟨1, by omega⟩
      have hlab'_old : ∀ (p : StateVertex (w ++ [g])) (hp : p.1.val ≤ w.length),
          lab' p = shift1 (st.lab (castOld p)) := fun p hp => by simp [lab', hp]
      have hlab'_new : ∀ j : Fin 2, lab' (Fin.last (w ++ [g]).length, j) = ⟨1, by omega⟩ := by
        intro j; simp only [lab', Fin.val_last, hlen]; split_ifs with h <;> [omega; rfl]
      have hg0 : g.1 = 0 := Subsingleton.elim g.1 0
      have hshift_inj : Function.Injective shift1 := by
        intro a b hab
        dsimp [shift1] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (ha.trans hb.symm)
        · have h0 := congrArg Fin.val hab; have := b.isLt; dsimp at h0; omega
        · have h0 := congrArg Fin.val hab; have := a.isLt; dsimp at h0; omega
        · exact Fin.ext (by have h0 := congrArg Fin.val hab; dsimp at h0; exact h0)
      refine ⟨{
        m := 1
        c := st.c + 1
        lab := lab'
        hleft := fun j => by
          rw [hlab'_old (0, j) (Nat.zero_le _)]
          have hc : castOld (0, j) = (0, j) := by ext <;> simp [castOld]
          rw [hc]
          have hl := st.hleft j
          rw [hm1] at hl
          dsimp [shift1, bdyLab2] at hl ⊢
          simp [hl]
        hright := fun j => by rw [hlab'_new j]; fin_cases j <;> rfl
        hsurj := fun y => by
          by_cases hy1 : y.val = 1
          · refine ⟨(Fin.last (w ++ [g]).length, 0), ?_⟩
            ext; rw [hlab'_new]; exact hy1.symm
          · by_cases hyl : y.val = 2 + st.c
            · obtain ⟨u, hu⟩ := st.hsurj ⟨1, by omega⟩
              refine ⟨(⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2), ?_⟩
              rw [hlab'_old _ (Nat.le_of_lt_succ u.1.isLt)]
              have hc : castOld (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2) = u := by
                ext <;> simp [castOld, Nat.le_of_lt_succ u.1.isLt]
              rw [hc, hu]; ext; simp [shift1, hyl]
            · obtain ⟨u, hu⟩ := st.hsurj ⟨y.val, by omega⟩
              refine ⟨(⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2), ?_⟩
              rw [hlab'_old _ (Nat.le_of_lt_succ u.1.isLt)]
              have hc : castOld (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2) = u := by
                ext <;> simp [castOld, Nat.le_of_lt_succ u.1.isLt]
              rw [hc, hu]; ext; simp [shift1, hy1]
        harc := fun u v huv => by
          rcases huv with ⟨k, hk⟩
          by_cases hkw : k.val < w.length
          · have hget : (w ++ [g]).get k = w.get ⟨k.val, hkw⟩ := by
              simp [List.get_eq_getElem, List.getElem_append_left hkw]
            have hsk : s k = s' ⟨k.val, hkw⟩ := by
              rw [hs' ⟨k.val, hkw⟩]
            have hu_le : u.1.val ≤ w.length := by
              simp only [hget, hsk] at hk
              split_ifs at hk
              · rcases hk with ⟨⟨h1, _, _⟩, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> omega
              · rcases hk with ⟨h1, _, _⟩; omega
            have hv_le : v.1.val ≤ w.length := by
              simp only [hget, hsk] at hk
              split_ifs at hk
              · rcases hk with ⟨⟨_, h2, _⟩, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> omega
              · rcases hk with ⟨_, h2, _⟩; omega
            rw [hlab'_old u hu_le, hlab'_old v hv_le]
            congr 1
            apply st.harc
            refine ⟨⟨k.val, hkw⟩, ?_⟩
            simpa only [hget, hsk, castOld, hu_le, hv_le, ↓reduceDIte] using hk
          · have hkeq : k = ⟨w.length, by simp⟩ := by
              ext; dsimp; have hlt := k.isLt; simp at hlt; omega
            have hget : (w ++ [g]).get k = g := by
              rw [hkeq]; simp [List.get_eq_getElem]
            have hsk : s k = true := by rw [hkeq]; exact hb
            rw [hget, hsk] at hk
            simp only [↓reduceIte, hg0, Fin.val_zero, zero_add, hkeq] at hk
            rcases hk with ⟨⟨_, _, _⟩, h1, h2⟩ | ⟨hu1, hv1, hu2, hv2⟩ | ⟨hu1, hv1, hu2, hv2⟩
            · have := u.2.isLt; omega
            · have hule : u.1.val ≤ w.length := by omega
              have hvle : v.1.val ≤ w.length := by omega
              rw [hlab'_old u hule, hlab'_old v hvle]
              have hcu : castOld u = (Fin.last w.length, u.2) := by
                ext <;> simp [castOld, hule, hu1]
              have hcv : castOld v = (Fin.last w.length, v.2) := by
                ext <;> simp [castOld, hvle, hv1]
              rw [hcu, hcv]
              have hru := st.hright u.2
              have hrv := st.hright v.2
              rw [hm1] at hru hrv
              dsimp [shift1, bdyLab2] at hru hrv ⊢
              ext; simp [hru, hrv]
            · simp only [lab', hu1, hv1, Nat.not_succ_le_self, ↓reduceIte]
        hreach := fun u v huv => by
          by_cases hu : u.1.val ≤ w.length <;> by_cases hv : v.1.val ≤ w.length
          · rw [hlab'_old u hu, hlab'_old v hv] at huv
            have hr := openGraph_snoc_lift w g s s' hs' (st.hreach _ _ (hshift_inj huv))
            rwa [h_old_eq u hu, h_old_eq v hv] at hr
          · rw [hlab'_old u hu] at huv
            have hv' : lab' v = ⟨1, by omega⟩ := by simp [lab', hv]
            rw [hv'] at huv
            dsimp [shift1] at huv
            split_ifs at huv with h1
            · have h0 := congrArg Fin.val huv; simp at h0; omega
            · exact absurd (congrArg Fin.val huv) h1
          · rw [hlab'_old v hv] at huv
            have hu' : lab' u = ⟨1, by omega⟩ := by simp [lab', hu]
            rw [hu'] at huv
            dsimp [shift1] at huv
            split_ifs at huv with h1
            · have h0 := congrArg Fin.val huv; simp at h0; omega
            · exact absurd (congrArg Fin.val huv.symm) h1
          · have hu1 : u.1.val = w.length + 1 := by have := u.1.isLt; simp at this; omega
            have hv1 : v.1.val = w.length + 1 := by have := v.1.isLt; simp at this; omega
            have hcup := openGraph_snoc_cup w g s hb
            have hsame : ∀ j : Fin 2, (openGraph (w ++ [g]) s).Reachable
                (⟨w.length + 1, by simp⟩, j) (⟨w.length + 1, by simp⟩, g.1.castSucc) := by
              intro j; fin_cases j
              · rw [hg0]; exact SimpleGraph.Reachable.refl _
              · change (openGraph (w ++ [g]) s).Reachable
                  (⟨w.length + 1, by simp⟩, (0 : Fin 1).succ) (⟨w.length + 1, by simp⟩, g.1.castSucc)
                rw [hg0] at hcup ⊢; exact hcup.symm
            have hueq : u = (⟨w.length + 1, by simp⟩, u.2) := Prod.ext (Fin.ext hu1) rfl
            have hveq : v = (⟨w.length + 1, by simp⟩, v.2) := Prod.ext (Fin.ext hv1) rfl
            rw [hueq, hveq]
            exact (hsame u.2).trans (hsame v.2).symm
      }, by simp [hb, hm]⟩
  · -- Straight through (s last = false)
    have hfalse : s ⟨w.length, by simp⟩ = false := Bool.eq_false_iff.mpr hb
    let lab' : StateVertex (w ++ [g]) → Fin (2 + st.c) := fun p => st.lab (castOld p)
    have hstep_reach : ∀ p : StateVertex (w ++ [g]),
        (openGraph (w ++ [g]) s).Reachable p
          (⟨(castOld p).1.val, by rw [List.length_append, List.length_singleton]; omega⟩, (castOld p).2) := by
      intro p
      by_cases hp : p.1.val ≤ w.length
      · rw [h_old_eq p hp]
      · have hp1 : p.1.val = w.length + 1 := by have := p.1.isLt; simp at this; omega
        have heq1 : p = (⟨w.length + 1, by simp⟩, p.2) := Prod.ext (Fin.ext hp1) rfl
        have heq2 : ((⟨(castOld p).1.val, by rw [List.length_append, List.length_singleton]; omega⟩, (castOld p).2) : StateVertex (w ++ [g])) =
            (⟨w.length, by simp⟩, p.2) := by ext <;> simp [castOld, hp]
        rw [heq2, heq1]
        exact (openGraph_snoc_straight w g s p.2 (Or.inl hfalse)).symm
    refine ⟨{
      m := st.m
      c := st.c
      lab := lab'
      hleft := fun j => by
        dsimp [lab']
        have hc : castOld (0, j) = (0, j) := by ext <;> simp [castOld]
        rw [hc]; exact st.hleft j
      hright := fun j => by
        dsimp [lab']
        have hc : castOld (Fin.last (w ++ [g]).length, j) = (Fin.last w.length, j) := by
          ext <;> simp [castOld, hlen]
        rw [hc]; exact st.hright j
      hsurj := fun y => by
        obtain ⟨u, hu⟩ := st.hsurj y
        refine ⟨(⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2), ?_⟩
        dsimp [lab']
        have hc : castOld (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2) = u := by
          ext <;> simp [castOld, Nat.le_of_lt_succ u.1.isLt]
        rw [hc, hu]
      harc := fun u v huv => by
        rcases huv with ⟨k, hk⟩
        by_cases hkw : k.val < w.length
        · have hget : (w ++ [g]).get k = w.get ⟨k.val, hkw⟩ := by
            simp [List.get_eq_getElem, List.getElem_append_left hkw]
          have hsk : s k = s' ⟨k.val, hkw⟩ := by
            rw [hs' ⟨k.val, hkw⟩]
          have hu_le : u.1.val ≤ w.length := by
            simp only [hget, hsk] at hk
            split_ifs at hk
            · rcases hk with ⟨⟨h1, _, _⟩, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> omega
            · rcases hk with ⟨h1, _, _⟩; omega
          have hv_le : v.1.val ≤ w.length := by
            simp only [hget, hsk] at hk
            split_ifs at hk
            · rcases hk with ⟨⟨_, h2, _⟩, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> omega
            · rcases hk with ⟨_, h2, _⟩; omega
          apply st.harc
          refine ⟨⟨k.val, hkw⟩, ?_⟩
          simpa only [hget, hsk, castOld, hu_le, hv_le, ↓reduceDIte] using hk
        · have hkeq : k = ⟨w.length, by simp⟩ := by
            ext; dsimp; have hlt := k.isLt; simp at hlt; omega
          have hsk : s k = false := by rw [hkeq]; exact hfalse
          rw [hsk] at hk
          simp only [Bool.false_eq_true, ↓reduceIte, hkeq] at hk
          rcases hk with ⟨hu1, hv1, huv2⟩
          dsimp [lab']
          have hcu : castOld u = (Fin.last w.length, u.2) := by
            ext <;> simp [castOld, hu1]
          have hcv : castOld v = (Fin.last w.length, v.2) := by
            ext <;> simp [castOld, hv1]
          rw [hcu, hcv, huv2]
      hreach := fun u v huv =>
        (hstep_reach u).trans
          ((openGraph_snoc_lift w g s s' hs' (st.hreach _ _ huv)).trans (hstep_reach v).symm)
    }, by simp [hfalse]⟩

private lemma openState2_close_card {w : Word 1} {s : Fin w.length → Bool}
    (st : OpenState2 w s) :
    Nat.card (stateGraph w s).ConnectedComponent = (if st.m = 0 then 2 else 1) + st.c := by
  by_cases hm : st.m = 0
  · simp only [hm, ↓reduceIte]
    refine natCard_connectedComponent_of_label (stateGraph w s) (2 + st.c) st.lab st.hsurj ?_ ?_
    · intro u v huv
      rcases huv.2 with h | h
      · rcases h with ⟨h0, h1, h2⟩ | hopen
        · have hu : u = (0, u.2) := Prod.ext (Fin.ext h0) rfl
          have hv : v = (Fin.last w.length, u.2) := Prod.ext (Fin.ext h1) h2.symm
          rw [hu, hv]; ext; rw [st.hleft, st.hright, hm]
          generalize u.2 = j; fin_cases j <;> rfl
        · exact st.harc u v hopen
      · rcases h with ⟨h0, h1, h2⟩ | hopen
        · have hv : v = (0, v.2) := Prod.ext (Fin.ext h0) rfl
          have hu : u = (Fin.last w.length, v.2) := Prod.ext (Fin.ext h1) h2.symm
          rw [hu, hv]; ext; rw [st.hleft, st.hright, hm]
          generalize v.2 = j; fin_cases j <;> rfl
        · exact (st.harc v u hopen).symm
    · intro u v huv
      exact openGraph_le_stateGraph w s (st.hreach u v huv)
  · simp only [hm, ↓reduceIte]
    have hm1 : st.m = 1 := by revert hm; generalize st.m = x; fin_cases x <;> decide
    let q : Fin (2 + st.c) → Fin (1 + st.c) := fun y =>
      if h : y.val = 0 then ⟨0, by omega⟩ else ⟨y.val - 1, by omega⟩
    refine natCard_connectedComponent_of_label (stateGraph w s) (1 + st.c) (q ∘ st.lab) ?_ ?_ ?_
    · intro y
      by_cases hy0 : y.val = 0
      · obtain ⟨u, hu⟩ := st.hsurj ⟨0, by omega⟩
        refine ⟨u, ?_⟩; ext; simp [q, hu, hy0]
      · obtain ⟨u, hu⟩ := st.hsurj ⟨y.val + 1, by omega⟩
        refine ⟨u, ?_⟩; ext; simp [q, hu]
    · intro u v huv
      have harc : ∀ a b, stateArc w s a b → q (st.lab a) = q (st.lab b) := by
        intro a b hab
        rcases hab with ⟨h0, h1, h2⟩ | hopen
        · have ha : a = (0, a.2) := Prod.ext (Fin.ext h0) rfl
          have hb : b = (Fin.last w.length, a.2) := Prod.ext (Fin.ext h1) h2.symm
          rw [ha, hb]
          have hl := st.hleft a.2; have hr := st.hright a.2
          rw [hm1] at hl hr; dsimp [bdyLab2] at hl hr
          ext; simp [q, hl, hr]
        · exact congrArg q (st.harc a b hopen)
      rcases huv.2 with h | h
      · exact harc u v h
      · exact (harc v u h).symm
    · intro u v huv
      by_cases heq : st.lab u = st.lab v
      · exact openGraph_le_stateGraph w s (st.hreach u v heq)
      · have h01 : ((st.lab u).val = 0 ∨ (st.lab u).val = 1) ∧
            ((st.lab v).val = 0 ∨ (st.lab v).val = 1) := by
          dsimp [q] at huv
          split_ifs at huv with h1 h2 h2
          · exact ⟨Or.inl h1, Or.inl h2⟩
          · have hv := congrArg Fin.val huv; dsimp at hv; exact ⟨Or.inl h1, Or.inr (by omega)⟩
          · have hv := congrArg Fin.val huv; dsimp at hv; exact ⟨Or.inr (by omega), Or.inl h2⟩
          · have hv := congrArg Fin.val huv; dsimp at hv
            exact absurd (Fin.ext (by omega)) heq
        have hcl := stateGraph_closure_adj w s 0
        have hto0 : ∀ x, ((st.lab x).val = 0 ∨ (st.lab x).val = 1) →
            (stateGraph w s).Reachable x (0, 0) := by
          intro x hx
          rcases hx with h0 | h1
          · have hl : st.lab x = st.lab (0, 0) := by
              ext; rw [h0, st.hleft, hm1]; rfl
            exact openGraph_le_stateGraph w s (st.hreach x (0, 0) hl)
          · have hr : st.lab x = st.lab (Fin.last w.length, 0) := by
              ext; rw [h1, st.hright, hm1]; rfl
            exact (openGraph_le_stateGraph w s (st.hreach x _ hr)).trans hcl.symm
        exact (hto0 u h01.1).trans (hto0 v h01.2).symm

private noncomputable def tl2Step (g : Fin 1 × Bool) (v : LaurentPolynomial ℤ × LaurentPolynomial ℤ) :
    LaurentPolynomial ℤ × LaurentPolynomial ℤ :=
  if g.2 then
    (T 1 * v.1, T (-1) * v.1 + (T 1 + T (-1) * delta) * v.2)
  else
    (T (-1) * v.1, T 1 * v.1 + (T (-1) + T 1 * delta) * v.2)

private noncomputable def tl2Eval : Word 1 → LaurentPolynomial ℤ × LaurentPolynomial ℤ
  | [] => (1, 0)
  | w => w.foldl (fun acc g => tl2Step g acc) (1, 0)

private lemma tl2Eval_nil : tl2Eval [] = (1, 0) := rfl

private lemma tl2Eval_snoc (w : Word 1) (g : Fin 1 × Bool) :
    tl2Eval (w ++ [g]) = tl2Step g (tl2Eval w) := by
  cases w with
  | nil => simp [tl2Eval]
  | cons a rest => simp [tl2Eval]

private lemma bracket1_eq_tl2 (w : Word 1) :
    bracket w = delta * (tl2Eval w).1 + (tl2Eval w).2 := by
  suffices h : ∀ w : Word 1,
      ∃ (S : ∀ s : Fin w.length → Bool, OpenState2 w s),
        (∑ s : Fin w.length → Bool,
          if (S s).m = 0 then
            T (∑ k : Fin w.length, if s k = (w.get k).2 then -1 else 1) * delta ^ (S s).c
          else 0) = (tl2Eval w).1 ∧
        (∑ s : Fin w.length → Bool,
          if (S s).m = 1 then
            T (∑ k : Fin w.length, if s k = (w.get k).2 then -1 else 1) * delta ^ (S s).c
          else 0) = (tl2Eval w).2 by
    obtain ⟨S, h0, h1⟩ := h w
    unfold bracket
    have hterm : ∀ s : Fin w.length → Bool,
        T (∑ k : Fin w.length, if s k = (w.get k).2 then -1 else 1) *
          delta ^ (Nat.card (stateGraph w s).ConnectedComponent - 1) =
        delta * (if (S s).m = 0 then
            T (∑ k : Fin w.length, if s k = (w.get k).2 then -1 else 1) * delta ^ (S s).c else 0) +
          (if (S s).m = 1 then
            T (∑ k : Fin w.length, if s k = (w.get k).2 then -1 else 1) * delta ^ (S s).c else 0) := by
      intro s
      rw [openState2_close_card (S s)]
      have hm : (S s).m = 0 ∨ (S s).m = 1 := by generalize (S s).m = x; fin_cases x <;> simp
      rcases hm with h0m | h1m
      · simp only [h0m, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, add_zero]
        rw [show 2 + (S s).c - 1 = (S s).c + 1 by omega, pow_succ]
        ring
      · simp only [h1m, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
        rw [show 1 + (S s).c - 1 = (S s).c by omega]
    change ∑ s : Fin w.length → Bool,
      T (∑ k : Fin w.length, if s k = (w.get k).2 then -1 else 1) *
        delta ^ (Nat.card (stateGraph w s).ConnectedComponent - 1) = _
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1]
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun s => openState2_nil s, ?_, ?_⟩
    · simp [tl2Eval, openState2_nil]
    · simp [tl2Eval, openState2_nil]
  | append_singleton w g ih =>
    obtain ⟨S, h0, h1⟩ := ih
    let snocSt (s : Fin (w ++ [g]).length → Bool) :=
      openState2_snoc w g s (fun k => s ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) (fun _ => rfl)
        (S (fun k => s ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩))
    refine ⟨fun s => (snocSt s).1, ?_, ?_⟩
    · rw [tl2Eval_snoc, sum_states_snoc]
      have hbody : ∀ s' : Fin w.length → Bool,
          (let sF : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else false
           let sT : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else true
           (if (snocSt sF).1.m = 0 then
             T (∑ k : Fin (w ++ [g]).length, if sF k = ((w ++ [g]).get k).2 then -1 else 1) * delta ^ (snocSt sF).1.c else 0) +
           (if (snocSt sT).1.m = 0 then
             T (∑ k : Fin (w ++ [g]).length, if sT k = ((w ++ [g]).get k).2 then -1 else 1) * delta ^ (snocSt sT).1.c else 0)) =
          (if g.2 then T 1 else T (-1)) *
            (if (S s').m = 0 then T (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) * delta ^ (S s').c else 0) := by
        intro s'
        dsimp only
        set sF : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else false
        set sT : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else true
        have hF_sub : (fun k : Fin w.length => sF ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) = s' := by
          funext k; simp [sF, k.isLt]
        have hT_sub : (fun k : Fin w.length => sT ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) = s' := by
          funext k; simp [sT, k.isLt]
        have hF_spec : (snocSt sF).1.m = (S s').m ∧ (snocSt sF).1.c = (S s').c := by
          have h := of_if_false (by simp [sF]) (snocSt sF).2
          exact ⟨h.1.trans (congrArg (fun x => (S x).m) hF_sub),
                 h.2.trans (congrArg (fun x => (S x).c) hF_sub)⟩
        have hT_m1 : (snocSt sT).1.m = 1 := by
          have h := of_if_true (by simp [sT]) (snocSt sT).2
          split_ifs at h <;> exact h.1
        have hsum_split : ∀ (b : Bool),
            (∑ k : Fin (w ++ [g]).length,
              if (if hk : k.val < w.length then s' ⟨k.val, hk⟩ else b) = ((w ++ [g]).get k).2 then (-1 : ℤ) else 1) =
            (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) + (if b = g.2 then -1 else 1) := by
          intro b
          rw [sum_fin_append_singleton]
          congr 1
          · apply Finset.sum_congr rfl; intro k _
            simp [List.get_eq_getElem, k.isLt, List.getElem_append_left]
          · simp [List.get_eq_getElem]
        have hsumF : (∑ k : Fin (w ++ [g]).length, if sF k = ((w ++ [g]).get k).2 then (-1 : ℤ) else 1) =
            (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) + (if g.2 then 1 else -1) := by
          have := hsum_split false
          cases hb2 : g.2 <;> simpa [sF, hb2] using this
        rw [hT_m1, if_neg (by decide : (1 : Fin 2) ≠ 0), add_zero, hF_spec.1, hF_spec.2, hsumF, T_add]
        cases hb2 : g.2 <;> by_cases hm : (S s').m = 0 <;>
          simp only [hb2, hm, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_mul, add_zero, zero_add] <;> ring
      simp_rw [hbody, ← Finset.mul_sum, h0]
      unfold tl2Step; cases g.2 <;> simp
    · rw [tl2Eval_snoc, sum_states_snoc]
      have hbody : ∀ s' : Fin w.length → Bool,
          (let sF : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else false
           let sT : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else true
           (if (snocSt sF).1.m = 1 then
             T (∑ k : Fin (w ++ [g]).length, if sF k = ((w ++ [g]).get k).2 then -1 else 1) * delta ^ (snocSt sF).1.c else 0) +
           (if (snocSt sT).1.m = 1 then
             T (∑ k : Fin (w ++ [g]).length, if sT k = ((w ++ [g]).get k).2 then -1 else 1) * delta ^ (snocSt sT).1.c else 0)) =
          (if g.2 then T (-1) else T 1) *
            (if (S s').m = 0 then T (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) * delta ^ (S s').c else 0) +
          (if g.2 then T 1 + T (-1) * delta else T (-1) + T 1 * delta) *
            (if (S s').m = 1 then T (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) * delta ^ (S s').c else 0) := by
        intro s'
        dsimp only
        set sF : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else false
        set sT : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else true
        have hF_sub : (fun k : Fin w.length => sF ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) = s' := by
          funext k; simp [sF, k.isLt]
        have hT_sub : (fun k : Fin w.length => sT ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) = s' := by
          funext k; simp [sT, k.isLt]
        have hF_spec : (snocSt sF).1.m = (S s').m ∧ (snocSt sF).1.c = (S s').c := by
          have h := of_if_false (by simp [sF]) (snocSt sF).2
          exact ⟨h.1.trans (congrArg (fun x => (S x).m) hF_sub),
                 h.2.trans (congrArg (fun x => (S x).c) hF_sub)⟩
        have hT_spec : if (S s').m = 0 then (snocSt sT).1.m = 1 ∧ (snocSt sT).1.c = (S s').c
            else (snocSt sT).1.m = 1 ∧ (snocSt sT).1.c = (S s').c + 1 := by
          have h := of_if_true (by simp [sT]) (snocSt sT).2
          have hmEq : (S (fun k => sT ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩)).m = (S s').m :=
            congrArg (fun x => (S x).m) hT_sub
          have hcEq : (S (fun k => sT ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩)).c = (S s').c :=
            congrArg (fun x => (S x).c) hT_sub
          by_cases hm0 : (S s').m = 0
          · have h' := of_if_true (hmEq.trans hm0) h
            rw [if_pos hm0]
            exact ⟨h'.1, h'.2.trans hcEq⟩
          · have h' := of_if_false (fun he => hm0 (hmEq.symm.trans he)) h
            rw [if_neg hm0]
            exact ⟨h'.1, h'.2.trans (congrArg (· + 1) hcEq)⟩
        have hsum_gen : ∀ (b : Bool),
            (∑ k : Fin (w ++ [g]).length,
              if (if hk : k.val < w.length then s' ⟨k.val, hk⟩ else b) = ((w ++ [g]).get k).2 then (-1 : ℤ) else 1) =
            (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) + (if b = g.2 then -1 else 1) := by
          intro b
          rw [sum_fin_append_singleton]
          congr 1
          · apply Finset.sum_congr rfl; intro k _
            simp [List.get_eq_getElem, k.isLt, List.getElem_append_left]
          · simp [List.get_eq_getElem]
        have hsumF := hsum_gen false
        have hsumT := hsum_gen true
        change (if (snocSt sF).1.m = 1 then
            T (∑ k : Fin (w ++ [g]).length, if sF k = ((w ++ [g]).get k).2 then -1 else 1) * delta ^ (snocSt sF).1.c else 0) +
          (if (snocSt sT).1.m = 1 then
            T (∑ k : Fin (w ++ [g]).length, if sT k = ((w ++ [g]).get k).2 then -1 else 1) * delta ^ (snocSt sT).1.c else 0) = _
        rw [hF_spec.1, hF_spec.2]
        have hm01 : (S s').m = 0 ∨ (S s').m = 1 := by generalize (S s').m = x; fin_cases x <;> simp
        rcases hm01 with hm0 | hm1
        · rw [if_pos hm0] at hT_spec
          rw [hm0, hT_spec.1, hT_spec.2]
          simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_add, mul_zero, add_zero]
          have hT' : (∑ k : Fin (w ++ [g]).length, if sT k = ((w ++ [g]).get k).2 then (-1 : ℤ) else 1) =
              (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) + (if true = g.2 then -1 else 1) := hsumT
          rw [hT', T_add]
          cases g.2 <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> ring
        · rw [if_neg (by rw [hm1]; decide)] at hT_spec
          rw [hm1, hT_spec.1, hT_spec.2]
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
          have hF' : (∑ k : Fin (w ++ [g]).length, if sF k = ((w ++ [g]).get k).2 then (-1 : ℤ) else 1) =
              (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) + (if false = g.2 then -1 else 1) := hsumF
          have hT' : (∑ k : Fin (w ++ [g]).length, if sT k = ((w ++ [g]).get k).2 then (-1 : ℤ) else 1) =
              (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) + (if true = g.2 then -1 else 1) := hsumT
          rw [hF', hT', T_add, T_add, pow_succ]
          cases g.2 <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> ring
      simp_rw [hbody, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1]
      unfold tl2Step; cases g.2 <;> simp

private lemma tl2Step_cancel (b : Bool) (v : LaurentPolynomial ℤ × LaurentPolynomial ℤ) :
    tl2Step (0, !b) (tl2Step (0, b) v) = v := by
  have h1 : T (1 : ℤ) * T (-1 : ℤ) = (1 : LaurentPolynomial ℤ) := by rw [← T_add]; simp
  have h2 : T (-1 : ℤ) * T (1 : ℤ) = (1 : LaurentPolynomial ℤ) := by rw [← T_add]; simp
  have h3 : T (1 : ℤ) + T (-1 : ℤ) * delta = -(T (-3 : ℤ)) := by
    unfold delta; rw [mul_sub, mul_neg, ← T_add, ← T_add]; ring
  have h4 : T (-1 : ℤ) + T (1 : ℤ) * delta = -(T (3 : ℤ)) := by
    unfold delta; rw [mul_sub, mul_neg, ← T_add, ← T_add]; ring
  have h5 : T (-3 : ℤ) * T (3 : ℤ) = (1 : LaurentPolynomial ℤ) := by rw [← T_add]; simp
  have h6 : T (3 : ℤ) * T (-3 : ℤ) = (1 : LaurentPolynomial ℤ) := by rw [← T_add]; simp
  have h7 : (T (-1 : ℤ) : LaurentPolynomial ℤ) * T (-1 : ℤ) = T (-2 : ℤ) := by rw [← T_add]; norm_num
  have h8 : (T (1 : ℤ) : LaurentPolynomial ℤ) * T (1 : ℤ) = T (2 : ℤ) := by rw [← T_add]; norm_num
  have h9 : (T (3 : ℤ) : LaurentPolynomial ℤ) * T (-1 : ℤ) = T (2 : ℤ) := by rw [← T_add]; norm_num
  have h10 : (T (-3 : ℤ) : LaurentPolynomial ℤ) * T (1 : ℤ) = T (-2 : ℤ) := by rw [← T_add]; norm_num
  cases b <;> simp only [tl2Step, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    h3, h4] <;> apply Prod.ext
  · change T 1 * (T (-1) * v.1) = v.1
    rw [← mul_assoc, h1, one_mul]
  · change T (-1) * (T (-1) * v.1) + -T (-3) * (T 1 * v.1 + -T 3 * v.2) = v.2
    linear_combination v.1 * h7 - v.1 * h10 + v.2 * h5
  · change T (-1) * (T 1 * v.1) = v.1
    rw [← mul_assoc, h2, one_mul]
  · change T 1 * (T 1 * v.1) + -T 3 * (T (-1) * v.1 + -T (-3) * v.2) = v.2
    linear_combination v.1 * h8 - v.1 * h9 + v.2 * h6

private lemma tl2Eval_append (u v : Word 1) :
    tl2Eval (u ++ v) = v.foldl (fun acc g => tl2Step g acc) (tl2Eval u) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v g ih =>
    rw [← List.append_assoc, tl2Eval_snoc, ih, List.foldl_append]
    rfl

private lemma tl2Eval_eq_of_writhe (w : Word 1) :
    let e : ℤ := ∑ k : Fin w.length, if (w.get k).2 then 1 else -1
    (tl2Eval w).1 = T e ∧
      delta * (tl2Eval w).2 = (if Even e then 1 else -1) * T (-3 * e) - T e := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [tl2Eval]
  | append_singleton w g ih =>
    rcases ih with ⟨ih1, ih2⟩
    have he_eq : (∑ k : Fin (w ++ [g]).length, if ((w ++ [g]).get k).2 then (1 : ℤ) else -1) =
        (∑ k : Fin w.length, if (w.get k).2 then 1 else -1) + (if g.2 then 1 else -1) := by
      rw [sum_fin_append_singleton]
      congr 1
      · apply Finset.sum_congr rfl; intro k _
        simp [List.get_eq_getElem, k.isLt, List.getElem_append_left]
      · simp [List.get_eq_getElem]
    set e : ℤ := ∑ k : Fin w.length, if (w.get k).2 then 1 else -1
    rw [he_eq, tl2Eval_snoc]
    have hpar_add : ∀ a : ℤ, Even (a + 1) ↔ ¬ Even a := fun a => by
      constructor
      · rintro ⟨r, hr⟩ ⟨s, hs⟩; omega
      · intro h; rw [Int.not_even_iff_odd] at h; rcases h with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
    have hpar_sub : ∀ a : ℤ, Even (a + -1) ↔ ¬ Even a := fun a => by
      constructor
      · rintro ⟨r, hr⟩ ⟨s, hs⟩; omega
      · intro h; rw [Int.not_even_iff_odd] at h; rcases h with ⟨r, hr⟩; exact ⟨r, by omega⟩
    have h3p : T (1 : ℤ) + T (-1 : ℤ) * delta = -(T (-3 : ℤ)) := by
      unfold delta; rw [mul_sub, mul_neg, ← T_add, ← T_add]; ring
    have h3m : T (-1 : ℤ) + T (1 : ℤ) * delta = -(T (3 : ℤ)) := by
      unfold delta; rw [mul_sub, mul_neg, ← T_add, ← T_add]; ring
    have hd_m1 : delta * T (-1 : ℤ) = -T 1 - T (-3) := by
      unfold delta; rw [sub_mul, neg_mul, ← T_add, ← T_add]; norm_num
    have hd_p1 : delta * T (1 : ℤ) = -T 3 - T (-1) := by
      unfold delta; rw [sub_mul, neg_mul, ← T_add, ← T_add]; norm_num
    cases hg : g.2
    · simp only [tl2Step, hg, Bool.false_eq_true, ↓reduceIte, ih1, h3m]
      constructor
      · rw [← T_add, add_comm]
      · have hev : (if Even (e + -1) then (1 : LaurentPolynomial ℤ) else -1) =
            -(if Even e then (1 : LaurentPolynomial ℤ) else -1) := by
          by_cases h : Even e <;> simp [h, hpar_sub]
        rw [hev, mul_add, ← mul_assoc, hd_p1]
        have hstep : delta * (-T 3 * (tl2Eval w).2) = -T 3 * (delta * (tl2Eval w).2) := by ring
        rw [hstep, ih2]
        have ht1 : (T (3 : ℤ) : LaurentPolynomial ℤ) * T e = T (e + 3) := by rw [← T_add, add_comm]
        have ht2 : (T (-1 : ℤ) : LaurentPolynomial ℤ) * T e = T (e + -1) := by rw [← T_add, add_comm]
        have ht3 : (T (3 : ℤ) : LaurentPolynomial ℤ) * T (-3 * e) = T (-3 * (e + -1)) := by
          rw [← T_add]; congr 1; ring
        have hmul : (-(T 3 : LaurentPolynomial ℤ) - T (-1)) * T e +
            -T 3 * ((if Even e then 1 else -1) * T (-3 * e) - T e) =
            -(if Even e then 1 else -1) * (T 3 * T (-3 * e)) - T (-1) * T e := by ring
        rw [hmul, ht3, ht2]
    · simp only [tl2Step, hg, ↓reduceIte, ih1, h3p]
      constructor
      · rw [← T_add, add_comm]
      · have hev : (if Even (e + 1) then (1 : LaurentPolynomial ℤ) else -1) =
            -(if Even e then (1 : LaurentPolynomial ℤ) else -1) := by
          by_cases h : Even e <;> simp [h, hpar_add]
        rw [hev, mul_add, ← mul_assoc, hd_m1]
        have hstep : delta * (-T (-3) * (tl2Eval w).2) = -T (-3) * (delta * (tl2Eval w).2) := by ring
        rw [hstep, ih2]
        have ht2 : (T (1 : ℤ) : LaurentPolynomial ℤ) * T e = T (e + 1) := by rw [← T_add, add_comm]
        have ht3 : (T (-3 : ℤ) : LaurentPolynomial ℤ) * T (-3 * e) = T (-3 * (e + 1)) := by
          rw [← T_add]; congr 1; ring
        have hmul : (-(T 1 : LaurentPolynomial ℤ) - T (-3)) * T e +
            -T (-3) * ((if Even e then 1 else -1) * T (-3 * e) - T e) =
            -(if Even e then 1 else -1) * (T (-3) * T (-3 * e)) - T 1 * T e := by ring
        rw [hmul, ht3, ht2]

private lemma jones_one_ne_one_of_writhe_ge_three (w : Word 1)
    (he3 : 3 ≤ (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1).natAbs) :
    jones w ≠ 1 := by
  intro hj
  set e : ℤ := ∑ k : Fin w.length, if (w.get k).2 then 1 else -1
  have htl := tl2Eval_eq_of_writhe w
  have hbr := bracket1_eq_tl2 w
  have hsc : (C (if Even e then (1 : ℤ) else -1) : LaurentPolynomial ℤ) =
      if Even e then 1 else -1 := by
    by_cases h : Even e <;> simp [h]
  have hmul_delta : delta * jones w = delta := by rw [hj, mul_one]
  unfold jones at hmul_delta
  change delta * (C (if Even e then (1 : ℤ) else -1) * T (-3 * e) * bracket w) = delta at hmul_delta
  rw [hsc, hbr] at hmul_delta
  have h1 : delta * ((if Even e then (1 : LaurentPolynomial ℤ) else -1) * T (-3 * e) *
      (delta * (tl2Eval w).1 + (tl2Eval w).2)) =
      (if Even e then (1 : LaurentPolynomial ℤ) else -1) * T (-3 * e) *
      (delta ^ 2 * (tl2Eval w).1 + delta * (tl2Eval w).2) := by ring
  rw [h1, htl.1, htl.2] at hmul_delta
  have hd2 : delta ^ 2 = T 4 + 2 + T (-4) := by
    unfold delta
    have ha : (T (2 : ℤ) : LaurentPolynomial ℤ) * T 2 = T 4 := by rw [← T_add]; norm_num
    have hb : (T (-2 : ℤ) : LaurentPolynomial ℤ) * T (-2) = T (-4) := by rw [← T_add]; norm_num
    have hc : (T (2 : ℤ) : LaurentPolynomial ℤ) * T (-2) = 1 := by rw [← T_add]; simp
    linear_combination ha + hb + 2 * hc
  rw [hd2] at hmul_delta
  have hsign_sq : (if Even e then (1 : LaurentPolynomial ℤ) else -1) *
      (if Even e then (1 : LaurentPolynomial ℤ) else -1) = 1 := by
    by_cases h : Even e <;> simp [h]
  have h_lhs : (if Even e then (1 : LaurentPolynomial ℤ) else -1) * T (-3 * e) *
      ((T 4 + 2 + T (-4)) * T e + ((if Even e then 1 else -1) * T (-3 * e) - T e)) =
      (if Even e then 1 else -1) * (T (-2 * e + 4) + T (-2 * e) + T (-2 * e - 4)) + T (-6 * e) := by
    have ha : (T (-3 * e) : LaurentPolynomial ℤ) * (T 4 * T e) = T (-2 * e + 4) := by
      rw [← T_add, ← T_add]; congr 1; ring
    have hb : (T (-3 * e) : LaurentPolynomial ℤ) * T e = T (-2 * e) := by rw [← T_add]; congr 1; ring
    have hc : (T (-3 * e) : LaurentPolynomial ℤ) * (T (-4) * T e) = T (-2 * e - 4) := by
      rw [← T_add, ← T_add]; congr 1; ring
    have hd : (T (-3 * e) : LaurentPolynomial ℤ) * T (-3 * e) = T (-6 * e) := by rw [← T_add]; congr 1; ring
    linear_combination (if Even e then (1 : LaurentPolynomial ℤ) else -1) * ha +
      (if Even e then (1 : LaurentPolynomial ℤ) else -1) * hb +
      (if Even e then (1 : LaurentPolynomial ℤ) else -1) * hc +
      (T (-3 * e) * T (-3 * e)) * hsign_sq + hd
  rw [h_lhs] at hmul_delta
  -- Compare coefficient at `-6 * e`: since `|e| ≥ 3`, `-6 * e` differs from `2, -2, -2e+4, -2e, -2e-4`!
  have hcoeff := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-6 * e)) hmul_delta
  have hne1 : -2 * e + 4 ≠ -6 * e := by omega
  have hne2 : -2 * e ≠ -6 * e := by omega
  have hne3 : -2 * e - 4 ≠ -6 * e := by omega
  have hne4 : (2 : ℤ) ≠ -6 * e := by omega
  have hne5 : (-2 : ℤ) ≠ -6 * e := by omega
  by_cases hev : Even e
  · simp only [hev, ↓reduceIte, one_mul, delta, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_neg, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.neg_apply, T_apply_int, hne1, hne2, hne3, hne4, hne5] at hcoeff
    omega
  · simp only [hev, ↓reduceIte, neg_mul, one_mul, delta, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_neg, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.neg_apply, T_apply_int, hne1, hne2, hne3, hne4, hne5] at hcoeff
    omega

/- Part 4: `n = 2` (`TL_3`) exact bracket formula and `2 × 2` reduced Burau representation. -/

private def bdyLab3 (m : Fin 5) (side : Bool) (j : Fin 3) : Fin 3 :=
  match m.val, side, j.val with
  | 0, _, 0 => 0
  | 0, _, 1 => 1
  | 0, _, _ => 2
  | 1, false, 0 => 0
  | 1, false, 1 => 0
  | 1, false, _ => 2
  | 1, true, 0 => 1
  | 1, true, 1 => 1
  | 1, true, _ => 2
  | 2, false, 0 => 0
  | 2, false, _ => 1
  | 2, true, 0 => 0
  | 2, true, _ => 2
  | 3, false, 0 => 0
  | 3, false, 1 => 0
  | 3, false, _ => 2
  | 3, true, 0 => 2
  | 3, true, _ => 1
  | _, false, 0 => 0
  | _, false, _ => 1
  | _, true, 0 => 2
  | _, true, 1 => 2
  | _, true, _ => 0

private def tl3IsLoop (m : Fin 5) (gen : Fin 2) : Bool :=
  bdyLab3 m true gen.castSucc == bdyLab3 m true gen.succ

private def tl3Next (m : Fin 5) (gen : Fin 2) : Fin 5 :=
  match m.val, gen.val with
  | 0, 0 => 1
  | 0, _ => 2
  | 1, 0 => 1
  | 1, _ => 3
  | 2, 0 => 4
  | 2, _ => 2
  | 3, 0 => 1
  | 3, _ => 3
  | _, 0 => 4
  | _, _ => 2

private def tl3Perm (m : Fin 5) (gen : Fin 2) (x : Fin 3) : Fin 3 :=
  match m.val, gen.val, x.val with
  | 1, 1, 0 => 0
  | 1, 1, 1 => 2
  | 1, 1, _ => 1
  | 4, 1, 0 => 2
  | 4, 1, 1 => 1
  | 4, 1, _ => 0
  | _, _, _ => x

private lemma tl3Perm_invol (m : Fin 5) (gen : Fin 2) (x : Fin 3) :
    tl3Perm m gen (tl3Perm m gen x) = x := by
  fin_cases m <;> fin_cases gen <;> fin_cases x <;> rfl

private lemma tl3Perm_bdy_left (m : Fin 5) (gen : Fin 2) (hno : tl3IsLoop m gen = false) (j : Fin 3) :
    let a := bdyLab3 m true gen.castSucc
    let b := bdyLab3 m true gen.succ
    let mg (x : Fin 3) : Fin 3 := if x = b then a else x
    tl3Perm m gen (mg (bdyLab3 m false j)) = bdyLab3 (tl3Next m gen) false j := by
  revert hno
  fin_cases m <;> fin_cases gen <;> fin_cases j <;> decide

private lemma tl3Perm_bdy_right_cup (m : Fin 5) (gen : Fin 2) (hno : tl3IsLoop m gen = false)
    (j : Fin 3) (hj : j = gen.castSucc ∨ j = gen.succ) :
    tl3Perm m gen (bdyLab3 m true gen.succ) = bdyLab3 (tl3Next m gen) true j := by
  revert hno hj
  fin_cases m <;> fin_cases gen <;> fin_cases j <;> decide

private lemma tl3Perm_bdy_right_other (m : Fin 5) (gen : Fin 2) (hno : tl3IsLoop m gen = false)
    (j : Fin 3) (hj1 : j ≠ gen.castSucc) (hj2 : j ≠ gen.succ) :
    let a := bdyLab3 m true gen.castSucc
    let b := bdyLab3 m true gen.succ
    let mg (x : Fin 3) : Fin 3 := if x = b then a else x
    tl3Perm m gen (mg (bdyLab3 m true j)) = bdyLab3 (tl3Next m gen) true j := by
  revert hno hj1 hj2
  fin_cases m <;> fin_cases gen <;> fin_cases j <;> decide

private lemma tl3_loop_left_ne (m : Fin 5) (gen : Fin 2) (hloop : tl3IsLoop m gen = true) (j : Fin 3) :
    bdyLab3 m false j ≠ bdyLab3 m true gen.castSucc := by
  revert hloop
  fin_cases m <;> fin_cases gen <;> fin_cases j <;> decide

private lemma tl3_loop_other_ne (m : Fin 5) (gen : Fin 2) (hloop : tl3IsLoop m gen = true)
    (j : Fin 3) (hj1 : j ≠ gen.castSucc) (hj2 : j ≠ gen.succ) :
    bdyLab3 m true j ≠ bdyLab3 m true gen.castSucc := by
  revert hloop hj1 hj2
  fin_cases m <;> fin_cases gen <;> fin_cases j <;> decide

private lemma tl3_loop_next (m : Fin 5) (gen : Fin 2) (hloop : tl3IsLoop m gen = true) :
    tl3Next m gen = m := by
  revert hloop
  fin_cases m <;> fin_cases gen <;> decide

private structure OpenState3 (w : Word 2) (s : Fin w.length → Bool) where
  m : Fin 5
  c : ℕ
  lab : StateVertex w → Fin (3 + c)
  hleft : ∀ j : Fin 3, (lab (0, j)).val = (bdyLab3 m false j).val
  hright : ∀ j : Fin 3, (lab (Fin.last w.length, j)).val = (bdyLab3 m true j).val
  hsurj : Function.Surjective lab
  harc : ∀ u v, openArc w s u v → lab u = lab v
  hreach : ∀ u v, lab u = lab v → (openGraph w s).Reachable u v

private def openState3_nil (s : Fin ([] : Word 2).length → Bool) : OpenState3 [] s where
  m := 0
  c := 0
  lab p := p.2
  hleft j := by fin_cases j <;> rfl
  hright j := by fin_cases j <;> rfl
  hsurj y := ⟨(0, y), rfl⟩
  harc _ _ h := by rcases h with ⟨k, _⟩; exact Fin.elim0 k
  hreach u v huv := by
    have hu : u = v := Prod.ext (Fin.ext (by
      have h1 := u.1.isLt; have h2 := v.1.isLt; simp only [List.length_nil] at h1 h2; omega)) huv
    rw [hu]

private def liftFin3 (c : ℕ) (f : Fin 3 → Fin 3) (y : Fin (3 + c)) : Fin (3 + c) :=
  if h : y.val < 3 then ⟨(f ⟨y.val, h⟩).val, by omega⟩ else y

private lemma liftFin3_lt (c : ℕ) (f : Fin 3 → Fin 3) (y : Fin (3 + c)) (hy : y.val < 3) :
    (liftFin3 c f y).val = (f ⟨y.val, hy⟩).val := by
  simp [liftFin3, hy]

private lemma liftFin3_ge (c : ℕ) (f : Fin 3 → Fin 3) (y : Fin (3 + c)) (hy : ¬ y.val < 3) :
    liftFin3 c f y = y := by
  simp [liftFin3, hy]

private def openState3_snoc (w : Word 2) (g : Fin 2 × Bool)
    (s : Fin (w ++ [g]).length → Bool)
    (s' : Fin w.length → Bool)
    (hs' : ∀ k : Fin w.length, s' k = s ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩)
    (st : OpenState3 w s') :
    { st' : OpenState3 (w ++ [g]) s //
      if s ⟨w.length, by simp⟩ then
        st'.m = tl3Next st.m g.1 ∧
          st'.c = if tl3IsLoop st.m g.1 then st.c + 1 else st.c
      else st'.m = st.m ∧ st'.c = st.c } := by
  have hlen : (w ++ [g]).length = w.length + 1 := by simp
  let castOld : StateVertex (w ++ [g]) → StateVertex w := fun p =>
    if hp : p.1.val ≤ w.length then (⟨p.1.val, by omega⟩, p.2) else (Fin.last w.length, p.2)
  have h_old_eq : ∀ (p : StateVertex (w ++ [g])) (hp : p.1.val ≤ w.length),
      (⟨(castOld p).1.val, by rw [List.length_append, List.length_singleton]; omega⟩, (castOld p).2) = p := by
    intro p hp; ext <;> simp [castOld, hp]
  by_cases hb : s ⟨w.length, by simp⟩ = true
  · by_cases hloop : tl3IsLoop st.m g.1 = true
    · -- Loop closed at right boundary: closed label `a` moves to `3 + st.c`; new cup gets `a`.
      let a : Fin 3 := bdyLab3 st.m true g.1.castSucc
      have hab : bdyLab3 st.m true g.1.succ = a := by
        dsimp [tl3IsLoop] at hloop
        exact (beq_iff_eq.mp hloop).symm
      let shiftA : Fin (3 + st.c) → Fin (3 + (st.c + 1)) := fun y =>
        if y.val = a.val then ⟨3 + st.c, by omega⟩ else ⟨y.val, by omega⟩
      have hshift_inj : Function.Injective shiftA := by
        intro x y hxy
        dsimp [shiftA] at hxy
        split_ifs at hxy with hx hy hy
        · exact Fin.ext (hx.trans hy.symm)
        · have h1 := congrArg Fin.val hxy; have := y.isLt; dsimp at h1; omega
        · have h1 := congrArg Fin.val hxy; have := x.isLt; dsimp at h1; omega
        · exact Fin.ext (by have h0 := congrArg Fin.val hxy; dsimp at h0; exact h0)
      let lab' : StateVertex (w ++ [g]) → Fin (3 + (st.c + 1)) := fun p =>
        if p.1.val ≤ w.length then shiftA (st.lab (castOld p))
        else if p.2 = g.1.castSucc ∨ p.2 = g.1.succ then ⟨a.val, by omega⟩
        else shiftA (st.lab (Fin.last w.length, p.2))
      have hlab'_old : ∀ (p : StateVertex (w ++ [g])) (hp : p.1.val ≤ w.length),
          lab' p = shiftA (st.lab (castOld p)) := fun p hp => by simp [lab', hp]
      have hlab'_new_cup : ∀ j : Fin 3, (j = g.1.castSucc ∨ j = g.1.succ) →
          lab' (Fin.last (w ++ [g]).length, j) = ⟨a.val, by omega⟩ := by
        intro j hj; simp only [lab', Fin.val_last, hlen, Nat.not_succ_le_self, ↓reduceIte, hj]
      have hlab'_new_other : ∀ j : Fin 3, j ≠ g.1.castSucc → j ≠ g.1.succ →
          lab' (Fin.last (w ++ [g]).length, j) = shiftA (st.lab (Fin.last w.length, j)) := by
        intro j hj1 hj2; simp only [lab', Fin.val_last, hlen, Nat.not_succ_le_self, ↓reduceIte, hj1, hj2, or_self]
      refine ⟨{
        m := st.m
        c := st.c + 1
        lab := lab'
        hleft := fun j => by
          rw [hlab'_old (0, j) (Nat.zero_le _)]
          have hc : castOld (0, j) = (0, j) := by ext <;> simp [castOld]
          rw [hc]
          have hl := st.hleft j
          have hne : bdyLab3 st.m false j ≠ a := tl3_loop_left_ne st.m g.1 hloop j
          have hne' : (bdyLab3 st.m false j).val ≠ a.val := fun h => hne (Fin.ext h)
          dsimp [shiftA]; simp [hl, hne']
        hright := fun j => by
          by_cases hj : j = g.1.castSucc ∨ j = g.1.succ
          · rw [hlab'_new_cup j hj]
            rcases hj with rfl | rfl
            · rfl
            · exact congrArg Fin.val hab.symm
          · push Not at hj
            rw [hlab'_new_other j hj.1 hj.2]
            have hr := st.hright j
            have hne : bdyLab3 st.m true j ≠ a := tl3_loop_other_ne st.m g.1 hloop j hj.1 hj.2
            have hne' : (bdyLab3 st.m true j).val ≠ a.val := fun h => hne (Fin.ext h)
            dsimp [shiftA]; simp [hr, hne']
        hsurj := fun y => by
          by_cases hya : y.val = a.val
          · refine ⟨(Fin.last (w ++ [g]).length, g.1.castSucc), ?_⟩
            ext; rw [hlab'_new_cup _ (Or.inl rfl)]; exact hya.symm
          · by_cases hyl : y.val = 3 + st.c
            · obtain ⟨u, hu⟩ := st.hsurj ⟨a.val, by omega⟩
              refine ⟨(⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2), ?_⟩
              rw [hlab'_old _ (Nat.le_of_lt_succ u.1.isLt)]
              have hc : castOld (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2) = u := by
                ext <;> simp [castOld, Nat.le_of_lt_succ u.1.isLt]
              rw [hc, hu]; ext; simp [shiftA, hyl]
            · obtain ⟨u, hu⟩ := st.hsurj ⟨y.val, by omega⟩
              refine ⟨(⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2), ?_⟩
              rw [hlab'_old _ (Nat.le_of_lt_succ u.1.isLt)]
              have hc : castOld (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2) = u := by
                ext <;> simp [castOld, Nat.le_of_lt_succ u.1.isLt]
              rw [hc, hu]; ext; simp [shiftA, hya]
        harc := fun u v huv => by
          rcases huv with ⟨k, hk⟩
          by_cases hkw : k.val < w.length
          · have hget : (w ++ [g]).get k = w.get ⟨k.val, hkw⟩ := by
              simp [List.get_eq_getElem, List.getElem_append_left hkw]
            have hsk : s k = s' ⟨k.val, hkw⟩ := by
              rw [hs' ⟨k.val, hkw⟩]
            have hu_le : u.1.val ≤ w.length := by
              simp only [hget, hsk] at hk
              split_ifs at hk
              · rcases hk with ⟨⟨h1, _, _⟩, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> omega
              · rcases hk with ⟨h1, _, _⟩; omega
            have hv_le : v.1.val ≤ w.length := by
              simp only [hget, hsk] at hk
              split_ifs at hk
              · rcases hk with ⟨⟨_, h2, _⟩, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> omega
              · rcases hk with ⟨_, h2, _⟩; omega
            rw [hlab'_old u hu_le, hlab'_old v hv_le]
            congr 1; apply st.harc
            refine ⟨⟨k.val, hkw⟩, ?_⟩
            simpa only [hget, hsk, castOld, hu_le, hv_le, ↓reduceDIte] using hk
          · have hkeq : k = ⟨w.length, by simp⟩ := by
              ext; dsimp; have hlt := k.isLt; simp at hlt; omega
            have hget : (w ++ [g]).get k = g := by rw [hkeq]; simp [List.get_eq_getElem]
            have hsk : s k = true := by rw [hkeq]; exact hb
            rw [hget, hsk] at hk
            simp only [↓reduceIte, hkeq] at hk
            rcases hk with ⟨⟨hu1, hv1, huv2⟩, h1, h2⟩ | ⟨hu1, hv1, hu2, hv2⟩ | ⟨hu1, hv1, hu2, hv2⟩
            · have hule : u.1.val ≤ w.length := by omega
              rw [hlab'_old u hule]
              have hcu : castOld u = (Fin.last w.length, u.2) := by
                ext <;> simp [castOld, hule, hu1]
              have hveq : v = (Fin.last (w ++ [g]).length, u.2) := by
                ext; simp [hv1, hlen]; exact congrArg Fin.val huv2.symm
              rw [hcu, hveq, hlab'_new_other u.2 (fun h => h1 (congrArg Fin.val h))
                (fun h => h2 (congrArg Fin.val h))]
            · have hule : u.1.val ≤ w.length := by omega
              have hvle : v.1.val ≤ w.length := by omega
              rw [hlab'_old u hule, hlab'_old v hvle]
              have hcu : castOld u = (Fin.last w.length, g.1.castSucc) := by
                ext <;> simp [castOld, hule, hu1, hu2]
              have hcv : castOld v = (Fin.last w.length, g.1.succ) := by
                ext <;> simp [castOld, hvle, hv1, hv2]
              rw [hcu, hcv]
              have hru := st.hright g.1.castSucc
              have hrv := st.hright g.1.succ
              rw [hab] at hrv
              ext; simp [shiftA, hru, hrv, a]
            · have hueq : u = (Fin.last (w ++ [g]).length, g.1.castSucc) := by
                ext; simp [hu1, hlen]; exact hu2
              have hveq : v = (Fin.last (w ++ [g]).length, g.1.succ) := by
                ext; simp [hv1, hlen]; exact hv2
              rw [hueq, hveq, hlab'_new_cup _ (Or.inl rfl), hlab'_new_cup _ (Or.inr rfl)]
        hreach := fun u v huv => by
          have hreduce : ∀ x : StateVertex (w ++ [g]),
              (∃ x0 : StateVertex (w ++ [g]), x0.1.val ≤ w.length ∧
                (openGraph (w ++ [g]) s).Reachable x x0 ∧ lab' x0 = lab' x) ∨
              (lab' x = ⟨a.val, by omega⟩ ∧
                (openGraph (w ++ [g]) s).Reachable x (⟨w.length + 1, by simp⟩, g.1.castSucc)) := by
            intro x
            by_cases hx : x.1.val ≤ w.length
            · exact Or.inl ⟨x, hx, SimpleGraph.Reachable.refl _, rfl⟩
            · have hx1 : x.1.val = w.length + 1 := by have := x.1.isLt; simp at this; omega
              have hxeq : x = (Fin.last (w ++ [g]).length, x.2) := by ext; simp [hx1, hlen]; rfl
              by_cases hcup : x.2 = g.1.castSucc ∨ x.2 = g.1.succ
              · right
                refine ⟨by rw [hxeq]; exact hlab'_new_cup x.2 hcup, ?_⟩
                have hxeq' : x = (⟨w.length + 1, by simp⟩, x.2) := Prod.ext (Fin.ext hx1) rfl
                rw [hxeq']
                rcases hcup with h | h
                · rw [h]
                · rw [h]; exact (openGraph_snoc_cup w g s hb).symm
              · push Not at hcup
                left
                refine ⟨(⟨w.length, by simp⟩, x.2), by simp, ?_, ?_⟩
                · have hxeq' : x = (⟨w.length + 1, by simp⟩, x.2) := Prod.ext (Fin.ext hx1) rfl
                  rw [hxeq']
                  exact (openGraph_snoc_straight w g s x.2 (Or.inr
                    ⟨fun h => hcup.1 (Fin.ext h), fun h => hcup.2 (Fin.ext h)⟩)).symm
                · rw [hlab'_old _ (by simp), hxeq, hlab'_new_other x.2 hcup.1 hcup.2]
                  congr 2; ext <;> simp [castOld]
          rcases hreduce u with ⟨u0, hu0, hru, hlu⟩ | ⟨hlu, hru⟩ <;>
            rcases hreduce v with ⟨v0, hv0, hrv, hlv⟩ | ⟨hlv, hrv⟩
          · rw [← hlu, ← hlv, hlab'_old u0 hu0, hlab'_old v0 hv0] at huv
            have hr := openGraph_snoc_lift w g s s' hs' (st.hreach _ _ (hshift_inj huv))
            rw [h_old_eq u0 hu0, h_old_eq v0 hv0] at hr
            exact hru.trans (hr.trans hrv.symm)
          · rw [← hlu, hlab'_old u0 hu0, hlv] at huv
            dsimp [shiftA] at huv
            split_ifs at huv with h1
            · have h0 := congrArg Fin.val huv; have := a.isLt; dsimp at h0; omega
            · exact absurd (congrArg Fin.val huv) h1
          · rw [← hlv, hlab'_old v0 hv0, hlu] at huv
            dsimp [shiftA] at huv
            split_ifs at huv with h1
            · have h0 := congrArg Fin.val huv; have := a.isLt; dsimp at h0; omega
            · exact absurd (congrArg Fin.val huv.symm) h1
          · exact hru.trans hrv.symm
      }, by simp [hb, hloop, tl3_loop_next st.m g.1 hloop]⟩
    · -- Non-loop merge case: merge `b → a`, new cup gets freed label `b`, permute `{0,1,2}` by `tl3Perm`.
      have hno : tl3IsLoop st.m g.1 = false := Bool.eq_false_iff.mpr hloop
      let a : Fin 3 := bdyLab3 st.m true g.1.castSucc
      let b : Fin 3 := bdyLab3 st.m true g.1.succ
      have hab : a ≠ b := by
        intro h; apply hloop; dsimp [tl3IsLoop]; exact beq_iff_eq.mpr h
      let mg3 : Fin 3 → Fin 3 := fun x => if x = b then a else x
      let perm : Fin 3 → Fin 3 := tl3Perm st.m g.1
      let mapOld : Fin (3 + st.c) → Fin (3 + st.c) := liftFin3 st.c (perm ∘ mg3)
      let cupLab : Fin (3 + st.c) := ⟨(perm b).val, by omega⟩
      let lab' : StateVertex (w ++ [g]) → Fin (3 + st.c) := fun p =>
        if p.1.val ≤ w.length then mapOld (st.lab (castOld p))
        else if p.2 = g.1.castSucc ∨ p.2 = g.1.succ then cupLab
        else mapOld (st.lab (Fin.last w.length, p.2))
      have hlab'_old : ∀ (p : StateVertex (w ++ [g])) (hp : p.1.val ≤ w.length),
          lab' p = mapOld (st.lab (castOld p)) := fun p hp => by simp [lab', hp]
      have hlab'_new_cup : ∀ j : Fin 3, (j = g.1.castSucc ∨ j = g.1.succ) →
          lab' (Fin.last (w ++ [g]).length, j) = cupLab := by
        intro j hj; simp only [lab', Fin.val_last, hlen, Nat.not_succ_le_self, ↓reduceIte, hj]
      have hlab'_new_other : ∀ j : Fin 3, j ≠ g.1.castSucc → j ≠ g.1.succ →
          lab' (Fin.last (w ++ [g]).length, j) = mapOld (st.lab (Fin.last w.length, j)) := by
        intro j hj1 hj2; simp only [lab', Fin.val_last, hlen, Nat.not_succ_le_self, ↓reduceIte, hj1, hj2, or_self]
      have hperm_inj : Function.Injective perm :=
        Function.Involutive.injective (tl3Perm_invol st.m g.1)
      have hmapOld_ne_cup : ∀ y : Fin (3 + st.c), mapOld y ≠ cupLab := by
        intro y hy
        dsimp [mapOld, cupLab] at hy
        by_cases hy3 : y.val < 3
        · have hy' := congrArg Fin.val hy
          rw [liftFin3_lt _ _ y hy3] at hy'
          have h1 : perm (mg3 ⟨y.val, hy3⟩) = perm b := Fin.ext hy'
          have h2 := hperm_inj h1
          dsimp [mg3] at h2
          split_ifs at h2 with h
          · exact hab h2
          · exact h h2
        · rw [liftFin3_ge _ _ y hy3] at hy
          have hval := congrArg Fin.val hy
          have hblt := (perm b).isLt
          dsimp at hval; omega
      refine ⟨{
        m := tl3Next st.m g.1
        c := st.c
        lab := lab'
        hleft := fun j => by
          rw [hlab'_old (0, j) (Nat.zero_le _)]
          have hc : castOld (0, j) = (0, j) := by ext <;> simp [castOld]
          rw [hc]
          have hl := st.hleft j
          have hlt3 : (st.lab (0, j)).val < 3 := by rw [hl]; exact (bdyLab3 st.m false j).isLt
          dsimp [mapOld]
          rw [liftFin3_lt _ _ _ hlt3]
          have hfin : (⟨(st.lab (0, j)).val, hlt3⟩ : Fin 3) = bdyLab3 st.m false j := Fin.ext hl
          rw [Function.comp_apply, hfin]
          exact congrArg Fin.val (tl3Perm_bdy_left st.m g.1 hno j)
        hright := fun j => by
          by_cases hj : j = g.1.castSucc ∨ j = g.1.succ
          · rw [hlab'_new_cup j hj]
            exact congrArg Fin.val (tl3Perm_bdy_right_cup st.m g.1 hno j hj)
          · push Not at hj
            rw [hlab'_new_other j hj.1 hj.2]
            have hr := st.hright j
            have hlt3 : (st.lab (Fin.last w.length, j)).val < 3 := by
              rw [hr]; exact (bdyLab3 st.m true j).isLt
            dsimp [mapOld]
            rw [liftFin3_lt _ _ _ hlt3]
            have hfin : (⟨(st.lab (Fin.last w.length, j)).val, hlt3⟩ : Fin 3) = bdyLab3 st.m true j :=
              Fin.ext hr
            rw [Function.comp_apply, hfin]
            exact congrArg Fin.val (tl3Perm_bdy_right_other st.m g.1 hno j hj.1 hj.2)
        hsurj := fun y => by
          by_cases hyc : y = cupLab
          · exact ⟨(Fin.last (w ++ [g]).length, g.1.castSucc), by rw [hyc]; exact hlab'_new_cup _ (Or.inl rfl)⟩
          · by_cases hy3 : y.val < 3
            · let x0 : Fin 3 := perm ⟨y.val, hy3⟩
              have hx0_ne_b : x0 ≠ b := by
                intro h
                apply hyc
                ext
                dsimp [cupLab]
                rw [← h, show perm x0 = ⟨y.val, hy3⟩ from tl3Perm_invol st.m g.1 ⟨y.val, hy3⟩]
              obtain ⟨u, hu⟩ := st.hsurj ⟨x0.val, by omega⟩
              refine ⟨(⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2), ?_⟩
              rw [hlab'_old _ (Nat.le_of_lt_succ u.1.isLt)]
              have hc : castOld (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2) = u := by
                ext <;> simp [castOld, Nat.le_of_lt_succ u.1.isLt]
              rw [hc, hu]
              ext
              dsimp [mapOld]
              rw [liftFin3_lt _ _ _ x0.isLt]
              simp only [Function.comp_apply, mg3, Fin.eta, hx0_ne_b, ↓reduceIte]
              exact congrArg Fin.val (tl3Perm_invol st.m g.1 ⟨y.val, hy3⟩)
            · obtain ⟨u, hu⟩ := st.hsurj y
              refine ⟨(⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2), ?_⟩
              rw [hlab'_old _ (Nat.le_of_lt_succ u.1.isLt)]
              have hc : castOld (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2) = u := by
                ext <;> simp [castOld, Nat.le_of_lt_succ u.1.isLt]
              rw [hc, hu]
              dsimp [mapOld]; rw [liftFin3_ge _ _ y hy3]
        harc := fun u v huv => by
          rcases huv with ⟨k, hk⟩
          by_cases hkw : k.val < w.length
          · have hget : (w ++ [g]).get k = w.get ⟨k.val, hkw⟩ := by
              simp [List.get_eq_getElem, List.getElem_append_left hkw]
            have hsk : s k = s' ⟨k.val, hkw⟩ := by rw [hs' ⟨k.val, hkw⟩]
            have hu_le : u.1.val ≤ w.length := by
              simp only [hget, hsk] at hk
              split_ifs at hk
              · rcases hk with ⟨⟨h1, _, _⟩, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> omega
              · rcases hk with ⟨h1, _, _⟩; omega
            have hv_le : v.1.val ≤ w.length := by
              simp only [hget, hsk] at hk
              split_ifs at hk
              · rcases hk with ⟨⟨_, h2, _⟩, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> omega
              · rcases hk with ⟨_, h2, _⟩; omega
            rw [hlab'_old u hu_le, hlab'_old v hv_le]
            congr 1; apply st.harc
            refine ⟨⟨k.val, hkw⟩, ?_⟩
            simpa only [hget, hsk, castOld, hu_le, hv_le, ↓reduceDIte] using hk
          · have hkeq : k = ⟨w.length, by simp⟩ := by
              ext; dsimp; have hlt := k.isLt; simp at hlt; omega
            have hget : (w ++ [g]).get k = g := by rw [hkeq]; simp [List.get_eq_getElem]
            have hsk : s k = true := by rw [hkeq]; exact hb
            rw [hget, hsk] at hk
            simp only [↓reduceIte, hkeq] at hk
            rcases hk with ⟨⟨hu1, hv1, huv2⟩, h1, h2⟩ | ⟨hu1, hv1, hu2, hv2⟩ | ⟨hu1, hv1, hu2, hv2⟩
            · have hule : u.1.val ≤ w.length := by omega
              rw [hlab'_old u hule]
              have hcu : castOld u = (Fin.last w.length, u.2) := by
                ext <;> simp [castOld, hule, hu1]
              have hveq : v = (Fin.last (w ++ [g]).length, u.2) := by
                ext; simp [hv1, hlen]; exact congrArg Fin.val huv2.symm
              rw [hcu, hveq, hlab'_new_other u.2 (fun h => h1 (congrArg Fin.val h))
                (fun h => h2 (congrArg Fin.val h))]
            · have hule : u.1.val ≤ w.length := by omega
              have hvle : v.1.val ≤ w.length := by omega
              rw [hlab'_old u hule, hlab'_old v hvle]
              have hcu : castOld u = (Fin.last w.length, g.1.castSucc) := by
                ext <;> simp [castOld, hule, hu1, hu2]
              have hcv : castOld v = (Fin.last w.length, g.1.succ) := by
                ext <;> simp [castOld, hvle, hv1, hv2]
              rw [hcu, hcv]
              have hru := st.hright g.1.castSucc
              have hrv := st.hright g.1.succ
              have hlt1 : (st.lab (Fin.last w.length, g.1.castSucc)).val < 3 := by rw [hru]; exact a.isLt
              have hlt2 : (st.lab (Fin.last w.length, g.1.succ)).val < 3 := by rw [hrv]; exact b.isLt
              ext; dsimp [mapOld]
              rw [liftFin3_lt _ _ _ hlt1, liftFin3_lt _ _ _ hlt2]
              have hf1 : (⟨(st.lab (Fin.last w.length, g.1.castSucc)).val, hlt1⟩ : Fin 3) = a := Fin.ext hru
              have hf2 : (⟨(st.lab (Fin.last w.length, g.1.succ)).val, hlt2⟩ : Fin 3) = b := Fin.ext hrv
              simp [hf1, hf2, mg3, hab]
            · have hueq : u = (Fin.last (w ++ [g]).length, g.1.castSucc) := by
                ext; simp [hu1, hlen]; exact hu2
              have hveq : v = (Fin.last (w ++ [g]).length, g.1.succ) := by
                ext; simp [hv1, hlen]; exact hv2
              rw [hueq, hveq, hlab'_new_cup _ (Or.inl rfl), hlab'_new_cup _ (Or.inr rfl)]
        hreach := fun u v huv => by
          have hreduce : ∀ x : StateVertex (w ++ [g]),
              (∃ x0 : StateVertex (w ++ [g]), x0.1.val ≤ w.length ∧
                (openGraph (w ++ [g]) s).Reachable x x0 ∧ lab' x0 = lab' x) ∨
              (lab' x = cupLab ∧
                (openGraph (w ++ [g]) s).Reachable x (⟨w.length + 1, by simp⟩, g.1.castSucc)) := by
            intro x
            by_cases hx : x.1.val ≤ w.length
            · exact Or.inl ⟨x, hx, SimpleGraph.Reachable.refl _, rfl⟩
            · have hx1 : x.1.val = w.length + 1 := by have := x.1.isLt; simp at this; omega
              have hxeq : x = (Fin.last (w ++ [g]).length, x.2) := by ext; simp [hx1, hlen]; rfl
              by_cases hcup : x.2 = g.1.castSucc ∨ x.2 = g.1.succ
              · right
                refine ⟨by rw [hxeq]; exact hlab'_new_cup x.2 hcup, ?_⟩
                have hxeq' : x = (⟨w.length + 1, by simp⟩, x.2) := Prod.ext (Fin.ext hx1) rfl
                rw [hxeq']
                rcases hcup with h | h
                · rw [h]
                · rw [h]; exact (openGraph_snoc_cup w g s hb).symm
              · push Not at hcup
                left
                refine ⟨(⟨w.length, by simp⟩, x.2), by simp, ?_, ?_⟩
                · have hxeq' : x = (⟨w.length + 1, by simp⟩, x.2) := Prod.ext (Fin.ext hx1) rfl
                  rw [hxeq']
                  exact (openGraph_snoc_straight w g s x.2 (Or.inr
                    ⟨fun h => hcup.1 (Fin.ext h), fun h => hcup.2 (Fin.ext h)⟩)).symm
                · rw [hlab'_old _ (by simp), hxeq, hlab'_new_other x.2 hcup.1 hcup.2]
                  congr 2; ext <;> simp [castOld]
          rcases hreduce u with ⟨u0, hu0, hru, hlu⟩ | ⟨hlu, hru⟩ <;>
            rcases hreduce v with ⟨v0, hv0, hrv, hlv⟩ | ⟨hlv, hrv⟩
          · rw [← hlu, ← hlv, hlab'_old u0 hu0, hlab'_old v0 hv0] at huv
            by_cases heq : st.lab (castOld u0) = st.lab (castOld v0)
            · have hr := openGraph_snoc_lift w g s s' hs' (st.hreach _ _ heq)
              rw [h_old_eq u0 hu0, h_old_eq v0 hv0] at hr
              exact hru.trans (hr.trans hrv.symm)
            · have hcap := openGraph_snoc_cap w g s hb
              have htoA : ∀ x : StateVertex (w ++ [g]), (hx : x.1.val ≤ w.length) →
                  ((st.lab (castOld x)).val = a.val ∨ (st.lab (castOld x)).val = b.val) →
                  (openGraph (w ++ [g]) s).Reachable x (⟨w.length, by simp⟩, g.1.castSucc) := by
                intro x hx habx
                rcases habx with ha | hb'
                · have hlab : st.lab (castOld x) = st.lab (Fin.last w.length, g.1.castSucc) := by
                    ext; rw [ha, st.hright]
                  have hr := openGraph_snoc_lift w g s s' hs' (st.hreach _ _ hlab)
                  rw [h_old_eq x hx] at hr; exact hr
                · have hlab : st.lab (castOld x) = st.lab (Fin.last w.length, g.1.succ) := by
                    ext; rw [hb', st.hright]
                  have hr := openGraph_snoc_lift w g s s' hs' (st.hreach _ _ hlab)
                  rw [h_old_eq x hx] at hr; exact hr.trans hcap.symm
              have hboth : ((st.lab (castOld u0)).val = a.val ∨ (st.lab (castOld u0)).val = b.val) ∧
                  ((st.lab (castOld v0)).val = a.val ∨ (st.lab (castOld v0)).val = b.val) := by
                dsimp [mapOld] at huv
                by_cases h1 : (st.lab (castOld u0)).val < 3 <;>
                  by_cases h2 : (st.lab (castOld v0)).val < 3
                · have huv' := congrArg Fin.val huv
                  rw [liftFin3_lt _ _ _ h1, liftFin3_lt _ _ _ h2] at huv'
                  have hm := hperm_inj (Fin.ext huv')
                  dsimp [mg3] at hm
                  split_ifs at hm with hu' hv' hv'
                  · exact ⟨Or.inr (congrArg Fin.val hu'), Or.inr (congrArg Fin.val hv')⟩
                  · exact ⟨Or.inr (congrArg Fin.val hu'), Or.inl (congrArg Fin.val hm.symm)⟩
                  · exact ⟨Or.inl (congrArg Fin.val hm), Or.inr (congrArg Fin.val hv')⟩
                  · exact absurd (Fin.ext (by have h0 := congrArg Fin.val hm; dsimp at h0; exact h0)) heq
                · have huv' := congrArg Fin.val huv
                  rw [liftFin3_lt _ _ _ h1, liftFin3_ge _ _ _ h2] at huv'
                  have := (perm (mg3 ⟨(st.lab (castOld u0)).val, h1⟩)).isLt; omega
                · have huv' := congrArg Fin.val huv
                  rw [liftFin3_ge _ _ _ h1, liftFin3_lt _ _ _ h2] at huv'
                  have := (perm (mg3 ⟨(st.lab (castOld v0)).val, h2⟩)).isLt; omega
                · rw [liftFin3_ge _ _ _ h1, liftFin3_ge _ _ _ h2] at huv
                  exact absurd huv heq
              exact hru.trans ((htoA u0 hu0 hboth.1).trans ((htoA v0 hv0 hboth.2).symm.trans hrv.symm))
          · rw [← hlu, hlab'_old u0 hu0, hlv] at huv
            exact absurd huv (hmapOld_ne_cup _)
          · rw [← hlv, hlab'_old v0 hv0, hlu] at huv
            exact absurd huv.symm (hmapOld_ne_cup _)
          · exact hru.trans hrv.symm
      }, by simp [hb, hno]⟩
  · -- Straight through (`s last = false`)
    have hfalse : s ⟨w.length, by simp⟩ = false := Bool.eq_false_iff.mpr hb
    let lab' : StateVertex (w ++ [g]) → Fin (3 + st.c) := fun p => st.lab (castOld p)
    have hstep_reach : ∀ p : StateVertex (w ++ [g]),
        (openGraph (w ++ [g]) s).Reachable p
          (⟨(castOld p).1.val, by rw [List.length_append, List.length_singleton]; omega⟩, (castOld p).2) := by
      intro p
      by_cases hp : p.1.val ≤ w.length
      · rw [h_old_eq p hp]
      · have hp1 : p.1.val = w.length + 1 := by have := p.1.isLt; simp at this; omega
        have heq1 : p = (⟨w.length + 1, by simp⟩, p.2) := Prod.ext (Fin.ext hp1) rfl
        have heq2 : ((⟨(castOld p).1.val, by rw [List.length_append, List.length_singleton]; omega⟩, (castOld p).2) : StateVertex (w ++ [g])) =
            (⟨w.length, by simp⟩, p.2) := by ext <;> simp [castOld, hp]
        rw [heq2, heq1]
        exact (openGraph_snoc_straight w g s p.2 (Or.inl hfalse)).symm
    refine ⟨{
      m := st.m
      c := st.c
      lab := lab'
      hleft := fun j => by
        dsimp [lab']
        have hc : castOld (0, j) = (0, j) := by ext <;> simp [castOld]
        rw [hc]; exact st.hleft j
      hright := fun j => by
        dsimp [lab']
        have hc : castOld (Fin.last (w ++ [g]).length, j) = (Fin.last w.length, j) := by
          ext <;> simp [castOld, hlen]
        rw [hc]; exact st.hright j
      hsurj := fun y => by
        obtain ⟨u, hu⟩ := st.hsurj y
        refine ⟨(⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2), ?_⟩
        dsimp [lab']
        have hc : castOld (⟨u.1.val, by rw [List.length_append, List.length_singleton]; omega⟩, u.2) = u := by
          ext <;> simp [castOld, Nat.le_of_lt_succ u.1.isLt]
        rw [hc, hu]
      harc := fun u v huv => by
        rcases huv with ⟨k, hk⟩
        by_cases hkw : k.val < w.length
        · have hget : (w ++ [g]).get k = w.get ⟨k.val, hkw⟩ := by
            simp [List.get_eq_getElem, List.getElem_append_left hkw]
          have hsk : s k = s' ⟨k.val, hkw⟩ := by rw [hs' ⟨k.val, hkw⟩]
          have hu_le : u.1.val ≤ w.length := by
            simp only [hget, hsk] at hk
            split_ifs at hk
            · rcases hk with ⟨⟨h1, _, _⟩, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> omega
            · rcases hk with ⟨h1, _, _⟩; omega
          have hv_le : v.1.val ≤ w.length := by
            simp only [hget, hsk] at hk
            split_ifs at hk
            · rcases hk with ⟨⟨_, h2, _⟩, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> omega
            · rcases hk with ⟨_, h2, _⟩; omega
          apply st.harc
          refine ⟨⟨k.val, hkw⟩, ?_⟩
          simpa only [hget, hsk, castOld, hu_le, hv_le, ↓reduceDIte] using hk
        · have hkeq : k = ⟨w.length, by simp⟩ := by
            ext; dsimp; have hlt := k.isLt; simp at hlt; omega
          have hsk : s k = false := by rw [hkeq]; exact hfalse
          rw [hsk] at hk
          simp only [Bool.false_eq_true, ↓reduceIte, hkeq] at hk
          rcases hk with ⟨hu1, hv1, huv2⟩
          dsimp [lab']
          have hcu : castOld u = (Fin.last w.length, u.2) := by
            ext <;> simp [castOld, hu1]
          have hcv : castOld v = (Fin.last w.length, v.2) := by
            ext <;> simp [castOld, hv1]
          rw [hcu, hcv, huv2]
      hreach := fun u v huv =>
        (hstep_reach u).trans
          ((openGraph_snoc_lift w g s s' hs' (st.hreach _ _ huv)).trans (hstep_reach v).symm)
    }, by simp [hfalse]⟩

private def tl3CloseCount (m : Fin 5) : ℕ :=
  match m.val with
  | 0 => 3
  | 1 => 2
  | 2 => 2
  | _ => 1

private lemma openState3_close_card {w : Word 2} {s : Fin w.length → Bool}
    (st : OpenState3 w s) :
    Nat.card (stateGraph w s).ConnectedComponent = tl3CloseCount st.m + st.c := by
  generalize hm : st.m = m
  fin_cases m
  · -- m = 0: 3 + c
    simp only [tl3CloseCount]
    refine natCard_connectedComponent_of_label (stateGraph w s) (3 + st.c) st.lab st.hsurj ?_ ?_
    · intro u v huv
      have harc : ∀ a b, stateArc w s a b → st.lab a = st.lab b := by
        intro a b hab
        rcases hab with ⟨h0, h1, h2⟩ | hopen
        · have ha : a = (0, a.2) := Prod.ext (Fin.ext h0) rfl
          have hb : b = (Fin.last w.length, a.2) := Prod.ext (Fin.ext h1) h2.symm
          rw [ha, hb]; ext; rw [st.hleft, st.hright, hm]
          generalize a.2 = j; fin_cases j <;> rfl
        · exact st.harc a b hopen
      exact huv.2.elim (harc u v) (fun h => (harc v u h).symm)
    · intro u v huv; exact openGraph_le_stateGraph w s (st.hreach u v huv)
  · -- m = 1: merge 0 and 1 -> 2 + c
    simp only [tl3CloseCount]
    let q : Fin (3 + st.c) → Fin (2 + st.c) := fun y =>
      if y.val = 0 then ⟨0, by omega⟩ else ⟨y.val - 1, by omega⟩
    refine natCard_connectedComponent_of_label (stateGraph w s) (2 + st.c) (q ∘ st.lab) ?_ ?_ ?_
    · intro y
      by_cases hy0 : y.val = 0
      · obtain ⟨u, hu⟩ := st.hsurj ⟨0, by omega⟩; exact ⟨u, by ext; simp [q, hu, hy0]⟩
      · obtain ⟨u, hu⟩ := st.hsurj ⟨y.val + 1, by omega⟩; exact ⟨u, by ext; simp [q, hu]⟩
    · intro u v huv
      have harc : ∀ a b, stateArc w s a b → q (st.lab a) = q (st.lab b) := by
        intro a b hab
        rcases hab with ⟨h0, h1, h2⟩ | hopen
        · have ha : a = (0, a.2) := Prod.ext (Fin.ext h0) rfl
          have hb : b = (Fin.last w.length, a.2) := Prod.ext (Fin.ext h1) h2.symm
          rw [ha, hb]
          have hl := st.hleft a.2; have hr := st.hright a.2; rw [hm] at hl hr
          ext; dsimp [q]; generalize a.2 = j at hl hr; fin_cases j <;>
            simp [bdyLab3] at hl hr <;> simp [hl, hr]
        · exact congrArg q (st.harc a b hopen)
      exact huv.2.elim (harc u v) (fun h => (harc v u h).symm)
    · intro u v huv
      by_cases heq : st.lab u = st.lab v
      · exact openGraph_le_stateGraph w s (st.hreach u v heq)
      · have h01 : ((st.lab u).val = 0 ∨ (st.lab u).val = 1) ∧
            ((st.lab v).val = 0 ∨ (st.lab v).val = 1) := by
          dsimp [q] at huv; split_ifs at huv with h1 h2 h2
          · exact ⟨Or.inl h1, Or.inl h2⟩
          · have hv := congrArg Fin.val huv; dsimp at hv; exact ⟨Or.inl h1, Or.inr (by omega)⟩
          · have hv := congrArg Fin.val huv; dsimp at hv; exact ⟨Or.inr (by omega), Or.inl h2⟩
          · have hv := congrArg Fin.val huv; dsimp at hv; exact absurd (Fin.ext (by omega)) heq
        have hcl := stateGraph_closure_adj w s 0
        have hto : ∀ x, ((st.lab x).val = 0 ∨ (st.lab x).val = 1) →
            (stateGraph w s).Reachable x (0, 0) := by
          intro x hx; rcases hx with h0 | h1
          · exact openGraph_le_stateGraph w s (st.hreach x (0, 0) (by ext; rw [h0, st.hleft, hm]; rfl))
          · exact (openGraph_le_stateGraph w s (st.hreach x _ (by ext; rw [h1, st.hright, hm]; rfl))).trans hcl.symm
        exact (hto u h01.1).trans (hto v h01.2).symm
  · -- m = 2: merge 1 and 2 -> 2 + c
    simp only [tl3CloseCount]
    let q : Fin (3 + st.c) → Fin (2 + st.c) := fun y =>
      if y.val = 0 then ⟨0, by omega⟩ else if y.val = 1 then ⟨1, by omega⟩ else ⟨y.val - 1, by omega⟩
    refine natCard_connectedComponent_of_label (stateGraph w s) (2 + st.c) (q ∘ st.lab) ?_ ?_ ?_
    · intro y
      by_cases hy0 : y.val = 0
      · obtain ⟨u, hu⟩ := st.hsurj ⟨0, by omega⟩; exact ⟨u, by ext; simp [q, hu, hy0]⟩
      · obtain ⟨u, hu⟩ := st.hsurj ⟨y.val + 1, by omega⟩
        refine ⟨u, ?_⟩; ext; dsimp [q]; rw [hu]; dsimp; split_ifs <;> omega
    · intro u v huv
      have harc : ∀ a b, stateArc w s a b → q (st.lab a) = q (st.lab b) := by
        intro a b hab
        rcases hab with ⟨h0, h1, h2⟩ | hopen
        · have ha : a = (0, a.2) := Prod.ext (Fin.ext h0) rfl
          have hb : b = (Fin.last w.length, a.2) := Prod.ext (Fin.ext h1) h2.symm
          rw [ha, hb]
          have hl := st.hleft a.2; have hr := st.hright a.2; rw [hm] at hl hr
          ext; dsimp [q]; generalize a.2 = j at hl hr; fin_cases j <;>
            simp [bdyLab3] at hl hr <;> simp [hl, hr]
        · exact congrArg q (st.harc a b hopen)
      exact huv.2.elim (harc u v) (fun h => (harc v u h).symm)
    · intro u v huv
      by_cases heq : st.lab u = st.lab v
      · exact openGraph_le_stateGraph w s (st.hreach u v heq)
      · have h12 : ((st.lab u).val = 1 ∨ (st.lab u).val = 2) ∧
            ((st.lab v).val = 1 ∨ (st.lab v).val = 2) := by
          dsimp [q] at huv
          by_cases hu0 : (st.lab u).val = 0 <;> by_cases hv0 : (st.lab v).val = 0
          · exact absurd (Fin.ext (hu0.trans hv0.symm)) heq
          · simp only [hu0, hv0, ↓reduceIte] at huv
            split_ifs at huv with hv1
            · have hv := congrArg Fin.val huv; dsimp at hv; omega
            · have hv := congrArg Fin.val huv; dsimp at hv; omega
          · simp only [hu0, hv0, ↓reduceIte] at huv
            split_ifs at huv with hu1
            · have hv := congrArg Fin.val huv; dsimp at hv; omega
            · have hv := congrArg Fin.val huv; dsimp at hv; omega
          · simp only [hu0, hv0, ↓reduceIte] at huv
            by_cases hu1 : (st.lab u).val = 1 <;> by_cases hv1 : (st.lab v).val = 1
            · exact ⟨Or.inl hu1, Or.inl hv1⟩
            · simp only [hu1, hv1, ↓reduceIte] at huv
              have hv := congrArg Fin.val huv; dsimp at hv; exact ⟨Or.inl hu1, Or.inr (by omega)⟩
            · simp only [hu1, hv1, ↓reduceIte] at huv
              have hv := congrArg Fin.val huv; dsimp at hv; exact ⟨Or.inr (by omega), Or.inl hv1⟩
            · simp only [hu1, hv1, ↓reduceIte] at huv
              have hv := congrArg Fin.val huv; dsimp at hv; exact absurd (Fin.ext (by omega)) heq
        have hcl := stateGraph_closure_adj w s 1
        have hto : ∀ x, ((st.lab x).val = 1 ∨ (st.lab x).val = 2) →
            (stateGraph w s).Reachable x (0, 1) := by
          intro x hx; rcases hx with h1 | h2
          · exact openGraph_le_stateGraph w s (st.hreach x (0, 1) (by ext; rw [h1, st.hleft, hm]; rfl))
          · exact (openGraph_le_stateGraph w s (st.hreach x _ (by ext; rw [h2, st.hright, hm]; rfl))).trans hcl.symm
        exact (hto u h12.1).trans (hto v h12.2).symm
  · -- m = 3: merge 0, 1, 2 -> 1 + c
    simp only [tl3CloseCount]
    let q : Fin (3 + st.c) → Fin (1 + st.c) := fun y =>
      if y.val < 3 then ⟨0, by omega⟩ else ⟨y.val - 2, by omega⟩
    refine natCard_connectedComponent_of_label (stateGraph w s) (1 + st.c) (q ∘ st.lab) ?_ ?_ ?_
    · intro y
      by_cases hy0 : y.val = 0
      · obtain ⟨u, hu⟩ := st.hsurj ⟨0, by omega⟩; exact ⟨u, by ext; simp [q, hu, hy0]⟩
      · obtain ⟨u, hu⟩ := st.hsurj ⟨y.val + 2, by omega⟩
        refine ⟨u, ?_⟩; ext; dsimp [q]; rw [hu]; dsimp; split_ifs <;> dsimp <;> omega
    · intro u v huv
      have harc : ∀ a b, stateArc w s a b → q (st.lab a) = q (st.lab b) := by
        intro a b hab
        rcases hab with ⟨h0, h1, h2⟩ | hopen
        · have ha : a = (0, a.2) := Prod.ext (Fin.ext h0) rfl
          have hb : b = (Fin.last w.length, a.2) := Prod.ext (Fin.ext h1) h2.symm
          rw [ha, hb]
          have hl := st.hleft a.2; have hr := st.hright a.2; rw [hm] at hl hr
          ext; dsimp [q]; generalize a.2 = j at hl hr; fin_cases j <;>
            simp [bdyLab3] at hl hr <;> simp [hl, hr]
        · exact congrArg q (st.harc a b hopen)
      exact huv.2.elim (harc u v) (fun h => (harc v u h).symm)
    · intro u v huv
      by_cases heq : st.lab u = st.lab v
      · exact openGraph_le_stateGraph w s (st.hreach u v heq)
      · have h012 : (st.lab u).val < 3 ∧ (st.lab v).val < 3 := by
          dsimp [q] at huv; split_ifs at huv with h1 h2 h2
          · exact ⟨h1, h2⟩
          · have hv := congrArg Fin.val huv; dsimp at hv; omega
          · have hv := congrArg Fin.val huv; dsimp at hv; omega
          · have hv := congrArg Fin.val huv; dsimp at hv; exact absurd (Fin.ext (by omega)) heq
        have hcl0 := stateGraph_closure_adj w s 0
        have hcl1 := stateGraph_closure_adj w s 1
        have h01 : (stateGraph w s).Reachable (0, 0) (0, 1) :=
          openGraph_le_stateGraph w s (st.hreach _ _ (by ext; rw [st.hleft, st.hleft, hm]; rfl))
        have hto : ∀ x, (st.lab x).val < 3 → (stateGraph w s).Reachable x (0, 0) := by
          intro x hx
          have hcases : (st.lab x).val = 0 ∨ (st.lab x).val = 1 ∨ (st.lab x).val = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · exact openGraph_le_stateGraph w s (st.hreach x (0, 0) (by ext; rw [h0, st.hleft, hm]; rfl))
          · exact (openGraph_le_stateGraph w s
              (st.hreach x _ (by ext; rw [h1, st.hright, hm]; rfl))).trans (hcl1.symm.trans h01.symm)
          · exact (openGraph_le_stateGraph w s
              (st.hreach x _ (by ext; rw [h2, st.hright, hm]; rfl))).trans hcl0.symm
        exact (hto u h012.1).trans (hto v h012.2).symm
  · -- m = 4: merge 0, 1, 2 -> 1 + c
    simp only [tl3CloseCount]
    let q : Fin (3 + st.c) → Fin (1 + st.c) := fun y =>
      if y.val < 3 then ⟨0, by omega⟩ else ⟨y.val - 2, by omega⟩
    refine natCard_connectedComponent_of_label (stateGraph w s) (1 + st.c) (q ∘ st.lab) ?_ ?_ ?_
    · intro y
      by_cases hy0 : y.val = 0
      · obtain ⟨u, hu⟩ := st.hsurj ⟨0, by omega⟩; exact ⟨u, by ext; simp [q, hu, hy0]⟩
      · obtain ⟨u, hu⟩ := st.hsurj ⟨y.val + 2, by omega⟩
        refine ⟨u, ?_⟩; ext; dsimp [q]; rw [hu]; dsimp; split_ifs <;> dsimp <;> omega
    · intro u v huv
      have harc : ∀ a b, stateArc w s a b → q (st.lab a) = q (st.lab b) := by
        intro a b hab
        rcases hab with ⟨h0, h1, h2⟩ | hopen
        · have ha : a = (0, a.2) := Prod.ext (Fin.ext h0) rfl
          have hb : b = (Fin.last w.length, a.2) := Prod.ext (Fin.ext h1) h2.symm
          rw [ha, hb]
          have hl := st.hleft a.2; have hr := st.hright a.2; rw [hm] at hl hr
          ext; dsimp [q]; generalize a.2 = j at hl hr; fin_cases j <;>
            simp [bdyLab3] at hl hr <;> simp [hl, hr]
        · exact congrArg q (st.harc a b hopen)
      exact huv.2.elim (harc u v) (fun h => (harc v u h).symm)
    · intro u v huv
      by_cases heq : st.lab u = st.lab v
      · exact openGraph_le_stateGraph w s (st.hreach u v heq)
      · have h012 : (st.lab u).val < 3 ∧ (st.lab v).val < 3 := by
          dsimp [q] at huv; split_ifs at huv with h1 h2 h2
          · exact ⟨h1, h2⟩
          · have hv := congrArg Fin.val huv; dsimp at hv; omega
          · have hv := congrArg Fin.val huv; dsimp at hv; omega
          · have hv := congrArg Fin.val huv; dsimp at hv; exact absurd (Fin.ext (by omega)) heq
        have hcl0 := stateGraph_closure_adj w s 0
        have hcl2 := stateGraph_closure_adj w s 2
        have h12 : (stateGraph w s).Reachable (0, 1) (0, 2) :=
          openGraph_le_stateGraph w s (st.hreach _ _ (by ext; rw [st.hleft, st.hleft, hm]; rfl))
        have h02' : (stateGraph w s).Reachable (0, 0) (Fin.last w.length, 2) :=
          openGraph_le_stateGraph w s (st.hreach _ _ (by ext; rw [st.hleft, st.hright, hm]; rfl))
        have hto : ∀ x, (st.lab x).val < 3 → (stateGraph w s).Reachable x (0, 0) := by
          intro x hx
          have hcases : (st.lab x).val = 0 ∨ (st.lab x).val = 1 ∨ (st.lab x).val = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · exact openGraph_le_stateGraph w s (st.hreach x (0, 0) (by ext; rw [h0, st.hleft, hm]; rfl))
          · exact (openGraph_le_stateGraph w s
              (st.hreach x (0, 2) (by ext; rw [h1, st.hleft, hm]; rfl))).trans (hcl2.trans h02'.symm)
          · exact (openGraph_le_stateGraph w s
              (st.hreach x _ (by ext; rw [h2, st.hright, hm]; rfl))).trans hcl0.symm
        exact (hto u h012.1).trans (hto v h012.2).symm

private noncomputable def tl3Step (g : Fin 2 × Bool) (v : Fin 5 → LaurentPolynomial ℤ) :
    Fin 5 → LaurentPolynomial ℤ := fun m =>
  (if g.2 then T 1 else T (-1)) * v m +
    (if g.2 then T (-1) else T 1) *
      ∑ m0 : Fin 5, if tl3Next m0 g.1 = m then (if tl3IsLoop m0 g.1 then delta else 1) * v m0 else 0

private noncomputable def tl3Eval (w : Word 2) : Fin 5 → LaurentPolynomial ℤ :=
  w.foldl (fun acc g => tl3Step g acc) (fun m => if m = 0 then 1 else 0)

private lemma tl3Eval_nil : tl3Eval [] = fun m => if m = 0 then 1 else 0 := rfl

private lemma tl3Eval_snoc (w : Word 2) (g : Fin 2 × Bool) :
    tl3Eval (w ++ [g]) = tl3Step g (tl3Eval w) := by
  simp [tl3Eval]

private noncomputable def tl3Trace (v : Fin 5 → LaurentPolynomial ℤ) : LaurentPolynomial ℤ :=
  delta ^ 2 * v 0 + delta * v 1 + delta * v 2 + v 3 + v 4

private lemma bracket2_eq_tl3 (w : Word 2) : bracket w = tl3Trace (tl3Eval w) := by
  suffices h : ∀ w : Word 2,
      ∃ (S : ∀ s : Fin w.length → Bool, OpenState3 w s),
        ∀ m : Fin 5,
          (∑ s : Fin w.length → Bool,
            if (S s).m = m then
              T (∑ k : Fin w.length, if s k = (w.get k).2 then -1 else 1) * delta ^ (S s).c
            else 0) = tl3Eval w m by
    obtain ⟨S, hS⟩ := h w
    unfold bracket tl3Trace
    rw [← hS 0, ← hS 1, ← hS 2, ← hS 3, ← hS 4]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [openState3_close_card (S s), show (-T 2 - T (-2) : LaurentPolynomial ℤ) = delta from rfl]
    generalize hm : (S s).m = m
    fin_cases m <;> simp only [tl3CloseCount]
    · simp only [show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, ↓reduceIte,
        show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide,
        show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 4 by decide,
        mul_zero, add_zero, zero_add]
      rw [show 3 + (S s).c - 1 = (S s).c + 2 by omega, pow_add]; ring
    · simp only [show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, ↓reduceIte,
        show (1 : Fin 5) ≠ 0 by decide, show (1 : Fin 5) ≠ 2 by decide,
        show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 4 by decide,
        mul_zero, add_zero, zero_add]
      rw [show 2 + (S s).c - 1 = (S s).c + 1 by omega, pow_succ]; ring
    · simp only [show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, ↓reduceIte,
        show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide,
        show (2 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 4 by decide,
        mul_zero, add_zero, zero_add]
      rw [show 2 + (S s).c - 1 = (S s).c + 1 by omega, pow_succ]; ring
    · simp only [show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, ↓reduceIte,
        show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
        show (3 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 4 by decide,
        mul_zero, add_zero, zero_add]
      rw [show 1 + (S s).c - 1 = (S s).c by omega]
    · simp only [show (⟨4, by omega⟩ : Fin 5) = 4 from rfl, ↓reduceIte,
        show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
        show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide,
        mul_zero, add_zero, zero_add]
      rw [show 1 + (S s).c - 1 = (S s).c by omega]
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun s => openState3_nil s, fun m => ?_⟩
    simp [tl3Eval, openState3_nil]
    by_cases hm : m = 0 <;> simp [hm, eq_comm]
  | append_singleton w g ih =>
    obtain ⟨S, hS⟩ := ih
    let snocSt (s : Fin (w ++ [g]).length → Bool) :=
      openState3_snoc w g s (fun k => s ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) (fun _ => rfl)
        (S (fun k => s ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩))
    refine ⟨fun s => (snocSt s).1, fun m => ?_⟩
    rw [tl3Eval_snoc, sum_states_snoc]
    have hbody : ∀ s' : Fin w.length → Bool,
        (let sF : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else false
         let sT : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else true
         (if (snocSt sF).1.m = m then
           T (∑ k : Fin (w ++ [g]).length, if sF k = ((w ++ [g]).get k).2 then -1 else 1) * delta ^ (snocSt sF).1.c else 0) +
         (if (snocSt sT).1.m = m then
           T (∑ k : Fin (w ++ [g]).length, if sT k = ((w ++ [g]).get k).2 then -1 else 1) * delta ^ (snocSt sT).1.c else 0)) =
        (if g.2 then T 1 else T (-1)) *
          (if (S s').m = m then T (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) * delta ^ (S s').c else 0) +
        (if g.2 then T (-1) else T 1) *
          ∑ m0 : Fin 5, if tl3Next m0 g.1 = m then
            (if tl3IsLoop m0 g.1 then delta else 1) *
              (if (S s').m = m0 then T (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) * delta ^ (S s').c else 0)
          else 0 := by
      intro s'
      dsimp only
      set sF : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else false
      set sT : Fin (w ++ [g]).length → Bool := fun k => if hk : k.val < w.length then s' ⟨k.val, hk⟩ else true
      have hF_sub : (fun k : Fin w.length => sF ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) = s' := by
        funext k; simp [sF, k.isLt]
      have hT_sub : (fun k : Fin w.length => sT ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩) = s' := by
        funext k; simp [sT, k.isLt]
      have hF_spec : (snocSt sF).1.m = (S s').m ∧ (snocSt sF).1.c = (S s').c := by
        have h := of_if_false (by simp [sF]) (snocSt sF).2
        exact ⟨h.1.trans (congrArg (fun x => (S x).m) hF_sub),
               h.2.trans (congrArg (fun x => (S x).c) hF_sub)⟩
      have hT_spec : (snocSt sT).1.m = tl3Next (S s').m g.1 ∧
          (snocSt sT).1.c = if tl3IsLoop (S s').m g.1 then (S s').c + 1 else (S s').c := by
        have h := of_if_true (by simp [sT]) (snocSt sT).2
        have hmEq : (S (fun k => sT ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩)).m = (S s').m :=
          congrArg (fun x => (S x).m) hT_sub
        have hcEq : (S (fun k => sT ⟨k.val, by rw [List.length_append, List.length_singleton]; omega⟩)).c = (S s').c :=
          congrArg (fun x => (S x).c) hT_sub
        refine ⟨h.1.trans (congrArg (fun m0 => tl3Next m0 g.1) hmEq), ?_⟩
        rw [h.2, hmEq, hcEq]
      have hsum_gen : ∀ (b : Bool),
          (∑ k : Fin (w ++ [g]).length,
            if (if hk : k.val < w.length then s' ⟨k.val, hk⟩ else b) = ((w ++ [g]).get k).2 then (-1 : ℤ) else 1) =
          (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) + (if b = g.2 then -1 else 1) := by
        intro b
        rw [sum_fin_append_singleton]
        congr 1
        · apply Finset.sum_congr rfl; intro k _
          simp [List.get_eq_getElem, k.isLt, List.getElem_append_left]
        · simp [List.get_eq_getElem]
      have hF_sum : (∑ k : Fin (w ++ [g]).length, if sF k = ((w ++ [g]).get k).2 then (-1 : ℤ) else 1) =
          (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) + (if false = g.2 then -1 else 1) :=
        hsum_gen false
      have hT_sum : (∑ k : Fin (w ++ [g]).length, if sT k = ((w ++ [g]).get k).2 then (-1 : ℤ) else 1) =
          (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) + (if true = g.2 then -1 else 1) :=
        hsum_gen true
      have hcollapse : (∑ m0 : Fin 5, if tl3Next m0 g.1 = m then
          (if tl3IsLoop m0 g.1 then delta else 1) *
            (if (S s').m = m0 then T (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) * delta ^ (S s').c else 0)
          else 0) =
          if tl3Next (S s').m g.1 = m then
            (if tl3IsLoop (S s').m g.1 then delta else 1) *
              (T (∑ k : Fin w.length, if s' k = (w.get k).2 then -1 else 1) * delta ^ (S s').c)
          else 0 := by
        rw [Finset.sum_eq_single (S s').m]
        · simp
        · intro m0 _ hm0; simp [Ne.symm hm0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcollapse, hF_spec.1, hF_spec.2, hT_spec.1, hT_spec.2, hF_sum, hT_sum, T_add, T_add]
      congr 1
      · by_cases hm : (S s').m = m <;> cases g.2 <;>
          simp only [hm, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero] <;> ring
      · by_cases hm : tl3Next (S s').m g.1 = m <;> by_cases hl : tl3IsLoop (S s').m g.1 = true <;>
          cases g.2 <;> simp only [hm, hl, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero, one_mul, pow_succ] <;> ring
    simp_rw [hbody, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold tl3Step
    congr 1
    · rw [hS m]
    · congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m0 _
      by_cases hm : tl3Next m0 g.1 = m
      · simp only [hm, ↓reduceIte, ← Finset.mul_sum, hS m0]
      · simp [hm]

/- Part 5: From `TL_3` to the `2 × 2` reduced Burau matrix `B(w)` over `ℤ[t, t⁻¹]`. -/

private noncomputable def burauGen (g : Fin 2 × Bool) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  match g.1.val, g.2 with
  | 0, true => !![-T 1, 1; 0, 1]
  | 0, false => !![-T (-1), T (-1); 0, 1]
  | _, true => !![1, 0; T 1, -T 1]
  | _, false => !![1, 0; 1, -T (-1)]

private noncomputable def burau (w : Word 2) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  (w.map burauGen).prod

private lemma burau_nil : burau [] = 1 := rfl

private lemma burau_append (u v : Word 2) : burau (u ++ v) = burau u * burau v := by
  simp [burau]

private noncomputable def matE1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  !![delta, 1; 0, 0]

private noncomputable def matE2 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  !![0, 0; 1, delta]

private noncomputable def matOfTL3 (v : Fin 5 → LaurentPolynomial ℤ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  v 0 • (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) + v 1 • matE1 + v 2 • matE2 +
    v 3 • (matE1 * matE2) + v 4 • (matE2 * matE1)

private noncomputable def matGenA (g : Fin 2 × Bool) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  (if g.2 then (T 1 : LaurentPolynomial ℤ) else T (-1)) • (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) +
    (if g.2 then (T (-1) : LaurentPolynomial ℤ) else T 1) • (if g.1 = 0 then matE1 else matE2)

private lemma tl3Trace_eq_matOfTL3 (v : Fin 5 → LaurentPolynomial ℤ) :
    tl3Trace v = (T 4 + T (-4)) * v 0 + (matOfTL3 v 0 0 + matOfTL3 v 1 1) := by
  have hd2 : delta ^ 2 = T 4 + 2 + T (-4) := by
    unfold delta
    have ha : (T (2 : ℤ) : LaurentPolynomial ℤ) * T 2 = T 4 := by rw [← T_add]; norm_num
    have hb : (T (-2 : ℤ) : LaurentPolynomial ℤ) * T (-2) = T (-4) := by rw [← T_add]; norm_num
    have hc : (T (2 : ℤ) : LaurentPolynomial ℤ) * T (-2) = 1 := by rw [← T_add]; simp
    linear_combination ha + hb + 2 * hc
  unfold tl3Trace matOfTL3 matE1 matE2
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination v 0 * hd2

private lemma matOfTL3_step (g : Fin 2 × Bool) (v : Fin 5 → LaurentPolynomial ℤ) :
    matOfTL3 (tl3Step g v) = matOfTL3 v * matGenA g := by
  have h00 : tl3Next 0 0 = 1 := rfl
  have h10 : tl3Next 1 0 = 1 := rfl
  have h20 : tl3Next 2 0 = 4 := rfl
  have h30 : tl3Next 3 0 = 1 := rfl
  have h40 : tl3Next 4 0 = 4 := rfl
  have h01 : tl3Next 0 1 = 2 := rfl
  have h11 : tl3Next 1 1 = 3 := rfl
  have h21 : tl3Next 2 1 = 2 := rfl
  have h31 : tl3Next 3 1 = 3 := rfl
  have h41 : tl3Next 4 1 = 2 := rfl
  have l00 : tl3IsLoop 0 0 = false := rfl
  have l10 : tl3IsLoop 1 0 = true := rfl
  have l20 : tl3IsLoop 2 0 = false := rfl
  have l30 : tl3IsLoop 3 0 = false := rfl
  have l40 : tl3IsLoop 4 0 = true := rfl
  have l01 : tl3IsLoop 0 1 = false := rfl
  have l11 : tl3IsLoop 1 1 = false := rfl
  have l21 : tl3IsLoop 2 1 = true := rfl
  have l31 : tl3IsLoop 3 1 = true := rfl
  have l41 : tl3IsLoop 4 1 = false := rfl
  have hstep0 : ∀ (b : Bool),
      tl3Step (0, b) v 0 = (if b then T 1 else T (-1)) * v 0 ∧
      tl3Step (0, b) v 1 = (if b then T 1 else T (-1)) * v 1 +
        (if b then T (-1) else T 1) * (v 0 + delta * v 1 + v 3) ∧
      tl3Step (0, b) v 2 = (if b then T 1 else T (-1)) * v 2 ∧
      tl3Step (0, b) v 3 = (if b then T 1 else T (-1)) * v 3 ∧
      tl3Step (0, b) v 4 = (if b then T 1 else T (-1)) * v 4 +
        (if b then T (-1) else T 1) * (v 2 + delta * v 4) := by
    intro b
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (unfold tl3Step; rw [Fin.sum_univ_five];
       simp only [h00, h10, h20, h30, h40, l00, l10, l20, l30, l40,
         ↓reduceIte, Bool.false_eq_true, one_mul,
         show (1 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide,
         show (4 : Fin 5) ≠ 1 by decide, show (1 : Fin 5) ≠ 2 by decide,
         show (4 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 3 by decide,
         show (4 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 4 by decide];
       ring)
  have hstep1 : ∀ (b : Bool),
      tl3Step (1, b) v 0 = (if b then T 1 else T (-1)) * v 0 ∧
      tl3Step (1, b) v 1 = (if b then T 1 else T (-1)) * v 1 ∧
      tl3Step (1, b) v 2 = (if b then T 1 else T (-1)) * v 2 +
        (if b then T (-1) else T 1) * (v 0 + delta * v 2 + v 4) ∧
      tl3Step (1, b) v 3 = (if b then T 1 else T (-1)) * v 3 +
        (if b then T (-1) else T 1) * (v 1 + delta * v 3) ∧
      tl3Step (1, b) v 4 = (if b then T 1 else T (-1)) * v 4 := by
    intro b
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (unfold tl3Step; rw [Fin.sum_univ_five];
       simp only [h01, h11, h21, h31, h41, l01, l11, l21, l31, l41,
         ↓reduceIte, Bool.false_eq_true, one_mul,
         show (2 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 0 by decide,
         show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide,
         show (3 : Fin 5) ≠ 2 by decide, show (2 : Fin 5) ≠ 3 by decide,
         show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide];
       ring)
  rcases g with ⟨g1, g2⟩
  have hg1 : g1 = 0 ∨ g1 = 1 := by fin_cases g1 <;> simp
  rcases hg1 with rfl | rfl
  · obtain ⟨s0, s1, s2, s3, s4⟩ := hstep0 g2
    rw [matrix2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [matOfTL3, matGenA, matE1, matE2, s0, s1, s2, s3, s4,
         Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
         Fin.sum_univ_two, smul_eq_mul, ↓reduceIte,
         show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
       ring)
  · obtain ⟨s0, s1, s2, s3, s4⟩ := hstep1 g2
    rw [matrix2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [matOfTL3, matGenA, matE1, matE2, s0, s1, s2, s3, s4,
         Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
         Fin.sum_univ_two, smul_eq_mul, ↓reduceIte,
         show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
       ring)

private lemma tl3Eval_zero (w : Word 2) :
    tl3Eval w 0 = T (∑ k : Fin w.length, if (w.get k).2 then 1 else -1) := by
  induction w using List.reverseRecOn with
  | nil => simp [tl3Eval]
  | append_singleton w g ih =>
    have he_eq : (∑ k : Fin (w ++ [g]).length, if ((w ++ [g]).get k).2 then (1 : ℤ) else -1) =
        (∑ k : Fin w.length, if (w.get k).2 then 1 else -1) + (if g.2 then 1 else -1) := by
      rw [sum_fin_append_singleton]
      congr 1
      · apply Finset.sum_congr rfl; intro k _
        simp [List.get_eq_getElem, k.isLt, List.getElem_append_left]
      · simp [List.get_eq_getElem]
    rw [tl3Eval_snoc, he_eq, T_add]
    unfold tl3Step
    have hno0 : ∀ m0 : Fin 5, tl3Next m0 g.1 ≠ 0 := by
      intro m0; generalize g.1 = g1; fin_cases m0 <;> fin_cases g1 <;> decide
    simp only [hno0, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero, ih]
    cases g.2 <;> simp only [↓reduceIte, Bool.false_eq_true, mul_comm]

private noncomputable def diagP : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) := !![1, 0; 0, T 2]
private noncomputable def diagPinv : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) := !![1, 0; 0, T (-2)]

private lemma diagP_mul_inv : diagP * diagPinv = 1 := by
  rw [matrix2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [diagP, diagPinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  rw [← T_add]; simp

private lemma diagPinv_mul : diagPinv * diagP = 1 := by
  rw [matrix2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [diagP, diagPinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  rw [← T_add]; simp

private lemma matGenA_eq_conj_burau (g : Fin 2 × Bool) :
    matGenA g =
      (if g.2 then (T 1 : LaurentPolynomial ℤ) else T (-1)) • (diagP * (burauGen g).map embedT4 * diagPinv) := by
  rcases g with ⟨g1, g2⟩
  have hg1 : g1 = 0 ∨ g1 = 1 := by fin_cases g1 <;> simp
  rcases hg1 with rfl | rfl <;> cases g2 <;> (
    rw [matrix2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      simp only [matGenA, matE1, matE2, delta, burauGen, diagP, diagPinv, embedT4_T,
        Fin.val_zero, Fin.val_one,
        Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.sum_univ_two, smul_eq_mul, ↓reduceIte, Bool.false_eq_true,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        map_zero, map_one, map_neg, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
        mul_sub, mul_neg, sub_mul, neg_mul]
      repeat rw [← T_add]
      try simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceMul, Int.reduceSub, T_zero]
      try ring))

private lemma matOfTL3_eq_burau (w : Word 2) :
    matOfTL3 (tl3Eval w) =
      (T (∑ k : Fin w.length, if (w.get k).2 then 1 else -1) : LaurentPolynomial ℤ) •
        (diagP * (burau w).map embedT4 * diagPinv) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [tl3Eval_nil]
    have hmap1 : (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map embedT4 = 1 :=
      Matrix.map_one embedT4 (map_zero _) (map_one _)
    simp only [matOfTL3, burau_nil, hmap1, Matrix.mul_one, diagP_mul_inv,
      List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, T_zero, one_smul,
      ↓reduceIte, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide,
      zero_smul, add_zero]
  | append_singleton w g ih =>
    have he_eq : (∑ k : Fin (w ++ [g]).length, if ((w ++ [g]).get k).2 then (1 : ℤ) else -1) =
        (∑ k : Fin w.length, if (w.get k).2 then 1 else -1) + (if g.2 then 1 else -1) := by
      rw [sum_fin_append_singleton]
      congr 1
      · apply Finset.sum_congr rfl; intro k _
        simp [List.get_eq_getElem, k.isLt, List.getElem_append_left]
      · simp [List.get_eq_getElem]
    rw [tl3Eval_snoc, matOfTL3_step, ih, matGenA_eq_conj_burau, he_eq, T_add, burau_append]
    simp only [burau, List.map_singleton, List.prod_singleton, Matrix.map_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    refine congrArg₂ (· • ·) ?_ ?_
    · cases g.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
    · generalize ((List.map burauGen w).prod.map ⇑embedT4) = A
      generalize ((burauGen g).map ⇑embedT4) = B
      calc diagP * A * diagPinv * (diagP * B * diagPinv)
          = diagP * (A * ((diagPinv * diagP) * (B * diagPinv))) := by simp only [Matrix.mul_assoc]
        _ = diagP * (A * B) * diagPinv := by rw [diagPinv_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]

private lemma bracket2_eq_burau (w : Word 2) :
    bracket w =
      T (∑ k : Fin w.length, if (w.get k).2 then 1 else -1) *
        embedT4 (T (-1) + T 1 + ((burau w) 0 0 + (burau w) 1 1)) := by
  rw [bracket2_eq_tl3, tl3Trace_eq_matOfTL3, tl3Eval_zero, matOfTL3_eq_burau]
  have htr : (diagP * (burau w).map embedT4 * diagPinv) 0 0 +
      (diagP * (burau w).map embedT4 * diagPinv) 1 1 =
      embedT4 ((burau w) 0 0 + (burau w) 1 1) := by
    simp only [diagP, diagPinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.map_apply,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, map_add]
    have hinv : T (2 : ℤ) * embedT4 (burau w 1 1) * T (-2 : ℤ) = embedT4 (burau w 1 1) := by
      calc T (2 : ℤ) * embedT4 (burau w 1 1) * T (-2 : ℤ)
          = (T (2 : ℤ) * T (-2 : ℤ)) * embedT4 (burau w 1 1) := by ring
        _ = embedT4 (burau w 1 1) := by rw [← T_add]; simp
    rw [hinv]
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_add, htr, map_add, embedT4_T]
  have h4 : (-4 : ℤ) * -1 = 4 := by norm_num
  have hm4 : (-4 : ℤ) * 1 = -4 := by norm_num
  rw [h4, hm4]
  ring

private lemma writhe_even_of_closesToKnot2 {w : Word 2} (hknot : closesToKnot w) :
    Even (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) := by
  have hlen_mod : (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) % 2 = (w.length : ℤ) % 2 := by
    clear hknot
    induction w with
    | nil => simp
    | cons c rest ih =>
      change (∑ k : Fin (rest.length + 1), if ((c :: rest).get k).2 then (1 : ℤ) else -1) % 2 = _
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, List.length_cons]
      have ih' : (∑ k : Fin rest.length, if rest[k.val].2 then (1 : ℤ) else -1) % 2 = (rest.length : ℤ) % 2 := by
        simpa [List.get_eq_getElem] using ih
      rcases c with ⟨c1, c2⟩
      cases c2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;> omega
  -- Sign of permutation of w is (-1)^{w.length}; a transitive permutation of Fin 3 is a 3-cycle, hence even!
  let σ : Equiv.Perm (Fin 3) := (w.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod
  have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ w.length := by
    dsimp [σ]
    clear hknot hlen_mod
    induction w with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ', ih]
      have hne : c.1.castSucc ≠ c.1.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Equiv.Perm.sign_swap hne]
  have hσ_even : Equiv.Perm.sign σ = 1 := by
    have hne0 : σ 0 ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := hknot 0 1
      have hinv : σ⁻¹ 0 = 0 := by have := σ.symm_apply_apply 0; rwa [h0] at this
      have hfix : ∀ m : ℤ, (σ ^ m) 0 = 0 := by
        intro m
        induction m using Int.induction_on with
        | zero => rfl
        | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, h0, ih]
        | pred i ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
      have : (0 : Fin 3) = 1 := (hfix k).symm.trans hk
      exact absurd this (by decide)
    have hne1 : σ 1 ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := hknot 1 0
      have hinv : σ⁻¹ 1 = 1 := by have := σ.symm_apply_apply 1; rwa [h1] at this
      have hfix : ∀ m : ℤ, (σ ^ m) 1 = 1 := by
        intro m
        induction m using Int.induction_on with
        | zero => rfl
        | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, h1, ih]
        | pred i ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
      have : (1 : Fin 3) = 0 := (hfix k).symm.trans hk
      exact absurd this (by decide)
    have hne2 : σ 2 ≠ 2 := by
      intro h2
      obtain ⟨k, hk⟩ := hknot 2 0
      have hinv : σ⁻¹ 2 = 2 := by have := σ.symm_apply_apply 2; rwa [h2] at this
      have hfix : ∀ m : ℤ, (σ ^ m) 2 = 2 := by
        intro m
        induction m using Int.induction_on with
        | zero => rfl
        | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, h2, ih]
        | pred i ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
      have : (2 : Fin 3) = 0 := (hfix k).symm.trans hk
      exact absurd this (by decide)
    -- Every derangement of Fin 3 is a 3-cycle, hence has sign 1!
    generalize σ = τ at hne0 hne1 hne2 ⊢
    revert τ hne0 hne1 hne2
    decide
  rw [hσ_even] at hsign
  have hlen_even : Even w.length := by
    by_contra hodd
    have h1 : w.length % 2 = 1 := by
      rw [Nat.not_even_iff_odd] at hodd; rcases hodd with ⟨r, hr⟩; omega
    have hp : (-1 : ℤˣ) ^ w.length = -1 := by
      rw [← Nat.div_add_mod w.length 2, h1, pow_add, pow_mul]
      simp
    rw [hp] at hsign
    exact absurd hsign (by decide)
  rcases hlen_even with ⟨r, hr⟩
  have hmod0 : (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) % 2 = 0 := by
    rw [hlen_mod, hr]; push_cast; omega
  exact Int.even_iff.mpr hmod0

private lemma jones2_eq_one_iff {w : Word 2} (hknot : closesToKnot w) :
    jones w = 1 ↔
      ∃ k : ℤ, (∑ i : Fin w.length, if (w.get i).2 then (1 : ℤ) else -1) = 2 * k ∧
        (burau w) 0 0 + (burau w) 1 1 = T (-k) - T 1 - T (-1) := by
  obtain ⟨k, hk⟩ := writhe_even_of_closesToKnot2 hknot
  have hk2 : (∑ i : Fin w.length, if (w.get i).2 then (1 : ℤ) else -1) = 2 * k := by omega
  have hev : Even (∑ i : Fin w.length, if (w.get i).2 then (1 : ℤ) else -1) := ⟨k, hk⟩
  have hj_eq : jones w = embedT4 (T k * (T (-1) + T 1 + ((burau w) 0 0 + (burau w) 1 1))) := by
    unfold jones
    dsimp only
    rw [bracket2_eq_burau, if_pos hev, map_one, one_mul, ← mul_assoc, ← T_add, hk2, map_mul,
      embedT4_T]
    congr 2
    ring
  rw [hj_eq, show (1 : LaurentPolynomial ℤ) = embedT4 1 from (map_one embedT4).symm]
  constructor
  · intro h
    have h1 := embedT4_injective h
    have h2 : T (-k) * (T k * (T (-1) + T 1 + ((burau w) 0 0 + (burau w) 1 1))) = T (-k) * 1 :=
      congrArg (T (-k) * ·) h1
    rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul, mul_one] at h2
    exact ⟨k, hk2, by linear_combination h2⟩
  · rintro ⟨k', hk', htr⟩
    have hkk : k' = k := by omega
    rcases hkk with rfl
    congr 1
    rw [htr]
    have : (T (-1) : LaurentPolynomial ℤ) + T 1 + (T (-k') - T 1 - T (-1)) = T (-k') := by ring
    rw [this, ← T_add, add_neg_cancel, T_zero]

/- Part 6: `B_3` equivalence calculus and Murasugi normal form. -/

private def BraidEqv2 (u v : Word 2) : Prop :=
  Relation.EqvGen MarkovMove ⟨2, u⟩ ⟨2, v⟩

private lemma BraidEqv2.refl (u : Word 2) : BraidEqv2 u u := Relation.EqvGen.refl _
private lemma BraidEqv2.symm {u v : Word 2} (h : BraidEqv2 u v) : BraidEqv2 v u :=
  Relation.EqvGen.symm _ _ h
private lemma BraidEqv2.trans {u v w : Word 2} (h1 : BraidEqv2 u v) (h2 : BraidEqv2 v w) :
    BraidEqv2 u w := Relation.EqvGen.trans _ _ _ h1 h2

private lemma braidEqv2_rotate (u v : Word 2) : BraidEqv2 (u ++ v) (v ++ u) := by
  induction u generalizing v with
  | nil => simp; exact BraidEqv2.refl v
  | cons c rest ih =>
    simp only [List.cons_append]
    have h1 : BraidEqv2 (c :: (rest ++ v)) ((rest ++ v) ++ [c]) :=
      Relation.EqvGen.rel _ _ (MarkovMove.rotate 2 (rest ++ v) c)
    rw [List.append_assoc] at h1
    have h2 : BraidEqv2 (rest ++ (v ++ [c])) ((v ++ [c]) ++ rest) := ih (v ++ [c])
    rw [List.append_assoc] at h2
    exact h1.trans h2

private lemma braidEqv2_cancel (p q : Word 2) (i : Fin 2) (s : Bool) :
    BraidEqv2 (p ++ [(i, s), (i, !s)] ++ q) (p ++ q) :=
  Relation.EqvGen.rel _ _ (MarkovMove.cancel 2 p q i s)

private lemma braidEqv2_braid (p q : Word 2) :
    BraidEqv2 (p ++ [(0, true), (1, true), (0, true)] ++ q)
      (p ++ [(1, true), (0, true), (1, true)] ++ q) :=
  Relation.EqvGen.rel _ _ (MarkovMove.braidRelation 2 p q 0 1 rfl)

/-- Stronger word-level `B_3` congruence (allows rewriting inside any context `p ++ _ ++ q`). -/
private inductive BraidCong : Word 2 → Word 2 → Prop
  | refl (u : Word 2) : BraidCong u u
  | symm {u v} : BraidCong u v → BraidCong v u
  | trans {u v w} : BraidCong u v → BraidCong v w → BraidCong u w
  | cancel (p q : Word 2) (i : Fin 2) (s : Bool) :
      BraidCong (p ++ [(i, s), (i, !s)] ++ q) (p ++ q)
  | braid (p q : Word 2) :
      BraidCong (p ++ [(0, true), (1, true), (0, true)] ++ q)
        (p ++ [(1, true), (0, true), (1, true)] ++ q)

private lemma BraidCong.toEqv {u v : Word 2} (h : BraidCong u v) : BraidEqv2 u v := by
  induction h with
  | refl u => exact BraidEqv2.refl u
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cancel p q i s => exact braidEqv2_cancel p q i s
  | braid p q => exact braidEqv2_braid p q

private lemma BraidCong.append_left (p : Word 2) {u v : Word 2} (h : BraidCong u v) :
    BraidCong (p ++ u) (p ++ v) := by
  induction h with
  | refl u => exact BraidCong.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cancel a b i s =>
    have h1 : p ++ (a ++ [(i, s), (i, !s)] ++ b) = (p ++ a) ++ [(i, s), (i, !s)] ++ b := by
      simp [List.append_assoc]
    have h2 : p ++ (a ++ b) = (p ++ a) ++ b := by simp [List.append_assoc]
    rw [h1, h2]; exact BraidCong.cancel (p ++ a) b i s
  | braid a b =>
    have h1 : p ++ (a ++ [(0, true), (1, true), (0, true)] ++ b) =
        (p ++ a) ++ [(0, true), (1, true), (0, true)] ++ b := by simp [List.append_assoc]
    have h2 : p ++ (a ++ [(1, true), (0, true), (1, true)] ++ b) =
        (p ++ a) ++ [(1, true), (0, true), (1, true)] ++ b := by simp [List.append_assoc]
    rw [h1, h2]; exact BraidCong.braid (p ++ a) b

private lemma BraidCong.append_right (q : Word 2) {u v : Word 2} (h : BraidCong u v) :
    BraidCong (u ++ q) (v ++ q) := by
  induction h with
  | refl u => exact BraidCong.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cancel a b i s =>
    have h1 : a ++ [(i, s), (i, !s)] ++ b ++ q = a ++ [(i, s), (i, !s)] ++ (b ++ q) := by
      simp [List.append_assoc]
    have h2 : a ++ b ++ q = a ++ (b ++ q) := by simp [List.append_assoc]
    rw [h1, h2]; exact BraidCong.cancel a (b ++ q) i s
  | braid a b =>
    have h1 : a ++ [(0, true), (1, true), (0, true)] ++ b ++ q =
        a ++ [(0, true), (1, true), (0, true)] ++ (b ++ q) := by simp [List.append_assoc]
    have h2 : a ++ [(1, true), (0, true), (1, true)] ++ b ++ q =
        a ++ [(1, true), (0, true), (1, true)] ++ (b ++ q) := by simp [List.append_assoc]
    rw [h1, h2]; exact BraidCong.braid a (b ++ q)

private lemma BraidCong.append {u1 v1 u2 v2 : Word 2} (h1 : BraidCong u1 v1) (h2 : BraidCong u2 v2) :
    BraidCong (u1 ++ u2) (v1 ++ v2) :=
  (h1.append_right u2).trans (h2.append_left v1)

/-- Conjugacy equivalence in `B_3` (preserves `burau` up to conjugation, `writhe`, `closesToKnot`, `jones`). -/
private inductive BraidConj : Word 2 → Word 2 → Prop
  | ofCong {u v} : BraidCong u v → BraidConj u v
  | rotate (u v : Word 2) : BraidConj (u ++ v) (v ++ u)
  | symm {u v} : BraidConj u v → BraidConj v u
  | trans {u v w} : BraidConj u v → BraidConj v w → BraidConj u w

private lemma BraidConj.toEqv {u v : Word 2} (h : BraidConj u v) : BraidEqv2 u v := by
  induction h with
  | ofCong h => exact h.toEqv
  | rotate u v => exact braidEqv2_rotate u v
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma burauGen_cancel (i : Fin 2) (s : Bool) :
    burauGen (i, s) * burauGen (i, !s) = 1 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> cases s <;> (
    rw [matrix2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      simp only [burauGen, Fin.val_zero, Fin.val_one,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg]
      repeat rw [← T_add]
      try simp only [add_neg_cancel, neg_add_cancel, T_zero]
      try ring))

private lemma burauGen_braid :
    burauGen (0, true) * burauGen (1, true) * burauGen (0, true) =
      burauGen (1, true) * burauGen (0, true) * burauGen (1, true) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [burauGen, Matrix.mul_apply, Fin.sum_univ_two]

private lemma BraidCong.burau_eq {u v : Word 2} (h : BraidCong u v) : burau u = burau v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cancel p q i s =>
    rw [burau_append, burau_append, burau_append]
    simp only [burau, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, burauGen_cancel]
  | braid p q =>
    rw [burau_append, burau_append, burau_append, burau_append]
    simp only [burau, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, ← Matrix.mul_assoc, burauGen_braid]

private lemma writhe_append {n : ℕ} (u v : Word n) :
    (∑ k : Fin (u ++ v).length, if ((u ++ v).get k).2 then (1 : ℤ) else -1) =
      (∑ k : Fin u.length, if (u.get k).2 then 1 else -1) +
        (∑ k : Fin v.length, if (v.get k).2 then 1 else -1) := by
  have h1 : ∀ w : Word n, (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) =
      (w.map fun c => if c.2 then (1 : ℤ) else -1).sum := by
    intro w
    induction w with
    | nil => simp
    | cons c rest ih =>
      change (∑ k : Fin (rest.length + 1), if ((c :: rest).get k).2 then (1 : ℤ) else -1) = _
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, List.map_cons, List.sum_cons]
      rw [← ih]; rfl
  rw [h1, h1, h1, List.map_append, List.sum_append]

private lemma BraidConj.jones_eq {u v : Word 2} (h : BraidConj u v) : jones u = jones v := by
  suffices hpair :
      (∑ k : Fin u.length, if (u.get k).2 then (1 : ℤ) else -1) =
        (∑ k : Fin v.length, if (v.get k).2 then (1 : ℤ) else -1) ∧
      (burau u) 0 0 + (burau u) 1 1 = (burau v) 0 0 + (burau v) 1 1 by
    unfold jones
    rw [bracket2_eq_burau, bracket2_eq_burau, hpair.1, hpair.2]
  induction h with
  | ofCong hc =>
    refine ⟨?_, by rw [hc.burau_eq]⟩
    induction hc with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cancel p q i s =>
      rw [writhe_append, writhe_append, writhe_append]
      have h2 : (∑ k : Fin ([(i, s), (i, !s)] : Word 2).length,
          if (([(i, s), (i, !s)] : Word 2).get k).2 then (1 : ℤ) else -1) = 0 := by
        fin_cases i <;> cases s <;> decide
      rw [h2, add_zero]
    | braid p q =>
      rw [writhe_append, writhe_append, writhe_append, writhe_append]
      have h3 : (∑ k : Fin ([(0, true), (1, true), (0, true)] : Word 2).length,
          if (([(0, true), (1, true), (0, true)] : Word 2).get k).2 then (1 : ℤ) else -1) =
          (∑ k : Fin ([(1, true), (0, true), (1, true)] : Word 2).length,
          if (([(1, true), (0, true), (1, true)] : Word 2).get k).2 then (1 : ℤ) else -1) := by decide
      rw [h3]
  | rotate a b =>
    constructor
    · rw [writhe_append, writhe_append, add_comm]
    · rw [burau_append, burau_append]
      have htr := Matrix.trace_mul_comm (burau a) (burau b)
      simpa [Matrix.trace, Fin.sum_univ_two] using htr
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

private lemma BraidConj.closesToKnot_iff {u v : Word 2} (h : BraidConj u v) :
    closesToKnot u ↔ closesToKnot v := by
  let perm (w : Word 2) : Equiv.Perm (Fin 3) :=
    (w.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod
  have hconj : ∃ τ : Equiv.Perm (Fin 3), perm v = τ * perm u * τ⁻¹ := by
    induction h with
    | ofCong hc =>
      refine ⟨1, ?_⟩
      simp only [one_mul, inv_one, mul_one]
      symm
      induction hc with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | cancel p q i s =>
        simp only [perm, List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, Equiv.swap_mul_self]
      | braid p q =>
        simp only [perm, List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        congr 2
        ext x; fin_cases x <;> decide
    | rotate a b =>
      refine ⟨perm b, ?_⟩
      simp only [perm, List.map_append, List.prod_append, mul_assoc, mul_inv_cancel, mul_one]
    | symm _ ih =>
      rcases ih with ⟨τ, hτ⟩
      refine ⟨τ⁻¹, ?_⟩
      rw [hτ]; group
    | trans _ _ ih1 ih2 =>
      rcases ih1 with ⟨τ1, hτ1⟩; rcases ih2 with ⟨τ2, hτ2⟩
      refine ⟨τ2 * τ1, ?_⟩
      rw [hτ2, hτ1]; group
  rcases hconj with ⟨τ, hτ⟩
  have hpow : ∀ k : ℤ, (perm v) ^ k = τ * (perm u) ^ k * τ⁻¹ := by
    intro k; rw [hτ, conj_zpow]
  constructor
  · intro hu i j
    obtain ⟨k, hk⟩ := hu (τ⁻¹ i) (τ⁻¹ j)
    refine ⟨k, ?_⟩
    change ((perm v) ^ k) i = j
    rw [hpow k, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk, ← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]
  · intro hv i j
    obtain ⟨k, hk⟩ := hv (τ i) (τ j)
    refine ⟨k, ?_⟩
    change ((perm u) ^ k) i = j
    have hk' : ((perm v) ^ k) (τ i) = τ j := hk
    have hti : τ⁻¹ (τ i) = i := by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hpow k, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hti] at hk'
    exact τ.injective hk'

/- Generators `x = σ₁ σ₂ σ₁`, `y = σ₁ σ₂`, `z = (σ₁ σ₂)^3`, `zi = z⁻¹`. -/

private def wX : Word 2 := [(0, true), (1, true), (0, true)]
private def wY : Word 2 := [(0, true), (1, true)]
private def wZ : Word 2 := [(0, true), (1, true), (0, true), (1, true), (0, true), (1, true)]
private def wZi : Word 2 := [(1, false), (0, false), (1, false), (0, false), (1, false), (0, false)]

private def wZpow : ℤ → Word 2
  | Int.ofNat n => (List.replicate n wZ).flatten
  | Int.negSucc n => (List.replicate (n + 1) wZi).flatten

private lemma wX_alt : BraidCong wX [(1, true), (0, true), (1, true)] := by
  simpa [wX] using BraidCong.braid [] []

private lemma wX_mul_wX : BraidCong (wX ++ wX) wZ := by
  have h := (BraidCong.refl wX).append wX_alt
  simpa [wX, wZ] using h

private lemma wY_cube : BraidCong (wY ++ wY ++ wY) wZ := BraidCong.refl _

private lemma wZ_mul_wZi : BraidCong (wZ ++ wZi) [] := by
  have step : ∀ (a b : Word 2) (i : Fin 2), BraidCong (a ++ [(i, true), (i, false)] ++ b) (a ++ b) :=
    fun a b i => BraidCong.cancel a b i true
  have h1 := step [(0, true), (1, true), (0, true), (1, true), (0, true)]
    [(0, false), (1, false), (0, false), (1, false), (0, false)] 1
  have h2 := step [(0, true), (1, true), (0, true), (1, true)]
    [(1, false), (0, false), (1, false), (0, false)] 0
  have h3 := step [(0, true), (1, true), (0, true)]
    [(0, false), (1, false), (0, false)] 1
  have h4 := step [(0, true), (1, true)] [(1, false), (0, false)] 0
  have h5 := step [(0, true)] [(0, false)] 1
  have h6 := step [] [] 0
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

private lemma wZi_mul_wZ : BraidCong (wZi ++ wZ) [] := by
  have step : ∀ (a b : Word 2) (i : Fin 2), BraidCong (a ++ [(i, false), (i, true)] ++ b) (a ++ b) :=
    fun a b i => BraidCong.cancel a b i false
  have h1 := step [(1, false), (0, false), (1, false), (0, false), (1, false)]
    [(1, true), (0, true), (1, true), (0, true), (1, true)] 0
  have h2 := step [(1, false), (0, false), (1, false), (0, false)]
    [(0, true), (1, true), (0, true), (1, true)] 1
  have h3 := step [(1, false), (0, false), (1, false)]
    [(1, true), (0, true), (1, true)] 0
  have h4 := step [(1, false), (0, false)] [(0, true), (1, true)] 1
  have h5 := step [(1, false)] [(1, true)] 0
  have h6 := step [] [] 1
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

private lemma wX_comm_0 : BraidCong ([(0, true)] ++ wX) (wX ++ [(1, true)]) := by
  have h1 := (BraidCong.refl [(0, true)]).append wX_alt
  have h2 : BraidCong ([(0, true), (1, true), (0, true), (1, true)]) (wX ++ [(1, true)]) :=
    BraidCong.refl _
  have h0 : [(0, true)] ++ [(1, true), (0, true), (1, true)] =
      [(0, true), (1, true), (0, true)] ++ [(1, true)] := rfl
  have h3 : BraidCong ([(0, true)] ++ [(1, true), (0, true), (1, true)])
      ([(1, true), (0, true), (1, true)] ++ [(1, true)]) := by
    simpa using BraidCong.braid [] [(1, true)]
  exact h1.trans (BraidCong.refl _)

private lemma wX_comm_1 : BraidCong ([(1, true)] ++ wX) (wX ++ [(0, true)]) := by
  have h1 : BraidCong ([(1, true)] ++ wX) ([(0, true), (1, true), (0, true)] ++ [(0, true)]) := by
    simpa [wX] using (BraidCong.braid [] [(0, true)]).symm
  exact h1

private lemma wZ_comm_gen (g : Fin 2 × Bool) : BraidCong ([g] ++ wZ) (wZ ++ [g]) := by
  have hpos : ∀ i : Fin 2, BraidCong ([(i, true)] ++ wZ) (wZ ++ [(i, true)]) := by
    intro i
    fin_cases i
    · have c1 := (BraidCong.refl [(0, true)]).append wX_mul_wX.symm
      have c2 : BraidCong ([(0, true)] ++ (wX ++ wX)) ((wX ++ [(1, true)]) ++ wX) := by
        rw [← List.append_assoc]; exact wX_comm_0.append_right wX
      have c3 : BraidCong ((wX ++ [(1, true)]) ++ wX) ((wX ++ wX) ++ [(0, true)]) := by
        rw [List.append_assoc, List.append_assoc]; exact wX_comm_1.append_left wX
      have c4 := wX_mul_wX.append_right [(0, true)]
      exact c1.trans (c2.trans (c3.trans c4))
    · have c1 := (BraidCong.refl [(1, true)]).append wX_mul_wX.symm
      have c2 : BraidCong ([(1, true)] ++ (wX ++ wX)) ((wX ++ [(0, true)]) ++ wX) := by
        rw [← List.append_assoc]; exact wX_comm_1.append_right wX
      have c3 : BraidCong ((wX ++ [(0, true)]) ++ wX) ((wX ++ wX) ++ [(1, true)]) := by
        rw [List.append_assoc, List.append_assoc]; exact wX_comm_0.append_left wX
      have c4 := wX_mul_wX.append_right [(1, true)]
      exact c1.trans (c2.trans (c3.trans c4))
  rcases g with ⟨i, s⟩
  cases s
  · -- Negative generator: multiply `[(i, true)] ++ wZ ~ wZ ++ [(i, true)]` on both sides by `(i, false)`.
    have c1 : BraidCong ([(i, false)] ++ wZ) ([(i, false)] ++ wZ ++ [(i, true), (i, false)]) := by
      simpa using (BraidCong.cancel ([(i, false)] ++ wZ) [] i true).symm
    have c2 : BraidCong ([(i, false)] ++ wZ ++ [(i, true), (i, false)])
        ([(i, false)] ++ ([(i, true)] ++ wZ) ++ [(i, false)]) := by
      have hsub := ((hpos i).symm.append_left [(i, false)]).append_right [(i, false)]
      simpa [List.append_assoc] using hsub
    have c3 : BraidCong ([(i, false)] ++ ([(i, true)] ++ wZ) ++ [(i, false)])
        (wZ ++ [(i, false)]) := by
      simpa [List.append_assoc] using BraidCong.cancel [] (wZ ++ [(i, false)]) i false
    exact c1.trans (c2.trans c3)
  · exact hpos i

private lemma wZ_comm (w : Word 2) : BraidCong (w ++ wZ) (wZ ++ w) := by
  induction w with
  | nil => simp; exact BraidCong.refl _
  | cons g rest ih =>
    have c1 : BraidCong (g :: rest ++ wZ) ([g] ++ (wZ ++ rest)) :=
      ih.append_left [g]
    have c2 : BraidCong ([g] ++ (wZ ++ rest)) ((wZ ++ [g]) ++ rest) := by
      rw [← List.append_assoc]; exact (wZ_comm_gen g).append_right rest
    exact c1.trans (by simpa [List.append_assoc] using c2)

private lemma wZi_comm (w : Word 2) : BraidCong (w ++ wZi) (wZi ++ w) := by
  have c1 : BraidCong (w ++ wZi) ((wZi ++ wZ) ++ (w ++ wZi)) := by
    simpa using (wZi_mul_wZ.symm.append_right (w ++ wZi))
  have c2 : BraidCong ((wZi ++ wZ) ++ (w ++ wZi)) (wZi ++ (w ++ (wZ ++ wZi))) := by
    have h := (wZ_comm w).symm.append_left wZi
    have h' := h.append_right wZi
    simpa [List.append_assoc] using h'
  have c3 : BraidCong (wZi ++ (w ++ (wZ ++ wZi))) (wZi ++ w) := by
    simpa [List.append_assoc] using wZ_mul_wZi.append_left (wZi ++ w)
  exact c1.trans (c2.trans c3)

private lemma wZpow_add (a b : ℤ) : BraidCong (wZpow a ++ wZpow b) (wZpow (a + b)) := by
  have hpos : ∀ m n : ℕ, (List.replicate m wZ).flatten ++ (List.replicate n wZ).flatten =
      (List.replicate (m + n) wZ).flatten := by
    intro m n; rw [← List.flatten_append, List.replicate_add]
  have hneg : ∀ m n : ℕ, (List.replicate m wZi).flatten ++ (List.replicate n wZi).flatten =
      (List.replicate (m + n) wZi).flatten := by
    intro m n; rw [← List.flatten_append, List.replicate_add]
  have hcancel_pn : ∀ m n : ℕ,
      BraidCong ((List.replicate m wZ).flatten ++ (List.replicate n wZi).flatten)
        (wZpow ((m : ℤ) - n)) := by
    intro m
    induction m with
    | zero =>
      intro n
      cases n with
      | zero => simp [wZpow]; exact BraidCong.refl _
      | succ k =>
        have : (0 : ℤ) - (k + 1 : ℕ) = Int.negSucc k := by omega
        simp only [Nat.cast_zero]; rw [this]; simp [wZpow]; exact BraidCong.refl _
    | succ m ih =>
      intro n
      cases n with
      | zero =>
        simp [wZpow]; exact BraidCong.refl _
      | succ k =>
        have h1 : (List.replicate (m + 1) wZ).flatten ++ (List.replicate (k + 1) wZi).flatten =
            (List.replicate m wZ).flatten ++ (wZ ++ wZi) ++ (List.replicate k wZi).flatten := by
          rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
            List.replicate_succ, List.flatten_cons]
          simp [List.append_assoc]
        rw [h1]
        have hstep : BraidCong ((List.replicate m wZ).flatten ++ (wZ ++ wZi) ++ (List.replicate k wZi).flatten)
            ((List.replicate m wZ).flatten ++ (List.replicate k wZi).flatten) := by
          simpa [List.append_assoc] using (wZ_mul_wZi.append_left (List.replicate m wZ).flatten).append_right
            (List.replicate k wZi).flatten
        have heq : ((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := by omega
        rw [heq]
        exact hstep.trans (ih k)
  have hcancel_np : ∀ m n : ℕ,
      BraidCong ((List.replicate m wZi).flatten ++ (List.replicate n wZ).flatten)
        (wZpow ((n : ℤ) - m)) := by
    intro m
    induction m with
    | zero =>
      intro n; simp [wZpow]; exact BraidCong.refl _
    | succ m ih =>
      intro n
      cases n with
      | zero =>
        have : (0 : ℤ) - (m + 1 : ℕ) = Int.negSucc m := by omega
        simp only [Nat.cast_zero]; rw [this]; simp [wZpow]; exact BraidCong.refl _
      | succ k =>
        have h1 : (List.replicate (m + 1) wZi).flatten ++ (List.replicate (k + 1) wZ).flatten =
            (List.replicate m wZi).flatten ++ (wZi ++ wZ) ++ (List.replicate k wZ).flatten := by
          rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
            List.replicate_succ, List.flatten_cons]
          simp [List.append_assoc]
        rw [h1]
        have hstep : BraidCong ((List.replicate m wZi).flatten ++ (wZi ++ wZ) ++ (List.replicate k wZ).flatten)
            ((List.replicate m wZi).flatten ++ (List.replicate k wZ).flatten) := by
          simpa [List.append_assoc] using (wZi_mul_wZ.append_left (List.replicate m wZi).flatten).append_right
            (List.replicate k wZ).flatten
        have heq : ((k + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = (k : ℤ) - (m : ℤ) := by omega
        rw [heq]
        exact hstep.trans (ih k)
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change BraidCong ((List.replicate m wZ).flatten ++ (List.replicate n wZ).flatten)
        (List.replicate (m + n) wZ).flatten
      rw [hpos]; exact BraidCong.refl _
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = (m : ℤ) - ((n + 1 : ℕ) : ℤ) := by
        simp only [Int.ofNat_eq_coe]; omega
      rw [heq]; exact hcancel_pn m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = (n : ℤ) - ((m + 1 : ℕ) : ℤ) := by
        simp only [Int.ofNat_eq_coe]; omega
      rw [heq]; exact hcancel_np (m + 1) n
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq]
      change BraidCong ((List.replicate (m + 1) wZi).flatten ++ (List.replicate (n + 1) wZi).flatten)
        (List.replicate (m + n + 1 + 1) wZi).flatten
      rw [hneg, show m + 1 + (n + 1) = m + n + 1 + 1 by omega]
      exact BraidCong.refl _

private lemma wZpow_comm (d : ℤ) (w : Word 2) : BraidCong (w ++ wZpow d) (wZpow d ++ w) := by
  cases d with
  | ofNat n =>
    induction n with
    | zero => simp [wZpow]; exact BraidCong.refl _
    | succ n ih =>
      have hrep : wZpow (Int.ofNat (n + 1)) = wZ ++ wZpow (Int.ofNat n) := by
        simp [wZpow, List.replicate_succ]
      rw [hrep]
      have c1 : BraidCong (w ++ (wZ ++ wZpow (Int.ofNat n))) ((wZ ++ w) ++ wZpow (Int.ofNat n)) := by
        rw [← List.append_assoc]; exact (wZ_comm w).append_right _
      have c2 : BraidCong ((wZ ++ w) ++ wZpow (Int.ofNat n)) (wZ ++ (wZpow (Int.ofNat n) ++ w)) := by
        rw [List.append_assoc]; exact ih.append_left wZ
      exact c1.trans (by simpa [List.append_assoc] using c2)
  | negSucc n =>
    induction n with
    | zero => simpa [wZpow] using wZi_comm w
    | succ n ih =>
      have hrep : wZpow (Int.negSucc (n + 1)) = wZi ++ wZpow (Int.negSucc n) := by
        simp [wZpow, List.replicate_succ]
      rw [hrep]
      have c1 : BraidCong (w ++ (wZi ++ wZpow (Int.negSucc n))) ((wZi ++ w) ++ wZpow (Int.negSucc n)) := by
        rw [← List.append_assoc]; exact (wZi_comm w).append_right _
      have c2 : BraidCong ((wZi ++ w) ++ wZpow (Int.negSucc n)) (wZi ++ (wZpow (Int.negSucc n) ++ w)) := by
        rw [List.append_assoc]; exact ih.append_left wZi
      exact c1.trans (by simpa [List.append_assoc] using c2)

private inductive Token
  | X | Y1 | Y2
  deriving DecidableEq

private def evalTok : Token → Word 2
  | Token.X => wX
  | Token.Y1 => wY
  | Token.Y2 => wY ++ wY

private def evalToks (L : List Token) : Word 2 := (L.map evalTok).flatten

private lemma evalToks_append (L1 L2 : List Token) :
    evalToks (L1 ++ L2) = evalToks L1 ++ evalToks L2 := by
  simp [evalToks]

private lemma y2x_eq_z_s1 : BraidCong (wY ++ wY ++ wX) (wZ ++ [(0, true)]) := by
  have h1 : wY ++ wY ++ wX = wZ ++ [(0, true)] := rfl
  rw [h1]; exact BraidCong.refl _

private lemma yx_eq_z_s2i : BraidCong (wY ++ wX) (wZ ++ [(1, false)]) := by
  have h1 : BraidCong (wY ++ wX) (wY ++ wX ++ [(1, true), (1, false)]) := by
    simpa using (BraidCong.cancel (wY ++ wX) [] 1 true).symm
  have h2 : wY ++ wX ++ [(1, true), (1, false)] = wZ ++ [(1, false)] := rfl
  rwa [h2] at h1

private lemma gen_to_tokens (g : Fin 2 × Bool) :
    ∃ (d : ℤ) (L : List Token), BraidCong [g] (wZpow d ++ evalToks L) := by
  rcases g with ⟨i, s⟩
  fin_cases i <;> cases s
  · -- (0, false): `σ₁⁻¹ ~ z⁻¹ x y`
    refine ⟨-1, [Token.X, Token.Y1], ?_⟩
    have hxy : BraidCong ([(0, true)] ++ (wX ++ wY)) wZ := by
      have c1 : BraidCong ([(0, true)] ++ (wX ++ wY)) ((wX ++ [(1, true)]) ++ wY) := by
        rw [← List.append_assoc]; exact wX_comm_0.append_right wY
      have c2 : (wX ++ [(1, true)]) ++ wY = wZ := rfl
      rwa [c2] at c1
    have c1 : BraidCong [(0, false)] ([(0, false)] ++ (wZ ++ wZi)) := by
      simpa using (wZ_mul_wZi.symm.append_left [(0, false)])
    have c2 : BraidCong ([(0, false)] ++ (wZ ++ wZi)) (([(0, false)] ++ ([(0, true)] ++ (wX ++ wY))) ++ wZi) := by
      have h := (hxy.symm.append_left [(0, false)]).append_right wZi
      simpa [List.append_assoc] using h
    have c3 : BraidCong (([(0, false)] ++ ([(0, true)] ++ (wX ++ wY))) ++ wZi) ((wX ++ wY) ++ wZi) := by
      have h := BraidCong.cancel [] (wX ++ wY ++ wZi) 0 false
      simpa [List.append_assoc] using h
    have c4 : BraidCong ((wX ++ wY) ++ wZi) (wZi ++ (wX ++ wY)) := wZi_comm (wX ++ wY)
    have hwzi : wZpow (-1) = wZi := by show (List.replicate 1 wZi).flatten = wZi; simp
    rw [hwzi]
    simpa [evalToks, evalTok, List.append_assoc] using c1.trans (c2.trans (c3.trans c4))
  · -- (0, true): `σ₁ ~ z⁻¹ y² x`
    refine ⟨-1, [Token.Y2, Token.X], ?_⟩
    have c1 : BraidCong [(0, true)] ((wZi ++ wZ) ++ [(0, true)]) := by
      simpa using wZi_mul_wZ.symm.append_right [(0, true)]
    have c2 : BraidCong ((wZi ++ wZ) ++ [(0, true)]) (wZi ++ (wY ++ wY ++ wX)) := by
      rw [List.append_assoc]; exact y2x_eq_z_s1.symm.append_left wZi
    have hwzi : wZpow (-1) = wZi := by show (List.replicate 1 wZi).flatten = wZi; simp
    rw [hwzi]
    simpa [evalToks, evalTok, List.append_assoc] using c1.trans c2
  · -- (1, false): `σ₂⁻¹ ~ z⁻¹ y x`
    refine ⟨-1, [Token.Y1, Token.X], ?_⟩
    have c1 : BraidCong [(1, false)] ((wZi ++ wZ) ++ [(1, false)]) := by
      simpa using wZi_mul_wZ.symm.append_right [(1, false)]
    have c2 : BraidCong ((wZi ++ wZ) ++ [(1, false)]) (wZi ++ (wY ++ wX)) := by
      rw [List.append_assoc]; exact yx_eq_z_s2i.symm.append_left wZi
    have hwzi : wZpow (-1) = wZi := by show (List.replicate 1 wZi).flatten = wZi; simp
    rw [hwzi]
    simpa [evalToks, evalTok, List.append_assoc] using c1.trans c2
  · -- (1, true): `σ₂ ~ z⁻¹ x y²`
    refine ⟨-1, [Token.X, Token.Y2], ?_⟩
    have hxy2 : BraidCong (wX ++ wY ++ wY) (wZ ++ [(1, true)]) := by
      have h1 : BraidCong (wX ++ (wY ++ wY)) ([(1, true), (0, true), (1, true)] ++ (wY ++ wY)) :=
        wX_alt.append_right (wY ++ wY)
      have h2 : [(1, true), (0, true), (1, true)] ++ (wY ++ wY) = [(1, true)] ++ wZ := rfl
      rw [h2] at h1
      simpa [List.append_assoc] using h1.trans (wZ_comm [(1, true)])
    have c1 : BraidCong [(1, true)] ((wZi ++ wZ) ++ [(1, true)]) := by
      simpa using wZi_mul_wZ.symm.append_right [(1, true)]
    have c2 : BraidCong ((wZi ++ wZ) ++ [(1, true)]) (wZi ++ (wX ++ wY ++ wY)) := by
      rw [List.append_assoc]; exact hxy2.symm.append_left wZi
    have hwzi : wZpow (-1) = wZi := by show (List.replicate 1 wZi).flatten = wZi; simp
    rw [hwzi]
    simpa [evalToks, evalTok, List.append_assoc] using c1.trans c2

private lemma word_to_tokens (w : Word 2) :
    ∃ (d : ℤ) (L : List Token), BraidCong w (wZpow d ++ evalToks L) := by
  induction w with
  | nil => exact ⟨0, [], by simp [wZpow, evalToks]; exact BraidCong.refl _⟩
  | cons g rest ih =>
    obtain ⟨d1, L1, h1⟩ := gen_to_tokens g
    obtain ⟨d2, L2, h2⟩ := ih
    refine ⟨d1 + d2, L1 ++ L2, ?_⟩
    have c1 : BraidCong (g :: rest) ((wZpow d1 ++ evalToks L1) ++ (wZpow d2 ++ evalToks L2)) :=
      h1.append h2
    have c2 : BraidCong ((wZpow d1 ++ evalToks L1) ++ (wZpow d2 ++ evalToks L2))
        ((wZpow d1 ++ wZpow d2) ++ (evalToks L1 ++ evalToks L2)) := by
      have h := ((wZpow_comm d2 (evalToks L1)).append_left (wZpow d1)).append_right (evalToks L2)
      simpa [List.append_assoc] using h
    have c3 := (wZpow_add d1 d2).append_right (evalToks L1 ++ evalToks L2)
    rw [evalToks_append]
    exact c1.trans (c2.trans c3)

private def isY : Token → Bool
  | Token.X => false
  | _ => true

private lemma tok_pair_reduce (t1 t2 : Token) (h : (t1 = Token.X ∧ t2 = Token.X) ∨ (isY t1 = true ∧ isY t2 = true)) :
    ∃ (δ : ℤ) (L : List Token), L.length ≤ 1 ∧
      BraidCong (evalTok t1 ++ evalTok t2) (wZpow δ ++ evalToks L) := by
  cases t1 <;> cases t2 <;> simp [isY] at h
  · exact ⟨1, [], by simp, by simpa [evalTok, wZpow, evalToks] using wX_mul_wX⟩
  · exact ⟨0, [Token.Y2], by simp, by simp [evalTok, wZpow, evalToks]; exact BraidCong.refl _⟩
  · exact ⟨1, [], by simp, by simpa [evalTok, wZpow, evalToks, List.append_assoc] using wY_cube⟩
  · exact ⟨1, [], by simp, by simpa [evalTok, wZpow, evalToks, List.append_assoc] using wY_cube⟩
  · refine ⟨1, [Token.Y1], by simp, ?_⟩
    have h1 : evalTok Token.Y2 ++ evalTok Token.Y2 = (wY ++ wY ++ wY) ++ wY := by
      simp [evalTok, List.append_assoc]
    rw [h1]
    simpa [wZpow, evalToks, evalTok] using wY_cube.append_right wY

private lemma find_adj_same : ∀ L : List Token,
    (∃ (p q : List Token) (t1 t2 : Token),
      L = p ++ [t1, t2] ++ q ∧ ((t1 = Token.X ∧ t2 = Token.X) ∨ (isY t1 = true ∧ isY t2 = true))) ∨
    (∀ i (hi : i + 1 < L.length),
      ¬ ((L[i] = Token.X ∧ L[i + 1] = Token.X) ∨ (isY L[i] = true ∧ isY L[i + 1] = true)))
  | [] => Or.inr (fun _ hi => by simp at hi)
  | [a] => Or.inr (fun _ hi => by simp at hi)
  | a :: b :: rest => by
    by_cases hab : (a = Token.X ∧ b = Token.X) ∨ (isY a = true ∧ isY b = true)
    · exact Or.inl ⟨[], rest, a, b, rfl, hab⟩
    · rcases find_adj_same (b :: rest) with ⟨p, q, t1, t2, heq, h⟩ | hno
      · exact Or.inl ⟨a :: p, q, t1, t2, by simp [heq], h⟩
      · right
        intro i hi
        cases i with
        | zero => exact hab
        | succ k => exact hno k (by simp at hi ⊢; omega)

private def tokPairs (ps : List Bool) : List Token :=
  (ps.map fun b => if b then [Token.Y2, Token.X] else [Token.Y1, Token.X]).flatten

private lemma no_adj_to_pairs :
    ∀ (n : ℕ) (L : List Token), L.length ≤ n →
      (∀ i (hi : i + 1 < L.length),
        ¬ ((L[i] = Token.X ∧ L[i + 1] = Token.X) ∨ (isY L[i] = true ∧ isY L[i + 1] = true))) →
      (L = [] ∨ (∃ t, L = [t]) ∨
        (∃ a L' b, L = a :: L' ++ [b] ∧
          ((a = Token.X ∧ b = Token.X) ∨ (isY a = true ∧ isY b = true))) ∨
        (∃ ps : List Bool, ps ≠ [] ∧ L = tokPairs ps) ∨
        (∃ ps : List Bool, ps ≠ [] ∧ ∃ rest, L = Token.X :: rest ∧ rest ++ [Token.X] = tokPairs ps))
  | 0, L, hlen, _ => Or.inl (List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen))
  | n + 1, L, hlen, hno => by
    cases L with
    | nil => exact Or.inl rfl
    | cons a rest =>
      cases rest with
      | nil => exact Or.inr (Or.inl ⟨a, rfl⟩)
      | cons b rest' =>
        have hlen_rest : (b :: rest').length ≤ n := by simp at hlen ⊢; omega
        have hab : ¬ ((a = Token.X ∧ b = Token.X) ∨ (isY a = true ∧ isY b = true)) := hno 0 (by simp)
        -- Split `a :: b :: rest'` at its last element
        rcases List.eq_nil_or_concat (b :: rest') with hnil | ⟨mid, last, hlast⟩
        · simp at hnil
        rw [List.concat_eq_append] at hlast
        by_cases hsame : (a = Token.X ∧ last = Token.X) ∨ (isY a = true ∧ isY last = true)
        · right; right; left
          exact ⟨a, mid, last, by simp [hlast], hsame⟩
        · -- `a` and `last` have opposite types!
          have hstep_pairs : ∀ (m : ℕ) (M : List Token), M.length ≤ m →
              (∀ i (hi : i + 1 < M.length),
                ¬ ((M[i] = Token.X ∧ M[i + 1] = Token.X) ∨ (isY M[i] = true ∧ isY M[i + 1] = true))) →
              (∀ t, M.head? = some t → isY t = true) →
              (∀ t, M.getLast? = some t → t = Token.X) →
              ∃ ps : List Bool, M = tokPairs ps := by
            intro m
            induction m with
            | zero =>
              intro M hm _ _ _
              exact ⟨[], by rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hm)]; rfl⟩
            | succ m ihm =>
              intro M hm hnoM hh hl
              cases M with
              | nil => exact ⟨[], rfl⟩
              | cons u r =>
                have hu : isY u = true := hh u rfl
                cases r with
                | nil =>
                  have huX : u = Token.X := hl u rfl
                  subst huX; simp [isY] at hu
                | cons v r2 =>
                  have huv : ¬ ((u = Token.X ∧ v = Token.X) ∨ (isY u = true ∧ isY v = true)) :=
                    hnoM 0 (by simp)
                  have hv : v = Token.X := by
                    cases u <;> cases v <;> simp [isY] at hu huv ⊢
                  subst hv
                  have hr2_no : ∀ i (hi : i + 1 < r2.length),
                      ¬ ((r2[i] = Token.X ∧ r2[i + 1] = Token.X) ∨
                        (isY r2[i] = true ∧ isY r2[i + 1] = true)) :=
                    fun i hi => hnoM (i + 2) (by simp at hi ⊢; omega)
                  have hr2_h : ∀ t, r2.head? = some t → isY t = true := by
                    intro t ht
                    cases r2 with
                    | nil => simp at ht
                    | cons c r3 =>
                      have htc : c = t := by simpa using ht
                      subst htc
                      have h1 := hnoM 1 (by simp)
                      cases c <;> simp [isY] at h1 ⊢
                  have hr2_l : ∀ t, r2.getLast? = some t → t = Token.X := by
                    intro t ht
                    apply hl t
                    cases r2 with
                    | nil => simp at ht
                    | cons c r3 => simpa using ht
                  obtain ⟨ps, hps⟩ := ihm r2 (by simp at hm ⊢; omega) hr2_no hr2_h hr2_l
                  cases u with
                  | X => simp [isY] at hu
                  | Y1 => exact ⟨false :: ps, by simp [tokPairs, hps]⟩
                  | Y2 => exact ⟨true :: ps, by simp [tokPairs, hps]⟩
          cases a with
          | Y1 =>
            have hlastX : last = Token.X := by
              cases last <;> simp [isY] at hsame ⊢
            have hM := hstep_pairs (n + 1) (Token.Y1 :: b :: rest') hlen hno
              (fun t ht => by simp at ht; rw [← ht]; rfl)
              (fun t ht => by
                have : (Token.Y1 :: b :: rest').getLast? = some last := by
                  rw [hlast, show Token.Y1 :: (mid ++ [last]) = (Token.Y1 :: mid) ++ [last] from rfl]
                  exact List.getLast?_concat
                rw [this] at ht; injection ht with h; rw [← h, hlastX])
            rcases hM with ⟨ps, hps⟩
            have hps_ne : ps ≠ [] := by intro h; simp [h, tokPairs] at hps
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ps, hps_ne, hps⟩)))
          | Y2 =>
            have hlastX : last = Token.X := by
              cases last <;> simp [isY] at hsame ⊢
            have hM := hstep_pairs (n + 1) (Token.Y2 :: b :: rest') hlen hno
              (fun t ht => by simp at ht; rw [← ht]; rfl)
              (fun t ht => by
                have : (Token.Y2 :: b :: rest').getLast? = some last := by
                  rw [hlast, show Token.Y2 :: (mid ++ [last]) = (Token.Y2 :: mid) ++ [last] from rfl]
                  exact List.getLast?_concat
                rw [this] at ht; injection ht with h; rw [← h, hlastX])
            rcases hM with ⟨ps, hps⟩
            have hps_ne : ps ≠ [] := by intro h; simp [h, tokPairs] at hps
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ps, hps_ne, hps⟩)))
          | X =>
            have hlastY : isY last = true := by
              cases last <;> simp [isY] at hsame ⊢
            have hbY : isY b = true := by
              cases b <;> simp [isY] at hab ⊢
            let rot := (b :: rest') ++ [Token.X]
            have hrot_no : ∀ i (hi : i + 1 < rot.length),
                ¬ ((rot[i] = Token.X ∧ rot[i + 1] = Token.X) ∨
                  (isY rot[i] = true ∧ isY rot[i + 1] = true)) := by
              intro i hi
              have hlen_r : ((b :: rest') ++ [Token.X]).length = (b :: rest').length + 1 := by simp
              have hlen_x : (Token.X :: b :: rest').length = (b :: rest').length + 1 := rfl
              have hi_rot : i + 1 < ((b :: rest') ++ [Token.X]).length := hi
              have hi_rot0 : i < ((b :: rest') ++ [Token.X]).length := by omega
              change ¬ ((((b :: rest') ++ [Token.X])[i] = Token.X ∧ ((b :: rest') ++ [Token.X])[i + 1] = Token.X) ∨
                (isY ((b :: rest') ++ [Token.X])[i] = true ∧ isY ((b :: rest') ++ [Token.X])[i + 1] = true))
              by_cases hlt : i + 1 < (b :: rest').length
              · have he1 : ((b :: rest') ++ [Token.X])[i] = (Token.X :: b :: rest')[i + 1]'(by omega) := by
                  rw [List.getElem_append_left (by omega)]; rfl
                have he2 : ((b :: rest') ++ [Token.X])[i + 1] = (Token.X :: b :: rest')[i + 2]'(by omega) := by
                  rw [List.getElem_append_left hlt]; rfl
                rw [he1, he2]
                exact hno (i + 1) (by omega)
              · have hieq : i + 1 = (b :: rest').length := by omega
                have h2 : ((b :: rest') ++ [Token.X])[i + 1] = Token.X := by
                  rw [List.getElem_append_right (by omega)]
                  simp [hieq]
                have h1 : ((b :: rest') ++ [Token.X])[i] = last := by
                  rw [List.getElem_append_left (by omega)]
                  have hml : (mid ++ [last]).length = (b :: rest').length := by rw [hlast]
                  have hml' : mid.length + 1 = (b :: rest').length := by simpa using hml
                  have hi' : i = mid.length := by omega
                  simp only [hlast, hi', List.getElem_append_right le_rfl, Nat.sub_self,
                    List.getElem_cons_zero]
                rw [h1, h2]
                cases last <;> simp [isY] at hlastY ⊢
            have hM := hstep_pairs (n + 1) rot (by simp [rot] at hlen ⊢; omega) hrot_no
              (fun t ht => by
                have : t = b := by simpa [rot, eq_comm] using ht
                rw [this]; exact hbY)
              (fun t ht => by
                have : rot.getLast? = some Token.X := by
                  change ((b :: rest') ++ [Token.X]).getLast? = some Token.X
                  exact List.getLast?_concat
                rw [this] at ht; injection ht with h; exact h.symm)
            rcases hM with ⟨ps, hps⟩
            have hps_ne : ps ≠ [] := by intro h; simp [h, tokPairs, rot] at hps
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ps, hps_ne, b :: rest', rfl, hps⟩)))

private lemma cyclic_tok_reduce :
    ∀ (n : ℕ) (d : ℤ) (L : List Token), L.length ≤ n →
      ∃ (d' : ℤ),
        BraidConj (wZpow d ++ evalToks L) (wZpow d') ∨
        BraidConj (wZpow d ++ evalToks L) (wZpow d' ++ wX) ∨
        BraidConj (wZpow d ++ evalToks L) (wZpow d' ++ wY) ∨
        BraidConj (wZpow d ++ evalToks L) (wZpow d' ++ (wY ++ wY)) ∨
        (∃ ps : List Bool, ps ≠ [] ∧
          BraidConj (wZpow d ++ evalToks L) (wZpow d' ++ evalToks (tokPairs ps)))
  | 0, d, L, hlen => by
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)]
      exact ⟨d, Or.inl (by simp [evalToks]; exact BraidConj.ofCong (BraidCong.refl _))⟩
  | n + 1, d, L, hlen => by
      rcases find_adj_same L with ⟨p, q, t1, t2, rfl, hpair⟩ | hno
      · obtain ⟨δ, M, hMlen, hM⟩ := tok_pair_reduce t1 t2 hpair
        have hstep : BraidCong (wZpow d ++ evalToks (p ++ [t1, t2] ++ q))
            (wZpow (d + δ) ++ evalToks (p ++ M ++ q)) := by
          simp only [evalToks_append]
          have he2 : evalToks [t1, t2] = evalTok t1 ++ evalTok t2 := by simp [evalToks]
          rw [he2]
          have c1 : BraidCong (wZpow d ++ (evalToks p ++ (evalTok t1 ++ evalTok t2) ++ evalToks q))
              (wZpow d ++ (evalToks p ++ (wZpow δ ++ evalToks M) ++ evalToks q)) :=
            ((hM.append_left (evalToks p)).append_right (evalToks q)).append_left (wZpow d)
          have c2 : BraidCong (wZpow d ++ (evalToks p ++ (wZpow δ ++ evalToks M) ++ evalToks q))
              ((wZpow d ++ wZpow δ) ++ (evalToks p ++ evalToks M ++ evalToks q)) := by
            have h := ((wZpow_comm δ (evalToks p)).append_left (wZpow d)).append_right (evalToks M ++ evalToks q)
            simpa [List.append_assoc] using h
          have c3 := (wZpow_add d δ).append_right (evalToks p ++ evalToks M ++ evalToks q)
          exact c1.trans (c2.trans c3)
        have hlen' : (p ++ M ++ q).length ≤ n := by simp at hlen ⊢; omega
        obtain ⟨d', hres⟩ := cyclic_tok_reduce n (d + δ) (p ++ M ++ q) hlen'
        refine ⟨d', ?_⟩
        rcases hres with h1 | h2 | h3 | h4 | ⟨ps, hps, h5⟩
        · exact Or.inl ((BraidConj.ofCong hstep).trans h1)
        · exact Or.inr (Or.inl ((BraidConj.ofCong hstep).trans h2))
        · exact Or.inr (Or.inr (Or.inl ((BraidConj.ofCong hstep).trans h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((BraidConj.ofCong hstep).trans h4))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ps, hps, (BraidConj.ofCong hstep).trans h5⟩)))
      · rcases no_adj_to_pairs (n + 1) L hlen hno with
            rfl | ⟨t, rfl⟩ | ⟨a, mid, b, rfl, hsame⟩ | ⟨ps, hps, rfl⟩ | ⟨ps, hps, rest, rfl, hrot⟩
        · exact ⟨d, Or.inl (by simp [evalToks]; exact BraidConj.ofCong (BraidCong.refl _))⟩
        · cases t
          · exact ⟨d, Or.inr (Or.inl (by simp [evalToks, evalTok]; exact BraidConj.ofCong (BraidCong.refl _)))⟩
          · exact ⟨d, Or.inr (Or.inr (Or.inl (by simp [evalToks, evalTok]; exact BraidConj.ofCong (BraidCong.refl _))))⟩
          · exact ⟨d, Or.inr (Or.inr (Or.inr (Or.inl (by simp [evalToks, evalTok]; exact BraidConj.ofCong (BraidCong.refl _)))))⟩
        · -- Rotate `b` to the front, then reduce `b, a`!
          have hrot1 : BraidConj (wZpow d ++ evalToks (a :: mid ++ [b]))
              (wZpow d ++ evalToks ([b, a] ++ mid)) := by
            have h1 : wZpow d ++ evalToks (a :: mid ++ [b]) =
                (wZpow d ++ evalToks (a :: mid)) ++ evalTok b := by
              simp [evalToks, List.append_assoc]
            rw [h1]
            have h2 := BraidConj.rotate (wZpow d ++ evalToks (a :: mid)) (evalTok b)
            have h3 : BraidCong (evalTok b ++ (wZpow d ++ evalToks (a :: mid)))
                (wZpow d ++ evalToks ([b, a] ++ mid)) := by
              have hc := (wZpow_comm d (evalTok b)).append_right (evalToks (a :: mid))
              simpa [evalToks, List.append_assoc] using hc
            exact h2.trans (BraidConj.ofCong h3)
          have hpair' : (b = Token.X ∧ a = Token.X) ∨ (isY b = true ∧ isY a = true) :=
            hsame.imp And.symm And.symm
          obtain ⟨δ, M, hMlen, hM⟩ := tok_pair_reduce b a hpair'
          have hred : BraidCong (wZpow d ++ evalToks ([b, a] ++ mid))
              (wZpow (d + δ) ++ evalToks (M ++ mid)) := by
            have h1 : evalToks ([b, a] ++ mid) = (evalTok b ++ evalTok a) ++ evalToks mid := by
              simp [evalToks, List.append_assoc]
            rw [h1, evalToks_append]
            have c1 : BraidCong (wZpow d ++ ((evalTok b ++ evalTok a) ++ evalToks mid))
                (wZpow d ++ ((wZpow δ ++ evalToks M) ++ evalToks mid)) :=
              (hM.append_right (evalToks mid)).append_left (wZpow d)
            have c2 : BraidCong (wZpow d ++ ((wZpow δ ++ evalToks M) ++ evalToks mid))
                (wZpow (d + δ) ++ (evalToks M ++ evalToks mid)) := by
              simpa [List.append_assoc] using (wZpow_add d δ).append_right (evalToks M ++ evalToks mid)
            exact c1.trans c2
          have hlen' : (M ++ mid).length ≤ n := by simp at hlen ⊢; omega
          obtain ⟨d', hres⟩ := cyclic_tok_reduce n (d + δ) (M ++ mid) hlen'
          have hcomb := hrot1.trans (BraidConj.ofCong hred)
          refine ⟨d', ?_⟩
          rcases hres with h1 | h2 | h3 | h4 | ⟨ps, hps, h5⟩
          · exact Or.inl (hcomb.trans h1)
          · exact Or.inr (Or.inl (hcomb.trans h2))
          · exact Or.inr (Or.inr (Or.inl (hcomb.trans h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hcomb.trans h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ps, hps, hcomb.trans h5⟩)))
        · exact ⟨d, Or.inr (Or.inr (Or.inr (Or.inr ⟨ps, hps, BraidConj.ofCong (BraidCong.refl _)⟩)))⟩
        · -- Rotate leading `X` to the end!
          refine ⟨d, Or.inr (Or.inr (Or.inr (Or.inr ⟨ps, hps, ?_⟩)))⟩
          have h1 : wZpow d ++ evalToks (Token.X :: rest) =
              (wZpow d ++ evalTok Token.X) ++ evalToks rest := by
            simp [evalToks, List.append_assoc]
          have h2 : BraidCong (wZpow d ++ evalTok Token.X) (evalTok Token.X ++ wZpow d) :=
            (wZpow_comm d (evalTok Token.X)).symm
          have h3 : BraidConj ((evalTok Token.X ++ wZpow d) ++ evalToks rest)
              ((wZpow d ++ evalToks rest) ++ evalTok Token.X) := by
            have := BraidConj.rotate (evalTok Token.X) (wZpow d ++ evalToks rest)
            simpa [List.append_assoc] using this
          have h4 : (wZpow d ++ evalToks rest) ++ evalTok Token.X = wZpow d ++ evalToks (tokPairs ps) := by
            rw [← hrot]; simp [evalToks, List.append_assoc]
          rw [h1, ← h4]
          exact (BraidConj.ofCong (h2.append_right (evalToks rest))).trans h3

private def altWord (ps : List Bool) : Word 2 :=
  ps.map fun b => if b then (0, true) else (1, false)

private lemma tokPairs_to_altWord (ps : List Bool) :
    BraidCong (evalToks (tokPairs ps)) (wZpow (ps.length : ℤ) ++ altWord ps) := by
  induction ps with
  | nil => simp [tokPairs, evalToks, wZpow, altWord]; exact BraidCong.refl _
  | cons b rest ih =>
    have hhead : evalToks (tokPairs (b :: rest)) =
        (if b then wY ++ wY ++ wX else wY ++ wX) ++ evalToks (tokPairs rest) := by
      cases b <;> simp [tokPairs, evalToks, evalTok, List.append_assoc]
    have hstep : BraidCong (if b then wY ++ wY ++ wX else wY ++ wX)
        (wZ ++ [if b then (0, true) else (1, false)]) := by
      cases b
      · simpa using yx_eq_z_s2i
      · simpa using y2x_eq_z_s1
    rw [hhead]
    have c1 := hstep.append ih
    have c2 : BraidCong ((wZ ++ [if b then (0, true) else (1, false)]) ++ (wZpow (rest.length : ℤ) ++ altWord rest))
        ((wZ ++ wZpow (rest.length : ℤ)) ++ ([if b then (0, true) else (1, false)] ++ altWord rest)) := by
      have h := ((wZpow_comm (rest.length : ℤ) [if b then (0, true) else (1, false)]).append_left wZ).append_right
        (altWord rest)
      simpa [List.append_assoc] using h
    have c3 : BraidCong (wZ ++ wZpow (rest.length : ℤ)) (wZpow ((b :: rest).length : ℤ)) := by
      have h1 : wZ = wZpow 1 := by simp [wZpow]
      have h2 : (1 : ℤ) + (rest.length : ℤ) = ((b :: rest).length : ℤ) := by simp; omega
      rw [h1, ← h2]
      exact wZpow_add 1 (rest.length : ℤ)
    exact c1.trans (c2.trans (c3.append_right _))

private lemma murasugi_normal_form (w : Word 2) :
    ∃ (d : ℤ),
      BraidConj w (wZpow d) ∨
      BraidConj w (wZpow d ++ wX) ∨
      BraidConj w (wZpow d ++ wY) ∨
      BraidConj w (wZpow d ++ (wY ++ wY)) ∨
      (∃ ps : List Bool, ps ≠ [] ∧ BraidConj w (wZpow d ++ altWord ps)) := by
  obtain ⟨d0, L, hL⟩ := word_to_tokens w
  obtain ⟨d1, hres⟩ := cyclic_tok_reduce L.length d0 L le_rfl
  rcases hres with h1 | h2 | h3 | h4 | ⟨ps, hps, h5⟩
  · exact ⟨d1, Or.inl ((BraidConj.ofCong hL).trans h1)⟩
  · exact ⟨d1, Or.inr (Or.inl ((BraidConj.ofCong hL).trans h2))⟩
  · exact ⟨d1, Or.inr (Or.inr (Or.inl ((BraidConj.ofCong hL).trans h3)))⟩
  · exact ⟨d1, Or.inr (Or.inr (Or.inr (Or.inl ((BraidConj.ofCong hL).trans h4))))⟩
  · refine ⟨d1 + ps.length, Or.inr (Or.inr (Or.inr (Or.inr ⟨ps, hps, ?_⟩)))⟩
    have hc1 := (tokPairs_to_altWord ps).append_left (wZpow d1)
    have hc2 : BraidCong (wZpow d1 ++ (wZpow (ps.length : ℤ) ++ altWord ps))
        (wZpow (d1 + ps.length) ++ altWord ps) := by
      simpa [List.append_assoc] using (wZpow_add d1 ps.length).append_right (altWord ps)
    exact ((BraidConj.ofCong hL).trans h5).trans (BraidConj.ofCong (hc1.trans hc2))

/- Part 7: `t = -1` trace bound on `altWord ps`, `d`-equations, and unknot destabilizations. -/

private lemma burau_wZ : burau wZ = (T 3 : LaurentPolynomial ℤ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) := by
  have hY : burau wY = !![0, -T 1; T 1, -T 1] := by
    rw [matrix2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      simp only [wY, burau, burauGen, Fin.val_zero, Fin.val_one,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.sum_univ_two, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, mul_one, mul_neg, neg_mul]
      try ring)
  have hZ : wZ = wY ++ wY ++ wY := rfl
  rw [hZ, burau_append, burau_append, hY, matrix2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, smul_eq_mul, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
      mul_add, add_mul, mul_neg, neg_mul, neg_neg]
    repeat rw [← T_add]
    try simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceMul, Int.reduceSub, T_zero]
    try ring)

private lemma burau_wZi : burau wZi = (T (-3) : LaurentPolynomial ℤ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) := by
  have h1 : burau wZ * burau wZi = 1 := by
    rw [← burau_append, wZ_mul_wZi.burau_eq]; rfl
  rw [burau_wZ, Matrix.smul_mul, Matrix.one_mul] at h1
  have h2 := congrArg ((T (-3) : LaurentPolynomial ℤ) • ·) h1
  rw [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul] at h2
  exact h2

private lemma burau_wZpow (d : ℤ) :
    burau (wZpow d) = (T (3 * d) : LaurentPolynomial ℤ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) := by
  cases d with
  | ofNat n =>
    induction n with
    | zero => simp [wZpow, burau]
    | succ n ih =>
      have hrep : wZpow (Int.ofNat (n + 1)) = wZ ++ wZpow (Int.ofNat n) := by
        simp [wZpow, List.replicate_succ]
      rw [hrep, burau_append, burau_wZ, ih, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, ← T_add]
      congr 2; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc n =>
    induction n with
    | zero =>
      have hwzi : wZpow (Int.negSucc 0) = wZi := by show (List.replicate 1 wZi).flatten = wZi; simp
      rw [hwzi]; simpa using burau_wZi
    | succ n ih =>
      have hrep : wZpow (Int.negSucc (n + 1)) = wZi ++ wZpow (Int.negSucc n) := by
        simp [wZpow, List.replicate_succ]
      rw [hrep, burau_append, burau_wZi, ih, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, ← T_add]
      congr 2; omega

private lemma writhe_wZpow (d : ℤ) :
    (∑ k : Fin (wZpow d).length, if ((wZpow d).get k).2 then (1 : ℤ) else -1) = 6 * d := by
  have hwZ : (∑ k : Fin wZ.length, if (wZ.get k).2 then (1 : ℤ) else -1) = 6 := by decide
  have hwZi : (∑ k : Fin wZi.length, if (wZi.get k).2 then (1 : ℤ) else -1) = -6 := by decide
  cases d with
  | ofNat n =>
    induction n with
    | zero =>
      have h0 : wZpow (Int.ofNat 0) = [] := rfl
      rw [h0]; decide
    | succ n ih =>
      have hrep : wZpow (Int.ofNat (n + 1)) = wZ ++ wZpow (Int.ofNat n) := by
        simp [wZpow, List.replicate_succ]
      rw [hrep, writhe_append, hwZ, ih]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc n =>
    induction n with
    | zero =>
      have hwzi : wZpow (Int.negSucc 0) = wZi := by show (List.replicate 1 wZi).flatten = wZi; simp
      rw [hwzi]; exact hwZi
    | succ n ih =>
      have hrep : wZpow (Int.negSucc (n + 1)) = wZi ++ wZpow (Int.negSucc n) := by
        simp [wZpow, List.replicate_succ]
      rw [hrep, writhe_append, hwZi, ih]; omega

private lemma normalForm_trace_eq {d : ℤ} {w0 : Word 2}
    (hknot : closesToKnot (wZpow d ++ w0)) (hj : jones (wZpow d ++ w0) = 1) :
    ∃ k0 : ℤ, (∑ i : Fin w0.length, if (w0.get i).2 then (1 : ℤ) else -1) = 2 * k0 ∧
      (burau w0) 0 0 + (burau w0) 1 1 = T (-6 * d - k0) - T (1 - 3 * d) - T (-1 - 3 * d) := by
  obtain ⟨k, hk, htr⟩ := (jones2_eq_one_iff hknot).mp hj
  rw [writhe_append, writhe_wZpow] at hk
  refine ⟨k - 3 * d, by omega, ?_⟩
  rw [burau_append, burau_wZpow, Matrix.smul_mul, Matrix.one_mul] at htr
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_add] at htr
  have hmul := congrArg (T (-3 * d) * ·) htr
  rw [← mul_assoc, ← T_add, show -3 * d + 3 * d = 0 by ring, T_zero, one_mul,
    mul_sub, mul_sub, ← T_add, ← T_add, ← T_add] at hmul
  have e1 : -3 * d + -k = -6 * d - (k - 3 * d) := by ring
  have e2 : -3 * d + 1 = 1 - 3 * d := by ring
  have e3 : -3 * d + -1 = -1 - 3 * d := by ring
  rw [e1, e2, e3] at hmul
  exact hmul

private def matU : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
private def matL : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]

private def evalUL (ps : List Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  (ps.map fun b => if b then matU else matL).prod

private lemma evalNegOne_burau_altWord (ps : List Bool) :
    (burau (altWord ps)).map evalNegOne = evalUL ps := by
  induction ps with
  | nil =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [altWord, burau, evalUL]
  | cons b rest ih =>
    have hstep : (burauGen (if b then (0, true) else (1, false))).map evalNegOne =
        if b then matU else matL := by
      cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [burauGen, matU, matL, evalNegOne_T])
    change (burauGen (if b then (0, true) else (1, false)) * burau (altWord rest)).map evalNegOne =
      (if b then matU else matL) * evalUL rest
    rw [Matrix.map_mul, hstep, ih]

private lemma evalUL_ge_id (ps : List Bool) :
    1 ≤ evalUL ps 0 0 ∧ 0 ≤ evalUL ps 0 1 ∧ 0 ≤ evalUL ps 1 0 ∧ 1 ≤ evalUL ps 1 1 := by
  induction ps with
  | nil => simp [evalUL]
  | cons b rest ih =>
    change 1 ≤ ((if b then matU else matL) * evalUL rest) 0 0 ∧
      0 ≤ ((if b then matU else matL) * evalUL rest) 0 1 ∧
      0 ≤ ((if b then matU else matL) * evalUL rest) 1 0 ∧
      1 ≤ ((if b then matU else matL) * evalUL rest) 1 1
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, matU, matL, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add] <;>
      refine ⟨by omega, by omega, by omega, by omega⟩

private lemma evalUL_trace_ge_four {ps : List Bool} (hlen : 3 ≤ ps.length)
    (hT : true ∈ ps) (hF : false ∈ ps) :
    4 ≤ evalUL ps 0 0 + evalUL ps 1 1 := by
  -- Rotate `ps` so it starts with `true` and ends with `false` (trace is rotation-invariant!).
  have hex_rot : ∃ mid : List Bool, 1 ≤ mid.length ∧
      evalUL ps 0 0 + evalUL ps 1 1 = evalUL (true :: mid ++ [false]) 0 0 + evalUL (true :: mid ++ [false]) 1 1 := by
    -- Find a cyclic transition from `false` to `true`: rotate to put `true` first and `false` last!
    have hex_adj : ∃ a b : List Bool, ps = a ++ [false, true] ++ b ∨
        (ps.head? = some true ∧ ps.getLast? = some false) := by
      by_cases hbd : ps.head? = some true ∧ ps.getLast? = some false
      · exact ⟨[], [], Or.inr hbd⟩
      · -- Since both `true` and `false` appear, if not `(head = true ∧ last = false)`, scan for `[false, true]`.
        have hfind : ∀ L : List Bool, true ∈ L → false ∈ L →
            (L.head? = some true ∧ L.getLast? = some false) ∨
            ∃ a b : List Bool, L = a ++ [false, true] ++ b := by
          intro L
          induction L with
          | nil => intro h; simp at h
          | cons x xs ih =>
            intro hxt hxf
            cases xs with
            | nil =>
              simp at hxt hxf; rw [hxt] at hxf; exact absurd hxf (by decide)
            | cons y ys =>
              by_cases hxy : x = false ∧ y = true
              · exact Or.inr ⟨[], ys, by simp [hxy.1, hxy.2]⟩
              · cases x
                · -- x = false, so y must be false!
                  have hy : y = false := by cases y <;> [rfl; exact absurd ⟨rfl, rfl⟩ hxy]
                  have ht_in : true ∈ y :: ys := by
                    simp only [List.mem_cons] at hxt
                    exact List.mem_cons.mpr (hxt.resolve_left (by decide))
                  have hf_in : false ∈ y :: ys := by simp [hy]
                  rcases ih ht_in hf_in with ⟨hh, _⟩ | ⟨a, b, hab⟩
                  · simp [hy] at hh
                  · exact Or.inr ⟨false :: a, b, by simp [hab]⟩
                · -- x = true
                  by_cases hlast : (y :: ys).getLast? = some false
                  · exact Or.inl ⟨rfl, by simpa using hlast⟩
                  · -- last of y :: ys is `true`!
                    have hlast_t : (y :: ys).getLast? = some true := by
                      cases h : (y :: ys).getLast? with
                      | none => simp at h
                      | some z => cases z <;> [exact absurd h hlast; rfl]
                    have ht_in : true ∈ y :: ys := List.mem_of_getLast? hlast_t
                    have hf_in : false ∈ y :: ys := by
                      simp only [List.mem_cons] at hxf
                      exact List.mem_cons.mpr (hxf.resolve_left (by decide))
                    rcases ih ht_in hf_in with ⟨_, hl⟩ | ⟨a, b, hab⟩
                    · rw [hlast_t] at hl; simp at hl
                    · exact Or.inr ⟨true :: a, b, by simp [hab]⟩
        rcases hfind ps hT hF with h1 | ⟨a, b, hab⟩
        · exact absurd h1 hbd
        · exact ⟨a, b, Or.inl hab⟩
    rcases hex_adj with ⟨a, b, hsplit | ⟨hh, hl⟩⟩
    · refine ⟨b ++ a, by rw [hsplit] at hlen; simp at hlen ⊢; omega, ?_⟩
      have heq1 : ps = (a ++ [false]) ++ (true :: b) := by simp [hsplit]
      have heq2 : true :: (b ++ a) ++ [false] = (true :: b) ++ (a ++ [false]) := by simp [List.append_assoc]
      rw [heq1, heq2]
      have hmul : ∀ u v : List Bool, evalUL (u ++ v) = evalUL u * evalUL v := by
        intro u v; simp [evalUL]
      rw [hmul (a ++ [false]) (true :: b), hmul (true :: b) (a ++ [false])]
      have htr := Matrix.trace_mul_comm (evalUL (a ++ [false])) (evalUL (true :: b))
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
      exact htr
    · cases ps with
      | nil => simp at hh
      | cons x xs =>
        have hx : x = true := by simpa using hh
        subst hx
        have hxs_ne : xs ≠ [] := by intro h; simp [h] at hlen
        rcases List.eq_nil_or_concat xs with hnil | ⟨mid, last, hlast⟩
        · exact absurd hnil hxs_ne
        rw [List.concat_eq_append] at hlast
        have hlf : last = false := by
          have : (true :: xs).getLast? = some last := by
            rw [hlast, show true :: (mid ++ [last]) = (true :: mid) ++ [last] from rfl]
            exact List.getLast?_concat
          rw [this] at hl; injection hl
        subst hlf
        refine ⟨mid, by rw [hlast] at hlen; simp at hlen ⊢; omega, ?_⟩
        rw [hlast]; rfl
  rcases hex_rot with ⟨mid, hmid_len, htr_eq⟩
  rw [htr_eq]
  cases mid with
  | nil => simp at hmid_len
  | cons c rest =>
    have hP := evalUL_ge_id rest
    have hmul : evalUL (true :: c :: rest ++ [false]) =
        matU * (if c then matU else matL) * evalUL rest * matL := by
      simp [evalUL, Matrix.mul_assoc]
    rw [hmul]
    set P := evalUL rest
    cases c <;> simp only [↓reduceIte, Bool.false_eq_true, matU, matL, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;> omega

private lemma perm_wZ :
    (wZ.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod = (1 : Equiv.Perm (Fin 3)) := by
  ext x; fin_cases x <;> decide

private lemma perm_wZi :
    (wZi.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod = (1 : Equiv.Perm (Fin 3)) := by
  ext x; fin_cases x <;> decide

private lemma perm_wZpow (d : ℤ) :
    ((wZpow d).map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod = (1 : Equiv.Perm (Fin 3)) := by
  cases d with
  | ofNat n =>
    induction n with
    | zero => simp [wZpow]
    | succ n ih =>
      have hrep : wZpow (Int.ofNat (n + 1)) = wZ ++ wZpow (Int.ofNat n) := by
        simp [wZpow, List.replicate_succ]
      rw [hrep, List.map_append, List.prod_append, perm_wZ, ih, one_mul]
  | negSucc n =>
    induction n with
    | zero => simpa [wZpow] using perm_wZi
    | succ n ih =>
      have hrep : wZpow (Int.negSucc (n + 1)) = wZi ++ wZpow (Int.negSucc n) := by
        simp [wZpow, List.replicate_succ]
      rw [hrep, List.map_append, List.prod_append, perm_wZi, ih, one_mul]

private lemma closesToKnot_wZpow_iff (d : ℤ) (w0 : Word 2) :
    closesToKnot (wZpow d ++ w0) ↔ closesToKnot w0 := by
  unfold closesToKnot
  rw [List.map_append, List.prod_append, perm_wZpow d, one_mul]

private lemma not_closesToKnot_nil : ¬ closesToKnot ([] : Word 2) := by
  intro h
  obtain ⟨k, hk⟩ := h 0 1
  simp at hk

private lemma not_closesToKnot_wX : ¬ closesToKnot wX := by
  intro h
  have h1 : (wX.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod (1 : Fin 3) = 1 := by decide
  have h1i : (wX.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod⁻¹ (1 : Fin 3) = 1 := by
    have hs := (wX.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod.symm_apply_apply (1 : Fin 3)
    rwa [h1] at hs
  obtain ⟨k, hk⟩ := h 1 0
  have hfix : ∀ m : ℤ, ((wX.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod ^ m) (1 : Fin 3) = 1 := by
    intro m
    induction m using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, h1, ih]
    | pred i ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, h1i, ih]
  exact absurd ((hfix k).symm.trans hk) (by decide)

private lemma not_closesToKnot_all_same (b : Bool) (ps : List Bool) (hall : ∀ x ∈ ps, x = b) :
    ¬ closesToKnot (altWord ps) := by
  intro h
  let fixpt : Fin 3 := if b then 2 else 0
  have hfix1 : ((altWord ps).map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod fixpt = fixpt := by
    clear h
    induction ps with
    | nil => simp [altWord]
    | cons x rest ih =>
      have hx : x = b := hall x List.mem_cons_self
      have hrest : ∀ y ∈ rest, y = b := fun y hy => hall y (List.mem_cons_of_mem x hy)
      change (Equiv.swap (if x then ((0 : Fin 2), true) else ((1 : Fin 2), false)).1.castSucc
        (if x then ((0 : Fin 2), true) else ((1 : Fin 2), false)).1.succ)
        (((altWord rest).map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod fixpt) = fixpt
      rw [hx, ih hrest]
      cases b <;> decide
  have hfix1i : ((altWord ps).map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod⁻¹ fixpt = fixpt := by
    have hs := ((altWord ps).map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod.symm_apply_apply fixpt
    rwa [hfix1] at hs
  obtain ⟨k, hk⟩ := h fixpt 1
  have hfixm : ∀ m : ℤ, (((altWord ps).map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod ^ m) fixpt = fixpt := by
    intro m
    induction m using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix1, ih]
    | pred i ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hfix1i, ih]
  have hne : fixpt ≠ (1 : Fin 3) := by cases b <;> decide
  exact hne ((hfixm k).symm.trans hk)

private lemma destabilize_two (s1 s2 : Bool) :
    Relation.EqvGen MarkovMove ⟨2, [(0, s1), (1, s2)]⟩ ⟨0, []⟩ := by
  have h1 : Relation.EqvGen MarkovMove ⟨2, [(0, s1), (1, s2)]⟩ ⟨1, [(0, s1)]⟩ :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (MarkovMove.stabilize 1 [(0, s1)] s2))
  have h2 : Relation.EqvGen MarkovMove ⟨1, [(0, s1)]⟩ ⟨0, []⟩ :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (MarkovMove.stabilize 0 [] s1))
  exact Relation.EqvGen.trans _ _ _ h1 h2

private lemma n_eq_two_case (w : Word 2) (hknot : closesToKnot w) (hj : jones w = 1) :
    Relation.EqvGen MarkovMove ⟨2, w⟩ ⟨0, []⟩ := by
  obtain ⟨d, hnf⟩ := murasugi_normal_form w
  rcases hnf with h1 | h2 | h3 | h4 | ⟨ps, hps_ne, h5⟩
  · -- w ~ z^d: fails closesToKnot!
    have hk' := h1.closesToKnot_iff.mp hknot
    rw [show wZpow d = wZpow d ++ [] by simp, closesToKnot_wZpow_iff] at hk'
    exact absurd hk' not_closesToKnot_nil
  · -- w ~ z^d x: fails closesToKnot!
    have hk' := h2.closesToKnot_iff.mp hknot
    rw [closesToKnot_wZpow_iff] at hk'
    exact absurd hk' not_closesToKnot_wX
  · -- w ~ z^d y: trace(B y) = -T 1, k0 = 1 -> forces d = 0 -> y destabilizes!
    have hk' := h3.closesToKnot_iff.mp hknot
    have hj' : jones (wZpow d ++ wY) = 1 := h3.jones_eq.symm.trans hj
    obtain ⟨k0, hk0, htr⟩ := normalForm_trace_eq hk' hj'
    have hwy_w : (∑ i : Fin wY.length, if (wY.get i).2 then (1 : ℤ) else -1) = 2 := by decide
    have hk0_eq : k0 = 1 := by omega
    subst hk0_eq
    have htrY : (burau wY) 0 0 + (burau wY) 1 1 = -T 1 := by
      simp [wY, burau, burauGen, Matrix.mul_apply, Fin.sum_univ_two]
    rw [htrY] at htr
    have hd0 : d = 0 := by
      by_contra hne
      have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-6 * d - 1)) htr
      have h1 : (1 : ℤ) ≠ -6 * d - 1 := by omega
      have h2 : 1 - 3 * d ≠ -6 * d - 1 := by omega
      have h3' : -1 - 3 * d ≠ -6 * d - 1 := by omega
      simp only [AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_sub,
        Finsupp.neg_apply, Finsupp.sub_apply, T_apply_int, h1, h2, h3', ↓reduceIte] at hc
      omega
    subst hd0
    have hnorm : wZpow 0 ++ wY = [(0, true), (1, true)] := rfl
    rw [hnorm] at h3
    exact Relation.EqvGen.trans _ _ _ h3.toEqv (destabilize_two true true)
  · -- w ~ z^d y^2: trace(B y^2) = -T 2, k0 = 2 -> forces d = -1 -> z^-1 y^2 ~ [(1, false), (0, false)] -> destabilizes!
    have hk' := h4.closesToKnot_iff.mp hknot
    have hj' : jones (wZpow d ++ (wY ++ wY)) = 1 := h4.jones_eq.symm.trans hj
    obtain ⟨k0, hk0, htr⟩ := normalForm_trace_eq hk' hj'
    have hwy2_w : (∑ i : Fin (wY ++ wY).length, if ((wY ++ wY).get i).2 then (1 : ℤ) else -1) = 4 := by decide
    have hk0_eq : k0 = 2 := by omega
    subst hk0_eq
    have htrY2 : (burau (wY ++ wY)) 0 0 + (burau (wY ++ wY)) 1 1 = -T 2 := by
      simp [wY, burau, burauGen, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [mul_add, add_mul, mul_neg, neg_mul, ← T_add]
      ring
    rw [htrY2] at htr
    have hdm1 : d = -1 := by
      by_contra hne
      have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-6 * d - 2)) htr
      have h1 : (2 : ℤ) ≠ -6 * d - 2 := by omega
      have h2 : 1 - 3 * d ≠ -6 * d - 2 := by omega
      have h3' : -1 - 3 * d ≠ -6 * d - 2 := by omega
      simp only [AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_sub,
        Finsupp.neg_apply, Finsupp.sub_apply, T_apply_int, h1, h2, h3', ↓reduceIte] at hc
      omega
    subst hdm1
    -- Cancel `wZi ++ (wY ++ wY)` down to `[(1, false), (0, false)]`, rotate to `[(0, false), (1, false)]`!
    have hred : BraidCong (wZpow (-1) ++ (wY ++ wY)) [(1, false), (0, false)] := by
      have c1 : BraidCong (wZi ++ (wY ++ wY))
          ([(1, false), (0, false), (1, false), (0, false), (1, false)] ++
            [(1, true), (0, true), (1, true)]) := by
        simpa [wZi, wY] using BraidCong.cancel
          [(1, false), (0, false), (1, false), (0, false), (1, false)]
          [(1, true), (0, true), (1, true)] 0 false
      have c2 : BraidCong ([(1, false), (0, false), (1, false), (0, false), (1, false)] ++
            [(1, true), (0, true), (1, true)])
          ([(1, false), (0, false), (1, false), (0, false)] ++ [(0, true), (1, true)]) := by
        simpa using BraidCong.cancel [(1, false), (0, false), (1, false), (0, false)]
          [(0, true), (1, true)] 1 false
      have c3 : BraidCong ([(1, false), (0, false), (1, false), (0, false)] ++ [(0, true), (1, true)])
          ([(1, false), (0, false), (1, false)] ++ [(1, true)]) := by
        simpa using BraidCong.cancel [(1, false), (0, false), (1, false)] [(1, true)] 0 false
      have c4 : BraidCong ([(1, false), (0, false), (1, false)] ++ [(1, true)]) [(1, false), (0, false)] := by
        simpa using BraidCong.cancel [(1, false), (0, false)] [] 1 false
      have hwzi : wZpow (-1) = wZi := by show (List.replicate 1 wZi).flatten = wZi; simp
      rw [hwzi]
      exact c1.trans (c2.trans (c3.trans c4))
    have hrot : BraidConj [(1, false), (0, false)] [(0, false), (1, false)] :=
      BraidConj.rotate [(1, false)] [(0, false)]
    exact Relation.EqvGen.trans _ _ _ (h4.trans ((BraidConj.ofCong hred).trans hrot)).toEqv
      (destabilize_two false false)
  · -- w ~ z^d ++ altWord ps
    have hk' := h5.closesToKnot_iff.mp hknot
    have hk_alt : closesToKnot (altWord ps) := (closesToKnot_wZpow_iff d (altWord ps)).mp hk'
    have hT : true ∈ ps := by
      by_contra hno
      exact not_closesToKnot_all_same false ps (fun x hx => by
        cases x; rfl; exact absurd hx hno) hk_alt
    have hF : false ∈ ps := by
      by_contra hno
      exact not_closesToKnot_all_same true ps (fun x hx => by
        cases x; exact absurd hx hno; rfl) hk_alt
    have hj' : jones (wZpow d ++ altWord ps) = 1 := h5.jones_eq.symm.trans hj
    obtain ⟨k0, hk0, htr⟩ := normalForm_trace_eq hk' hj'
    -- Evaluate `htr` at `t = -1` via `evalNegOne`!
    have htr_neg := congrArg evalNegOne htr
    have hlhs_neg : evalNegOne ((burau (altWord ps)) 0 0 + (burau (altWord ps)) 1 1) =
        evalUL ps 0 0 + evalUL ps 1 1 := by
      rw [map_add]
      have hM := evalNegOne_burau_altWord ps
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hM
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hM
      simp only [Matrix.map_apply] at h00 h11
      rw [h00, h11]
    rw [hlhs_neg, map_sub, map_sub, evalNegOne_T, evalNegOne_T, evalNegOne_T] at htr_neg
    have htr_le3 : evalUL ps 0 0 + evalUL ps 1 1 ≤ 3 := by
      split_ifs at htr_neg <;> omega
    have hlen_le2 : ps.length ≤ 2 := by
      by_contra hgt
      have hge4 := evalUL_trace_ge_four (by omega) hT hF
      omega
    -- Since both `true` and `false` belong to `ps` and `ps.length ≤ 2`, `ps = [true, false]` or `[false, true]`!
    have hps_cases : ps = [true, false] ∨ ps = [false, true] := by
      cases ps with
      | nil => simp at hT
      | cons a r =>
        cases r with
        | nil =>
          simp at hT hF; rw [hT] at hF; exact absurd hF (by decide)
        | cons b r2 =>
          cases r2 with
          | nil =>
            cases a <;> cases b
            · simp at hT
            · exact Or.inr rfl
            · exact Or.inl rfl
            · simp at hF
          | cons _ _ => simp at hlen_le2
    have htr_eq_base : (burau (altWord ps)) 0 0 + (burau (altWord ps)) 1 1 = 1 - T 1 - T (-1) := by
      rcases hps_cases with rfl | rfl <;>
        (simp [altWord, burau, burauGen, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    have hk0_zero : k0 = 0 := by
      rcases hps_cases with rfl | rfl
      · have hw : (∑ i : Fin (altWord [true, false]).length,
            if ((altWord [true, false]).get i).2 then (1 : ℤ) else -1) = 0 := by decide
        omega
      · have hw : (∑ i : Fin (altWord [false, true]).length,
            if ((altWord [false, true]).get i).2 then (1 : ℤ) else -1) = 0 := by decide
        omega
    subst hk0_zero
    rw [htr_eq_base] at htr
    have hd0 : d = 0 := by
      by_contra hne
      have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-6 * d)) htr
      have h0 : (0 : ℤ) ≠ -6 * d := by omega
      have h1 : (1 : ℤ) ≠ -6 * d := by omega
      have hm1 : (-1 : ℤ) ≠ -6 * d := by omega
      have h2 : 1 - 3 * d ≠ -6 * d := by omega
      have h3' : -1 - 3 * d ≠ -6 * d := by omega
      have hsub0 : -6 * d - 0 = -6 * d := by omega
      rw [hsub0, show (1 : LaurentPolynomial ℤ) = T 0 from T_zero.symm] at hc
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply_int, h0, h1, hm1, h2, h3', ↓reduceIte] at hc
      omega
    subst hd0
    rcases hps_cases with rfl | rfl
    · have hnorm : wZpow 0 ++ altWord [true, false] = [(0, true), (1, false)] := rfl
      rw [hnorm] at h5
      exact Relation.EqvGen.trans _ _ _ h5.toEqv (destabilize_two true false)
    · have hnorm : wZpow 0 ++ altWord [false, true] = [(1, false), (0, true)] := rfl
      rw [hnorm] at h5
      have hrot : BraidConj [(1, false), (0, true)] [(0, true), (1, false)] :=
        BraidConj.rotate [(1, false)] [(0, true)]
      exact Relation.EqvGen.trans _ _ _ (h5.trans hrot).toEqv (destabilize_two true false)

end OMA.P_wpc_jones_unknot_R1_H1

open OMA.P_wpc_jones_unknot_R1_H1 in
theorem OMA.solution : OMA.R_wpc_jones_unknot_R1.H1 := by
  intro n h1 h2 w _ _ h1cond hknot hjones
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl
  · exact absurd hjones (jones_one_ne_one_of_writhe_ge_three w (h1cond rfl).2)
  · exact n_eq_two_case w hknot hjones

