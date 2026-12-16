import OMAStatements.S_mo_440228
import Mathlib.Tactic.Choose

/-!
# An unused Cohen coordinate separates the two logics

First isolate any point by looking at its predecessors. Then prove
inductively that Boolean truth of membership-language formulas commutes
with the flips on names. If an alleged definition agrees with all the
generic bits below a nonzero Boolean value, refine to a condition
unchanged by some flip. That condition now forces both possible answers
to the same membership question. The final supremum includes every
formula and every possible tuple of ordinal parameters.
-/

namespace OMA.S_mo_440228

open Word
variable {I : Type} [LinearOrder I] [WellFoundedLT I]

def conj (p q : Word) : Word := neg (any Bool (fun b => if b then neg p else neg q))

omit [WellFoundedLT I] in
theorem holdsConj (p q : Word) (x : I) :
    Holds (conj p q) x ↔ Holds p x ∧ Holds q x := by
  classical
  simp [conj,Holds,not_or,and_comm]

/-- At least a places are available if all shorter initial segments
occur among our predecessors. -/
theorem atLeast (a : I) : ∃ p : Word, ∀ x : I, Holds p x ↔ a ≤ x := by
  classical
  induction a using (wellFounded_lt (α := I)).induction with
  | h a ih =>
    have ex (b : Set.Iio a) : ∃ p : Word, ∀ x : I, Holds p x ↔ b.val ≤ x :=
      ih b.val (Set.mem_Iio.mp b.property)
    choose f hf using ex
    refine ⟨neg (any (Set.Iio a) (fun b => neg (past (f b)))),?_⟩
    intro x
    simp only [Holds,hf]
    constructor
    · intro h
      by_contra! l
      apply h
      refine ⟨⟨x,l⟩,?_⟩
      rintro ⟨y,hy,hxy⟩
      exact hy.not_ge hxy
    · rintro h ⟨b,hb⟩
      exact hb ⟨b.val,lt_of_lt_of_le (Set.mem_Iio.mp b.property) h,le_rfl⟩

theorem point (a : I) : ∃ p : Word, ∀ x : I, Holds p x ↔ x = a := by
  obtain ⟨p,hp⟩ := atLeast a
  refine ⟨conj p (neg (past p)),?_⟩
  intro x
  rw [holdsConj,hp,Holds,Holds]
  constructor
  · rintro ⟨h,hn⟩
    exact le_antisymm (le_of_not_gt (fun hx => hn ⟨a,hx,(hp a).mpr le_rfl⟩)) h
  · rintro rfl
    refine ⟨le_rfl,?_⟩
    rintro ⟨y,hy,he⟩
    exact hy.not_ge ((hp y).mp he)

theorem allSubsets (S : Set I) : ∃ p : Word, ∀ x : I, Holds p x ↔ x ∈ S := by
  choose f hf using point (I := I)
  refine ⟨any S (fun a => f a.val),?_⟩
  intro x
  rw [Holds]
  constructor
  · rintro ⟨a,ha⟩
    exact ((hf a.val x).mp ha).symm ▸ a.property
  · intro hx
    exact ⟨⟨x,hx⟩,(hf x x).mpr rfl⟩

end OMA.S_mo_440228

namespace OMA.S_mo_440228

variable {I N B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

/-- Truth in the language of set theory commutes with permutations of names. -/
theorem transported (M : Universe I N B) (k i : I) (q : Code) (e : ℕ → N) :
    M.flip k i (truth M q e) = truth M q (M.act k i ∘ e) := by
  induction q generalizing e with
  | mem a b => exact M.onMem k i _ _
  | eq a b => exact M.onEq k i _ _
  | neg q ih => rw [truth,truth,map_compl',ih]
  | both q r ih jh => rw [truth,truth,OrderIso.map_inf,ih,jh]
  | some n q ih =>
    rw [truth,truth,OrderIso.map_iSup]
    refine Eq.trans (iSup_congr (fun x => (ih (Function.update e n x)).trans ?_))
      ((M.act k i).iSup_comp
        (g := fun x => truth M q (Function.update (M.act k i ∘ e) n x)))
    rw [Function.comp_update]

theorem invariant (M : Universe I N B) {p k} (hp : M.support p < k)
    (i j : I) (q : Code) (o : ℕ → I) :
    M.flip k j (truth M q (env M p k i o)) = truth M q (env M p k i o) := by
  rw [transported]
  apply congrArg (truth M q)
  funext n
  match n with
  | 0 => exact M.fixed _ _ _ hp
  | 1 => exact M.onOrd _ _ _
  | 2 => exact M.onOrd _ _ _
  | _+3 => exact M.onOrd _ _ _

theorem disjoint (x y : B) : agree x y ⊓ agree x yᶜ = ⊥ := by
  unfold agree
  have cross (a b c d : B) : a ⊓ b ⊓ (c ⊓ d) = a ⊓ c ⊓ (b ⊓ d) := by
    rw [inf_assoc,inf_left_comm b c,inf_assoc]
  rw [compl_compl,inf_sup_left,inf_sup_right,inf_sup_right,
    cross x y x _,cross _ _ x _,cross x y _ _,cross (xᶜ) (yᶜ) (xᶜ) y]
  simp

theorem agreeFlip (s : B ≃o B) (x y : B) :
    s (agree x y) = agree (s x) (s y) := by
  unfold agree
  rw [s.map_sup,s.map_inf,s.map_inf,map_compl',map_compl']

/-- An invariant vector cannot coincide with the generic sequence
on any positive Boolean value. -/
theorem excluded (M : Universe I N B) {k} (hk : k ∈ M.coords)
    (f : I → B) (hf : ∀ i j, M.flip k j (f i) = f i) : captures M k f = ⊥ := by
  by_contra bad
  obtain ⟨b,hb,hc,i,hi,hfix⟩ := M.fresh _ hk _ bad
  have one : b ≤ agree (f i) (M.bit k i) := hc.trans (iInf_le _ (⟨i,hi⟩ : Set.Iio k))
  have two := (M.flip k i).monotone one
  rw [hfix,agreeFlip,hf,M.toggle _ hk _ hi] at two
  have empty := le_inf one two
  rw [disjoint] at empty
  exact hb (le_antisymm empty bot_le)

theorem noDefinition (M : Universe I N B) {p k} (hp : M.support p < k)
    (hk : k ∈ M.coords) : definable M p k = ⊥ := by
  apply iSup_eq_bot.mpr
  intro q
  apply iSup_eq_bot.mpr
  intro o
  exact excluded M hk _ (fun i j => invariant M hp i j q o)

end OMA.S_mo_440228

open OMA.S_mo_440228

theorem OMA.solution : type_of% @OMA.S_mo_440228.main := by
  refine ⟨fun _ _ _ => allSubsets,?_⟩
  intro I N B _ _ M p
  obtain ⟨k,hk,hp⟩ := M.above (M.support p)
  have h := noDefinition M hp hk
  refine ⟨k,hk,hp,h,?_⟩
  intro E L
  apply iSup_eq_bot.mpr
  intro e
  obtain ⟨q,o,ho⟩ := L.code e k
  rw [funext ho]
  exact (iSup_eq_bot.mp (iSup_eq_bot.mp h q)) o
