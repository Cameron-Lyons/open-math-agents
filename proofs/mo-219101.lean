import OMAStatements.S_mo_219101

namespace OMA.S_mo_219101

variable {B : Type} [CompleteBooleanAlgebra B] {M : Ranks B}
variable {p q r : B}

theorem splitAt (p q : B) : p = (p ⊓ q) ⊔ (p ⊓ qᶜ) := by
  rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]

theorem apart (h : p ⊓ q = ⊥) : p ≤ qᶜ := by
  calc
    p = (p ⊓ q) ⊔ (p ⊓ qᶜ) := splitAt _ _
    _ ≤ qᶜ := by rw [h,bot_sup_eq]; exact inf_le_right

theorem conflict (hp : p ≤ q) (hn : p ≤ qᶜ) : p = ⊥ :=
  le_bot_iff.mp ((le_inf hp hn).trans inf_compl_eq_bot.le)

theorem project (h : p ⊓ q ≤ r) : p ≤ qᶜ ⊔ r := by
  calc
    p = (p ⊓ q) ⊔ (p ⊓ qᶜ) := splitAt _ _
    _ ≤ qᶜ ⊔ r := sup_le (h.trans le_sup_right) (inf_le_right.trans le_sup_left)

theorem same (p : B) : agree p p = ⊤ := by simp [agree]

theorem transferPos (p q : B) : q ⊓ agree p q ≤ p := by
  rw [agree,inf_sup_left,inf_left_comm q pᶜ,inf_compl_eq_bot,inf_bot_eq,sup_bot_eq]
  exact inf_le_right.trans inf_le_left

theorem transferNeg (p q : B) : qᶜ ⊓ agree p q ≤ pᶜ := by
  have h : agree p q = agree pᶜ qᶜ := by simp [agree,sup_comm]
  rw [h]
  exact transferPos _ _

theorem Decides.smaller (h : Decides M p) (le : q ≤ p) : Decides M q :=
  fun a => (h a).imp le.trans le.trans

theorem Decides.bitValue (h : Decides M p) (d : Description) (i : Ord) :
    p ≤ bit M d i ∨ p ≤ (bit M d i)ᶜ := by
  cases d with
  | catalogue => exact h (M.enumerate i)
  | row q => exact h {q with args := i :: q.args}

theorem fixed {I : Type 1} {x : I → B}
    (h : ∀ i, p ≤ x i ∨ p ≤ (x i)ᶜ) : p ≤ ground x := by
  classical
  let f (i : I) := decide (p ≤ x i)
  apply le_iSup_of_le f
  apply le_iInf
  intro i
  by_cases hi : p ≤ x i
  · simp [signed,f,hi]
  · simpa [signed,f,hi] using (h i).resolve_left hi

/-- A condition need not choose a single definition. For each possible
definition, intersect the condition with its Boolean value of success.
On this intersection every bit of the proposed set is decided. -/
theorem Decides.saves (h : Decides M p) {a : Ord} (x : Set.Iio a → B) :
    p ⊓ defined M x ≤ ground x := by
  rw [defined,inf_iSup_eq]
  apply iSup_le
  intro d
  apply fixed
  intro i
  have ha := iInf_le (fun j => agree (x j) (bit M d j.val)) i
  rcases h.bitValue d i.val with hp | hn
  · exact Or.inl ((inf_le_inf hp ha).trans (transferPos _ _))
  · exact Or.inr ((inf_le_inf hn ha).trans (transferNeg _ _))

theorem Decides.safe (h : Decides M p) : p ≤ preserved M :=
  le_iInf fun _ => le_iInf fun x => project (h.saves x)

theorem catalogueOD (M : Ranks B) (a : Ord) : defined M (partOfBook M a) = ⊤ := by
  apply top_le_iff.mp
  apply le_iSup_of_le Description.catalogue
  apply le_iInf
  intro i
  exact (same _).ge

theorem testOne (M : Ranks B) (a : Ord) : preserved M ≤ ground (partOfBook M a) := by
  apply iInf_le_of_le a
  apply iInf_le_of_le (partOfBook M a)
  rw [catalogueOD,compl_top,bot_sup_eq]

end OMA.S_mo_219101

namespace OMA.S_mo_219101

variable {B : Type} [CompleteBooleanAlgebra B] {M : Ranks B} {p q : B}

theorem inAnswer (M : Ranks B) (a : Question) : answer M a ∈ algebra M :=
  fun _ h => h.1 a

theorem inCompl (hp : p ∈ algebra M) : pᶜ ∈ algebra M :=
  fun _ h => h.2.1 _ (hp _ h)

theorem inSup {T : Set B} (ht : T ⊆ algebra M) : sSup T ∈ algebra M :=
  fun _ h => h.2.2 T (fun _ h' => ht h' _ h)

theorem inJoin {I : Sort*} {f : I → B} (hf : ∀ i, f i ∈ algebra M) :
    iSup f ∈ algebra M := by
  apply inSup
  rintro _ ⟨i,rfl⟩
  exact hf i

theorem inMeet {I : Sort*} {f : I → B} (hf : ∀ i, f i ∈ algebra M) :
    iInf f ∈ algebra M := by
  have h := inCompl (inJoin fun i => inCompl (hf i))
  simpa only [compl_iSup,compl_compl] using h

theorem inBoth (hp : p ∈ algebra M) (hq : q ∈ algebra M) : p ⊓ q ∈ algebra M := by
  have hs : ({pᶜ,qᶜ} : Set B) ⊆ algebra M := by
    rintro _ (rfl | h)
    · exact inCompl hp
    · rw [Set.mem_singleton_iff.mp h]
      exact inCompl hq
  simpa only [sSup_pair,compl_sup,compl_compl] using inCompl (inSup hs)

theorem Point.chooses (h : Point M p) (hq : q ∈ algebra M) : p ≤ q ∨ p ≤ qᶜ := by
  by_cases v : p ⊓ q = ⊥
  · exact Or.inr (apart v)
  · have e := h.2.2 _ (inBoth h.1 hq) inf_le_left v
    exact Or.inl (e.ge.trans inf_le_right)

theorem Point.decides (h : Point M p) : Decides M p :=
  fun a => h.chooses (inAnswer M a)

/-- The values decided by a given condition form a complete
subalgebra. This also applies to conditions outside the algebra. -/
theorem Decides.closure (hp : Decides M p) (hq : q ∈ algebra M) : p ≤ q ∨ p ≤ qᶜ := by
  apply hq {x | p ≤ x ∨ p ≤ xᶜ}
  refine ⟨hp,?_,?_⟩
  · intro b hb
    change p ≤ bᶜ ∨ p ≤ bᶜᶜ
    rw [compl_compl]
    exact Or.symm hb
  · intro T hT
    by_cases h : ∃ t ∈ T, p ≤ t
    · obtain ⟨t,ht,hle⟩ := h
      exact Or.inl (hle.trans (le_sSup ht))
    right
    rw [compl_sSup]
    exact le_iInf fun t => le_iInf fun ht =>
      (show p ≤ t ∨ p ≤ tᶜ from hT ht).resolve_left fun le => h ⟨t,ht,le⟩

theorem Decides.point (h : Decides M p) (hp : p ∈ algebra M) (ne : p ≠ ⊥) :
    Point M p := by
  refine ⟨hp,ne,?_⟩
  intro q hq le hn
  rcases h.closure hq with yes | no
  · exact le_antisymm le yes
  · exact (hn (conflict le_rfl (le.trans no))).elim

def support (M : Ranks B) := sSup {p | Point M p}

theorem supportInside (M : Ranks B) : support M ∈ algebra M := inSup fun _ h => h.1

theorem supportSafe (M : Ranks B) : support M ≤ preserved M :=
  sSup_le fun _ hp => (Point.decides hp).safe

theorem supportAtomic (M : Ranks B) : support M = ⊤ ↔ Atomic M := by
  constructor
  · intro eq p pp ne
    by_contra fail
    have h : p ⊓ support M = ⊥ := by
      rw [support,inf_sSup_eq]
      apply iSup_eq_bot.mpr
      intro t
      apply iSup_eq_bot.mpr
      intro ht
      by_contra hn
      have pt : Point M t := ht
      have e := pt.2.2 _ (inBoth pp pt.1) inf_le_right hn
      exact fail ⟨t,pt,e.ge.trans inf_le_left⟩
    rw [eq,inf_top_eq] at h
    exact ne h
  · intro atomic
    by_contra ne
    have hn : (support M)ᶜ ≠ ⊥ := by simpa using ne
    obtain ⟨q,hq,hle⟩ := atomic _ (inCompl (supportInside M)) hn
    exact hq.2.1 (conflict (le_sSup (show q ∈ {q | Point M q} from hq)) hle)

end OMA.S_mo_219101

namespace OMA.S_mo_219101

variable {B : Type} [CompleteBooleanAlgebra B] {M : Ranks B} {a b : Ord}

def Enough (M : Ranks B) (a : Ord) :=
  ∀ q, ∃ i : Set.Iio a, answer M q = partOfBook M a i

/-- There are only set many distinct Boolean values. Take one
index for each of them and bound all these indices at once. -/
theorem cap (M : Ranks B) : ∃ a, Enough M a := by
  let f (v : Set.range (book M)) := Classical.choose v.property
  obtain ⟨k,hk⟩ := (show BddAbove (Set.range f) from Ordinal.bddAbove_of_small)
  refine ⟨Order.succ k,?_⟩
  intro q
  obtain ⟨j,rfl⟩ := M.full q
  let v : Set.range (book M) := ⟨book M j,Set.mem_range_self _⟩
  have lt : f v < Order.succ k := Order.lt_succ_of_le (hk (Set.mem_range_self v))
  exact ⟨⟨f v,lt⟩,(Classical.choose_spec v.property).symm⟩

theorem Enough.later (h : Enough M a) (le : a ≤ b) : Enough M b := by
  intro q
  obtain ⟨i,hi⟩ := h q
  exact ⟨⟨i.val,i.property.trans_le le⟩,hi⟩

def piece (M : Ranks B) (a : Ord) (f : Set.Iio a → Bool) :=
  ⨅ i, signed (partOfBook M a i) (f i)

theorem pieceInside (M : Ranks B) (a : Ord) (f : Set.Iio a → Bool) :
    piece M a f ∈ algebra M := by
  apply inMeet
  intro i
  have h : partOfBook M a i ∈ algebra M := inAnswer M _
  unfold signed
  split
  · exact h
  · exact inCompl h

theorem Enough.pieceDecides (h : Enough M a) (f : Set.Iio a → Bool) :
    Decides M (piece M a f) := by
  intro q
  obtain ⟨i,hi⟩ := h q
  rw [hi]
  have le : piece M a f ≤ signed (partOfBook M a i) (f i) := iInf_le _ i
  cases he : f i
  · exact Or.inr (by simpa [signed,he] using le)
  · exact Or.inl (by simpa [signed,he] using le)

theorem Enough.groundSupport (h : Enough M a) :
    ground (partOfBook M a) ≤ support M := by
  apply iSup_le
  intro f
  change piece M a f ≤ _
  by_cases ne : piece M a f = ⊥
  · rw [ne]
    exact bot_le
  exact le_sSup (show Point M _ from (h.pieceDecides f).point (pieceInside M a f) ne)

theorem supportDense (h : support M = ⊤) : Dense M := by
  intro p ne
  by_contra bad
  have z : p ⊓ support M = ⊥ := by
    rw [support,inf_sSup_eq]
    apply iSup_eq_bot.mpr
    intro q
    apply iSup_eq_bot.mpr
    intro hq
    by_contra hn
    exact bad ⟨p ⊓ q,hn,inf_le_left,(Point.decides hq).smaller inf_le_right⟩
  rw [h,inf_top_eq] at z
  exact ne z

theorem densePreserves (h : Dense M) : preserved M = ⊤ := by
  by_contra ne
  have hn : (preserved M)ᶜ ≠ ⊥ := by simpa using ne
  obtain ⟨q,hq,le,d⟩ := h _ hn
  exact hq (conflict d.safe le)

end OMA.S_mo_219101

open OMA.S_mo_219101

theorem OMA.solution : type_of% @OMA.S_mo_219101.main := by
  intro B _ M
  obtain ⟨a,ha⟩ := cap M
  have e := le_antisymm ((testOne M a).trans ha.groundSupport) (supportSafe M)
  refine ⟨a,ha,?_,e,?_,?_⟩
  · intro b hb
    exact le_antisymm ((ha.later hb).groundSupport.trans (supportSafe M)) (testOne M b)
  · exact ⟨fun h => supportDense (e.symm.trans h),densePreserves⟩
  · rw [e]
    exact supportAtomic M
