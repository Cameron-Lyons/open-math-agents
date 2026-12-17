import OMAStatements.S_mo_512482
import Mathlib.Data.Finset.Powerset

namespace OMA.S_mo_512482


section
variable {P : Type} {le : P → P → Prop}

def Avoid (x : RealName le) (q : P) (m : ℕ) : Prop :=
  ∀ u : Word m, ∃ (n : ℕ) (v : Word n), Extends v u ∧
    ∀ r, le r q → ¬ ∀ j : Fin n, x.bit r j.val (v j)

/-- One fresh bit per candidate suffices to find a disjoint cylinder. -/
theorem avoid_of_list (x : RealName le) (p : P) (m : ℕ)
    (I : Type) [Fintype I] (n : ℕ) (hn : m + Fintype.card I ≤ n)
    (z : I → Word n)
    (cover : ∀ r, le r p → ∀ w : Word n, (∀ j : Fin n, x.bit r j.val (w j)) →
      ∃ a, w = z a) : Avoid x p m := by
  intro u
  let e := Fintype.equivFin I
  let v : Word n := fun j =>
    if h : j.val < m then u ⟨j.val, h⟩ else
    if h' : j.val - m < Fintype.card I then !(z (e.symm ⟨j.val - m, h'⟩) j)
    else false
  refine ⟨n, v, ⟨by omega, ?_⟩, ?_⟩
  · intro i j hij
    simp [v, ← hij, i.isLt]
  · intro r hr h
    obtain ⟨a, ha⟩ := cover r hr v h
    let j : Fin n := ⟨m + (e a).val, by have := (e a).isLt; omega⟩
    have hv : v j = !(z a j) := by
      simp [v, j, (e a).isLt]
    rw [ha] at hv
    cases hbit : z a j <;> simp [hbit] at hv

end

end OMA.S_mo_512482

namespace OMA.S_mo_512482


namespace Laver

def nextTo (u : Stem) (i : ℕ) : Prop := ∀ a ∈ u, a < i

theorem boundStem (u : Stem) : nextTo u (u.sup id + 1) := by
  intro a ha
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)

theorem own (p : First) : Plays p p.stem :=
  ⟨fun _ h => h, fun _ h hh => False.elim (hh h)⟩

theorem rfl₁ (p : First) : LE₁ p p := fun _ h => h

theorem tr₁ {p q r : First} (h : LE₁ p q) (k : LE₁ q r) : LE₁ p r :=
  fun _ ht => k _ (h _ ht)

theorem poset : Forcing LE₁ :=
  ⟨⟨⟨∅, fun _ => ⟨Set.univ, fun b => ⟨b, Set.mem_univ _, le_rfl⟩⟩⟩⟩,
    rfl₁, fun h k => tr₁ h k⟩

theorem cmem {u : Stem} {i m : ℕ} : i ∈ cut u m ↔ i ∈ u ∧ i < m :=
  Finset.mem_filter

theorem nested {u : Stem} {m n : ℕ} (h : m ≤ n) :
    cut (cut u n) m = cut u m := by
  ext i
  simp only [cmem]
  exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, lt_of_lt_of_le a.2 h⟩, a.2⟩⟩

def atStem (p : First) (t : Stem) : First := ⟨t, p.tree⟩

theorem sub {p : First} {t : Stem} (h : Plays p t) :
    LE₁ (atStem p t) p := by
  intro v hv
  change t ⊆ v ∧ ∀ n ∈ v, n ∉ t →
    (∀ a ∈ t, a < n) ∧ n ∈ (p.tree (cut v n)).val at hv
  refine ⟨Finset.Subset.trans h.1 hv.1, ?_⟩
  intro n hn hp
  by_cases ht : n ∈ t
  · have he : cut v n = cut t n := by
      ext i
      simp only [cmem]
      exact ⟨fun hi => ⟨by
        by_contra ha
        exact (lt_asymm hi.2 ((hv.2 i hi.1 ha).1 n ht)), hi.2⟩,
        fun hi => ⟨hv.1 hi.1, hi.2⟩⟩
    rw [he]
    exact h.2 n ht hp
  · exact ⟨fun a ha => (hv.2 n hn ht).1 a (h.1 ha), (hv.2 n hn ht).2⟩

theorem reset {q p : First} (h : LE₁ q p) : LE₁ q (atStem p q.stem) := by
  intro t ht
  refine ⟨ht.1, ?_⟩
  intro n hn hq
  exact ⟨(ht.2 n hn hq).1, ((h t ht).2 n hn
    (fun a => hq ((h _ (own q)).1 a))).2⟩

theorem step {p : First} {i : ℕ} (hi : nextTo p.stem i)
    (hs : i ∈ (p.tree p.stem).val) : Plays p (insert i p.stem) := by
  refine ⟨Finset.subset_insert _ _, ?_⟩
  intro n hn h
  have hn' := (Finset.mem_insert.mp hn).resolve_right h
  subst n
  have he : cut (insert i p.stem) i = p.stem := by
    ext a
    rw [cmem, Finset.mem_insert]
    exact ⟨fun t => t.1.resolve_left t.2.ne, fun t => ⟨Or.inr t, hi a t⟩⟩
  rw [he]
  exact ⟨hi, hs⟩

theorem grow (p : First) (b : ℕ) : ∃ q, LE₁ q p ∧ ∃ i ∈ q.stem, b ≤ i := by
  obtain ⟨i, hi, hbi⟩ := (p.tree p.stem).property (max b (p.stem.sup id + 1))
  have hg : nextTo p.stem i := fun a ha =>
    lt_of_lt_of_le (boundStem p.stem a ha) (le_trans (le_max_right _ _) hbi)
  exact ⟨_, sub (step hg hi), i, Finset.mem_insert_self _ _,
    le_trans (le_max_left _ _) hbi⟩

theorem gaps (f : ℕ → ℕ) (p : First) : ∃ q b, LE₁ q p ∧
    ∀ r, LE₁ r q → Gaps (↑r.stem) f b := by
  let T : Tree := fun s =>
    ⟨{n | n ∈ (p.tree s).val ∧ s.sup f ≤ n}, fun b => by
      obtain ⟨n, h, h'⟩ := (p.tree s).property (max b (s.sup f))
      exact ⟨n, ⟨h, le_trans (le_max_right _ _) h'⟩, le_trans (le_max_left _ _) h'⟩⟩
  refine ⟨⟨p.stem, T⟩, p.stem.sup id + 1, ?_, ?_⟩
  · intro t ht
    exact ⟨ht.1, fun n hn hp => ⟨(ht.2 n hn hp).1, (ht.2 n hn hp).2.1⟩⟩
  · intro r hr i hi hb j hj hij
    have h : j ∉ p.stem := fun hmem =>
      (not_le_of_gt (boundStem p.stem j hmem)) (le_trans hb hij.le)
    exact le_trans (Finset.le_sup (f := f) (cmem.mpr ⟨hi, hij⟩))
      (((hr _ (own r)).2 j hj h).2.2)

end Laver

end OMA.S_mo_512482

namespace OMA.S_mo_512482


namespace Laver

def entry (s v : Stem) (i : ℕ) : Prop := i ∈ v ∧ cut v i = s

theorem entered {s v : Stem} {i : ℕ} (hi : entry s v i) : i ∉ s := by
  rw [← hi.2]
  exact fun h => (cmem.mp h).2.false

theorem firstEntry {p : First} {v : Stem} (h : Plays p v) (ne : v ≠ p.stem) :
    ∃ i, entry p.stem v i := by
  have hs : (v \ p.stem).Nonempty := by
    by_contra h0
    exact ne (Finset.Subset.antisymm (fun i hi => by
      by_contra hn
      exact h0 ⟨i, Finset.mem_sdiff.mpr ⟨hi, hn⟩⟩) h.1)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ id hs
  obtain ⟨hiv, hip⟩ := Finset.mem_sdiff.mp hi
  refine ⟨i, hiv, ?_⟩
  ext a
  rw [cmem]
  constructor
  · intro ha
    by_contra ht
    exact (not_le_of_gt ha.2) (hmin a (Finset.mem_sdiff.mpr ⟨ha.1, ht⟩))
  · exact fun ha => ⟨h.1 ha, (h.2 i hiv hip).1 a ha⟩

theorem stayEntry {s : Stem} {q : First} {i : ℕ} (hi : entry s q.stem i)
    {v : Stem} (h : Plays q v) : entry s v i := by
  refine ⟨h.1 hi.1, ?_⟩
  rw [← hi.2]
  ext a
  rw [cmem, cmem]
  constructor
  · intro ha
    refine ⟨?_, ha.2⟩
    by_contra hc
    exact lt_asymm ha.2 ((h.2 a ha.1 hc).1 i hi.1)
  · exact fun ha => ⟨h.1 ha.1, ha.2⟩

theorem entry_unique {s v : Stem} {i j : ℕ} (hi : entry s v i) (hj : entry s v j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (entered hi (hj.2 ▸ cmem.mpr ⟨hi.1, h⟩ : i ∈ s))
  · exact h
  · exact False.elim (entered hj (hi.2 ▸ cmem.mpr ⟨hj.1, h⟩ : j ∈ s))

noncomputable def branch (s v : Stem) : ℕ := by
  classical
  exact if h : ∃ i, entry s v i then Classical.choose h else 0

theorem branch_eq {s v : Stem} {i : ℕ} (h : entry s v i) : branch s v = i := by
  classical
  have he : ∃ j, entry s v j := ⟨i,h⟩
  unfold branch
  rw [dif_pos he]
  exact entry_unique (Classical.choose_spec he) h

noncomputable def fan (s : Stem) (X : {S : Set ℕ // Unbounded S}) (k : ℕ → First) : First :=
  ⟨s, fun v => if v = s then X else (k (branch s v)).tree v⟩

theorem descend {s : Stem} {X : {S : Set ℕ // Unbounded S}} {k : ℕ → First}
    (hk : ∀ i ∈ X.val, (k i).stem = insert i s)
    {v : Stem} (hv : Plays (fan s X k) v) {i : ℕ} (hi : entry s v i) :
    i ∈ X.val ∧ Plays (k i) v := by
  have hX := (hv.2 i hi.1 (entered hi)).2
  rw [hi.2] at hX
  simp only [fan] at hX
  refine ⟨hX, ?_⟩
  unfold Plays
  rw [hk i hX]
  refine ⟨Finset.insert_subset hi.1 hv.1, ?_⟩
  intro n hn hns
  have hin : i < n := by
    by_contra ht
    rcases lt_or_eq_of_le (le_of_not_gt ht) with h | h
    · have hsub : n ∈ s := by
        rw [← hi.2]
        exact cmem.mpr ⟨hn,h⟩
      exact hns (Finset.mem_insert_of_mem hsub)
    · exact hns (Finset.mem_insert.mpr (Or.inl h))
  obtain ⟨h1,h2⟩ := hv.2 n hn (fun a => hns (Finset.mem_insert_of_mem a))
  have he : entry s (cut v n) i := ⟨cmem.mpr ⟨hi.1, hin⟩, (nested hin.le).trans hi.2⟩
  have hs : cut v n ≠ s := fun h => entered hi (h ▸ he.1 : i ∈ s)
  simp only [fan, if_neg hs, branch_eq he] at h2
  refine ⟨?_,h2⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | h
  · exact hin
  · exact h1 a h

end Laver

end OMA.S_mo_512482

namespace OMA.S_mo_512482


namespace Laver

variable (x : RealName LE₁) (d : ℕ)

/-- A decision without lengthening the stem. -/
def can (p : First) (b : Bool) : Prop :=
  ∃ q, q.stem = p.stem ∧ LE₁ q p ∧ x.bit q d b

def wins (p : First) (b : Bool) : Set ℕ :=
  {i | nextTo p.stem i ∧ i ∈ (p.tree p.stem).val ∧
    can x d (atStem p (insert i p.stem)) b}

theorem combine (p : First) (b : Bool) (h : Unbounded (wins x d p b)) :
    can x d p b := by
  classical
  let X : {S : Set ℕ // Unbounded S} := ⟨wins x d p b, h⟩
  have chooseChild : ∀ i : ℕ, ∃ q : First, i ∈ X.val →
      q.stem = insert i p.stem ∧ LE₁ q p ∧ x.bit q d b := by
    intro i
    by_cases e : i ∈ X.val
    · obtain ⟨a, c, t⟩ := (show i ∈ wins x d p b from e)
      obtain ⟨q,hq,hp,ht⟩ := t
      exact ⟨q, fun _ => ⟨hq, tr₁ hp (sub (step a c)), ht⟩⟩
    · exact ⟨p, fun hi => False.elim (e hi)⟩
  choose k hk using chooseChild
  let r := fan p.stem X k
  have hs : ∀ i ∈ X.val, (k i).stem = insert i p.stem :=
    fun i hi => (hk i hi).1
  refine ⟨r,rfl,?_,x.regular r d b ?_⟩
  · intro v hv
    by_cases he : v = p.stem
    · exact he.symm ▸ own p
    obtain ⟨i,hi⟩ := firstEntry hv he
    obtain ⟨ha,hc⟩ := descend hs hv hi
    exact (hk i ha).2.1 v hc
  · intro q hq a ha
    obtain ⟨t,ht,j,hj,hb⟩ := grow q (p.stem.sup id + 1)
    have htr := tr₁ ht hq
    have he : t.stem ≠ r.stem := by
      intro he
      have hm : j ∈ p.stem := he ▸ hj
      exact not_le_of_gt (boundStem p.stem j hm) hb
    obtain ⟨i,hi⟩ := firstEntry (htr _ (own t)) he
    have ht' : LE₁ t (k i) := fun v hv =>
      (descend hs (htr v hv) (stayEntry hi hv)).2
    have hiX := (descend hs (htr _ (own t)) hi).1
    exact x.unique (x.mono ht ha) (x.mono ht' (hk i hiX).2.2)

def bad (p : First) : Prop := ∀ b, ¬can x d p b

theorem prune (p : First) : ∃ A : {S : Set ℕ // Unbounded S},
    A.val ⊆ (p.tree p.stem).val ∧
    (bad x d p → ∀ i ∈ A.val, bad x d (atStem p (insert i p.stem))) := by
  classical
  by_cases h : bad x d p
  · have he : ∀ b, ∃ m, ∀ i ≥ m, i ∉ wins x d p b := by
      intro b
      have hh : ¬ Unbounded (wins x d p b) := fun he => h b (combine x d p b he)
      unfold Unbounded at hh
      push Not at hh
      obtain ⟨m,hm⟩ := hh
      exact ⟨m, fun i hi ha => (not_lt_of_ge hi) (hm i ha)⟩
    obtain ⟨m,hm⟩ := he false
    obtain ⟨n,hn⟩ := he true
    let l := max (p.stem.sup id + 1) (max m n)
    let S := {i | i ∈ (p.tree p.stem).val ∧ l ≤ i}
    have hu : Unbounded S := by
      intro r
      obtain ⟨i,hi,hr⟩ := (p.tree p.stem).property (max r l)
      exact ⟨i, ⟨hi, le_trans (le_max_right _ _) hr⟩, le_trans (le_max_left _ _) hr⟩
    refine ⟨⟨S,hu⟩,fun _ hi => hi.1, ?_⟩
    intro _ i hi b hb
    obtain ⟨hi', hl⟩ := (show i ∈ S from hi)
    have hh : i ∈ wins x d p b :=
      ⟨fun a ha => lt_of_lt_of_le (boundStem _ a ha) (le_trans (le_max_left _ _) hl),
       hi',hb⟩
    dsimp [l] at hl
    cases b
    · exact hm i (by omega) hh
    · exact hn i (by omega) hh
  · exact ⟨p.tree p.stem, fun _ ht => ht, fun h' => False.elim (h h')⟩

end Laver

end OMA.S_mo_512482

namespace OMA.S_mo_512482


namespace Laver

/-- Propagate an invariant one edge at a time up any finite play. -/
theorem propagate (p : First) (F : Stem → Prop) (base : F p.stem)
    (stepF : ∀ u, F u → ∀ i ∈ (p.tree u).val, F (insert i u))
    (v : Stem) (hv : Plays p v) : F v := by
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    by_cases he : v = p.stem
    · exact he.symm ▸ base
    obtain ⟨i,hi⟩ := firstEntry hv he
    have hn : v.Nonempty := ⟨i,hi.1⟩
    let j := v.max' hn
    have hj : j ∈ v := v.max'_mem hn
    have hn' : j ∉ p.stem := by
      intro h
      exact not_lt_of_ge (v.le_max' i hi.1) ((hv.2 i hi.1 (entered hi)).1 j h)
    obtain ⟨ha,hb⟩ := hv.2 j hj hn'
    have hp : Plays p (cut v j) := by
      refine ⟨fun a h => cmem.mpr ⟨hv.1 h, ha a h⟩, ?_⟩
      intro k hk ht
      obtain ⟨hk,hkj⟩ := cmem.mp hk
      rw [nested hkj.le]
      exact hv.2 k hk ht
    have hss : cut v j ⊂ v :=
      ⟨fun _ h => (cmem.mp h).1, fun h => (cmem.mp (h hj)).2.false⟩
    have hi' : insert j (cut v j) = v := by
      ext a
      rw [Finset.mem_insert, cmem]
      constructor
      · rintro (rfl | h)
        · exact hj
        · exact h.1
      · intro h
        rcases lt_or_eq_of_le (v.le_max' a h) with ha | ha
        · exact Or.inr ⟨h,ha⟩
        · exact Or.inl ha
    exact hi' ▸ stepF _ (ih _ hss hp) j hb

theorem pure_bit (x : RealName LE₁) (p : First) (d : ℕ) : ∃ b, can x d p b := by
  classical
  by_contra h
  have hb : bad x d p := fun b he => h ⟨b,he⟩
  choose T hT hk using fun u : Stem => prune x d (atStem p u)
  let r : First := ⟨p.stem,T⟩
  have hle : LE₁ r p := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    intro n hn hm
    exact ⟨(ht.2 n hn hm).1, hT (cut t n) (ht.2 n hn hm).2⟩
  obtain ⟨q,b,hq,ha⟩ := x.dense r d
  have hbad : bad x d (atStem p q.stem) :=
    propagate r (fun t => bad x d (atStem p t)) hb
      (fun t h => hk t h) q.stem (hq _ (own q))
  exact hbad b ⟨q,rfl,reset (tr₁ hq hle),ha⟩

theorem pure_word (x : RealName LE₁) (n : ℕ) (p : First) :
    ∃ (q : First) (v : Word n), q.stem = p.stem ∧ LE₁ q p ∧
      ∀ i : Fin n, x.bit q i.val (v i) := by
  induction n with
  | zero => exact ⟨p,fun _ => false,rfl,rfl₁ _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q,v,hs,hle,hh⟩ := ih
    obtain ⟨b,r,ht,hr,hb⟩ := pure_bit x q n
    refine ⟨r, (fun i => if h : i.val < n then v ⟨_,h⟩ else b),
      ht.trans hs,tr₁ hr hle, ?_⟩
    intro i
    dsimp only
    split
    · next h => exact x.mono hr (hh ⟨_,h⟩)
    · have h : i.val = n := by omega
      rw [h]
      exact hb

end Laver

end OMA.S_mo_512482

namespace OMA.S_mo_512482


namespace Laver

abbrev Small (l : ℕ) := ↥(Finset.range l).powerset

def small (v : Stem) (l : ℕ) : Small l :=
  ⟨cut v l, Finset.mem_powerset.mpr fun _ hi => Finset.mem_range.mpr (cmem.mp hi).2⟩

def keep (p q : First) (l : ℕ) : Prop :=
  q.stem = p.stem ∧ ∀ u i, i < l → i ∈ (p.tree u).val → i ∈ (q.tree u).val

def graft (p : First) (l : ℕ) (K : Stem → First) : First :=
  ⟨p.stem, fun u =>
    ⟨{i | (i < l ∧ i ∈ (p.tree u).val) ∨
           (l ≤ i ∧ i ∈ ((K (cut u l)).tree u).val)}, fun b => by
        obtain ⟨i,hi,hb⟩ := ((K (cut u l)).tree u).property (max b l)
        exact ⟨i, Or.inr ⟨le_trans (le_max_right _ _) hb, hi⟩, le_trans (le_max_left _ _) hb⟩⟩⟩

theorem graft_play (p : First) (l : ℕ) (hl : nextTo p.stem l)
    (K : Stem → First) (hs : ∀ u, (K u).stem = u)
    {t : Stem} (ht : Plays (graft p l K) t) :
    Plays p (cut t l) ∧ Plays (K (cut t l)) t := by
  constructor
  · refine ⟨fun a ha => cmem.mpr ⟨ht.1 ha, hl a ha⟩, ?_⟩
    intro a ha hp
    obtain ⟨hat, hal⟩ := cmem.mp ha
    obtain ⟨h1,h2⟩ := ht.2 a hat hp
    rw [nested hal.le]
    exact ⟨h1,(h2.resolve_right (fun b => (not_le_of_gt hal) b.1)).2⟩
  · unfold Plays
    rw [hs]
    refine ⟨fun _ hi => (cmem.mp hi).1, ?_⟩
    intro a ha hn
    have hla : l ≤ a := le_of_not_gt (fun hh => hn (cmem.mpr ⟨ha,hh⟩))
    have hm := (ht.2 a ha (fun h => not_lt_of_ge hla (hl a h))).2
    have h := (hm.resolve_left (fun b => (not_lt_of_ge hla) b.1)).2
    rw [nested hla] at h
    exact ⟨fun _ hx => lt_of_lt_of_le (cmem.mp hx).2 hla, h⟩

theorem graft_sub (p : First) (l : ℕ) (hl : nextTo p.stem l)
    (K : Stem → First) (hs : ∀ u, (K u).stem = u)
    (hk : ∀ u, LE₁ (K u) (atStem p u)) : LE₁ (graft p l K) p := by
  intro t ht
  obtain ⟨h,ht'⟩ := graft_play p l hl K hs ht
  exact sub h _ (hk _ _ ht')

theorem graft_tail (p : First) (l : ℕ) (hl : nextTo p.stem l)
    (K : Stem → First) (hs : ∀ u, (K u).stem = u)
    {q : First} (hq : LE₁ q (graft p l K)) {j : ℕ} (hj : j ∈ q.stem) (hb : l ≤ j) :
    LE₁ q (K (cut q.stem l)) := by
  intro t ht
  have he : cut q.stem l = cut t l := by
    ext a
    rw [cmem, cmem]
    refine ⟨fun h => ⟨ht.1 h.1, h.2⟩,fun h => ⟨?_,h.2⟩⟩
    by_contra hn
    exact not_lt_of_ge (le_trans hb ((ht.2 a h.1 hn).1 j hj).le) h.2
  rw [he]
  exact (graft_play p l hl K hs (hq _ ht)).2

theorem avoid_step (x : RealName LE₁) (m : ℕ) (p : First) (l : ℕ)
    (hl : nextTo p.stem l) : ∃ q, LE₁ q p ∧ keep p q l ∧ Avoid x q m := by
  let n := m + Fintype.card (Small l)
  choose K z hs hk hd using fun u : Stem => pure_word x n (atStem p u)
  refine ⟨_,graft_sub p l hl K hs hk,
    ⟨rfl,fun u i hi h => Or.inl ⟨hi,h⟩⟩,
    avoid_of_list x _ m (Small l) n le_rfl (fun a => z a.val) ?_⟩
  intro r hr v hv
  obtain ⟨t,ht,j,hj,hb⟩ := grow r l
  have hle := graft_tail p l hl K hs (tr₁ ht hr) hj hb
  refine ⟨small t.stem l, ?_⟩
  funext i
  exact x.unique (x.mono ht (hv i)) (x.mono hle (hd _ i))

end Laver

end OMA.S_mo_512482

namespace OMA.S_mo_512482


theorem weave {P : Type} (p : P) (a : ℕ) (ok : P → ℕ → Prop)
    (R : ℕ → P → ℕ → P → ℕ → Prop) (hp : ok p a)
    (step : ∀ n p i, ok p i → ∃ q j, i < j ∧ ok q j ∧ R n p i q j) :
    ∃ (w : ℕ → P) (h : ℕ → ℕ), w 0 = p ∧ (∀ n, n ≤ h n) ∧
      (∀ n, h n < h (n+1)) ∧ (∀ n, R n (w n) (h n) (w (n+1)) (h (n+1))) := by
  let S := {z : P × ℕ // ok z.1 z.2}
  have h : ∀ n (z : S), ∃ y : S, z.val.2 < y.val.2 ∧
      R n z.val.1 z.val.2 y.val.1 y.val.2 := by
    intro n z
    obtain ⟨q,j,hj,hk,hm⟩ := step n z.val.1 z.val.2 z.property
    exact ⟨⟨(q,j),hk⟩,hj,hm⟩
  choose f hf using h
  let z : ℕ → S := Nat.rec ⟨(p,a),hp⟩ f
  have hi (n : ℕ) : (z n).val.2 < (z (n+1)).val.2 := (hf n (z n)).1
  refine ⟨fun n => (z n).val.1, fun n => (z n).val.2, rfl, ?_, hi, fun n => (hf n (z n)).2⟩
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (hi n)

end OMA.S_mo_512482

namespace OMA.S_mo_512482


namespace Laver

def marks (q : First) (l k : ℕ) : Prop :=
  ∀ u : Small l, ∃ i ∈ (q.tree u.val).val, l ≤ i ∧ i < k

theorem mark_next (q : First) (l : ℕ) : ∃ k, l < k ∧ marks q l k := by
  choose f hf using fun u : Small l => (q.tree u.val).property l
  let k := Finset.univ.sup f
  refine ⟨max l k + 1, by omega, ?_⟩
  intro u
  have h : f u ≤ k := Finset.le_sup (Finset.mem_univ u)
  exact ⟨_, (hf u).1, (hf u).2, by omega⟩

theorem no_cohen : NoCohen LE₁ := by
  intro x p
  let R := fun m (p : First) l q k => LE₁ q p ∧ keep p q l ∧ marks q l k ∧ Avoid x q m
  have he : ∀ m p l, nextTo p.stem l → ∃ q k, l < k ∧ nextTo q.stem k ∧ R m p l q k := by
    intro m p l hl
    obtain ⟨q,hq,hkeep,hav⟩ := avoid_step x m p l hl
    obtain ⟨k,hk,hm⟩ := mark_next q l
    refine ⟨q,k,hk,?_,hq,hkeep,hm,hav⟩
    rw [hkeep.1]
    exact fun a ha => lt_trans (hl a ha) hk
  obtain ⟨w,h,hw,hb,hi,hs⟩ :=
    weave p _ (fun p : First => nextTo p.stem) R (boundStem p.stem) he
  have stem (n : ℕ) : (w n).stem = p.stem := by
    induction n with
    | zero => rw [hw]
    | succ n ih => exact (hs n).2.1.1.trans ih
  let T (u : Stem) := {i : ℕ | ∀ n, i < n → i ∈ ((w n).tree u).val}
  have hu (u : Stem) : Unbounded (T u) := by
    intro b
    let n := max b (u.sup id + 1)
    have hul : u ∈ (Finset.range (h n)).powerset :=
      Finset.mem_powerset.mpr (fun a ha => Finset.mem_range.mpr
        (lt_of_lt_of_le (boundStem _ a ha) (le_trans (le_max_right _ _) (hb n))))
    obtain ⟨i,h0,h1,h2⟩ := (hs n).2.2.1 ⟨u,hul⟩
    have hni : n ≤ i := le_trans (hb n) h1
    refine ⟨i,?_,le_trans (le_max_left _ _) hni⟩
    have stable (j : ℕ) (hj : n+1 ≤ j) :
        i < h j ∧ i ∈ ((w j).tree u).val := by
      induction j, hj using Nat.le_induction with
      | base => exact ⟨h2,h0⟩
      | succ j _ ih =>
        exact ⟨lt_trans ih.1 (hi j),(hs j).2.1.2 _ _ ih.1 ih.2⟩
    exact fun j hj => (stable j (by omega)).2
  let r : First := ⟨p.stem,fun u => ⟨T u,hu u⟩⟩
  have below (m : ℕ) : LE₁ r (w m) := by
    intro v hv
    let n := max m (v.sup id + 1)
    have hn : Plays (w n) v := by
      unfold Plays
      rw [stem]
      refine ⟨hv.1,?_⟩
      intro i hi hp
      have hi' : i < n := lt_of_lt_of_le (boundStem v i hi) (le_max_right _ _)
      exact ⟨(hv.2 i hi hp).1,(hv.2 i hi hp).2 n hi'⟩
    have chain (j : ℕ) (hj : m ≤ j) : LE₁ (w j) (w m) := by
      induction j,hj using Nat.le_induction with
      | base => exact rfl₁ _
      | succ i _ ih => exact tr₁ (hs i).1 ih
    exact chain n (le_max_left _ _) _ hn
  refine ⟨r,hw ▸ below 0,?_⟩
  intro m u
  obtain ⟨n,v,hv,havoid⟩ := (hs m).2.2.2 u
  exact ⟨n,v,hv,fun t ht => havoid t (tr₁ ht (below _))⟩

end Laver

end OMA.S_mo_512482

namespace OMA.S_mo_512482


namespace Blocks

variable {G : Set ℕ}

theorem rfl₂ (p : Second G) : LE₂ p p := fun _ _ h => h

theorem tr₂ {p q r : Second G} (h : LE₂ p q) (k : LE₂ q r) : LE₂ p r :=
  fun i v ht => h i v (k i v ht)

theorem poset (h : Unbounded G) : Forcing (@LE₂ G) := by
  refine ⟨⟨⟨fun _ => none, ?_⟩⟩, rfl₂, fun a b => tr₂ a b⟩
  intro b
  obtain ⟨i,hi,hb⟩ := h b
  obtain ⟨j,hj,hij⟩ := h (i+1)
  exact ⟨i,hi,hb,j,hj,hij,fun _ _ _ => rfl⟩

def change (p : Second G) (l : ℕ) (v : ℕ → Option Bool) : Second G :=
  ⟨fun i => if i < l then v i else p.bits i, fun b => by
    obtain ⟨i,hi,hb,j,hj,hij,h⟩ := p.room (max b l)
    refine ⟨i,hi,le_trans (le_max_left _ _) hb,j,hj,hij,?_⟩
    intro k hk hkj
    rw [if_neg (show ¬ k < l by omega)]
    exact h k hk hkj⟩

def fill (p : Second G) {l : ℕ} (u : Word l) : Second G :=
  change p l fun i => if h : i < l then some ((p.bits i).getD (u ⟨i,h⟩)) else none

theorem fill_low (p : Second G) {l : ℕ} (u : Word l) {i : ℕ} (h : i < l) :
    (fill p u).bits i = some ((p.bits i).getD (u ⟨i,h⟩)) := by
  simp [fill, change, h]

theorem fill_high (p : Second G) {l : ℕ} (u : Word l) {i : ℕ} (h : l ≤ i) :
    (fill p u).bits i = p.bits i := by
  simp [fill, change, not_lt_of_ge h]

theorem fill_le (p : Second G) {l : ℕ} (u : Word l) : LE₂ (fill p u) p := by
  intro i b hb
  rcases lt_or_ge i l with hi | hi
  · rw [fill_low _ _ hi, hb]
    rfl
  · rw [fill_high _ _ hi, hb]

theorem total (p : Second G) (i : ℕ) : ∃ q, LE₂ q p ∧ ∃ v, q.bits i = some v :=
  ⟨_,fill_le p (fun _ : Fin (i+1) => false),_,fill_low _ _ (Nat.lt_succ_self i)⟩

theorem fill_mono {p q : Second G} {l : ℕ} (hq : LE₂ q p)
    (he : ∀ i < l, q.bits i = p.bits i) (u : Word l) :
    LE₂ (fill q u) (fill p u) := by
  intro i b hb
  rcases lt_or_ge i l with hi | hi
  · rw [fill_low _ _ hi] at hb ⊢
    rw [he i hi,hb]
  · rw [fill_high _ _ hi] at hb ⊢
    exact hq _ _ hb

theorem refills {p q : Second G} {l : ℕ} (u : Word l) (hq : LE₂ q p) :
    ∃ v : Word l, LE₂ (fill q u) (fill p v) := by
  let v : Word l := fun i => (q.bits i.val).getD (u i)
  refine ⟨v,?_⟩
  intro i b hb
  rcases lt_or_ge i l with hi | hi
  · rw [fill_low _ _ hi] at hb ⊢
    cases hp : p.bits i with
    | none =>
      rw [hp] at hb
      exact hb
    | some c =>
      rw [hp] at hb
      rw [hq _ _ hp]
      exact hb
  · rw [fill_high _ _ hi] at hb ⊢
    exact hq _ _ hb

/-- Merge a chosen refinement back into the common tail. -/
theorem undo {p q : Second G} {l : ℕ} {u : Word l} (h : LE₂ q (fill p u)) :
    ∃ r, LE₂ r p ∧ (∀ i < l, r.bits i = p.bits i) ∧ LE₂ (fill r u) q := by
  let r := change q l p.bits
  have hs : ∀ i < l, r.bits i = p.bits i := fun i hi => if_pos hi
  refine ⟨r, ?_, hs, ?_⟩
  · intro i b hb
    rcases lt_or_ge i l with hi | hi
    · exact (hs i hi).trans hb
    · have hr : r.bits i = q.bits i := if_neg (not_lt_of_ge hi)
      rw [hr]
      exact tr₂ h (fill_le _ _) i b hb
  · intro i b hb
    rcases lt_or_ge i l with hi | hi
    · rw [fill_low _ _ hi, hs i hi]
      exact (h i _ (fill_low _ _ hi)).symm.trans hb
    · rw [fill_high _ _ hi]
      exact (if_neg (not_lt_of_ge hi) : r.bits i = q.bits i).trans hb

end Blocks

end OMA.S_mo_512482

namespace OMA.S_mo_512482


namespace Blocks

variable {G : Set ℕ} (x : RealName (@LE₂ G))

def knows (n : ℕ) (p : Second G) : Prop :=
  ∃ v : Word n, ∀ i : Fin n, x.bit p i.val (v i)

theorem decide_word (n : ℕ) (p : Second G) : ∃ r, LE₂ r p ∧ knows x n r := by
  induction n with
  | zero => exact ⟨p,rfl₂ _,fun _ => false,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q,hle,v,hh⟩ := ih
    obtain ⟨r,b,hr,hb⟩ := x.dense q n
    refine ⟨r, tr₂ hr hle, (fun i => if h : i.val < n then v ⟨_,h⟩ else b), ?_⟩
    intro i
    dsimp only
    split
    · next h => exact x.mono hr (hh ⟨_,h⟩)
    · have h : i.val = n := by omega
      rw [h]
      exact hb

theorem knows_mono {p q : Second G} {n : ℕ} (h : LE₂ q p) (hp : knows x n p) :
    knows x n q := by
  obtain ⟨v,hv⟩ := hp
  exact ⟨v,fun i => x.mono h (hv i)⟩

/-- Process each filling of the reserved segment. Past decisions survive
because we only strengthen the common tail. -/
theorem together (p : Second G) (n l : ℕ) (s : Finset (Word l)) :
    ∃ q, LE₂ q p ∧ (∀ i < l, q.bits i = p.bits i) ∧
      ∀ u ∈ s, knows x n (fill q u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p,rfl₂ _,fun _ _ => rfl,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨q,hq,he,hv⟩ := ih
    obtain ⟨t,ht,ha⟩ := decide_word x n (fill q u)
    obtain ⟨r,hr,he',hm⟩ := undo ht
    refine ⟨r,tr₂ hr hq,fun i hi => (he' i hi).trans (he i hi),?_⟩
    intro v h
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact knows_mono x hm ha
    · exact knows_mono x (fill_mono hr he' v) (hv v h')

theorem avoid_step (p : Second G) (m l : ℕ) :
    ∃ q, LE₂ q p ∧ (∀ i < l, q.bits i = p.bits i) ∧ Avoid x q m := by
  let n := m + Fintype.card (Word l)
  obtain ⟨q,hq,he,h⟩ := together x p n l Finset.univ
  choose z hz using fun u : Word l => h u (Finset.mem_univ u)
  refine ⟨q,hq,he,avoid_of_list x q m (Word l) n le_rfl z ?_⟩
  intro r hr v hv
  let w : Word l := fun _ => false
  obtain ⟨u,hu⟩ := refills w hr
  refine ⟨u,?_⟩
  funext i
  exact x.unique (x.mono (fill_le r w) (hv i)) (x.mono hu (hz u i))

end Blocks

end OMA.S_mo_512482

namespace OMA.S_mo_512482


namespace Blocks

theorem no_cohen (G : Set ℕ) : NoCohen (@LE₂ G) := by
  intro x p
  let R := fun m (p : Second G) l q j =>
    LE₂ q p ∧ (∀ i < l, q.bits i = p.bits i) ∧ Avoid x q m ∧
    j ∈ G ∧ ∃ a ∈ G, l ≤ a ∧ a < j ∧ ∀ i, a ≤ i → i < j → q.bits i = none
  have he : ∀ m p l, True → ∃ q j, l < j ∧ True ∧ R m p l q j := by
    intro m p l _
    obtain ⟨q,hq,he,ha⟩ := avoid_step x p m l
    obtain ⟨i,hi,hb,j,hj,hij,hr⟩ := q.room l
    exact ⟨q,j,lt_of_le_of_lt hb hij,trivial,hq,he,ha,hj,i,hi,hb,hij,hr⟩
  obtain ⟨w,h,hw,hb,hi,hs⟩ :=
    weave p 0 (fun _ _ => True) R trivial he
  let t : ℕ → Option Bool := fun i => (w (i+1)).bits i
  have same (m i : ℕ) (hi' : i < h m) : t i = (w m).bits i := by
    have stable (a b : ℕ) (h1 : i < h a) (h2 : a ≤ b) :
        i < h b ∧ (w b).bits i = (w a).bits i := by
      induction b,h2 using Nat.le_induction with
      | base => exact ⟨h1,rfl⟩
      | succ n _ ih =>
        exact ⟨lt_trans ih.1 (hi n), ((hs n).2.1 i ih.1).trans ih.2⟩
    rcases le_total m (i+1) with h | h
    · exact (stable m (i+1) hi' h).2
    · exact (stable (i+1) m (hb _) h).2.symm
  have room : ∀ b, ∃ i ∈ G, b ≤ i ∧ ∃ j ∈ G, i < j ∧
      ∀ k, i ≤ k → k < j → t k = none := by
    intro b
    obtain ⟨hj,a,ha,h1,h2,hfree⟩ := (hs b).2.2.2
    refine ⟨a,ha,le_trans (hb b) h1,h (b+1),hj,h2,?_⟩
    exact fun i hia hij => (same _ i hij).trans (hfree i hia hij)
  let r : Second G := ⟨t,room⟩
  have below (m : ℕ) : LE₂ r (w m) := by
    intro i v hv
    let n := max m (i+1)
    have chain (j : ℕ) (hj : m ≤ j) : LE₂ (w j) (w m) := by
      induction j,hj using Nat.le_induction with
      | base => exact rfl₂ _
      | succ j _ ih => exact tr₂ (hs j).1 ih
    have hin : i < h n := le_trans (le_max_right _ _) (hb n)
    exact (same n i hin).trans (chain n (le_max_left _ _) i v hv)
  refine ⟨r,hw ▸ below 0,?_⟩
  intro m u
  obtain ⟨n,v,hv,havoid⟩ := (hs m).2.2.1 u
  exact ⟨n,v,hv,fun t ht => havoid t (tr₂ ht (below _))⟩

theorem bound (D : Test) (h : Dense D) : ∃ f, Bound D f := by
  choose n v hv using h
  refine ⟨fun m => Finset.univ.sup (n m), ?_⟩
  intro m u
  exact ⟨n m u,Finset.le_sup (Finset.mem_univ _),v m u,hv m u⟩

theorem meets (G : Set ℕ) (D : Test) (f : ℕ → ℕ) (b : ℕ)
    (h : Bound D f) (hg : Gaps G f b) (p : Second G) :
    ∃ q, LE₂ q p ∧ Meets D q := by
  obtain ⟨i,hi,hb,j,hj,hij,hfree⟩ := p.room b
  let u : Word i := fun a => (p.bits a.val).getD false
  obtain ⟨n,hn,v,he,hd⟩ := h i u
  have hnj : n ≤ j := le_trans hn (hg i hi hb j hj hij)
  refine ⟨fill p v, fill_le _ _, n,v,hd,?_⟩
  intro a
  rw [fill_low _ _ a.isLt]
  by_cases ha : a.val < i
  · have hh := he.2 ⟨a.val,ha⟩ a rfl
    rw [hh]
    dsimp only [u]
    cases p.bits a.val <;> rfl
  · rw [hfree _ (le_of_not_gt ha) (lt_of_lt_of_le a.isLt hnj)]
    rfl

end Blocks

end OMA.S_mo_512482

open OMA.S_mo_512482

theorem OMA.solution : type_of% @OMA.S_mo_512482.main := by
  exact ⟨Laver.poset,Laver.no_cohen,Laver.grow,Laver.gaps,
    fun G h => ⟨Blocks.poset h,Blocks.no_cohen G,Blocks.total⟩,
    Blocks.bound,Blocks.meets⟩
