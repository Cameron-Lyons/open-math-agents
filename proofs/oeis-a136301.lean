import OMAStatements.S_oeis_a136301

-- Problem: A136301: Frequency of occurrence for each possible "probability of derangement" for a Secret Santa drawing in which each person draws a nam
-- Upstream: formal-conjectures statements/oeis-a136301.lean:0 (declaration OMA.S_oeis_a136301.main)
-- Credit: @Cameron-Lyons (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_oeis_a136301

open OMA.S_oeis_a136301

def nextIn {α : Type*} [DecidableEq α] (d : α) : List α → α → α
  | [], u => u
  | [x], u => if u = x then d else u
  | x :: y :: rest, u => if u = x then y else nextIn d (y :: rest) u

lemma nextIn_of_notMem {α : Type*} [DecidableEq α] (d : α) :
    ∀ (l : List α) {u : α}, u ∉ l → nextIn d l u = u
  | [], _, _ => rfl
  | [x], u, hu => by
    have hne : u ≠ x := fun h => hu (List.mem_singleton.mpr h)
    simp only [nextIn, hne, ↓reduceIte]
  | x :: y :: rest, u, hu => by
    have hux : u ≠ x := fun h => hu (h ▸ List.mem_cons_self)
    have hur : u ∉ y :: rest := fun h => hu (List.mem_cons_of_mem x h)
    simp only [nextIn, hux, ↓reduceIte]
    exact nextIn_of_notMem d (y :: rest) hur

lemma nextIn_mem_or_eq {α : Type*} [DecidableEq α] (d : α) :
    ∀ (l : List α) {u : α}, u ∈ l → nextIn d l u = d ∨ nextIn d l u ∈ l
  | [], _, hu => nomatch hu
  | [x], u, hu => by
    have hux : u = x := List.mem_singleton.mp hu
    subst hux; exact Or.inl (by simp only [nextIn, ↓reduceIte])
  | x :: y :: rest, u, hu => by
    by_cases hux : u = x
    · subst hux
      exact Or.inr (by simp only [nextIn, ↓reduceIte]; exact List.mem_cons_of_mem u List.mem_cons_self)
    · have hmem : u ∈ y :: rest := (List.mem_cons.mp hu).resolve_left hux
      simp only [nextIn, hux, ↓reduceIte]
      rcases nextIn_mem_or_eq d (y :: rest) hmem with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem x h2)

lemma nextIn_change_end {α : Type*} [DecidableEq α] (a b : α) :
    ∀ (L : List α) {v : α}, v ∈ L → b ∉ L → nextIn b L v = b → nextIn a L v = a
  | [], _, hv, _, _ => nomatch hv
  | [z], v, hv, _, _ => by
    have hvz : v = z := List.mem_singleton.mp hv
    subst hvz; simp only [nextIn, ↓reduceIte]
  | z :: w :: tl, v, hv, hbz, heq => by
    have hwb : w ≠ b := fun h => hbz (List.mem_cons_of_mem z (h ▸ List.mem_cons_self))
    have hbwtl : b ∉ w :: tl := fun h => hbz (List.mem_cons_of_mem z h)
    simp only [nextIn] at heq ⊢
    by_cases hvz : v = z
    · simp only [hvz, ↓reduceIte] at heq
      exact absurd heq hwb
    · simp only [hvz, ↓reduceIte] at heq ⊢
      exact nextIn_change_end a b (w :: tl) ((List.mem_cons.mp hv).resolve_left hvz) hbwtl heq

lemma nextIn_keep_mid {α : Type*} [DecidableEq α] (a b : α) :
    ∀ (L : List α) {v : α}, v ∈ L → nextIn b L v ≠ b → nextIn a L v = nextIn b L v
  | [], _, hv, _ => nomatch hv
  | [z], v, hv, hne => by
    have hvz : v = z := List.mem_singleton.mp hv
    subst hvz; simp only [nextIn, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  | z :: w :: tl, v, hv, hne => by
    simp only [nextIn] at hne ⊢
    by_cases hvz : v = z
    · simp only [hvz, ↓reduceIte]
    · simp only [hvz, ↓reduceIte] at hne ⊢
      exact nextIn_keep_mid a b (w :: tl) ((List.mem_cons.mp hv).resolve_left hvz) hne

lemma swap_nextIn {α : Type*} [DecidableEq α] (a b : α) :
    ∀ (r : List α) (_ : (a :: b :: r).Nodup) (u : α),
      Equiv.swap a b (nextIn b (b :: r) u) = nextIn a (a :: b :: r) u
  | [], hn, u => by
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hn).1 (h ▸ List.mem_singleton.mpr rfl)
    by_cases hua : u = a
    · subst hua; simp only [nextIn, hab, ↓reduceIte, Equiv.swap_apply_left]
    · by_cases hub : u = b
      · subst hub; simp only [nextIn, ↓reduceIte, Ne.symm hab, Equiv.swap_apply_right]
      · simp only [nextIn, hua, hub, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hua hub]
  | c :: rest, hn, u => by
    have hna : a ∉ b :: c :: rest := (List.nodup_cons.mp hn).1
    have hnb : b ∉ c :: rest := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    by_cases hua : u = a
    · subst hua
      rw [nextIn_of_notMem b (b :: c :: rest) hna, Equiv.swap_apply_left]
      simp only [nextIn, ↓reduceIte]
    · by_cases hub : u = b
      · subst hub
        have hcb : c ≠ u := fun h => hnb (h ▸ List.mem_cons_self)
        have hca : c ≠ a := fun h => hna (List.mem_cons_of_mem u (h ▸ List.mem_cons_self))
        simp only [nextIn, hua, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hca hcb]
      · simp only [nextIn, hua, hub, ↓reduceIte]
        by_cases hur : u ∈ c :: rest
        · rcases nextIn_mem_or_eq b (c :: rest) hur with heq | hmem
          · rw [heq, Equiv.swap_apply_right]
            exact (nextIn_change_end a b (c :: rest) hur hnb heq).symm
          · have hnea : nextIn b (c :: rest) u ≠ a := fun h =>
              hna (List.mem_cons_of_mem b (h ▸ hmem))
            have hneb : nextIn b (c :: rest) u ≠ b := fun h => hnb (h ▸ hmem)
            rw [Equiv.swap_apply_of_ne_of_ne hnea hneb]
            exact (nextIn_keep_mid a b (c :: rest) hur hneb).symm
        · rw [nextIn_of_notMem b (c :: rest) hur, nextIn_of_notMem a (c :: rest) hur,
            Equiv.swap_apply_of_ne_of_ne hua hub]

lemma formPerm_eq_nextIn {α : Type*} [DecidableEq α] :
    ∀ {a : α} {l : List α}, (a :: l).Nodup → ∀ u : α, (a :: l).formPerm u = nextIn a (a :: l) u
  | a, [], _, u => by
    simp only [List.formPerm_singleton, Equiv.Perm.coe_one, id_eq, nextIn]
    by_cases h : u = a
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte]
  | a, b :: r, hn, u => by
    rw [List.formPerm_cons_cons, Equiv.Perm.mul_apply,
      formPerm_eq_nextIn (List.nodup_cons.mp hn).2 u, swap_nextIn a b r hn u]

lemma nextIn_head {α : Type*} [DecidableEq α] (d a : α) (l : List α) :
    nextIn d (a :: l) a = l.headD d := by
  cases l with
  | nil => simp only [nextIn, ↓reduceIte, List.headD_nil]
  | cons b r => simp only [nextIn, ↓reduceIte, List.headD_cons]

lemma nextIn_tail {α : Type*} [DecidableEq α] (d a b : α) (r : List α) {u : α} (hne : u ≠ a) :
    nextIn d (a :: b :: r) u = nextIn d (b :: r) u := by
  simp only [nextIn, hne, ↓reduceIte]

lemma nextIn_getLast {α : Type*} [DecidableEq α] (d : α) :
    ∀ (L : List α) (_ : L.Nodup) (hne : L ≠ []), nextIn d L (L.getLast hne) = d
  | [], _, hne => absurd rfl hne
  | [_], _, _ => by simp only [List.getLast_singleton, nextIn, ↓reduceIte]
  | x :: y :: r, hnd, _ => by
    have hx : x ∉ y :: r := (List.nodup_cons.mp hnd).1
    have hlast_mem : (y :: r).getLast (List.cons_ne_nil y r) ∈ y :: r :=
      List.getLast_mem (List.cons_ne_nil y r)
    have hne_x : (y :: r).getLast (List.cons_ne_nil y r) ≠ x := fun h => hx (h ▸ hlast_mem)
    rw [List.getLast_cons (List.cons_ne_nil y r), nextIn_tail d x y r hne_x]
    exact nextIn_getLast d (y :: r) (List.nodup_cons.mp hnd).2 (List.cons_ne_nil y r)

lemma nextIn_snoc {α : Type*} [DecidableEq α] (d last : α) :
    ∀ (init : List α) {y : α}, y ∈ init → nextIn d (init ++ [last]) y = nextIn last init y
  | [], _, hy => nomatch hy
  | [x], y, hy => by
    have hyx : y = x := List.mem_singleton.mp hy
    subst hyx; simp only [List.singleton_append, nextIn, ↓reduceIte]
  | x :: z :: r, y, hy => by
    by_cases hyx : y = x
    · subst hyx; simp only [List.cons_append, nextIn, ↓reduceIte]
    · simp only [List.cons_append, nextIn, hyx, ↓reduceIte]
      exact nextIn_snoc d last (z :: r) ((List.mem_cons.mp hy).resolve_left hyx)

lemma exists_prev_in_chain {α : Type*} [DecidableEq α] (d a : α) :
    ∀ (L : List α), (a :: L).Nodup → ∀ {y : α}, y ∈ L → ∃ v ∈ a :: L, nextIn d (a :: L) v = y
  | [], _, _, hy => nomatch hy
  | [b], _, y, hy => by
    have hyb : y = b := List.mem_singleton.mp hy
    subst hyb
    exact ⟨a, List.mem_cons_self, by simp only [nextIn, ↓reduceIte]⟩
  | b :: c :: r, hnd, y, hy => by
    have hna : a ∉ b :: c :: r := (List.nodup_cons.mp hnd).1
    by_cases hyb : y = b
    · subst hyb
      exact ⟨a, List.mem_cons_self, by simp only [nextIn, ↓reduceIte]⟩
    · have hycr : y ∈ c :: r := (List.mem_cons.mp hy).resolve_left hyb
      obtain ⟨v, hvmem, hvnext⟩ := exists_prev_in_chain d b (c :: r) (List.nodup_cons.mp hnd).2 hycr
      have hva : v ≠ a := fun h => hna (h ▸ hvmem)
      exact ⟨v, List.mem_cons_of_mem a hvmem, by rw [nextIn_tail d a b (c :: r) hva, hvnext]⟩

lemma lt_nextIn {M : ℕ} (d : Fin M) :
    ∀ (l : List (Fin M)), l.Pairwise (· < ·) → (∀ x ∈ l, x < d) → ∀ {u : Fin M}, u ∈ l → u < nextIn d l u
  | [], _, _, _, hu => nomatch hu
  | [x], _, hd, u, hu => by
    have hux : u = x := List.mem_singleton.mp hu
    subst hux; simp only [nextIn, ↓reduceIte]
    exact hd u (List.mem_singleton.mpr rfl)
  | x :: y :: r, hpw, hd, u, hu => by
    rcases List.pairwise_cons.mp hpw with ⟨hxy, hpwr⟩
    by_cases hux : u = x
    · subst hux; simp only [nextIn, ↓reduceIte]
      exact hxy y List.mem_cons_self
    · simp only [nextIn, hux, ↓reduceIte]
      exact lt_nextIn d (y :: r) hpwr (fun z hz => hd z (List.mem_cons_of_mem x hz))
        ((List.mem_cons.mp hu).resolve_left hux)

def sortedList {M : ℕ} (Z : Finset (Fin M)) : List (Fin M) :=
  Z.sort (· ≤ ·)

lemma pairwise_lt_of_nodup_le {M : ℕ} :
    ∀ (l : List (Fin M)), l.Nodup → l.Pairwise (· ≤ ·) → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hnd, hpw => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
    rcases List.pairwise_cons.mp hpw with ⟨hle, hpw'⟩
    refine List.pairwise_cons.mpr ⟨fun y hy => lt_of_le_of_ne (hle y hy) ?_,
      pairwise_lt_of_nodup_le xs hnd' hpw'⟩
    intro heq; exact hx (heq ▸ hy)

lemma sortedList_pairwise_lt {M : ℕ} (Z : Finset (Fin M)) :
    (sortedList Z).Pairwise (· < ·) :=
  pairwise_lt_of_nodup_le _ (Finset.sort_nodup Z (· ≤ ·)) (Finset.pairwise_sort Z (· ≤ ·))

lemma nodup_of_pairwise_lt {M : ℕ} :
    ∀ {l : List (Fin M)}, l.Pairwise (· < ·) → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hlt, hpw'⟩
    exact List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (hlt x hx), nodup_of_pairwise_lt hpw'⟩

lemma eq_sortedList_of_pairwise_lt {M : ℕ} {L : List (Fin M)} (hpw : L.Pairwise (· < ·)) :
    sortedList L.toFinset = L := by
  have hnd : L.Nodup := nodup_of_pairwise_lt hpw
  have hle : L.Pairwise (· ≤ ·) := hpw.imp le_of_lt
  have hperm : (sortedList L.toFinset).Perm L := by
    unfold sortedList
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd]
    intro x
    simp only [Finset.mem_sort, List.mem_toFinset]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) hle hperm

def Valid (K M : ℕ) (B : Finset (Fin M)) (N : ℕ) (p : Equiv.Perm (Fin M)) : Prop :=
  (∀ x : Fin M, x ∉ B ∧ ¬ (K ≤ x.val ∧ x.val < K + N) → p x = x) ∧
  (∀ x ∈ B, x < p x) ∧
  (∀ x : Fin M, K ≤ x.val ∧ x.val < K + N → p x < x)

noncomputable def validSet (K M : ℕ) (B : Finset (Fin M)) (N : ℕ) : Finset (Equiv.Perm (Fin M)) := by
  classical
  exact Finset.univ.filter (Valid K M B N)

lemma valid_mem_or_girl {K M : ℕ} {B : Finset (Fin M)} {N : ℕ} {p : Equiv.Perm (Fin M)}
    (hp : Valid K M B N p) {x : Fin M} (hne : p x ≠ x) :
    x ∈ B ∨ (K ≤ x.val ∧ x.val < K + N) := by
  by_cases h1 : x ∈ B
  · exact Or.inl h1
  · by_cases h2 : K ≤ x.val ∧ x.val < K + N
    · exact Or.inr h2
    · exact absurd (hp.1 x ⟨h1, h2⟩) hne

lemma valid_apply_mem {K M : ℕ} {B : Finset (Fin M)} {N : ℕ} {p : Equiv.Perm (Fin M)}
    (hp : Valid K M B N p) {x : Fin M} (hx : x ∈ B ∨ (K ≤ x.val ∧ x.val < K + N)) :
    p x ∈ B ∨ (K ≤ (p x).val ∧ (p x).val < K + N) := by
  have hne : p x ≠ x := by
    rcases hx with hb | hg
    · exact ne_of_gt (hp.2.1 x hb)
    · exact ne_of_lt (hp.2.2 x hg)
  exact valid_mem_or_girl hp (fun h => hne (p.injective h))

lemma card_validSet_zero (K M : ℕ) (B : Finset (Fin M)) (_ : ∀ x ∈ B, x.val < K) :
    (validSet K M B 0).card = A 0 B.card := by
  classical
  unfold validSet
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, A, ↓reduceIte]
    have h1 : Finset.univ.filter (Valid K M ∅ 0) = ({1} : Finset (Equiv.Perm (Fin M))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        ext x
        have hx : x ∉ (∅ : Finset (Fin M)) ∧ ¬ (K ≤ x.val ∧ x.val < K + 0) :=
          ⟨by simp, by omega⟩
        simp [hp.1 x hx]
      · rintro rfl
        exact ⟨fun _ _ => rfl, fun _ hx => by simp at hx, fun _ hx => by omega⟩
    rw [h1, Finset.card_singleton]
  · have hcard : B.card ≠ 0 := Finset.card_ne_zero.mpr hne
    simp only [A, hcard, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    let m := B.max' hne
    have hmB : m ∈ B := Finset.max'_mem B hne
    have hlt : m < p m := hp.2.1 m hmB
    rcases valid_apply_mem hp (Or.inl hmB) with hpmB | hg
    · exact not_le_of_gt hlt (Finset.le_max' B (p m) hpmB)
    · omega

def orbitBelow {M : ℕ} (p : Equiv.Perm (Fin M)) (bound : Fin M) : ℕ → Fin M → List (Fin M)
  | 0, _ => []
  | fuel + 1, cur => if cur < bound then cur :: orbitBelow p bound fuel (p cur) else []

def stopAt {M : ℕ} (p : Equiv.Perm (Fin M)) (bound : Fin M) : ℕ → Fin M → Fin M
  | 0, cur => cur
  | fuel + 1, cur => if cur < bound then stopAt p bound fuel (p cur) else cur

lemma orbitBelow_of_chain {M : ℕ} (p : Equiv.Perm (Fin M)) (bound w : Fin M) (hbw : bound ≤ w) :
    ∀ (zs : List (Fin M)) (fuel : ℕ),
      zs.Pairwise (· < ·) →
      (∀ z ∈ zs, z < bound) →
      (∀ z ∈ zs, p z = nextIn w zs z) →
      zs.length < fuel →
      orbitBelow p bound fuel (zs.headD w) = zs ∧ stopAt p bound fuel (zs.headD w) = w
  | [], fuel, _, _, _, hlen => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hnl : ¬ (w < bound) := not_lt_of_ge hbw
      simp only [List.headD_nil, orbitBelow, stopAt, hnl, ↓reduceIte, and_self]
  | z :: rest, fuel, hpw, hlt, hpz, hlen => by
    cases fuel with
    | zero => omega
    | succ f =>
      rcases List.pairwise_cons.mp hpw with ⟨hzrest, hpwr⟩
      have hzb : z < bound := hlt z List.mem_cons_self
      have hpz0 : p z = rest.headD w := by
        rw [hpz z List.mem_cons_self, nextIn_head]
      have hprest : ∀ y ∈ rest, p y = nextIn w rest y := by
        intro y hy
        have hyz : y ≠ z := ne_of_gt (hzrest y hy)
        rw [hpz y (List.mem_cons_of_mem z hy)]
        cases rest with
        | nil => nomatch hy
        | cons u tl => exact nextIn_tail w z u tl hyz
      have hlen' : rest.length < f := by simp only [List.length_cons] at hlen; omega
      obtain ⟨ih1, ih2⟩ := orbitBelow_of_chain p bound w hbw rest f hpwr
        (fun y hy => hlt y (List.mem_cons_of_mem z hy)) hprest hlen'
      simp only [List.headD_cons, orbitBelow, stopAt, hzb, ↓reduceIte, hpz0, ih1, ih2, and_self]

lemma orbitBelow_spec {K M N : ℕ} {B : Finset (Fin M)} {p : Equiv.Perm (Fin M)}
    (hp : Valid K M B (N + 1) p) (hB : ∀ x ∈ B, x.val < K) {bound : Fin M} (hbound : bound.val < K) :
    ∀ (fuel : ℕ) (cur : Fin M),
      (cur ∈ B ∨ (K ≤ cur.val ∧ cur.val < K + (N + 1))) →
      M - cur.val ≤ fuel →
      let L := orbitBelow p bound fuel cur
      let w := stopAt p bound fuel cur
      (∀ y ∈ L, cur ≤ y ∧ y ∈ B ∧ y < bound) ∧
      L.Pairwise (· < ·) ∧
      (bound ≤ w ∧ (w ∈ B ∨ (K ≤ w.val ∧ w.val < K + (N + 1)))) ∧
      L.headD w = cur ∧
      (∀ y ∈ L, p y = nextIn w L y)
  | 0, cur, _, hfuel => by have := cur.isLt; omega
  | f + 1, cur, hcur, hfuel => by
    by_cases hlt : cur < bound
    · have hcurK : cur.val < K := lt_trans (Fin.lt_def.mp hlt) hbound
      have hcurB : cur ∈ B := hcur.resolve_right (fun h => by omega)
      have hstep : cur < p cur := hp.2.1 cur hcurB
      have hcur' := valid_apply_mem hp (Or.inl hcurB)
      have hf' : M - (p cur).val ≤ f := by
        have := (p cur).isLt
        have : cur.val < (p cur).val := Fin.lt_def.mp hstep
        omega
      obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := orbitBelow_spec hp hB hbound f (p cur) hcur' hf'
      dsimp only [orbitBelow, stopAt]
      rw [if_pos hlt, if_pos hlt]
      refine ⟨?_, ?_, ih3, rfl, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨le_rfl, hcurB, hlt⟩
        · obtain ⟨hle, hyB, hyb⟩ := ih1 y hy'
          exact ⟨le_of_lt (lt_of_lt_of_le hstep hle), hyB, hyb⟩
      · exact List.pairwise_cons.mpr ⟨fun y hy => lt_of_lt_of_le hstep (ih1 y hy).1, ih2⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rw [nextIn_head, ih4]
        · have hyne : y ≠ cur := ne_of_gt (lt_of_lt_of_le hstep (ih1 y hy').1)
          cases hL' : orbitBelow p bound f (p cur) with
          | nil => rw [hL'] at hy'; nomatch hy'
          | cons u tl =>
            rw [nextIn_tail _ cur u tl hyne, ← hL']
            exact ih5 y hy'
    · have hbw : bound ≤ cur := le_of_not_gt hlt
      dsimp only [orbitBelow, stopAt]
      rw [if_neg hlt, if_neg hlt]
      refine ⟨?_, List.Pairwise.nil, ⟨hbw, hcur⟩, rfl, ?_⟩
      · intro _ h; nomatch h
      · intro _ h; nomatch h

def choices {M : ℕ} (B : Finset (Fin M)) (g : Fin M) (j : ℕ) : Finset (Finset (Fin M)) :=
  if 0 < j then (insert g B).powersetCard (j + 1) else B.powersetCard 1

def eraseMax {M : ℕ} (T : Finset (Fin M)) : Finset (Fin M) :=
  if h : T.Nonempty then T.erase (T.max' h) else ∅

def cycList {M : ℕ} (g : Fin M) (T : Finset (Fin M)) : List (Fin M) :=
  if h : T.Nonempty then
    let x_top := T.max' h
    let zs := sortedList (T.erase x_top)
    if x_top = g then g :: zs else x_top :: g :: zs
  else []

def buildPerm {M : ℕ} (g : Fin M) (T : Finset (Fin M)) (q : Equiv.Perm (Fin M)) : Equiv.Perm (Fin M) :=
  q * (cycList g T).formPerm

noncomputable def bwd {M : ℕ} (g : Fin M) (p : Equiv.Perm (Fin M)) :
    ℕ × Finset (Fin M) × Equiv.Perm (Fin M) := by
  classical
  let x_star := p.symm g
  let L := orbitBelow p x_star M (p g)
  let w := stopAt p x_star M (p g)
  let T := if w = x_star then insert g (insert x_star L.toFinset) else insert x_star L.toFinset
  exact ((eraseMax T).card, T, p * ((cycList g T).formPerm)⁻¹)

noncomputable def domSet (K M : ℕ) (B : Finset (Fin M)) (N : ℕ) (g : Fin M) :
    Finset (ℕ × Finset (Fin M) × Equiv.Perm (Fin M)) := by
  classical
  exact (Finset.range (B.card + 1)).biUnion fun j =>
    (choices B g j).biUnion fun T =>
      (validSet K M (B \ eraseMax T) N).image fun q => (j, T, q)

lemma choices_props {M : ℕ} {B : Finset (Fin M)} {g : Fin M} (hBg : ∀ x ∈ B, x < g)
    {j : ℕ} {T : Finset (Fin M)} (hT : T ∈ choices B g j) :
    T.card = j + 1 ∧ T.Nonempty ∧ T ⊆ insert g B ∧ eraseMax T ⊆ B ∧ (eraseMax T).card = j := by
  have hsub_card : T ⊆ insert g B ∧ T.card = j + 1 := by
    unfold choices at hT
    split_ifs at hT with hj
    · exact Finset.mem_powersetCard.mp hT
    · have hj0 : j = 0 := by omega
      subst hj0
      obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hT
      exact ⟨hs.trans (Finset.subset_insert g B), hc⟩
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have heB : eraseMax T ⊆ B := by
    simp only [eraseMax, hne, ↓reduceDIte]
    intro z hz
    obtain ⟨hzne, hzT⟩ := Finset.mem_erase.mp hz
    rcases Finset.mem_insert.mp (hsub_card.1 hzT) with rfl | hzB
    · exfalso
      have hmax_le : T.max' hne ≤ z := by
        refine Finset.max'_le T hne z (fun y hy => ?_)
        rcases Finset.mem_insert.mp (hsub_card.1 hy) with rfl | hyB
        · exact le_rfl
        · exact le_of_lt (hBg y hyB)
      exact hzne (le_antisymm (Finset.le_max' T z hzT) hmax_le)
    · exact hzB
  have hecard : (eraseMax T).card = j := by
    simp only [eraseMax, hne, ↓reduceDIte]
    rw [Finset.card_erase_of_mem (Finset.max'_mem T hne), hsub_card.2]
    omega
  exact ⟨hsub_card.2, hne, hsub_card.1, heB, hecard⟩

lemma fwd_spec {K M N : ℕ} {B : Finset (Fin M)} (hKM : K + (N + 1) ≤ M)
    (hB : ∀ x ∈ B, x.val < K) {g : Fin M} (hg : g.val = K + N)
    {j : ℕ} (hj : j < B.card + 1) {T : Finset (Fin M)} (hT : T ∈ choices B g j)
    {q : Equiv.Perm (Fin M)} (hq : Valid K M (B \ eraseMax T) N q) :
    Valid K M B (N + 1) (buildPerm g T q) ∧ bwd g (buildPerm g T q) = (j, T, q) := by
  have hBg : ∀ x ∈ B, x < g := fun x hx => Fin.lt_def.mpr (by have := hB x hx; omega)
  have hgB : g ∉ B := fun h => lt_irrefl g (hBg g h)
  obtain ⟨hTcard, hne, hTsub, hZB, hZcard⟩ := choices_props hBg hT
  let x_top := T.max' hne
  let Z := T.erase x_top
  have heMax : eraseMax T = Z := dif_pos hne
  have hZB' : Z ⊆ B := heMax ▸ hZB
  have hZcard' : Z.card = j := heMax ▸ hZcard
  let zs := sortedList Z
  have hzs_pw : zs.Pairwise (· < ·) := sortedList_pairwise_lt Z
  have hzs_nd : zs.Nodup := Finset.sort_nodup Z (· ≤ ·)
  have hzs_mem : ∀ u, u ∈ zs ↔ u ∈ Z := fun _ => Finset.mem_sort (· ≤ ·)
  have hzs_len : zs.length = j := by dsimp only [zs, sortedList]; rw [Finset.length_sort, hZcard']
  have hq_g : q g = g := hq.1 g ⟨fun h => hgB (Finset.mem_sdiff.mp h).1, by omega⟩
  have hq_Z : ∀ z ∈ Z, q z = z := fun z hz =>
    hq.1 z ⟨fun h => (Finset.mem_sdiff.mp h).2 (heMax ▸ hz), by have := hB z (hZB' hz); omega⟩
  have hB_lt_M : B.card < M := by
    have hsub : B ⊆ Finset.univ.erase g := fun x hx =>
      Finset.mem_erase.mpr ⟨ne_of_lt (hBg x hx), Finset.mem_univ x⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_fin] at hc
    omega
  by_cases hx : x_top = g
  · have hj_pos : 0 < j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      subst hjz
      have hTB : T ⊆ B := (Finset.mem_powersetCard.mp hT).1
      exact hgB (hx ▸ hTB (Finset.max'_mem T hne))
    have hcyc : cycList g T = g :: zs := by
      simp only [cycList, hne, ↓reduceDIte]
      exact if_pos hx
    have hgzs : g ∉ zs := fun h => hgB (hZB' ((hzs_mem g).mp h))
    have hnd_cyc : (g :: zs).Nodup := List.nodup_cons.mpr ⟨hgzs, hzs_nd⟩
    have hzs_ne : zs ≠ [] := fun h => by rw [h] at hzs_len; simp at hzs_len; omega
    let σ := (g :: zs).formPerm
    have hp_eq : buildPerm g T q = q * σ := by simp only [buildPerm, hcyc, σ]
    have hval : Valid K M B (N + 1) (buildPerm g T q) := by
      rw [hp_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        have hug : u ≠ g := fun h => hu.2 (by subst h; omega)
        have huzs : u ∉ zs := fun h => hu.1 (hZB' ((hzs_mem u).mp h))
        have hu_not : u ∉ g :: zs := fun h => (List.mem_cons.mp h).elim hug huzs
        rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hu_not]
        exact hq.1 u ⟨fun h => hu.1 (Finset.mem_sdiff.mp h).1, by omega⟩
      · intro u huB
        have hug : u ≠ g := ne_of_lt (hBg u huB)
        rw [Equiv.Perm.mul_apply]
        by_cases huZ : u ∈ Z
        · have huzs : u ∈ zs := (hzs_mem u).mpr huZ
          rw [formPerm_eq_nextIn hnd_cyc u]
          have hstep_eq : nextIn g (g :: zs) u = nextIn g zs u := by
            cases hzs_c : zs with
            | nil => exact absurd hzs_c hzs_ne
            | cons a tl => exact nextIn_tail g g a tl hug
          rw [hstep_eq]
          have hlt : u < nextIn g zs u :=
            lt_nextIn g zs hzs_pw (fun y hy => hBg y (hZB' ((hzs_mem y).mp hy))) huzs
          rcases nextIn_mem_or_eq g zs huzs with heq | hmem
          · rw [heq, hq_g]; exact heq ▸ hlt
          · rw [hq_Z _ ((hzs_mem _).mp hmem)]; exact hlt
        · have huzs : u ∉ zs := fun h => huZ ((hzs_mem u).mp h)
          have hu_not : u ∉ g :: zs := fun h => (List.mem_cons.mp h).elim hug huzs
          rw [List.formPerm_apply_of_notMem hu_not]
          exact hq.2.1 u (Finset.mem_sdiff.mpr ⟨huB, heMax ▸ huZ⟩)
      · intro u huG
        rw [Equiv.Perm.mul_apply]
        by_cases hug : u = g
        · subst hug
          rw [formPerm_eq_nextIn hnd_cyc u, nextIn_head]
          have hhd_zs : zs.headD u ∈ zs := by
            cases hzs_c : zs with
            | nil => exact absurd hzs_c hzs_ne
            | cons a tl => simp only [List.headD_cons]; exact List.mem_cons_self
          have hhd_Z : zs.headD u ∈ Z := (hzs_mem _).mp hhd_zs
          rw [hq_Z _ hhd_Z]
          exact hBg _ (hZB' hhd_Z)
        · have hug_val : u.val ≠ K + N := fun h => hug (Fin.ext (by omega))
          have huzs : u ∉ zs := fun h => by have := hB u (hZB' ((hzs_mem u).mp h)); omega
          have hu_not : u ∉ g :: zs := fun h => (List.mem_cons.mp h).elim hug huzs
          rw [List.formPerm_apply_of_notMem hu_not]
          exact hq.2.2 u ⟨huG.1, by omega⟩
    refine ⟨hval, ?_⟩
    let p := buildPerm g T q
    let z_last := zs.getLast hzs_ne
    let init := zs.dropLast
    have hzs_split : init ++ [z_last] = zs := List.dropLast_append_getLast hzs_ne
    have hzlast_zs : z_last ∈ zs := List.getLast_mem hzs_ne
    have hzlast_ne_g : z_last ≠ g := fun h => hgzs (h ▸ hzlast_zs)
    have hp_zlast : p z_last = g := by
      dsimp only [p]
      rw [hp_eq, Equiv.Perm.mul_apply, formPerm_eq_nextIn hnd_cyc z_last]
      have hstep_eq : nextIn g (g :: zs) z_last = nextIn g zs z_last := by
        cases hzs_c : zs with
        | nil => exact absurd hzs_c hzs_ne
        | cons a tl => exact nextIn_tail g g a tl hzlast_ne_g
      rw [hstep_eq, nextIn_getLast g zs hzs_nd hzs_ne, hq_g]
    have hsymm : p.symm g = z_last := p.symm_apply_eq.mpr hp_zlast.symm
    have hpw_app := List.pairwise_append.mp (hzs_split ▸ hzs_pw)
    have hinit_pw : init.Pairwise (· < ·) := hpw_app.1
    have hinit_lt : ∀ y ∈ init, y < z_last := fun y hy => hpw_app.2.2 y hy z_last (List.mem_singleton.mpr rfl)
    have hp_g : p g = init.headD z_last := by
      dsimp only [p]
      rw [hp_eq, Equiv.Perm.mul_apply, formPerm_eq_nextIn hnd_cyc g, nextIn_head]
      have hhd_zs : zs.headD g ∈ zs := by
        cases hzs_c : zs with
        | nil => exact absurd hzs_c hzs_ne
        | cons a tl => simp only [List.headD_cons]; exact List.mem_cons_self
      rw [hq_Z _ ((hzs_mem _).mp hhd_zs), ← hzs_split]
      cases init with
      | nil => rfl
      | cons a tl => rfl
    have hp_init : ∀ y ∈ init, p y = nextIn z_last init y := by
      intro y hy
      have hy_zs : y ∈ zs := hzs_split ▸ List.mem_append_left [z_last] hy
      have hyg : y ≠ g := fun h => hgzs (h ▸ hy_zs)
      dsimp only [p]
      rw [hp_eq, Equiv.Perm.mul_apply, formPerm_eq_nextIn hnd_cyc y]
      have hstep_eq : nextIn g (g :: zs) y = nextIn g zs y := by
        cases hzs_c : zs with
        | nil => exact absurd hzs_c hzs_ne
        | cons a tl => exact nextIn_tail g g a tl hyg
      rw [hstep_eq, ← hzs_split, nextIn_snoc g z_last init hy]
      rcases nextIn_mem_or_eq z_last init hy with heq | hmem
      · rw [heq, hq_Z _ ((hzs_mem _).mp hzlast_zs)]
      · have hmem_zs : nextIn z_last init y ∈ zs := hzs_split ▸ List.mem_append_left [z_last] hmem
        rw [hq_Z _ ((hzs_mem _).mp hmem_zs)]
    have hinit_len : init.length < M := by
      have : init.length < zs.length := by
        rw [← hzs_split, List.length_append, List.length_singleton]; omega
      omega
    obtain ⟨horb, hstop⟩ := orbitBelow_of_chain p z_last z_last le_rfl init M hinit_pw hinit_lt hp_init hinit_len
    rw [← hp_g] at horb hstop
    have hT_eq : insert g (insert z_last init.toFinset) = T := by
      have hZ_eq : insert z_last init.toFinset = Z := by
        ext u
        simp only [Finset.mem_insert, List.mem_toFinset]
        rw [← hzs_mem, ← hzs_split, List.mem_append, List.mem_singleton, or_comm]
      rw [hZ_eq, ← hx]
      exact Finset.insert_erase (Finset.max'_mem T hne)
    change bwd g p = (j, T, q)
    unfold bwd
    dsimp only
    rw [hsymm, horb, hstop, if_pos rfl, hT_eq, hZcard]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only [p, buildPerm]
    exact mul_inv_cancel_right q _
  · have hx_topB : x_top ∈ B := (Finset.mem_insert.mp (hTsub (Finset.max'_mem T hne))).resolve_left hx
    have hx_topBZ : x_top ∈ B \ eraseMax T :=
      Finset.mem_sdiff.mpr ⟨hx_topB, by rw [heMax]; exact Finset.notMem_erase x_top T⟩
    have hcyc : cycList g T = x_top :: g :: zs := by
      simp only [cycList, hne, ↓reduceDIte]
      exact if_neg hx
    have hlt_xtop : ∀ y ∈ zs, y < x_top := by
      intro y hy
      obtain ⟨hyne, hyT⟩ := Finset.mem_erase.mp ((hzs_mem y).mp hy)
      exact lt_of_le_of_ne (Finset.le_max' T y hyT) hyne
    have hgzs : g ∉ zs := fun h => hgB (hZB' ((hzs_mem g).mp h))
    have hx_top_zs : x_top ∉ zs := fun h => lt_irrefl x_top (hlt_xtop x_top h)
    have hnd_cyc : (x_top :: g :: zs).Nodup :=
      List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hx hx_top_zs,
        List.nodup_cons.mpr ⟨hgzs, hzs_nd⟩⟩
    let σ := (x_top :: g :: zs).formPerm
    have hp_eq : buildPerm g T q = q * σ := by simp only [buildPerm, hcyc, σ]
    have hval : Valid K M B (N + 1) (buildPerm g T q) := by
      rw [hp_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        have hux : u ≠ x_top := fun h => hu.1 (h ▸ hx_topB)
        have hug : u ≠ g := fun h => hu.2 (by subst h; omega)
        have huzs : u ∉ zs := fun h => hu.1 (hZB' ((hzs_mem u).mp h))
        have hu_not : u ∉ x_top :: g :: zs := by simp only [List.mem_cons, not_or]; exact ⟨hux, hug, huzs⟩
        rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hu_not]
        exact hq.1 u ⟨fun h => hu.1 (Finset.mem_sdiff.mp h).1, by omega⟩
      · intro u huB
        have hug : u ≠ g := ne_of_lt (hBg u huB)
        rw [Equiv.Perm.mul_apply]
        by_cases hux : u = x_top
        · rw [hux, formPerm_eq_nextIn hnd_cyc x_top, nextIn_head, List.headD_cons, hq_g]
          exact hBg x_top hx_topB
        · by_cases huZ : u ∈ Z
          · have huzs : u ∈ zs := (hzs_mem u).mpr huZ
            rw [formPerm_eq_nextIn hnd_cyc u, nextIn_tail x_top x_top g zs hux]
            have hstep_eq : nextIn x_top (g :: zs) u = nextIn x_top zs u := by
              cases hzs_c : zs with
              | nil => rw [hzs_c] at huzs; nomatch huzs
              | cons a tl => exact nextIn_tail x_top g a tl hug
            rw [hstep_eq]
            have hlt : u < nextIn x_top zs u := lt_nextIn x_top zs hzs_pw hlt_xtop huzs
            rcases nextIn_mem_or_eq x_top zs huzs with heq | hmem
            · rw [heq]
              exact lt_trans (hlt_xtop u huzs) (hq.2.1 x_top hx_topBZ)
            · rw [hq_Z _ ((hzs_mem _).mp hmem)]
              exact hlt
          · have huzs : u ∉ zs := fun h => huZ ((hzs_mem u).mp h)
            have hu_not : u ∉ x_top :: g :: zs := by simp only [List.mem_cons, not_or]; exact ⟨hux, hug, huzs⟩
            rw [List.formPerm_apply_of_notMem hu_not]
            exact hq.2.1 u (Finset.mem_sdiff.mpr ⟨huB, heMax ▸ huZ⟩)
      · intro u huG
        rw [Equiv.Perm.mul_apply]
        by_cases hug : u = g
        · subst hug
          rw [formPerm_eq_nextIn hnd_cyc u, nextIn_tail x_top x_top u zs (Ne.symm hx), nextIn_head]
          cases hzs_c : zs with
          | nil =>
            simp only [List.headD_nil]
            rcases valid_apply_mem hq (Or.inl hx_topBZ) with hB' | hG'
            · exact hBg _ (Finset.mem_sdiff.mp hB').1
            · exact Fin.lt_def.mpr (by omega)
          | cons a tl =>
            simp only [List.headD_cons]
            have haZ : a ∈ Z := (hzs_mem a).mp (hzs_c ▸ List.mem_cons_self)
            rw [hq_Z a haZ]
            exact hBg a (hZB' haZ)
        · have hux : u ≠ x_top := fun h => by have := hB x_top hx_topB; subst h; omega
          have huzs : u ∉ zs := fun h => by have := hB u (hZB' ((hzs_mem u).mp h)); omega
          have hu_not : u ∉ x_top :: g :: zs := by simp only [List.mem_cons, not_or]; exact ⟨hux, hug, huzs⟩
          have hug_val : u.val ≠ K + N := fun h => hug (Fin.ext (by omega))
          rw [List.formPerm_apply_of_notMem hu_not]
          exact hq.2.2 u ⟨huG.1, by omega⟩
    refine ⟨hval, ?_⟩
    let p := buildPerm g T q
    have hp_xtop : p x_top = g := by
      dsimp only [p]
      rw [hp_eq, Equiv.Perm.mul_apply, formPerm_eq_nextIn hnd_cyc x_top, nextIn_head, List.headD_cons, hq_g]
    have hsymm : p.symm g = x_top := p.symm_apply_eq.mpr hp_xtop.symm
    let w0 := q x_top
    have hw0_gt : x_top < w0 := hq.2.1 x_top hx_topBZ
    have hw0_ne : w0 ≠ x_top := ne_of_gt hw0_gt
    have hp_g : p g = zs.headD w0 := by
      dsimp only [p]
      rw [hp_eq, Equiv.Perm.mul_apply, formPerm_eq_nextIn hnd_cyc g, nextIn_tail x_top x_top g zs (Ne.symm hx), nextIn_head]
      cases hzs_c : zs with
      | nil => rfl
      | cons a tl =>
        simp only [List.headD_cons]
        exact hq_Z a ((hzs_mem a).mp (hzs_c ▸ List.mem_cons_self))
    have hp_zs : ∀ z ∈ zs, p z = nextIn w0 zs z := by
      intro z hz
      have hzx : z ≠ x_top := ne_of_lt (hlt_xtop z hz)
      have hzg : z ≠ g := fun h => hgzs (h ▸ hz)
      dsimp only [p]
      rw [hp_eq, Equiv.Perm.mul_apply, formPerm_eq_nextIn hnd_cyc z, nextIn_tail x_top x_top g zs hzx]
      have hstep_eq : nextIn x_top (g :: zs) z = nextIn x_top zs z := by
        cases hzs_c : zs with
        | nil => rw [hzs_c] at hz; nomatch hz
        | cons a tl => exact nextIn_tail x_top g a tl hzg
      rw [hstep_eq]
      rcases nextIn_mem_or_eq x_top zs hz with heq | hmem
      · rw [heq, (nextIn_change_end w0 x_top zs hz hx_top_zs heq)]
      · have hne_xt : nextIn x_top zs z ≠ x_top := fun h => hx_top_zs (h ▸ hmem)
        rw [hq_Z _ ((hzs_mem _).mp hmem), nextIn_keep_mid w0 x_top zs hz hne_xt]
    have hzs_len_M : zs.length < M := by omega
    obtain ⟨horb, hstop⟩ := orbitBelow_of_chain p x_top w0 (le_of_lt hw0_gt) zs M hzs_pw hlt_xtop hp_zs hzs_len_M
    rw [← hp_g] at horb hstop
    have hT_eq : insert x_top zs.toFinset = T := by
      have hZ_eq : zs.toFinset = Z := by
        ext u; simp only [List.mem_toFinset]; exact hzs_mem u
      rw [hZ_eq]
      exact Finset.insert_erase (Finset.max'_mem T hne)
    change bwd g p = (j, T, q)
    unfold bwd
    dsimp only
    rw [hsymm, horb, hstop, if_neg hw0_ne, hT_eq, hZcard]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only [p, buildPerm]
    exact mul_inv_cancel_right q _

lemma perm_symm_mem_of_notMem_fix {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (l : List α)
    (hfix : ∀ x ∉ l, σ x = x) :
    (∀ u ∈ l, σ.symm u ∈ l) ∧ (∀ u ∉ l, σ.symm u = u) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    by_contra hnot
    have heq : σ (σ.symm u) = σ.symm u := hfix (σ.symm u) hnot
    rw [σ.apply_symm_apply] at heq
    exact hnot (heq ▸ hu)
  · intro u hu
    exact σ.symm_apply_eq.mpr (hfix u hu).symm

lemma bwd_mem {K M N : ℕ} {B : Finset (Fin M)}
    (hB : ∀ x ∈ B, x.val < K) {g : Fin M} (hg : g.val = K + N)
    {p : Equiv.Perm (Fin M)} (hp : Valid K M B (N + 1) p) :
    bwd g p ∈ domSet K M B N g := by
  classical
  have hBg : ∀ x ∈ B, x < g := fun x hx => Fin.lt_def.mpr (by have := hB x hx; omega)
  have hgB : g ∉ B := fun h => lt_irrefl g (hBg g h)
  have hgG : K ≤ g.val ∧ g.val < K + (N + 1) := ⟨by omega, by omega⟩
  have hpg_lt : p g < g := hp.2.2 g hgG
  let x_star := p.symm g
  have hpx_star : p x_star = g := p.apply_symm_apply g
  have hx_ne_g : x_star ≠ g := fun h => ne_of_lt hpg_lt (h ▸ hpx_star)
  have hx_star : x_star ∈ B := by
    have hpx_ne : p x_star ≠ x_star := by rw [hpx_star]; exact hx_ne_g.symm
    rcases valid_mem_or_girl hp hpx_ne with hB' | hG'
    · exact hB'
    · exfalso
      have hlt_x : p x_star < x_star := hp.2.2 x_star hG'
      have hx_val_ne : x_star.val ≠ K + N := fun h => hx_ne_g (Fin.ext (by omega))
      have : g.val < x_star.val := Fin.lt_def.mp (hpx_star ▸ hlt_x)
      omega
  have hx_starK : x_star.val < K := hB x_star hx_star
  have hpg_mem := valid_apply_mem hp (Or.inr hgG)
  have hfuel : M - (p g).val ≤ M := by omega
  obtain ⟨hL1, hLpw, ⟨hbw, hw_mem⟩, hLhd, hLp⟩ := orbitBelow_spec hp hB hx_starK M (p g) hpg_mem hfuel
  let L := orbitBelow p x_star M (p g)
  let w := stopAt p x_star M (p g)
  change L.headD w = p g at hLhd
  change ∀ y ∈ L, p y = nextIn w L y at hLp
  have hLnd : L.Nodup := nodup_of_pairwise_lt hLpw
  have hw_ne_g : w ≠ g := by
    by_cases hLnil : L = []
    · have hw_pg : w = p g := by have := hLhd; rw [hLnil, List.headD_nil] at this; exact this
      rw [hw_pg]; exact ne_of_lt hpg_lt
    · let zl := L.getLast hLnil
      have hzl_mem : zl ∈ L := List.getLast_mem hLnil
      have hzl_lt : zl < x_star := (hL1 zl hzl_mem).2.2
      have hpzl : p zl = w := by rw [hLp zl hzl_mem, nextIn_getLast w L hLnd hLnil]
      intro hwg
      have : p zl = p x_star := by rw [hpzl, hwg, hpx_star]
      exact ne_of_lt hzl_lt (p.injective this)
  have hw_memN : w ∈ B ∨ (K ≤ w.val ∧ w.val < K + N) := by
    rcases hw_mem with hwB | hwG
    · exact Or.inl hwB
    · have hw_val_ne : w.val ≠ K + N := fun h => hw_ne_g (Fin.ext (by omega))
      exact Or.inr ⟨hwG.1, by omega⟩
  by_cases hwx : w = x_star
  · let Z := insert x_star L.toFinset
    let T := insert g Z
    have hx_not_L : x_star ∉ L.toFinset := by
      rw [List.mem_toFinset]; intro h; exact lt_irrefl x_star (hL1 x_star h).2.2
    have hZB : Z ⊆ B := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyL
      · exact hx_star
      · exact (hL1 y (List.mem_toFinset.mp hyL)).2.1
    have hgZ : g ∉ Z := fun h => hgB (hZB h)
    have hTne : T.Nonempty := ⟨g, Finset.mem_insert_self g Z⟩
    have hmaxT : T.max' hTne = g := by
      refine le_antisymm (Finset.max'_le T hTne g (fun y hy => ?_)) (Finset.le_max' T g (Finset.mem_insert_self g Z))
      rcases Finset.mem_insert.mp hy with rfl | hyZ
      · exact le_rfl
      · exact le_of_lt (hBg y (hZB hyZ))
    have heMax : eraseMax T = Z := by
      simp only [eraseMax, hTne, ↓reduceDIte, hmaxT, T]
      exact Finset.erase_insert hgZ
    let j := Z.card
    have hj_pos : 0 < j := Finset.card_pos.mpr ⟨x_star, Finset.mem_insert_self _ _⟩
    have hj_lt : j < B.card + 1 := Nat.lt_succ_of_le (Finset.card_le_card hZB)
    have hT_mem : T ∈ choices B g j := by
      simp only [choices, hj_pos, ↓reduceIte, Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset_insert g hZB, Finset.card_insert_of_notMem hgZ⟩
    have hLx_pw : (L ++ [x_star]).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨hLpw, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact (hL1 a ha).2.2⟩
    have hLx_fin : (L ++ [x_star]).toFinset = Z := by
      ext u
      simp only [Z, List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
      exact or_comm
    have hsortZ : sortedList Z = L ++ [x_star] := by
      rw [← hLx_fin]; exact eq_sortedList_of_pairwise_lt hLx_pw
    have hcyc : cycList g T = g :: (L ++ [x_star]) := by
      simp only [cycList, hTne, ↓reduceDIte, hmaxT, ↓reduceIte]
      dsimp only [T]
      rw [Finset.erase_insert hgZ, hsortZ]
    have hg_not_Lx : g ∉ L ++ [x_star] := by
      intro h; exact hgZ (hLx_fin ▸ List.mem_toFinset.mpr h)
    have hnd_cyc : (g :: (L ++ [x_star])).Nodup :=
      List.nodup_cons.mpr ⟨hg_not_Lx, nodup_of_pairwise_lt hLx_pw⟩
    let σ := (g :: (L ++ [x_star])).formPerm
    have hp_on_cyc : ∀ v ∈ g :: (L ++ [x_star]), p v = σ v := by
      intro v hv
      rw [formPerm_eq_nextIn hnd_cyc v]
      rcases List.mem_cons.mp hv with rfl | hvLx
      · rw [nextIn_head]
        have hhd : (L ++ [x_star]).headD v = L.headD x_star := by cases L <;> rfl
        rw [hhd, ← hwx, hLhd]
      · have hvg : v ≠ g := fun h => hg_not_Lx (h ▸ hvLx)
        have hLx_ne : L ++ [x_star] ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil x_star [])
        have hstep_eq : nextIn g (g :: (L ++ [x_star])) v = nextIn g (L ++ [x_star]) v := by
          cases hc : L ++ [x_star] with
          | nil => exact absurd hc hLx_ne
          | cons a tl => exact nextIn_tail g g a tl hvg
        rw [hstep_eq]
        rcases List.mem_append.mp hvLx with hvL | hvx
        · rw [nextIn_snoc g x_star L hvL, ← hwx, hLp v hvL]
        · have hvx' : v = x_star := List.mem_singleton.mp hvx
          have hlast_eq : (L ++ [x_star]).getLast hLx_ne = x_star := List.getLast_append_singleton L
          have hn_last := nextIn_getLast g (L ++ [x_star]) (nodup_of_pairwise_lt hLx_pw) hLx_ne
          rw [hlast_eq] at hn_last
          rw [hvx', hn_last, hpx_star]
    obtain ⟨hσ_mem, hσ_out⟩ := perm_symm_mem_of_notMem_fix σ (g :: (L ++ [x_star]))
      (fun x hx => List.formPerm_apply_of_notMem hx)
    let q := p * σ⁻¹
    have hq_val : Valid K M (B \ eraseMax T) N q := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        change p (σ.symm u) = u
        by_cases hucyc : u ∈ g :: (L ++ [x_star])
        · rw [hp_on_cyc (σ.symm u) (hσ_mem u hucyc), σ.apply_symm_apply]
        · rw [hσ_out u hucyc]
          have hug : u ≠ g := fun h => hucyc (h ▸ List.mem_cons_self)
          have huZ : u ∉ Z := fun h => hucyc (List.mem_cons_of_mem g (List.mem_toFinset.mp (hLx_fin.symm ▸ h)))
          have huB : u ∉ B := fun h => hu.1 (Finset.mem_sdiff.mpr ⟨h, heMax ▸ huZ⟩)
          have hug_val : u.val ≠ K + N := fun h => hug (Fin.ext (by omega))
          exact hp.1 u ⟨huB, by omega⟩
      · intro u huBZ
        obtain ⟨huB, huZ⟩ := Finset.mem_sdiff.mp huBZ
        rw [heMax] at huZ
        have hucyc : u ∉ g :: (L ++ [x_star]) := by
          intro h
          rcases List.mem_cons.mp h with rfl | h'
          · exact hgB huB
          · exact huZ (hLx_fin ▸ List.mem_toFinset.mpr h')
        change u < p (σ.symm u)
        rw [hσ_out u hucyc]
        exact hp.2.1 u huB
      · intro u huG
        have hucyc : u ∉ g :: (L ++ [x_star]) := by
          intro h
          rcases List.mem_cons.mp h with rfl | h'
          · omega
          · have huZ : u ∈ Z := hLx_fin ▸ List.mem_toFinset.mpr h'
            have := hB u (hZB huZ); omega
        change p (σ.symm u) < u
        rw [hσ_out u hucyc]
        exact hp.2.2 u ⟨huG.1, by omega⟩
    have hbwd_eq : bwd g p = (j, T, q) := by
      unfold bwd
      simp only [x_star, L, w, hwx, ↓reduceIte, T, Z, heMax, j, hcyc, σ, q]
    rw [hbwd_eq]
    unfold domSet
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_biUnion.mpr ⟨T, hT_mem, Finset.mem_image.mpr ⟨q, ?_, rfl⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_val⟩
  · have hwx_lt : x_star < w := lt_of_le_of_ne hbw (Ne.symm hwx)
    let Z := L.toFinset
    let T := insert x_star Z
    have hx_not_Z : x_star ∉ Z := by
      rw [List.mem_toFinset]; intro h; exact lt_irrefl x_star (hL1 x_star h).2.2
    have hZB : Z ⊆ B := fun y hy => (hL1 y (List.mem_toFinset.mp hy)).2.1
    have hTB : T ⊆ B := Finset.insert_subset hx_star hZB
    have hTne : T.Nonempty := ⟨x_star, Finset.mem_insert_self x_star Z⟩
    have hmaxT : T.max' hTne = x_star := by
      refine le_antisymm (Finset.max'_le T hTne x_star (fun y hy => ?_))
        (Finset.le_max' T x_star (Finset.mem_insert_self x_star Z))
      rcases Finset.mem_insert.mp hy with rfl | hyZ
      · exact le_rfl
      · exact le_of_lt (hL1 y (List.mem_toFinset.mp hyZ)).2.2
    have heMax : eraseMax T = Z := by
      simp only [eraseMax, hTne, ↓reduceDIte, hmaxT, T]
      exact Finset.erase_insert hx_not_Z
    let j := Z.card
    have hTcard : T.card = j + 1 := Finset.card_insert_of_notMem hx_not_Z
    have hj_lt : j < B.card + 1 := by have := Finset.card_le_card hTB; omega
    have hT_mem : T ∈ choices B g j := by
      unfold choices
      split_ifs with hj_pos
      · exact Finset.mem_powersetCard.mpr ⟨hTB.trans (Finset.subset_insert g B), hTcard⟩
      · exact Finset.mem_powersetCard.mpr ⟨hTB, by omega⟩
    have hsortZ : sortedList Z = L := eq_sortedList_of_pairwise_lt hLpw
    have hcyc : cycList g T = x_star :: g :: L := by
      simp only [cycList, hTne, ↓reduceDIte, hmaxT, hx_ne_g, ↓reduceIte]
      dsimp only [T]
      rw [Finset.erase_insert hx_not_Z, hsortZ]
    have hgL : g ∉ L := fun h => hgB (hZB (List.mem_toFinset.mpr h))
    have hxL : x_star ∉ L := fun h => hx_not_Z (List.mem_toFinset.mpr h)
    have hnd_gl : (g :: L).Nodup := List.nodup_cons.mpr ⟨hgL, hLnd⟩
    have hnd_cyc : (x_star :: g :: L).Nodup :=
      List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hx_ne_g hxL, hnd_gl⟩
    let σ := (x_star :: g :: L).formPerm
    obtain ⟨_, hσ_out⟩ := perm_symm_mem_of_notMem_fix σ (x_star :: g :: L)
      (fun x hx => List.formPerm_apply_of_notMem hx)
    let q := p * σ⁻¹
    have hq_g : q g = g := by
      have hσx : σ x_star = g := by
        rw [formPerm_eq_nextIn hnd_cyc x_star, nextIn_head, List.headD_cons]
      have hsymm_g : σ.symm g = x_star := σ.symm_apply_eq.mpr hσx.symm
      change p (σ.symm g) = g
      rw [hsymm_g, hpx_star]
    have hq_Z : ∀ y ∈ Z, q y = y := by
      intro y hyZ
      have hyL : y ∈ L := List.mem_toFinset.mp hyZ
      obtain ⟨v, hv_mem, hv_next⟩ := exists_prev_in_chain x_star g L hnd_gl hyL
      have hv_ne_x : v ≠ x_star := by
        rcases List.mem_cons.mp hv_mem with rfl | hvL
        · exact hx_ne_g.symm
        · exact ne_of_lt (hL1 v hvL).2.2
      have hσv : σ v = y := by
        rw [formPerm_eq_nextIn hnd_cyc v, nextIn_tail x_star x_star g L hv_ne_x, hv_next]
      have hsymm_y : σ.symm y = v := σ.symm_apply_eq.mpr hσv.symm
      change p (σ.symm y) = y
      rw [hsymm_y]
      rcases List.mem_cons.mp hv_mem with rfl | hvL
      · rw [nextIn_head] at hv_next
        have hhd_eq : L.headD x_star = L.headD w := by
          cases hLc : L with
          | nil => rw [hLc] at hyL; nomatch hyL
          | cons a tl => rfl
        rw [← hLhd, ← hhd_eq, hv_next]
      · have hstep_eq : nextIn x_star (g :: L) v = nextIn x_star L v := by
          have hvg : v ≠ g := fun h => hgL (h ▸ hvL)
          cases hLc : L with
          | nil => rw [hLc] at hvL; nomatch hvL
          | cons a tl => exact nextIn_tail x_star g a tl hvg
        rw [hstep_eq] at hv_next
        have hne_xt : nextIn x_star L v ≠ x_star := by
          rw [hv_next]; exact ne_of_lt (hL1 y hyL).2.2
        rw [hLp v hvL, nextIn_keep_mid w x_star L hvL hne_xt, hv_next]
    have hq_xstar : q x_star = w := by
      by_cases hLnil : L = []
      · have hσg : σ g = x_star := by
          rw [formPerm_eq_nextIn hnd_cyc g, nextIn_tail x_star x_star g L hx_ne_g.symm, hLnil, nextIn_head, List.headD_nil]
        have hsymm_x : σ.symm x_star = g := σ.symm_apply_eq.mpr hσg.symm
        change p (σ.symm x_star) = w
        rw [hsymm_x, ← hLhd, hLnil, List.headD_nil]
      · let zl := L.getLast hLnil
        have hzl_mem : zl ∈ L := List.getLast_mem hLnil
        have hzl_ne_x : zl ≠ x_star := ne_of_lt (hL1 zl hzl_mem).2.2
        have hzl_ne_g : zl ≠ g := fun h => hgL (h ▸ hzl_mem)
        have hσzl : σ zl = x_star := by
          rw [formPerm_eq_nextIn hnd_cyc zl, nextIn_tail x_star x_star g L hzl_ne_x]
          have hstep_eq : nextIn x_star (g :: L) zl = nextIn x_star L zl := by
            cases hLc : L with
            | nil => exact absurd hLc hLnil
            | cons a tl => exact nextIn_tail x_star g a tl hzl_ne_g
          rw [hstep_eq, nextIn_getLast x_star L hLnd hLnil]
        have hsymm_x : σ.symm x_star = zl := σ.symm_apply_eq.mpr hσzl.symm
        change p (σ.symm x_star) = w
        rw [hsymm_x, hLp zl hzl_mem, nextIn_getLast w L hLnd hLnil]
    have hq_val : Valid K M (B \ eraseMax T) N q := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        by_cases hug : u = g
        · subst hug; exact hq_g
        · by_cases huZ : u ∈ Z
          · exact hq_Z u huZ
          · have hux : u ≠ x_star := fun h =>
              hu.1 (Finset.mem_sdiff.mpr ⟨h ▸ hx_star, heMax ▸ huZ⟩)
            have huL : u ∉ L := fun h => huZ (List.mem_toFinset.mpr h)
            have hucyc : u ∉ x_star :: g :: L := by simp only [List.mem_cons, not_or]; exact ⟨hux, hug, huL⟩
            change p (σ.symm u) = u
            rw [hσ_out u hucyc]
            have huB : u ∉ B := fun h => hu.1 (Finset.mem_sdiff.mpr ⟨h, heMax ▸ huZ⟩)
            have hug_val : u.val ≠ K + N := fun h => hug (Fin.ext (by omega))
            exact hp.1 u ⟨huB, by omega⟩
      · intro u huBZ
        obtain ⟨huB, huZ⟩ := Finset.mem_sdiff.mp huBZ
        rw [heMax] at huZ
        by_cases hux : u = x_star
        · subst hux; rw [hq_xstar]; exact hwx_lt
        · have hug : u ≠ g := ne_of_lt (hBg u huB)
          have huL : u ∉ L := fun h => huZ (List.mem_toFinset.mpr h)
          have hucyc : u ∉ x_star :: g :: L := by simp only [List.mem_cons, not_or]; exact ⟨hux, hug, huL⟩
          change u < p (σ.symm u)
          rw [hσ_out u hucyc]
          exact hp.2.1 u huB
      · intro u huG
        have hug : u ≠ g := fun h => by subst h; omega
        have hux : u ≠ x_star := fun h => by subst h; omega
        have huL : u ∉ L := fun h => by have := hB u (hZB (List.mem_toFinset.mpr h)); omega
        have hucyc : u ∉ x_star :: g :: L := by simp only [List.mem_cons, not_or]; exact ⟨hux, hug, huL⟩
        change p (σ.symm u) < u
        rw [hσ_out u hucyc]
        exact hp.2.2 u ⟨huG.1, by omega⟩
    have hbwd_eq : bwd g p = (j, T, q) := by
      unfold bwd
      simp only [x_star, L, w, hwx, ↓reduceIte, T, Z, heMax, j, hcyc, σ, q]
    rw [hbwd_eq]
    unfold domSet
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_biUnion.mpr ⟨T, hT_mem, Finset.mem_image.mpr ⟨q, ?_, rfl⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_val⟩

lemma card_validSet (K M N : ℕ) (hKM : K + N ≤ M) (B : Finset (Fin M)) (hB : ∀ x ∈ B, x.val < K) :
    (validSet K M B N).card = A N B.card := by
  classical
  induction N generalizing B with
  | zero => exact card_validSet_zero K M B hB
  | succ N ih =>
    let g : Fin M := ⟨K + N, by omega⟩
    have hg : g.val = K + N := rfl
    have hBg : ∀ x ∈ B, x < g := fun x hx => Fin.lt_def.mpr (by have := hB x hx; omega)
    have hgB : g ∉ B := fun h => lt_irrefl g (hBg g h)
    have hbij : (domSet K M B N g).card = (validSet K M B (N + 1)).card := by
      refine Finset.card_bij' (fun t _ => buildPerm g t.2.1 t.2.2) (fun p _ => bwd g p) ?_ ?_ ?_ ?_
      · intro t ht
        unfold domSet at ht
        obtain ⟨j, hj, ht1⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨T, hT, ht2⟩ := Finset.mem_biUnion.mp ht1
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht2
        have hq' := (Finset.mem_filter.mp hq).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (fwd_spec hKM hB hg (Finset.mem_range.mp hj) hT hq').1⟩
      · intro p hp
        exact bwd_mem hB hg (Finset.mem_filter.mp hp).2
      · intro t ht
        unfold domSet at ht
        obtain ⟨j, hj, ht1⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨T, hT, ht2⟩ := Finset.mem_biUnion.mp ht1
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht2
        have hq' := (Finset.mem_filter.mp hq).2
        exact (fwd_spec hKM hB hg (Finset.mem_range.mp hj) hT hq').2
      · intro p _
        unfold bwd buildPerm
        dsimp only
        exact inv_mul_cancel_right p _
    rw [← hbij]
    unfold domSet
    rw [Finset.card_biUnion]
    · simp only [A]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_lt : j < B.card + 1 := Finset.mem_range.mp hj
      rw [Finset.card_biUnion]
      · have hconst : ∀ T ∈ choices B g j,
            ((validSet K M (B \ eraseMax T) N).image (fun q => (j, T, q))).card = A N (B.card - j) := by
          intro T hT
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj ((Prod.mk.inj h).2)).2)]
          obtain ⟨_, _, _, hZB, hZcard⟩ := choices_props hBg hT
          have hBZ_sub : ∀ x ∈ B \ eraseMax T, x.val < K :=
            fun x hx => hB x (Finset.mem_sdiff.mp hx).1
          rw [ih (by omega) (B \ eraseMax T) hBZ_sub]
          have hcard_sdiff : (B \ eraseMax T).card = B.card - j := by
            have hd : Disjoint (B \ eraseMax T) (eraseMax T) := Finset.sdiff_disjoint
            have hu := Finset.card_union_of_disjoint hd
            rw [Finset.sdiff_union_of_subset hZB, hZcard] at hu
            omega
          rw [hcard_sdiff]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hch_card : (choices B g j).card = Nat.choose (B.card + if 0 < j then 1 else 0) (j + 1) := by
          unfold choices
          split_ifs with hpos
          · rw [Finset.card_powersetCard, Finset.card_insert_of_notMem hgB]
          · have hj0 : j = 0 := by omega
            subst hj0
            simp only [Nat.add_zero, Finset.card_powersetCard]
        rw [hch_card]
      · intro T₁ _ T₂ _ hne
        refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
        exact hne ((Prod.mk.inj (Prod.mk.inj h2).2).1).symm
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
      obtain ⟨_, _, hx1'⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1'
      obtain ⟨_, _, hx2'⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2'
      exact hne (Prod.mk.inj h2).1.symm

lemma H_eq_card_validSet (n k : ℕ) (hk : 1 ≤ k) :
    H (2 ^ n) (n + k) =
      (validSet k (n + k + 1) (Finset.univ.filter (fun x : Fin (n + k + 1) => x.val < k)) (n + 1)).card := by
  classical
  unfold H validSet
  refine Finset.card_bij' (fun σ _ => σ⁻¹) (fun τ _ => τ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rcases hσ with ⟨hder, hpat⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have := x.isLt
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hne : (σ⁻¹ x).val ≠ x.val := by
        intro heq
        have hfx : σ⁻¹ x = x := Fin.ext heq
        exact hder x (by simpa using (congrArg σ hfx).symm)
      by_cases hx0 : x.val = 0
      · rw [Fin.lt_def]; omega
      · have h1 : 1 ≤ x.val := by omega
        have h2 : x.val ≤ n + k - 1 := by omega
        have hbit : Nat.testBit (2 ^ n - 1) (n + k - 1 - x.val) = false := by
          rw [Nat.testBit_two_pow_sub_one]
          simp only [decide_eq_false_iff_not]
          omega
        have hex := mt (hpat x h1 h2).mp (by simp [hbit])
        have hnotlt : ¬ (σ⁻¹ x < x) := fun hlt => hex ⟨σ⁻¹ x, hlt, by simp⟩
        rw [Fin.lt_def] at hnotlt ⊢
        omega
    · intro x hx
      have hne : (σ⁻¹ x).val ≠ x.val := by
        intro heq
        have hfx : σ⁻¹ x = x := Fin.ext heq
        exact hder x (by simpa using (congrArg σ hfx).symm)
      by_cases hlast : x.val = n + k
      · rw [Fin.lt_def]
        have := (σ⁻¹ x).isLt
        omega
      · have h1 : 1 ≤ x.val := by omega
        have h2 : x.val ≤ n + k - 1 := by omega
        have hbit : Nat.testBit (2 ^ n - 1) (n + k - 1 - x.val) = true := by
          rw [Nat.testBit_two_pow_sub_one]
          simp only [decide_eq_true_eq]
          omega
        obtain ⟨u, hux, huσ⟩ := (hpat x h1 h2).mpr hbit
        have : u = σ⁻¹ x := by simp [← huσ]
        rwa [← this]
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rcases hτ with ⟨_, hB, hG⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi' : τ i = i := by simpa using (congrArg τ hi).symm
      by_cases hlt : i.val < k
      · have := hB i (by simp [hlt])
        rw [hi'] at this
        exact lt_irrefl _ this
      · have := hG i ⟨by omega, by have := i.isLt; omega⟩
        rw [hi'] at this
        exact lt_irrefl _ this
    · intro i hi1 hi2
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hlt : i.val < k
      · have hdec : decide (n + k - 1 - i.val < n) = false := by
          simp only [decide_eq_false_iff_not]; omega
        rw [hdec]
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨u, hui, hu⟩
        have hut : τ i = u := by
          have : τ⁻¹ u = i := hu
          simpa using (congrArg τ this).symm
        have := hB i (by simp [hlt])
        rw [hut] at this
        exact lt_asymm hui this
      · have hdec : decide (n + k - 1 - i.val < n) = true := by
          simp only [decide_eq_true_eq]; omega
        rw [hdec]
        simp only [iff_true]
        refine ⟨τ i, hG i ⟨by omega, by omega⟩, by simp⟩
  · intro _ _; exact inv_inv _
  · intro _ _; exact inv_inv _

theorem main_proof : ∀ n k : ℕ, 1 ≤ k → H (2 ^ n) (n + k) = A (n + 1) k := by
  intro n k hk
  rw [H_eq_card_validSet n k hk]
  let B0 : Finset (Fin (n + k + 1)) := Finset.univ.filter (fun x : Fin (n + k + 1) => x.val < k)
  have hB0 : ∀ x ∈ B0, x.val < k := fun x hx => (Finset.mem_filter.mp hx).2
  rw [card_validSet k (n + k + 1) (n + 1) (by omega) B0 hB0]
  have hcard : B0.card = k := by
    have hbij : B0.card = (Finset.range k).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (hB0 x hx)
      · intro x _ y _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard]

end OMA.P_oeis_a136301

theorem OMA.solution : type_of% @OMA.S_oeis_a136301.main :=
  OMA.P_oeis_a136301.main_proof
