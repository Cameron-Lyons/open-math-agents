import OMAStatements.S_mo_106395

namespace OMA.S_mo_106395

variable {P I : Type} [Preorder P] {p q : P} {U : P → Prop}

theorem reg_up (h : p ≤ q) (hp : regularize U p) : regularize U q :=
  fun r hr => hp r (h.trans hr)

theorem avoids_up (h : p ≤ q) (hp : avoids U p) : avoids U q :=
  fun r hr => hp r (h.trans hr)

theorem reg_reg (U : P → Prop) : regularize (regularize U) = regularize U := by
  funext p
  apply propext
  constructor
  · intro h q hq
    obtain ⟨r,hr,hr'⟩ := h q hq
    obtain ⟨s,hs,hs'⟩ := hr' r le_rfl
    exact ⟨s,hr.trans hs,hs'⟩
  · intro h q hq
    exact ⟨q,le_rfl,reg_up hq h⟩

theorem forced_up {u : ℕ → P → Prop} {c : Code I} (h : p ≤ q)
    (hp : forces u c p) : forces u c q := by
  cases c <;> rw [forces] at hp ⊢
  · exact reg_up h hp
  · exact avoids_up h hp
  · exact reg_up h hp
  · exact reg_up h hp

theorem complement_join {J : Type} {u : ℕ → P → Prop} (f : J → Code I) :
    avoids (regularize (fun q => ∃ i, forces u (f i) q)) p ↔
    ∀ i, avoids (forces u (f i)) p := by
  constructor
  · intro h i q hq hv
    apply h q hq
    intro r hr
    exact ⟨r,le_rfl,i,forced_up hr hv⟩
  · intro h q hq hv
    obtain ⟨r,hr,i,hi⟩ := hv q le_rfl
    exact h i r (hq.trans hr) hi

theorem double_reg : avoids (avoids (regularize U)) p ↔ regularize U p := by
  constructor
  · intro h
    rw [← reg_reg U]
    intro q hq
    by_contra he
    exact h q hq (fun r hr hv => he ⟨r,hr,hv⟩)
  · intro h q hq hn
    exact hn q le_rfl (reg_up hq h)

theorem ev_one (x y : RealSeq) : ev x (singletonCode y : Code I) ↔ y = x := by
  rw [singletonCode,ev,ev]
  constructor
  · intro h
    funext n
    have hn := fun e => h (Exists.intro n e)
    cases hy : y n <;> cases hx : x n <;> simp_all [ev]
  · rintro rfl ⟨n,hn⟩
    cases hy : y n <;> simp [hy,ev] at hn

theorem ev_out (e : I → RealSeq) (x : RealSeq) :
    ev x (outside e) ↔ x ∉ Set.range e := by
  rw [outside,ev,ev]
  exact not_congr (exists_congr fun i => ev_one _ _)

theorem fresh_empty (x : RealSeq) : ¬ ev x fresh :=
  fun h => (ev_out id x).mp h ⟨x,rfl⟩

theorem force_one {u : ℕ → P → Prop} (x : RealSeq) :
    forces u (singletonCode x : Code I) p ↔ fixes u p x := by
  rw [singletonCode,forces,forces,complement_join,fixes]
  apply forall_congr'
  intro n
  cases hx : x n
  · simp [forces]
  · simp [forces,double_reg]

theorem force_fresh (u : ℕ → P → Prop) (p : P) :
    forces u fresh p ↔ ∀ q, p ≤ q → ∀ x, ¬ fixes u q x := by
  rw [fresh,outside,forces,forces,complement_join]
  constructor
  · intro h q hq x he
    exact h x q hq ((force_one x).mpr he)
  · intro h x q hq he
    exact h q hq x ((force_one x).mp he)

end OMA.S_mo_106395

namespace OMA.S_mo_106395

variable {P I : Type} [Preorder P] {u : ℕ → P → Prop} {p : P} {x : RealSeq}

theorem fixed_union {J : Type} (f : J → Code I)
    (he : ∀ i q, p ≤ q → (forces u (f i) q ↔ ev x (f i)))
    (q : P) (hq : p ≤ q) :
    regularize (fun r => ∃ i, forces u (f i) r) q ↔ ∃ i, ev x (f i) := by
  constructor
  · intro h
    obtain ⟨r,hr,i,hi⟩ := h q le_rfl
    exact ⟨i,(he i r (hq.trans hr)).mp hi⟩
  · rintro ⟨i,hi⟩ r hr
    exact ⟨r,le_rfl,i,(he i r (hq.trans hr)).mpr hi⟩

theorem fixed_truth (h : fixes u p x) (c : Code I) :
    ∀ q, p ≤ q → (forces u c q ↔ ev x c) := by
  induction c with
  | bit n =>
    intro q hq
    rw [forces,ev]
    have hn := h n
    cases hx : x n
    · simp [hx] at hn
      exact iff_of_false (hn q hq) (by decide)
    · simp [hx] at hn
      exact iff_of_true (reg_up hq hn) rfl
  | neg a ih =>
    intro q hq
    rw [forces,ev]
    exact ⟨fun hn he => hn q le_rfl ((ih q hq).mpr he),
      fun he r hr hv => he ((ih r (hq.trans hr)).mp hv)⟩
  | join f ih =>
    intro q hq
    rw [forces,ev]
    exact fixed_union f ih q hq
  | wide f ih =>
    intro q hq
    rw [forces,ev]
    exact fixed_union f ih q hq

theorem no_new_absolute (h : test P) : absolute P := by
  intro J c hc u p hp
  apply h u p
  rw [force_fresh]
  intro q hq x hx
  exact hc x ((fixed_truth hx c q le_rfl).mp (forced_up hq hp))

theorem absolute_test (h : absolute P) : test P := h _ fresh fresh_empty

theorem dist_test (h : omegaTwo P) : test P := by
  classical
  intro u p hp
  obtain ⟨q,hq,hd⟩ := h (fun n => regularize (u n)) (fun n => reg_reg _) p
  apply (force_fresh u p).mp hp q hq (fun n => decide (regularize (u n) q))
  intro n
  by_cases hn : regularize (u n) q
  · simp [hn]
  · simpa [hn] using (hd n).resolve_left hn

theorem test_dist (h : test P) : omegaTwo P := by
  intro U hU p
  by_contra hn
  apply h U p
  rw [force_fresh]
  intro q hq x hx
  refine hn ⟨q,hq,?_⟩
  intro n
  have he := hx n
  rw [hU n] at he
  cases hb : x n
  · exact Or.inr (by simpa [hb] using he)
  · exact Or.inl (by simpa [hb] using he)

end OMA.S_mo_106395

namespace OMA.S_mo_106395

open Order

variable {P I : Type} [Preorder P] {u : ℕ → P → Prop}

def hit (G : Ideal P) (U : P → Prop) : Prop := ∃ p ∈ G, U p

noncomputable def readBits (G : Ideal P) (u : ℕ → P → Prop) : RealSeq := by
  classical
  exact fun n => decide (hit G (regularize (u n)))

def resolves (G : Ideal P) (U : P → Prop) : Prop :=
  hit G U ∨ hit G (avoids U)

def queries (u : ℕ → P → Prop) : Code I → Set (P → Prop)
  | .bit _ => ∅
  | .neg a => insert (forces u a) (queries u a)
  | .join f => insert (fun q => ∃ n, forces u (f n) q) (⋃ n, queries u (f n))
  | .wide _ => ∅

theorem small_queries (u : ℕ → P → Prop) (c : Code I) (h : Ordinary c) :
    (queries u c).Countable := by
  induction c with
  | bit n => exact Set.countable_empty
  | neg a ih => exact Set.Countable.insert _ (ih h)
  | join f ih =>
    rw [queries]
    rw [Ordinary] at h
    exact Set.Countable.insert _ (Set.countable_iUnion fun n => ih n (h n))
  | wide f => exact False.elim h

theorem can_resolve (p : P) (S : Set (P → Prop)) (hs : S.Countable) :
    ∃ G : Ideal P, p ∈ G ∧ ∀ U ∈ S, resolves G U := by
  classical
  let := hs.toEncodable
  let D : S → Cofinal P := fun U =>
    ⟨{q | U.val q ∨ avoids U.val q},by
      intro q
      by_cases h : ∃ r, q ≤ r ∧ U.val r
      · obtain ⟨r,hr,hu⟩ := h
        exact ⟨r,Or.inl hu,hr⟩
      · exact ⟨q,Or.inr (fun r hr hu => h ⟨r,hr,hu⟩),le_rfl⟩⟩
  refine ⟨idealOfCofinals p D,mem_idealOfCofinals p D,?_⟩
  intro U hu
  obtain ⟨q,hq,hg⟩ := cofinal_meets_idealOfCofinals p D ⟨U,hu⟩
  rcases (show U q ∨ avoids U q from hq) with h|h
  · exact Or.inl ⟨q,hg,h⟩
  · exact Or.inr ⟨q,hg,h⟩

theorem truthful (G : Ideal P) (c : Code I) (hc : Ordinary c)
    (hg : ∀ U ∈ queries u c, resolves G U) :
    hit G (forces u c) ↔ ev (readBits G u) c := by
  classical
  induction c with
  | bit n => simp [ev,forces,readBits]
  | neg a ih =>
    rw [queries] at hg
    rw [ev,forces,← ih hc (fun U h => hg U (Set.mem_insert_of_mem _ h))]
    constructor
    · rintro ⟨p,hp,hn⟩ ⟨q,hq,hv⟩
      obtain ⟨r,_,hr,hr'⟩ := G.directed p hp q hq
      exact hn r hr (forced_up hr' hv)
    · exact fun h => (hg _ (Set.mem_insert _ _)).resolve_left h
  | join f ih =>
    rw [queries] at hg
    rw [Ordinary] at hc
    have he : ∀ n, hit G (forces u (f n)) ↔ ev (readBits G u) (f n) :=
      fun n => ih n (hc n) (fun U h =>
        hg U (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨n,h⟩)))
    rw [ev,forces]
    constructor
    · rintro ⟨p,hp,hp'⟩
      rcases hg _ (Set.mem_insert _ _) with ⟨q,hq,n,hn⟩|⟨q,hq,hv⟩
      · exact ⟨n,(he n).mp ⟨q,hq,hn⟩⟩
      · obtain ⟨r,_,hr,hr'⟩ := G.directed p hp q hq
        obtain ⟨s,hs,hs'⟩ := hp' r hr
        exact False.elim (hv s (hr'.trans hs) hs')
    · rintro ⟨n,hn⟩
      obtain ⟨p,hp,hv⟩ := (he n).mpr hn
      exact ⟨p,hp,fun q hq => ⟨q,le_rfl,n,forced_up hq hv⟩⟩
  | wide f => exact False.elim hc

theorem ordinary_absolute (c : Code I) (hc : Ordinary c) (h : ∀ x, ¬ ev x c)
    (u : ℕ → P → Prop) (p : P) : ¬ forces u c p := by
  intro hp
  obtain ⟨G,hg,hs⟩ := can_resolve p _ (small_queries u c hc)
  exact h _ ((truthful G c hc hs).mp ⟨p,hg,hp⟩)

end OMA.S_mo_106395

namespace OMA.S_mo_106395

/-- Finite binary strings presented by a length and an arbitrary continuation.
Equivalent conditions are exactly the presentations of the same string. -/
structure Cohen where
  len : ℕ
  seq : RealSeq

instance : Nonempty Cohen := ⟨⟨0,fun _ => false⟩⟩

instance : Preorder Cohen where
  le p q := p.len ≤ q.len ∧ ∀ n, n < p.len → q.seq n = p.seq n
  le_refl _ := ⟨le_rfl,fun _ _ => rfl⟩
  le_trans _ _ _ h g :=
    ⟨h.1.trans g.1,fun n hn => (g.2 n (lt_of_lt_of_le hn h.1)).trans (h.2 n hn)⟩

def addedBit (n : ℕ) (q : Cohen) := n < q.len ∧ q.seq n = true

def appendBit (q : Cohen) (b : Bool) : Cohen :=
  ⟨q.len+1,fun n => if n = q.len then b else q.seq n⟩

theorem append_ge (q : Cohen) (b : Bool) : q ≤ appendBit q b :=
  ⟨Nat.le_succ _,fun _ h => if_neg (Nat.ne_of_lt h)⟩

theorem always_new (p : Cohen) : forces addedBit fresh p := by
  rw [force_fresh]
  intro q _ x hx
  have hd := hx q.len
  cases hb : x q.len
  · simp [hb] at hd
    apply hd _ (append_ge q true)
    intro r hr
    refine ⟨r,le_rfl,lt_of_lt_of_le (Nat.lt_succ_self q.len) hr.1,?_⟩
    rw [hr.2 q.len (Nat.lt_succ_self q.len)]
    simp [appendBit]
  · simp [hb] at hd
    obtain ⟨r,hr,_,hr'⟩ := hd _ (append_ge q false)
    rw [hr.2 q.len (Nat.lt_succ_self q.len)] at hr'
    simp [appendBit] at hr'

end OMA.S_mo_106395

open OMA.S_mo_106395

theorem OMA.solution : type_of% @OMA.S_mo_106395.main := by
  exact ⟨fun _ => ev_out, fresh_empty, fun _ _ => force_fresh,
    fun _ _ => ⟨⟨fun h => no_new_absolute (dist_test h),
      fun h => test_dist (absolute_test h)⟩,⟨absolute_test,no_new_absolute⟩⟩,
    fun _ _ _ => ordinary_absolute, ⟨Cohen,inferInstance,inferInstance,addedBit,always_new⟩⟩
