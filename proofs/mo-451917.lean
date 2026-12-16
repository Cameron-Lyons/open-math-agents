import OMAStatements.S_mo_451917

open OMA.S_mo_451917
namespace ManySizes

variable {X : Type}

/-- A sequence in a Dedekind-finite set takes only finitely many values.
If no finite initial segment suffices, pick successive least new indices. -/
theorem finite_range (d : ∀ P : Prop, Decidable P) (hd : DF X) (f : ℕ → X) :
    ∃ L : List X, ∀ n, f n ∈ L := by
  let _ : ∀ P : Prop, Decidable P := d
  by_cases yes : ∃ L : List X, ∀ n, f n ∈ L
  · exact yes
  have fresh (k : ℕ) : ∃ j, ∀ i ≤ k, f i ≠ f j := by
    by_cases good : ∃ j, ∀ i ≤ k, f i ≠ f j
    · exact good
    apply False.elim
    apply yes
    refine ⟨(List.range (k+1)).map f, fun j => ?_⟩
    by_cases hj : f j ∈ (List.range (k+1)).map f
    · exact hj
    exact False.elim (good ⟨j,fun i hi he => hj
      (List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),he⟩)⟩)
  let nextIndex (k : ℕ) := Nat.find (fresh k)
  have step (k : ℕ) : ∀ i ≤ k, f i ≠ f (nextIndex k) := Nat.find_spec (fresh k)
  let a : ℕ → ℕ := Nat.rec 0 (fun _ j => nextIndex j)
  have rise (n : ℕ) : a n < a (n+1) := by
    apply Nat.lt_of_not_ge
    intro le
    exact step (a n) (a (n+1)) le rfl
  have different (i j : ℕ) (lt : i < j) : f (a i) ≠ f (a j) := by
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero i lt)
    | succ j =>
      apply step (a j)
      have le : i ≤ j := Nat.le_of_lt_succ lt
      clear lt
      induction le with
      | refl => exact Nat.le_refl _
      | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (rise k))
  apply False.elim
  apply hd (fun n => f (a n))
  intro i j e
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (different i j lt e)
  · exact eq
  · exact False.elim (different j i gt e.symm)

/-- Diagonal enumeration of pairs of indices. -/
def advance : ℕ × ℕ → ℕ × ℕ
  | (0,j) => (j+1,0)
  | (i+1,j) => (i,j+1)

def diagonal : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => advance (diagonal n)

theorem visited (i j : ℕ) : ∃ n, diagonal n = (i,j) := by
  have sweep (i j : ℕ) (h : ∃ n, diagonal n = (i+j,0)) :
      ∃ n, diagonal n = (i,j) := by
    induction j generalizing i with
    | zero => exact h
    | succ j ih =>
      obtain ⟨n,hn⟩ := ih (i+1) (by rw [show i+1+j = i+(j+1) by omega]; exact h)
      exact ⟨n+1,by rw [diagonal,hn]; rfl⟩
  apply sweep
  generalize i+j = k
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := sweep 0 k (by rw [Nat.zero_add]; exact ih)
    exact ⟨n+1,by rw [diagonal,hn]; rfl⟩

theorem finite_alphabet (d : ∀ P : Prop, Decidable P)
    (hi : IsInfinite X) (hd : DF X) (f : ℕ → List X) :
    ∃ L : List X, ∀ n, f n ⊆ L := by
  obtain ⟨x,_⟩ := hi []
  let g (m : ℕ) := ((f (diagonal m).1)[(diagonal m).2]?).getD x
  obtain ⟨L,hL⟩ := finite_range d hd g
  refine ⟨L,?_⟩
  intro n y hy
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem hy
  obtain ⟨m,hm⟩ := visited n j
  have eg : g m = y := by
    unfold g
    rw [hm]
    change ((f n)[j]?).getD x = y
    rw [List.getElem?_eq_getElem hj,e]
    rfl
  exact eg ▸ hL m

/-- Delete one given letter from a list, keeping every other letter. -/
theorem remove {x : X} {L : List X} (hx : x ∈ L) :
    ∃ M : List X, M.length + 1 = L.length ∧ ∀ y ∈ L, y ≠ x → y ∈ M := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with e | h
    · refine ⟨L,rfl,?_⟩
      intro y hy ne
      exact (List.mem_cons.mp hy).resolve_left (fun he => ne (he.trans e.symm))
    · obtain ⟨M,hm,sub⟩ := ih h
      refine ⟨a::M,by rw [List.length_cons,List.length_cons,hm],?_⟩
      intro y hy ne
      rcases List.mem_cons.mp hy with he | ht
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons.mpr (.inr (sub y ht ne))

theorem nodup_bound {s L : List X} (nd : s.Nodup) (sub : s ⊆ L) :
    s.length ≤ L.length := by
  induction s generalizing L with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp nd
    obtain ⟨M,hm,keep⟩ := remove (x := a) (sub List.mem_cons_self)
    have tail : s ⊆ M := by
      intro y hy
      exact keep y (sub (List.mem_cons_of_mem a hy)) (fun e => h1 (e ▸ hy))
    rw [List.length_cons,← hm]
    exact Nat.succ_le_succ (ih h2 tail)

theorem strings (L : List X) (n : ℕ) :
    ∃ W : List (List X), ∀ s : List X, s.length ≤ n → s ⊆ L → s ∈ W := by
  induction n with
  | zero =>
    refine ⟨[[]],?_⟩
    rintro (_ | ⟨a,s⟩) h _
    · exact List.mem_cons_self
    · exact False.elim (Nat.not_succ_le_zero s.length h)
  | succ n ih =>
    obtain ⟨W,hW⟩ := ih
    refine ⟨[] :: L.flatMap (fun a => W.map (List.cons a)), ?_⟩
    rintro (_ | ⟨a,s⟩) h sub
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a,sub List.mem_cons_self,List.mem_map.mpr
          ⟨s,hW s (Nat.le_of_succ_le_succ h) (fun _ hs => sub (List.mem_cons_of_mem a hs)),rfl⟩⟩)

theorem finite_strings (d : ∀ P : Prop, Decidable P)
    (hi : IsInfinite X) (hd : DF X) (f : ℕ → List X) (nd : ∀ n, (f n).Nodup) :
    ∃ W : List (List X), ∀ n, f n ∈ W := by
  obtain ⟨L,hL⟩ := finite_alphabet d hi hd f
  obtain ⟨W,hW⟩ := strings L L.length
  exact ⟨W,fun n => hW _ (nodup_bound (nd n) (hL n)) (hL n)⟩

theorem no_injection (d : ∀ P : Prop, Decidable P) (L : List X)
    (f : ℕ → X) (h : ∀ n, f n ∈ L) (inj : Function.Injective f) : False := by
  induction L generalizing f with
  | nil => exact List.not_mem_nil (h 0)
  | cons a L ih =>
    let _ : ∀ P : Prop, Decidable P := d
    by_cases ha : ∃ n, f n = a
    · obtain ⟨k,hk⟩ := ha
      refine ih (fun i => f (k+1+i)) (fun i => ?_) (fun i j e => Nat.add_left_cancel (inj e))
      refine (List.mem_cons.mp (h (k+1+i))).resolve_left ?_
      intro he
      have hn : k+1+i = k := inj (he.trans hk.symm)
      exact Nat.ne_of_lt (Nat.lt_of_succ_le (Nat.le_add_right (k+1) i)) hn.symm
    · exact ih f (fun i => (List.mem_cons.mp (h i)).resolve_left
        (fun e => ha ⟨i,e⟩)) inj

/-- Encode a binary prefix by its numerical value, retaining its length. -/
def bits (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * bits b n + (b n).toNat

/-- Two strings of distinct letters. The first length is a prefix
length and the second ranges from zero through that prefix value. -/
def Cut (X : Type) (b : ℕ → Bool) :=
  {p : List X × List X // p.1.Nodup ∧ p.2.Nodup ∧ p.2.length ≤ bits b p.1.length}

theorem cut_df (d : ∀ P : Prop, Decidable P) (hi : IsInfinite X) (hd : DF X)
    (b : ℕ → Bool) : DF (Cut X b) := by
  intro f inj
  obtain ⟨U,hU⟩ := finite_strings d hi hd (fun n => (f n).val.1)
    (fun n => (f n).property.1)
  obtain ⟨V,hV⟩ := finite_strings d hi hd (fun n => (f n).val.2)
    (fun n => (f n).property.2.1)
  refine no_injection d (U.flatMap (fun u => V.map (Prod.mk u)))
    (fun n => (f n).val) (fun n => ?_) (fun i j e => inj (Subtype.ext e))
  exact List.mem_flatMap.mpr ⟨_,hU n,List.mem_map.mpr ⟨_,hV n,rfl⟩⟩

theorem word (hi : IsInfinite X) (n : ℕ) :
    ∃ l : List X, l.Nodup ∧ l.length = n := by
  induction n with
  | zero => exact ⟨[],List.nodup_nil,rfl⟩
  | succ n ih =>
    obtain ⟨l,nd,hl⟩ := ih
    obtain ⟨a,ha⟩ := hi l
    exact ⟨a::l,List.nodup_cons.mpr ⟨ha,nd⟩,by rw [List.length_cons,hl]⟩

theorem cut_infinite (hi : IsInfinite X) (b : ℕ → Bool) : IsInfinite (Cut X b) := by
  intro L
  have bound : ∃ n, ∀ x ∈ L, x.val.1.length < n := by
    induction L with
    | nil => exact ⟨0,fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons x L ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨x.val.1.length + 1 + n,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact Nat.lt_of_succ_le (Nat.le_add_right _ _)
      · exact Nat.lt_of_lt_of_le (hn y h) (Nat.le_add_left _ _)
  obtain ⟨n,hn⟩ := bound
  obtain ⟨w,nd,hw⟩ := word hi n
  let p : Cut X b := ⟨(w,[]),nd,List.nodup_nil,Nat.zero_le _⟩
  refine ⟨p,fun hp => ?_⟩
  have lt : w.length < n := hn p hp
  exact Nat.ne_of_lt lt hw

theorem growth {a b : ℕ → Bool} {m n : ℕ}
    (lt : bits a m < bits b m) (le : m ≤ n) : bits a n < bits b n := by
  induction le with
  | refl => exact lt
  | @step k _ ih =>
    rw [bits,bits]
    have ha : (a k).toNat ≤ 1 := by cases a k <;> decide
    omega

theorem comparable {a b : ℕ → Bool} {m : ℕ}
    (lt : bits a m < bits b m) (n : ℕ) : bits a n ≤ bits b n := by
  rcases Nat.le_total m n with le | le
  · exact Nat.le_of_lt (growth lt le)
  · exact Nat.le_of_not_lt fun h => Nat.not_lt_of_ge (Nat.le_of_lt lt) (growth h le)

theorem distinct_bits (d : ∀ P : Prop, Decidable P)
    {a b : ℕ → Bool} (hne : a ≠ b) :
    (∃ m, bits a m < bits b m) ∨ (∃ m, bits b m < bits a m) := by
  let _ : ∀ P : Prop, Decidable P := d
  by_cases h : ∃ m, bits a m < bits b m
  · exact Or.inl h
  by_cases g : ∃ m, bits b m < bits a m
  · exact Or.inr g
  have he (n : ℕ) : bits a n = bits b n :=
    Nat.le_antisymm (Nat.le_of_not_lt fun z => g ⟨n,z⟩) (Nat.le_of_not_lt fun z => h ⟨n,z⟩)
  apply False.elim
  apply hne
  funext n
  have e := he (n+1)
  rw [bits,bits,he n] at e
  have eq := Nat.add_left_cancel e
  cases ha : a n <;> cases hb : b n <;> rw [ha,hb] at eq <;> first | rfl | cases eq

/-- A strict inclusion of Dedekind-finite sets cannot be reversed. -/
theorem no_reverse {Y : Type} (hd : DF Y)
    (j : X → Y) (hj : Function.Injective j) (z : Y) (miss : ∀ x, j x ≠ z) :
    ¬ Embeds Y X := by
  rintro ⟨f,hf⟩
  let a : ℕ → Y := Nat.rec z (fun _ y => j (f y))
  apply hd a
  intro m n eq
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (miss (f (a n)) eq.symm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (miss (f (a m)) eq)
    | succ n => exact congrArg Nat.succ (ih (hf (hj eq)))

theorem smaller (d : ∀ P : Prop, Decidable P) (hi : IsInfinite X) (hd : DF X)
    {a b : ℕ → Bool} {m : ℕ} (lt : bits a m < bits b m) :
    Embeds (Cut X a) (Cut X b) ∧ ¬ Embeds (Cut X b) (Cut X a) := by
  let j : Cut X a → Cut X b := fun p =>
    ⟨p.val,p.property.1,p.property.2.1,Nat.le_trans p.property.2.2 (comparable lt _)⟩
  have hj : Function.Injective j := by
    intro p q e
    exact Subtype.ext (congrArg (fun t : Cut X b => t.val) e)
  obtain ⟨u,nu,hu⟩ := word hi m
  obtain ⟨v,nv,hv⟩ := word hi (bits b m)
  let z : Cut X b := ⟨(u,v),nu,nv,show v.length ≤ bits b u.length by rw [hu,hv]⟩
  refine ⟨⟨j,hj⟩,no_reverse (cut_df d hi hd b) j hj z ?_⟩
  intro p ep
  have h : p.val = (u,v) := congrArg (fun t : Cut X b => t.val) ep
  have le := p.property.2.2
  rw [h] at le
  change v.length ≤ bits a u.length at le
  rw [hv,hu] at le
  exact Nat.not_le.mpr lt le

def Isolates (S : ℕ → Type → Prop) (n : ℕ) (Y : Type) : Prop :=
  S n Y ∧ ∀ Z : Type, DF Z → Embeds Z Y → ¬ Embeds Y Z → ¬ S n Z

theorem unique_cut (d : ∀ P : Prop, Decidable P) (hi : IsInfinite X) (hd : DF X)
    {S : ℕ → Type → Prop} {n : ℕ} {a b : ℕ → Bool}
    (ha : Isolates S n (Cut X a)) (hb : Isolates S n (Cut X b)) : a = b := by
  let _ : ∀ P : Prop, Decidable P := d
  by_cases e : a = b
  · exact e
  rcases distinct_bits d e with ⟨m,lt⟩ | ⟨m,lt⟩
  · obtain ⟨j,h⟩ := smaller d hi hd lt
    exact False.elim (hb.2 _ (cut_df d hi hd a) j h ha.1)
  · obtain ⟨j,h⟩ := smaller d hi hd lt
    exact False.elim (ha.2 _ (cut_df d hi hd b) j h hb.1)

theorem weak_of_strong {S : ℕ → Type → Prop} (hd : DF X)
    (h : Strong S X) : Weak S X := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,(hn _ hd).mpr ⟨id,fun _ _ e => e⟩,
    fun Y hy _ ne s => ne ((hn _ hy).mp s)⟩

/-- Diagonalize against the relation of weak isolation, without
selecting formulas or enumerating cardinalities. -/
theorem obstruction (d : ∀ P : Prop, Decidable P) (X : Type)
    (hi : IsInfinite X) (hd : DF X) (S : ℕ → Type → Prop) :
    ∃ Y : Type, IsInfinite Y ∧ DF Y ∧ ¬ Weak S Y ∧ ¬ Strong S Y := by
  let bad (n : ℕ) := ∃ a : ℕ → Bool, Isolates S n (Cut X a) ∧ a n = false
  let b : ℕ → Bool := fun n => @ite Bool (bad n) (d _) true false
  have hw : ¬ Weak S (Cut X b) := by
    rintro ⟨n,hn⟩
    change Isolates S n (Cut X b) at hn
    let _ : Decidable (bad n) := d _
    by_cases e : bad n
    · have bit : b n = true := if_pos e
      obtain ⟨a,ha,h⟩ := e
      have eq := unique_cut d hi hd ha hn
      rw [eq,bit] at h
      cases h
    · exact e ⟨b,hn,if_neg e⟩
  have h := cut_df d hi hd b
  exact ⟨Cut X b,cut_infinite hi b,h,hw,fun hs => hw (weak_of_strong h hs)⟩

end ManySizes

theorem OMA.solution : type_of% @OMA.S_mo_451917.main := by
  exact ManySizes.obstruction
