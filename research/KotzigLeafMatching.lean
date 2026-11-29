import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Powerset

/-!
# Assigning distinct endpoints to prescribed leaf-edge colours

The Case A finishing step of Montgomery, Pokrovskiy and Sudakov asks for a
perfect rainbow matching from fixed anchors into an available vertex set.
After assigning one distinct colour to each anchor, the remaining choices
are its two signed endpoints. Hall's condition has a dual form: no set of
vertices can contain the entire candidate sets of more anchors than its
size. A pointwise bound of two on endpoint multiplicity suffices when both
signs at each anchor lie in the available vertex set.

Source: A proof of Ringel's conjecture, https://arxiv.org/abs/2001.02665 .
-/

namespace KotzigLeaf
open Finset

/-- Hall's condition in terms of candidate families trapped in a vertex set. -/
theorem representatives_iff {ι V : Type*} [Fintype ι] [DecidableEq V]
    (options : ι → Finset V) :
    (∃ f : ι ↪ V, ∀ i, f i ∈ options i) ↔
      ∀ U : Finset V, (univ.filter (fun i => options i ⊆ U)).card ≤ U.card := by
  classical
  constructor
  · rintro ⟨f,hf⟩ U
    let s := univ.filter (fun i => options i ⊆ U)
    have sub : s.image f ⊆ U := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hi).2 (hf i)
    simpa only [card_image_of_injective s f.injective] using card_le_card sub
  · intro h
    obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp (by
      intro s
      apply le_trans _ (h (s.biUnion options))
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩⟩)
    exact ⟨⟨f,inj⟩,hf⟩

/-- Exact reserve needed to survive the deletion of any b target vertices. -/
theorem robust_hall {ι V : Type*} [Finite ι] [DecidableEq V] (options : ι → Finset V) (b : ℕ) :
    (∀ D : Finset V, D.card ≤ b → ∃ f : ι ↪ V, ∀ i, f i ∈ options i ∧ f i ∉ D) ↔
      ∀ s : Finset ι, s.Nonempty → s.card + b ≤ (s.biUnion options).card := by
  classical
  constructor
  · intro robust s hs
    let U := s.biUnion options
    obtain ⟨D,hD,cardD⟩ := Finset.exists_subset_card_eq (min_le_right b U.card)
    obtain ⟨f,hf⟩ := robust D (cardD.trans_le (min_le_left _ _))
    have sub : s.image f ⊆ U \ D := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,(hf i).1⟩,(hf i).2⟩
    have h := card_le_card sub
    rw [card_image_of_injective _ f.injective] at h
    have sum := card_sdiff_add_card_eq_card hD
    have pos := Finset.card_pos.mpr hs
    change s.card + b ≤ U.card
    omega
  · intro expand D hD
    obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' (fun i => options i \ D)).mp (by
      intro s
      rcases s.eq_empty_or_nonempty with h|hne
      · simp [h]
      have bound := expand s hne
      have holes := card_le_card_sdiff_add_card (s:=s.biUnion options) (t:=D)
      have equal : (s.biUnion options) \ D = s.biUnion (fun i => options i \ D) := by
        ext v
        simp only [mem_biUnion, mem_sdiff]
        constructor
        · rintro ⟨⟨i,hi,hv⟩,fresh⟩
          exact ⟨i,hi,hv,fresh⟩
        · rintro ⟨i,hi,hv,fresh⟩
          exact ⟨⟨i,hi,hv⟩,fresh⟩
      rw [← equal]
      omega)
    exact ⟨⟨f,inj⟩,fun i => mem_sdiff.mp (hf i)⟩

/-- Lower degree on the left and the same upper degree on the right imply Hall. -/
theorem representatives_of_degrees {ι V : Type*} [Fintype ι] [DecidableEq V]
    (options : ι → Finset V) {d : ℕ} (pos : 0 < d)
    (left : ∀ i, d ≤ (options i).card)
    (right : ∀ v, (univ.filter (fun i => v ∈ options i)).card ≤ d) :
    ∃ f : ι ↪ V, ∀ i, f i ∈ options i := by
  classical
  apply (representatives_iff options).mpr
  intro U
  let s := univ.filter (fun i => options i ⊆ U)
  apply Nat.le_of_mul_le_mul_right (c:=d) _ pos
  apply card_mul_le_card_mul (fun i v => v ∈ options i)
  · intro i hi
    apply (left i).trans
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hi).2 hv,hv⟩
  · intro v _
    apply le_trans _ (right v)
    exact card_le_card (filter_subset_filter _ (s.subset_univ))

/-- Positive representatives of the n undirected colours in the cyclic host. -/
def step {n : ℕ} (c : Fin n) : Fin (2*n+1) := ⟨c.val+1, by omega⟩

theorem step_ne_neg {n : ℕ} (c d : Fin n) : step c ≠ -step d := by
  have hn : step d ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [step] at this
  intro h
  have val := congrArg Fin.val h
  rw [Fin.val_neg, if_neg hn] at val
  change c.val+1 = 2*n+1-(d.val+1) at val
  omega

private theorem step_inj {n : ℕ} {c d : Fin n} (h : step c = step d) : c = d :=
  Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

def endpoints {n : ℕ} (a : Fin (2*n+1)) (c : Fin n) : Finset (Fin (2*n+1)) :=
  {a + step c, a - step c}

theorem endpoints_card {n : ℕ} (a : Fin (2*n+1)) (c : Fin n) : (endpoints a c).card = 2 := by
  apply card_pair
  rw [sub_eq_add_neg]
  exact fun h => step_ne_neg c c (add_left_cancel h)

private theorem signed_difference {n : ℕ} {z a : Fin (2*n+1)} {c : Fin n} (h : z ∈ endpoints a c) :
    z-a = step c ∨ z-a = -step c := by
  simp only [endpoints, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl <;> simp

private theorem signs_unique {n : ℕ} {x y : Fin (2*n+1)} {c d : Fin n}
    (hx : x = step c ∨ x = -step c) (hy : y = step d ∨ y = -step d)
    (same : x = y ∨ x = -y) : c = d := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases same with h|h
  all_goals try simp only [neg_neg, neg_inj] at h
  all_goals first | exact step_inj h | exact (step_ne_neg c d h).elim | exact (step_ne_neg d c h.symm).elim

/-- At a fixed anchor, different undirected colours give disjoint endpoint pairs. -/
theorem disjoint_endpoints {n : ℕ} (a : Fin (2*n+1)) {c d : Fin n} (h : c ≠ d) :
    Disjoint (endpoints a c) (endpoints a d) := by
  apply Finset.disjoint_left.mpr
  intro z hc hd
  exact h (signs_unique (signed_difference hc) (signed_difference hd) (Or.inl rfl))

/-- Removing an old target destroys both signs of at most half as many new
colours as there are removed targets. Already assigned colours are excluded first. -/
theorem available_pair {n : ℕ} (a : Fin (2*n+1)) (palette used : Finset (Fin n))
    (taken : Finset (Fin (2*n+1))) (room : 2*used.card + taken.card < 2*palette.card) :
    ∃ c ∈ palette, c ∉ used ∧ ∃ z ∈ endpoints a c, z ∉ taken := by
  classical
  let fresh := palette \ used
  have dis : (fresh : Set (Fin n)).PairwiseDisjoint (endpoints a) :=
    fun _ _ _ _ neq => disjoint_endpoints a neq
  have card : (fresh.biUnion (endpoints a)).card = fresh.card * 2 := by
    rw [Finset.card_biUnion dis]
    simp [endpoints_card]
  have spare := Finset.card_le_card_sdiff_add_card (s:=palette) (t:=used)
  change palette.card ≤ fresh.card + used.card at spare
  by_contra! no
  have sub : fresh.biUnion (endpoints a) ⊆ taken := by
    intro z hz
    obtain ⟨c,hc,hz⟩ := Finset.mem_biUnion.mp hz
    exact no c (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc).2 z hz
  have le := Finset.card_le_card sub
  rw [card] at le
  omega

/-- Simultaneous greedy choice of the colours and the leaf labels. At the ith
anchor, 2 times the number of colours with both signs free initially must exceed
3 times the number of earlier anchors. No bound on endpoint congestion is required. -/
theorem choose_colours_and_targets {n : ℕ} (m : ℕ) (anchor : Fin m → Fin (2*n+1))
    (palette : Fin m → Finset (Fin n)) (room : ∀ i, 3*i.val < 2*(palette i).card) :
    ∃ c : Fin m ↪ Fin n, ∃ z : Fin m ↪ Fin (2*n+1),
      ∀ i, c i ∈ palette i ∧ z i ∈ endpoints (anchor i) (c i) := by
  classical
  induction m with
  | zero =>
    exact ⟨⟨Fin.elim0,isEmptyElim⟩, ⟨Fin.elim0,isEmptyElim⟩, fun i => isEmptyElim i⟩
  | succ m ih =>
    obtain ⟨c,z,h⟩ := ih (fun i => anchor i.castSucc) (fun i => palette i.castSucc)
      (fun i => room i.castSucc)
    let last := Fin.last m
    let C := Finset.univ.image c
    let Z := Finset.univ.image z
    have cardC : C.card = m := by simp [C,Finset.card_image_of_injective _ c.injective]
    have cardZ : Z.card = m := by simp [Z,Finset.card_image_of_injective _ z.injective]
    have enough : 2*C.card + Z.card < 2*(palette last).card := by
      rw [cardC,cardZ]
      have hlast := room last
      change 3 * m < _ at hlast
      omega
    obtain ⟨colour,hcolour,newC,pos,hpos,newZ⟩ := available_pair (anchor last) (palette last) C Z enough
    have nc : colour ∉ Set.range c := by
      rintro ⟨i,rfl⟩
      exact newC (Finset.mem_image_of_mem c (Finset.mem_univ i))
    have nz : pos ∉ Set.range z := by
      rintro ⟨i,rfl⟩
      exact newZ (Finset.mem_image_of_mem z (Finset.mem_univ i))
    refine ⟨⟨Fin.snoc c colour,Fin.snoc_injective_of_injective c.injective nc⟩,
      ⟨Fin.snoc z pos,Fin.snoc_injective_of_injective z.injective nz⟩,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa [last] using And.intro hcolour hpos
    | cast i => simpa using h i

/-- When every anchor sees both signs of each colour in an m-colour palette,
any specified first ceiling(2m/3) anchors can be matched with fresh labels and
distinct prescribed-palette colours. The actual palettes may vary by anchor. -/
theorem match_two_thirds {n M : ℕ} (m : ℕ) (size : m ≤ (2*M+2)/3)
    (anchor : Fin m → Fin (2*n+1)) (palette : Fin m → Finset (Fin n))
    (enough : ∀ i, M ≤ (palette i).card) (pool : Finset (Fin (2*n+1)))
    (both : ∀ i, ∀ c ∈ palette i, endpoints (anchor i) c ⊆ pool) :
    ∃ c : Fin m ↪ Fin n, ∃ f : Fin m ↪ Fin (2*n+1),
      (∀ i, c i ∈ palette i ∧ f i ∈ pool ∧ f i ∈ endpoints (anchor i) (c i)) ∧
      ∀ i j, (f i - anchor i = f j - anchor j ∨ f i - anchor i = anchor j - f j) → i = j := by
  have room (i : Fin m) : 3*i.val < 2*(palette i).card := by
    have := enough i
    have := i.isLt
    omega
  obtain ⟨c,f,pick⟩ := choose_colours_and_targets m anchor palette room
  refine ⟨c,f,fun i => ⟨(pick i).1, both i (c i) (pick i).1 (pick i).2,(pick i).2⟩,?_⟩
  intro i j h
  apply c.injective
  apply signs_unique (signed_difference (pick i).2) (signed_difference (pick j).2)
  simpa only [neg_sub] using h

/-- A simultaneous rainbow completion with the precise signed-difference test used
by the open Case A step. The pool may, for example, be disjoint from the core. -/
theorem match_prescribed {ι : Type*} [Fintype ι] {n : ℕ}
    (anchor : ι → Fin (2*n+1)) (colour : ι ↪ Fin n) (pool : Finset (Fin (2*n+1)))
    (available : ∀ i, endpoints (anchor i) (colour i) ⊆ pool)
    (load : ∀ z, (univ.filter (fun i => z ∈ endpoints (anchor i) (colour i))).card ≤ 2) :
    ∃ f : ι ↪ Fin (2*n+1), (∀ i, f i ∈ pool ∧ f i ∈ endpoints (anchor i) (colour i)) ∧
      ∀ i j, (f i - anchor i = f j - anchor j ∨ f i - anchor i = anchor j - f j) → i = j := by
  obtain ⟨f,hf⟩ := representatives_of_degrees (fun i => endpoints (anchor i) (colour i))
    (by decide : 0 < 2) (fun i => (endpoints_card _ _).ge) load
  refine ⟨f,fun i => ⟨available i (hf i),hf i⟩, ?_⟩
  intro i j h
  apply colour.injective
  apply signs_unique (signed_difference (hf i)) (signed_difference (hf j))
  simpa only [neg_sub] using h

/-- The exact reservoir expansion needed to finish a prescribed set of colours
after any b vertex deletions. Only the surviving endpoints have to lie in the pool. -/
theorem robust_signed_matching {ι : Type*} [Fintype ι] {n : ℕ}
    (anchor : ι → Fin (2*n+1)) (colour : ι ↪ Fin n) (pool : Finset (Fin (2*n+1))) (b : ℕ) :
    (∀ D : Finset (Fin (2*n+1)), D.card ≤ b → ∃ f : ι ↪ Fin (2*n+1),
      (∀ i, f i ∈ pool ∧ f i ∉ D ∧ f i ∈ endpoints (anchor i) (colour i)) ∧
      ∀ i j, (f i - anchor i = f j - anchor j ∨ f i - anchor i = anchor j - f j) → i = j) ↔
    ∀ s : Finset ι, s.Nonempty → s.card + b ≤
      (s.biUnion (fun i => endpoints (anchor i) (colour i) ∩ pool)).card := by
  rw [← robust_hall]
  constructor
  · intro h D hD
    obtain ⟨f,hf,_⟩ := h D hD
    exact ⟨f,fun i => ⟨mem_inter.mpr ⟨(hf i).2.2,(hf i).1⟩,(hf i).2.1⟩⟩
  · intro h D hD
    obtain ⟨f,hf⟩ := h D hD
    have pick (i : ι) := mem_inter.mp (hf i).1
    refine ⟨f, fun i => ⟨(pick i).2,(hf i).2,(pick i).1⟩, ?_⟩
    intro i j he
    apply colour.injective
    apply signs_unique (signed_difference (pick i).1) (signed_difference (pick j).1)
    simpa only [neg_sub] using he

private theorem midpoint_injective {n : ℕ} {a b : Fin (2*n+1)} (h : a+a = b+b) : a = b := by
  have hh := congrArg Fin.val h
  simp only [Fin.val_add] at hh
  have mod : 2*a.val ≡ 2*b.val [MOD 2*n+1] := by simpa [Nat.ModEq, two_mul] using hh
  have cop : (2*n+1).Coprime 2 := Nat.coprime_two_right.mpr ⟨n,rfl⟩
  exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop mod).eq_of_lt_of_lt a.isLt b.isLt)

private theorem sum_endpoints {n : ℕ} (a : Fin (2*n+1)) (c : Fin n) :
    (endpoints a c).sum id = a+a := by
  have h : a+step c ≠ a-step c := by
    rw [sub_eq_add_neg]
    exact fun e => step_ne_neg c c (add_left_cancel e)
  simp only [endpoints, Finset.sum_pair h, id_eq]
  abel

/-- Every four prescribed leaf-edge colours at distinct anchors can be matched
if both signs are available. A family of four different unordered pairs has
at least as many vertices as pairs in every subfamily. -/
theorem four_anchors {ι : Type*} [Fintype ι] {n : ℕ} (size : Fintype.card ι ≤ 4)
    (anchor : ι ↪ Fin (2*n+1)) (colour : ι ↪ Fin n) :
    ∃ f : ι ↪ Fin (2*n+1), ∀ i, f i ∈ endpoints (anchor i) (colour i) := by
  classical
  let opts := fun i => endpoints (anchor i) (colour i)
  have inj : Function.Injective opts := by
    intro i j eq
    have h := congrArg (fun S : Finset (Fin (2*n+1)) => S.sum id) eq
    simp only [opts, sum_endpoints] at h
    exact anchor.injective (midpoint_injective h)
  obtain ⟨f,fi,pick⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp (by
    intro s
    let U := s.biUnion opts
    by_contra! small
    have hs := (Finset.card_le_univ s).trans size
    have hu : U.card < s.card := small
    have sub : s.image opts ⊆ U.powersetCard 2 := by
      intro S h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩, endpoints_card _ _⟩
    have count := card_le_card sub
    rw [card_image_of_injective _ inj, card_powersetCard] at count
    have all : ∀ r : Fin 4, (r:ℕ).choose 2 ≤ r := by decide
    have h := all ⟨U.card,by omega⟩
    exact (Nat.not_le_of_lt hu) (count.trans h))
  exact ⟨⟨f,fi⟩,pick⟩

/-- For any sufficiently large host, five distinct anchors with five different
prescribed colours can have only four possible targets in total. The four
targets are all different from the anchors. -/
theorem five_anchors_obstruction (n : ℕ) (hn : 10 ≤ n) :
    ∃ a : Fin 5 ↪ Fin (2*n+1), ∃ c : Fin 5 ↪ Fin n, ∃ U : Finset ℕ,
      U.card = 4 ∧ (∀ i, (a i).val ∉ U) ∧
      (∀ i, ∀ z ∈ endpoints (a i) (c i), z.val ∈ U) ∧
      ¬∃ f : Fin 5 ↪ Fin (2*n+1), ∀ i, f i ∈ endpoints (a i) (c i) := by
  let A (i : Fin 5) : ℕ := match i.val with | 0 => 1 | 1 => 4 | 2 => 10 | 3 => 5 | _ => 11
  let C (i : Fin 5) : ℕ := match i.val with | 0 => 0 | 1 => 3 | 2 => 9 | 3 => 2 | _ => 8
  let U : Finset ℕ := {0,2,8,20}
  have ta : ∀ i, A i ≤ 11 := by decide
  have tc : ∀ i, C i < 10 := by decide
  have ai : ∀ i j, A i = A j → i = j := by decide
  have ci : ∀ i j, C i = C j → i = j := by decide
  let a : Fin 5 ↪ Fin (2*n+1) := ⟨fun i => ⟨A i,by have := ta i; omega⟩,
    fun i j h => ai i j (congrArg Fin.val h)⟩
  let c : Fin 5 ↪ Fin n := ⟨fun i => ⟨C i,by have := tc i; omega⟩,
    fun i j h => ci i j (congrArg Fin.val h)⟩
  have tab : ∀ i, C i+1 ≤ A i ∧ A i+(C i+1) ≤ 20 ∧
      A i+(C i+1) ∈ U ∧ A i-(C i+1) ∈ U := by decide
  have pick (i) (z) (h : z ∈ endpoints (a i) (c i)) : z.val ∈ U := by
    obtain ⟨le,hi,plus,minus⟩ := tab i
    rcases (by simpa only [endpoints, mem_insert, mem_singleton] using h :
      z = a i + step (c i) ∨ z = a i - step (c i)) with rfl|rfl
    · rw [Fin.val_add_eq_of_add_lt (show A i+(C i+1) < 2*n+1 by omega)]
      exact plus
    · rw [Fin.sub_val_of_le (show step (c i) ≤ a i from le)]
      exact minus
  have card : U.card = 4 := by decide
  refine ⟨a,c,U,card,show ∀ i, A i ∉ U by decide,pick,?_⟩
  rintro ⟨f,ok⟩
  let labels := fun i => (f i).val
  have inj : Function.Injective labels := fun i j hh => f.injective (Fin.ext hh)
  have sub : Finset.univ.image labels ⊆ U := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact pick i _ (ok i)
  have bad := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,card] at bad
  omega

end KotzigLeaf
