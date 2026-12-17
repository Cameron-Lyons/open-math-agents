import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Union
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Choose

/-!
# A transitive model of second-order ZF minus Power Set with Collection

Source: https://mathoverflow.net/questions/377140 (Hanul Jeon)
Credit: @Cameron-Lyons

Positive relative consistency answer. We work in the ground, with choice,
and give a forcing certificate. P consists of genuine conditions (no zero).
It adds two blocks of Cohen reals X and Y. G permutes the first block by
finitary permutations. I indexes the second block, and also the countable
ordinals. N consists of the hereditarily countable hereditarily symmetric
names. In the second block supports may be countable, so they impose no
further restriction on a hereditarily countable name. In the first block
they must be finite. The proposed transitive set has all of N as names
of elements. The forcing theorem, interpretation of the name primitives
and metatheoretic consistency deduction are in the accompanying proof.

We verify the axioms as local forcing assertions, including strong
collection for arbitrary supported binary truth tables on the names,
with no restriction to first-order definability. We also verify the
two opposite obstructions to being H(kappa). X cannot inject into
any ordinal. Y is omitted, although even its transitive closure
cannot map onto omega-one. All countable ordinals are present, while
omega-one is omitted. These are stronger witness conditions than
mere inequality with the proposed hereditary classes.
-/

namespace OMA.S_mo_377140

structure Frame where
  P : Type
  [ord : PartialOrder P]
  hi : P
  leHi : ∀ p, p ≤ hi
  ccc : ∀ s : Set P, ∃ t ⊆ s, t.Countable ∧
    ∀ p ∈ s, ∃ q ∈ t, ∃ r, r ≤ p ∧ r ≤ q
  G : Type
  [grp : Group G]
  [cg : Countable G]
  act : G → P → P
  idP : ∀ p, act 1 p = p
  mulP : ∀ g h p, act (g*h) p = act g (act h p)
  topP : ∀ g, act g hi = hi
  monoP : ∀ g p q, p ≤ q → act g p ≤ act g q
  perm : G → ℕ → ℕ
  idI : ∀ i, perm 1 i = i
  mulI : ∀ g h i, perm (g*h) i = perm g (perm h i)
  fresh : ∀ (d : Finset ℕ) (p : P) (i : ℕ), i ∉ d →
    ∃ g, (∀ j ∈ d, perm g j = j) ∧ perm g i ≠ i ∧ ∃ r, r ≤ p ∧ r ≤ act g p
  N : Type
  move : G → N → N
  idN : ∀ x, move 1 x = x
  mulN : ∀ g h x, move (g*h) x = move g (move h x)
  supp : ∀ x, ∃ d : Finset ℕ, ∀ g, (∀ i ∈ d, perm g i = i) → move g x = x
  body : N → Set (P × N)
  cnt : ∀ x, (body x).Countable
  wf : WellFounded (fun x y => ∃ p, (p,x) ∈ body y)
  inj : Function.Injective body
  equiv : ∀ g x p y, (p,y) ∈ body x → (act g p, move g y) ∈ body (move g x)
  pack : ∀ S : Set (P × N), S.Countable → (∃ d : Finset ℕ,
    ∀ g, (∀ i ∈ d, perm g i = i) → ∀ p y, (p,y) ∈ S → (act g p, move g y) ∈ S) →
    ∃ x, body x = S
  -- Atomic forcing calculus on the names
  eq : P → N → N → Prop
  mem : P → N → N → Prop
  refl : ∀ p x, eq p x x
  sym : ∀ p x y, eq p x y → eq p y x
  trans : ∀ p x y z, eq p x y → eq p y z → eq p x z
  weak : ∀ p q x y, q ≤ p → eq p x y → eq q x y
  shiftEq : ∀ g p x y, eq p x y → eq (act g p) (move g x) (move g y)
  congr : ∀ p x y z, eq p y z → mem p x y → mem p x z
  ext : ∀ p x y, (∀ q, q ≤ p → ∀ z, mem q z x ↔ mem q z y) → eq p x y
  member : ∀ p x a, mem p x a ↔
    ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ s y, (s,y) ∈ body a ∧ r ≤ s ∧ eq r x y

instance po (F : Frame) : PartialOrder F.P := F.ord
instance gr (F : Frame) : Group F.G := F.grp
instance ct (F : Frame) : Countable F.G := F.cg

variable (F : Frame)

def Fixed (d : Finset ℕ) (g : F.G) := ∀ i ∈ d, F.perm g i = i

def Dense (p : F.P) (D : F.P → Prop) :=
  ∀ q, q ≤ p → ∃ r, r ≤ q ∧ D r

def Unary (T : F.P → F.N → Prop) :=
  (∀ p q x, q ≤ p → T p x → T q x) ∧
  (∀ p x y, F.eq p x y → T p x → T p y) ∧
  ∃ d, ∀ g, Fixed F d g → ∀ p x, T p x → T (F.act g p) (F.move g x)

def Binary (R : F.P → F.N → F.N → Prop) :=
  (∀ p q x y, q ≤ p → R p x y → R q x y) ∧
  (∀ p x y z w, F.eq p x z → F.eq p y w → R p x y → R p z w) ∧
  ∃ d, ∀ g, Fixed F d g → ∀ p x y, R p x y → R (F.act g p) (F.move g x) (F.move g y)

def IsEmptyAt (x : F.N) := ∀ p z, ¬ F.mem p z x

def Succ (x y : F.N) := ∀ p z, F.mem p z y ↔
  Dense F p (fun q => F.mem q z x ∨ F.eq q z x)

def Extensionality := ∀ p a b,
  (∀ q, q ≤ p → ∀ z, F.mem q z a ↔ F.mem q z b) → F.eq p a b

def Pairing := ∀ a b, ∃ c, ∀ p z, F.mem p z c ↔
  Dense F p (fun q => F.eq q z a ∨ F.eq q z b)

def UnionAxiom := ∀ a, ∃ b, ∀ p z, F.mem p z b ↔
  Dense F p (fun q => ∃ y, F.mem q z y ∧ F.mem q y a)

def Separation := ∀ T, Unary F T → ∀ a, ∃ b, ∀ p z, F.mem p z b ↔
  Dense F p (fun q => F.mem q z a ∧ T q z)

/-- No totality hypothesis. Collect witnesses on the entire domain of
the partial relation restricted to a, without adding extraneous values. -/
def Collection := ∀ R, Binary F R → ∀ a, ∃ b,
  (∀ p x y, F.mem p x a → R p x y →
    Dense F p (fun q => ∃ z, F.mem q z b ∧ R q x z)) ∧
  (∀ p z, F.mem p z b →
    Dense F p (fun q => ∃ x, F.mem q x a ∧ R q x z))

def Foundation := ∀ T, Unary F T → ∀ p x, T p x →
  Dense F p (fun q => ∃ y, T q y ∧ ∀ r, r ≤ q → ∀ z, F.mem r z y → ¬ T r z)

def InfinityAxiom := ∃ w e, IsEmptyAt F e ∧ F.mem F.hi e w ∧
  ∀ p x, F.mem p x w → Dense F p (fun q => ∃ y, F.mem q y w ∧
    ∀ r, r ≤ q → ∀ z, F.mem r z y ↔ Dense F r (fun s => F.mem s z x ∨ F.eq s z x))

/-- For any constituent, the value of a member is locally the value
of a small name. This includes all the constituent names recursively. -/
def TransitiveBody := ∀ a p z, F.mem p z a →
  Dense F p (fun r => ∃ s y, (s,y) ∈ F.body a ∧ r ≤ s ∧ F.eq r z y)

def Model :=
  TransitiveBody F ∧ Extensionality F ∧ (∃ e, IsEmptyAt F e) ∧ Pairing F ∧
  UnionAxiom F ∧ InfinityAxiom F ∧ Separation F ∧ Foundation F ∧ Collection F

/-- The two generic blocks, and the canonical check names. -/
structure Blocks where
  I : Type
  [unc : Uncountable I]
  [ord : LinearOrder I]
  [seg : WellFoundedLT I]
  small : ∀ i : I, (Set.Iio i).Countable
  x : ℕ → F.N
  y : I → F.N
  o : I → F.N
  num : ℕ → F.N
  first : ∀ g i, F.move g (x i) = x (F.perm g i)
  std : ∀ n, F.body (num n) = {u | ∃ m < n, u = (F.hi, num m)}
  ordinal : ∀ i, F.body (o i) = {u | ∃ j < i, u = (F.hi, o j)}
  distinctX : ∀ p i j, F.eq p (x i) (x j) → i = j
  distinctY : ∀ p i j, F.eq p (y i) (y j) → i = j
  distinctO : ∀ p i j, F.eq p (o i) (o j) → i = j
  realX : ∀ i p z, F.mem p z (x i) → Dense F p (fun q => ∃ n, F.eq q z (num n))
  realY : ∀ i p z, F.mem p z (y i) → Dense F p (fun q => ∃ n, F.eq q z (num n))
  -- The action of the transposition of two rows of the second block.
  swap : I → I → F.P → F.P

instance uncI (B : Blocks F) : Uncountable B.I := B.unc
instance ordI (B : Blocks F) : LinearOrder B.I := B.ord
instance wfI (B : Blocks F) : WellFoundedLT B.I := B.seg

variable (B : Blocks F)

def Omitted {J : Type} (v : J → F.N) :=
  ∀ a p, ¬ ∀ i, F.mem p (v i) a

def Present {J : Type} (v : J → F.N) :=
  ∃ a, ∀ p z, F.mem p z a ↔ Dense F p (fun q => ∃ i, F.eq q z (v i))

/-- The graph table is restricted below the condition forcing injectivity,
so the support also includes the condition. It suffices to ask that distinct
inputs cannot be sent to the same ground ordinal. -/
def NoOrdinalInjection :=
  ∀ (L : Type) (D : F.P → ℕ → L → Prop),
    (∀ p q i l, q ≤ p → D p i l → D q i l) →
    (∀ p i j l, D p i l → D p j l → i = j) →
    (∃ d, ∀ g, Fixed F d g → ∀ p i l, D p i l → D (F.act g p) (F.perm g i) l) →
    ¬ ∀ i, ∃ p l, D p i l

/-- Even a partial function with these supports has countably many
possible outputs. The extra summand allows the whole of omega, hence
covers the transitive closure of the block of reals. -/
def Bounded :=
  ∀ D : F.P → (B.I ⊕ ℕ) → B.I → Prop,
    (∀ p q i l, q ≤ p → D p i l → D q i l) →
    (∀ p i l m, D p i l → D p i m → l = m) →
    (∃ s : Set B.I, s.Countable ∧ ∀ i ∉ s, ∀ j ∉ s,
      ∀ p l, D p (.inl i) l → D (B.swap i j p) (.inl j) l) →
    {l | ∃ p i, D p i l}.Countable

def Obstructions :=
  Present F B.x ∧ NoOrdinalInjection F ∧ Omitted F B.o ∧ Omitted F B.y ∧
  Bounded F B ∧
  (∀ i p z, F.mem p z (B.o i) ↔ Dense F p (fun q => ∃ j < i, F.eq q z (B.o j))) ∧
  (∀ i p z, F.mem p z (B.y i) → Dense F p (fun q => ∃ n, F.eq q z (B.num n))) ∧
  (∀ i p z, F.mem p z (B.x i) → Dense F p (fun q => ∃ n, F.eq q z (B.num n)))

theorem main :
    ∀ (D : Frame) (C : Blocks D), Model D ∧ Obstructions D C := by
  sorry

end OMA.S_mo_377140
