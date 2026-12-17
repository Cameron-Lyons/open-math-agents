import Mathlib.Data.List.Basic

/-!
# A new cardinal for the continuum, the same in two generic extensions

Source: https://mathoverflow.net/questions/368123 (Noah Schweber)
Credit: @Cameron-Lyons

Yes to both questions. Use countably many infinite blocks. Independently
in each generic omit an unordered pair per block and give every other
place a Cohen real. Also collapse the original reals to a sequence.

The theorem gives three criteria for this construction. The first two
are forcing calculations with externally indexed positions. The third
is applied internally in the product extension. See the accompanying
proof for the determinacy-preserving ground construction, the names and
the interpretation of these criteria. The original first question on
its own also follows from Paul Larson's https://mathoverflow.net/a/392486.
For a related example with atoms see Harry West's
https://mathoverflow.net/a/396375.
-/

namespace OMA.S_mo_368123

/-! After choosing the omitted pairs, externally number the remaining
positions in each block. A finite assignment of label bits. -/
structure Patch where
  val : ℕ → ℕ → ℕ → Bool → Prop
  bounded : ∃ m, ∀ i j k b, val i j k b → i < m ∧ j < m ∧ k < m
  unique : ∀ i j k b c, val i j k b → val i j k c → b = c

def Overlap (n : ℕ) (p q : Patch) : Prop :=
  ∀ i j k b c, p.val i j k b → q.val i j k c → i < n → j < n → b = c

def Fits (p q : Patch) : Prop :=
  ∀ i j k b c, p.val i j k b → q.val i j k c → b = c

structure Motion (n : ℕ) where
  map : ℕ → ℕ → ℕ
  twice : ∀ i j, map i (map i j) = j
  fixes : ∀ i j, i < n → j < n → map i j = j
  small : ∃ m, ∀ i j, m ≤ i ∨ m ≤ j → map i j = j

def Moved {n : ℕ} (σ : Motion n) (p q : Patch) : Prop :=
  ∀ i j k b, q.val i j k b ↔ p.val i (σ.map i j) k b

/-- Decisions about one bit, allowing restrictions of a common
collapse condition. The two outside relations can differ. -/
def Projection : Prop :=
  ∀ (n : ℕ) (B C : Patch → Bool → Prop),
    (∀ (σ : Motion n) p q b, Moved σ p q → B p b → B q b) →
    (∀ p q b c, B p b → C q c → Fits p q → b = c) →
    ∀ p q b c, B p b → C q c → Overlap n p q → b = c

/-! For the obstruction, display just one fresh block. We use the
conditions where both generics omit the same unordered pair there.
A trace includes both factors, indexed by Bool. -/
structure Block where
  hole : ℕ → Prop
  pair : ∃ a b, a ≠ b ∧ ∀ i, hole i ↔ i = a ∨ i = b
  val : Bool → ℕ → ℕ → Bool → Prop
  bounded : ∃ m, ∀ g i k b, val g i k b → i < m ∧ k < m
  unique : ∀ g i k b c, val g i k b → val g i k c → b = c
  visible : ∀ g i k b, val g i k b → ¬ hole i

def interchange (a b i : ℕ) : ℕ := if i = a then b else if i = b then a else i

def Shift (a b : ℕ) (p q : Block) : Prop :=
  (∀ i, q.hole i ↔ p.hole (interchange a b i)) ∧
  ∀ g i k c, q.val g i k c ↔ p.val g (interchange a b i) k c

def Compatible (p q : Block) : Prop :=
  (∀ i, p.hole i ↔ q.hole i) ∧
  ∀ g i k b c, p.val g i k b → q.val g i k c → b = c

/-- T ranges over preparatory conditions, D over the rest of the
product on a fixed cone and Z over names for old elements. Membership
and equality of these old elements use T alone. The output is a real.
Label says the output is the left-hand real at a given place.
Bit says one particular bit of the output has been decided. -/
structure Candidate (T D Z : Type) where
  stronger : T → T → Prop
  mem : T → Z → Prop
  eq : T → Z → Z → Prop
  label : T → D → Block → ℕ → Z → Prop
  bit : T → D → Block → Z → ℕ → Bool → Prop
  trans : ∀ u v w, stronger w v → stronger v u → stronger w u
  refl : ∀ t, stronger t t
  persist : ∀ t u z, stronger u t → mem t z → mem u z
  down : ∀ t u d p i z, stronger u t → label t d p i z → label u d p i z
  downBit : ∀ t u d p z k c, stronger u t → bit t d p z k c → bit u d p z k c
  covers : ∀ a b i : ℕ, a ≠ b → i ≠ a → i ≠ b →
    ∃ t d, ∃ p : Block, ∃ z, (∀ j, p.hole j ↔ j = a ∨ j = b) ∧ label t d p i z
  domain : ∀ t d p i z, label t d p i z → mem t z
  single : ∀ t d p q i j z w, Compatible p q → label t d p i z → label t d q j w →
    eq t z w → i = j
  injective : ∀ t d p i z w, label t d p i z → label t d p i w → eq t z w
  consistent : ∀ t d p z w k b c, bit t d p z k b → bit t d p w k c → eq t z w → b = c
  separate : ∀ t z w, mem t z → mem t w → (∀ u, stronger u t → ¬ eq u z w) →
    ∀ a b : ℕ, a ≠ b → ∃ u d, ∃ p : Block, ∃ k x y, stronger u t ∧ p.hole a ∧ p.hole b ∧
      bit u d p z k x ∧ bit u d p w k y ∧ x ≠ y
  /-- Lift the transposition, taking a common strengthening with
  the translated preparatory condition. -/
  lift : ∀ t a b, a ≠ b → ∃ u, ∃ σ : Z → Z, stronger u t ∧
    (∀ d p q i z, Shift a b p q → label t d p i z →
      label u d q (interchange a b i) (σ z)) ∧
    (∀ d p q z k x, Shift a b p q → bit t d p z k x → bit u d q (σ z) k x)

/-! Comparison inside the product extension. A is the set of places,
block is its partition, X is the real sort from one side and I indexes
the real codes from the collapse alone. -/
def EM := ∀ p : Prop, p ∨ ¬p

def UniqueValues := ∀ (U V : Type) (R : U → V → Prop),
  (∀ u, ∃! v, R u v) → ∃ f : U → V, ∀ u, R u (f u)

def Embeds (X Y : Type) := ∃ f : X → Y, Function.Injective f
def Same (X Y : Type) := ∃ f : X → Y, Function.Bijective f

structure OrderData (X : Type) where
  lt : X → X → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  tri : ∀ a b, lt a b ∨ a = b ∨ lt b a

structure Codes (I : Type) extends OrderData I where
  least : ∀ S : I → Prop, (∃ i, S i) → ∃ i, S i ∧ ∀ j, S j → ¬ lt j i
  tags : Embeds (ℕ × Bool) I

structure Side {A : Type} (block : A → ℕ) (I X : Type) where
  live : A → Prop
  two : ∀ a b c, ¬ live a → ¬ live b → ¬ live c →
    block a = block b → block b = block c → a = b ∨ a = c ∨ b = c
  label : {a // live a} → X
  distinct : Function.Injective label
  order : OrderData X
  pack : Embeds (List X × I) X
  read : List {a // live a} → I → X
  cover : ∀ x, ∃ s i, read s i = x
  /-- Intersection law for mutually generic finite Cohen tuples. -/
  meet : ∀ s t i j, read s i = read t j →
    ∀ u, (∀ a, a ∈ s → a ∈ t → a ∈ u) → ∃ k, read u k = read s i

theorem main :
    Projection ∧
    (∀ T D Z : Type, ¬ Nonempty (Candidate T D Z)) ∧
    (EM → UniqueValues → ∀ (A I X Y : Type) (block : A → ℕ),
      Codes I → Side block I X → Side block I Y → Same X Y) := by
  sorry

end OMA.S_mo_368123
