import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-!
# The finitary partition principle and choice for finite sets

Source: https://mathoverflow.net/questions/512638 (Guozhen Shen)
Credit: @Cameron-Lyons

The proposed answer is negative, relative to consistency of ZF. Every finite
partition here means a partition into finite blocks, with no restriction on
the number of blocks. An injection in FPP need not select a member.

The metatheory has choice. The quantifiers over maps in FPP, ACfin and
choice for pairs range over graphs IN the interpretation. Finiteness is
absolute in the intended transitive interpretation. We verify separation
from the local diagram and interpretation data below. The accompanying
written proof constructs these data in a pure ZF symmetric extension.
The forcing theorem and the metamathematical consistency deduction are
outside this file.
-/

namespace OMA.S_mo_512638

structure Universe (U : Type) where
  mem : U → U → Prop
  up : U → U → U
  ext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y
  pair : ∀ x y z, mem z (up x y) ↔ z = x ∨ z = y

variable {U : Type} (M : Universe U)

def opair (x y : U) := M.up (M.up x x) (M.up x y)
def app (g x y : U) := M.mem (opair M x y) g
def MapOn (g B : U) : Prop :=
  (∀ x, M.mem x B → ∃! y, app M g x y) ∧
    ∀ p, M.mem p g → ∃ x y, M.mem x B ∧ p = opair M x y

def Selects (g B : U) : Prop :=
  MapOn M g B ∧ ∀ x y, M.mem x B → app M g x y → M.mem y x

def Family (B : U) : Prop :=
  ∀ b, M.mem b B → (∃ z, M.mem z b) ∧ {z | M.mem z b}.Finite

def Partition (X B : U) : Prop :=
  Family M B ∧
    (∀ z b, M.mem b B → M.mem z b → M.mem z X) ∧
      ∀ z, M.mem z X → ∃! b, M.mem b B ∧ M.mem z b

def ACfin := ∀ B, Family M B → ∃ g, Selects M g B

def ACtwo :=
  ∀ B, (∀ b, M.mem b B → ∃ v w, v ≠ w ∧ b = M.up v w) → ∃ g, Selects M g B

def FPP :=
  ∀ X B, Partition M X B → ∃ g, MapOn M g B ∧
    (∀ b z, M.mem b B → app M g b z → M.mem z X) ∧
    ∀ b c z, M.mem b B → M.mem c B → app M g b z → app M g c z → b = c

/-! ## The shift on labels

A point carries an injective chart indexed by T. Its finitely many visible
states can be prescribed above a given point by lifting through e.
The shift s fixes the e-subdiagram. -/

structure Shift where
  T : Type
  [mon : Monoid T]
  left : ∀ a b c : T, a * b = a * c → b = c
  cone : ∀ a b : T, a * b = 1 → a = 1
  e : T
  s : T
  proper : s ≠ 1
  se : s * e = e
  D : Type
  start : D
  root : D → T → D
  one : ∀ d, root d 1 = d
  mul : ∀ d a b, root d (a * b) = root (root d a) b
  inj : ∀ d, Function.Injective (root d)
  Col : Type
  State : Type
  see : D → Col → State
  run : State → T → State
  read : ∀ d t l, see (root d t) l = run (see d l) t
  lift : ∀ y, ∃ x, run x e = y ∧ run x s = x
  dense : ∀ (p : D) (L : Finset Col) (v : Col → State),
    (∀ l ∈ L, run (v l) e = see p l) →
      ∃ r, root r e = p ∧ ∀ l ∈ L, see r l = v l

instance shiftMon (C : Shift) : Monoid C.T := C.mon

def Shift.step (C : Shift) (z : C.D) := C.root z C.s
def EvenTail (C : Shift) (z w : C.D) :=
  ∃ i j : ℕ, C.step^[2*i] z = C.step^[2*j] w

structure Labels (C : Shift) where
  label : C.D → U
  inj : Function.Injective label
  cls : C.D → U
  members : ∀ z u, M.mem u (cls z) ↔ ∃ w, u = label w ∧ EvenTail C z w
  pairs : U
  blocks : ∀ b, M.mem b pairs ↔ ∃ z, b = M.up (cls z) (cls (C.step z))
  -- Separation applied to a graph and the labels on which it picks the first class.
  sep : ∀ g, ∃ S, ∀ z,
    M.mem (label z) S ↔ app M g (M.up (cls z) (cls (C.step z))) (cls z)
  -- Local decision for an arbitrary internal predicate, with finite column support.
  decision : ∀ S, ∃ (p : C.D) (L : Finset C.Col), ∀ r r' t,
    C.root r t = p → C.root r' t = p →
    (∀ l ∈ L, C.see r l = C.see r' l) →
    (M.mem (label r) S ↔ M.mem (label r') S)


/-! ## A component of the system of representing diagrams

We use the initial chart of the component. Its positions are T. The
position of q is a and the position of the old base p is a * e. The
path of contractions n is cofinal in the prescribed ideal. Values in
the interpretation are used as names for the evaluated symbolic values
at this chart. Only values with the specified least column list are
counted as available.

The external wellorder is only used on the two exact fibers. It is the
order by least name at the initial chart of an orbit of components.
No wellorder of the internal sets is asserted to be internal.
-/

structure Frame (U : Type) where
  T : Type
  [mon : Monoid T]
  a : T
  e : T
  n : ℕ → T
  G : Type
  [grp : Group G]
  move : G → U → U
  ident : ∀ z, move 1 z = z
  prod : ∀ g h z, move (g * h) z = move g (move h z)
  -- The right action on the direct limit of positions.
  S : Type
  o : S
  turn : S → G → S
  unit : ∀ v, turn v 1 = v
  compose : ∀ v g h, turn (turn v g) h = turn v (g * h)
  free : Function.Injective (turn o)
  -- One birth per stabilizer subgroup, using its orbit on letters.
  mark : Set G → S → T
  -- States of the finite tuple, and their direct-limit classes.
  L : Type
  [fin : Finite L]
  C : Type
  paint : T → L → C
  V : Type
  germ : T → L → V
  act : V → G → V
  available : T → U → Prop
  paste : T → ℕ → U → U
  before : U → U → Prop

instance frameMon (D : Frame U) : Monoid D.T := D.mon
instance frameGrp (D : Frame U) : Group D.G := D.grp
instance frameFin (D : Frame U) : Finite D.L := D.fin

namespace Frame

variable (D : Frame U)

def p := D.a * D.e
def cut (v : D.T) := ∃ i, v ∣ D.n i
def exactAt (z : U) := ∀ v, v ∣ D.a → (D.available v z ↔ D.cut v)
def quiet := D.cut D.a
def fixes (b : U) : Set D.G := {g | D.move g b = b}

/-- Only require probes for subgroups actually occurring. The full
forcing extension may contain other subsets of the ground group. -/
def groupLike (H : Set D.G) :=
  1 ∈ H ∧ (∀ g h, g ∈ H → h ∈ H → g * h ∈ H) ∧
    (∀ g, g ∈ H → g⁻¹ ∈ H) ∧ ∃ b, H = D.fixes b

def together (H : Set D.G) (g h : D.G) := ∃ k ∈ H, g * k = h
def slot (H : Set D.G) (g : D.G) := D.mark H (D.turn D.o g)
def copies (t : D.T) (i : ℕ) := D.paint (t * D.n i) = D.paint (D.n i)

def meetBase (u v : D.T) :=
  ∀ w, u ∣ w → v ∣ w → D.p ∣ w

/-- Positions at one insertion. The relations before taking the letter
quotient are expressed by the right action on S. The same insertion
acts on the state classes by choosing an element of the orbit. -/
structure Probe : Prop where
  classEq : ∀ H, D.groupLike H → ∀ x y,
    D.mark H x = D.mark H y ↔ ∃ h ∈ H, D.turn x h = y
  path : ∀ H, D.groupLike H → ∀ g i, D.n i ∣ D.slot H g
  gate : ∀ H, D.groupLike H → ∀ g, D.slot H g * D.p = D.p
  exitCone : ∀ H, D.groupLike H → ∀ g v, v ∣ D.a → ¬D.cut v →
    D.meetBase (D.slot H g) v
  letters : ∀ H, D.groupLike H → ∀ g h, D.slot H g ≠ D.slot H h →
    D.meetBase (D.slot H g) (D.slot H h)
  births : ∀ H J, D.groupLike H → D.groupLike J → H ≠ J → ∀ g h,
    D.meetBase (D.slot H g) (D.slot J h)
  fixed : ∀ l g, D.act (D.germ 1 l) g = D.germ 1 l
  orbit : ∀ H, D.groupLike H → ∀ l,
    ∃ h ∈ H, D.germ (D.slot H 1) l = D.act (D.germ 1 l) h
  directLimit : ∀ l t u, D.germ t l = D.germ u l →
    ∃ i, ∀ j ≥ i, D.paint (t * D.n j) l = D.paint (u * D.n j) l

/-- Structural input on the component. The lifting test uses only
finitely many copies at a time and has no fixed bound on fiber size.
The old root and the chart over which the component is formed are
different, even for a principal ideal. -/
structure Local (X B : U) : Prop extends D.Probe where
  bounded : ∀ i, D.n i ∣ D.a
  quietGroup : D.quiet → ∀ g : D.G, g = 1
  order : ∀ P : U → Prop, (∃ z, P z) →
    ∃! z, P z ∧ ∀ w, P w → D.before z w
  upward : ∀ u v z, u ∣ v → v ∣ D.p → D.available v z → D.available u z
  descent : ∀ u v z, D.meetBase u v → D.available u z →
    D.available v z → D.available D.p z
  -- The block of an available point is uniquely specified.
  image : ∀ b z, M.mem b B → M.mem z b → ∀ v, v ∣ D.a →
    D.available v z → D.available v b
  -- Many copies over a smaller diagram. Coinciding copies descend to
  -- that diagram, and each transport reflects availability there.
  repeatOver : ∀ b z, M.mem b B → M.mem z b → ∀ v, v ∣ D.a →
    D.available v b → ∀ k : ℕ, ∃ w : Fin k → U,
      (∀ i, M.mem (w i) b) ∧
      (∀ i j, i ≠ j → w i = w j → D.available v (w i)) ∧
      (∀ i, D.available v (w i) → D.available v z)
  transport : ∀ g z, D.exactAt z → (M.mem z X ∨ M.mem z B) →
    D.exactAt (D.move g z) ∧
    (M.mem (D.move g z) X ↔ M.mem z X) ∧
    (M.mem (D.move g z) B ↔ M.mem z B)
  -- Translation to another chart at the same position of p.
  copyTo : ∀ t, t * D.p = D.p → ∀ i, D.copies t i → ∀ z,
    M.mem z X → D.available (D.n i) z →
    M.mem (D.paste t i z) X ∧
    D.available (t * D.n i) (D.paste t i z) ∧
    (D.available D.p (D.paste t i z) → D.available D.p z)
  reflectEq : ∀ t, t * D.p = D.p → ∀ i, D.copies t i → ∀ z w,
    M.mem z X → M.mem w X → D.available (D.n i) z → D.available (D.n i) w →
    D.paste t i z = D.paste t i w → z = w
  shifted : ∀ H, D.groupLike H → ∀ g z, D.exactAt z → M.mem z X →
    D.available (D.slot H 1) z → D.available (D.slot H g) (D.move g z)
  pointwise : ∀ H, D.groupLike H → ∀ g z, D.exactAt z → M.mem z X →
    D.available (D.slot H 1) z → D.slot H g = D.slot H 1 → D.move g z = z

end Frame


/-! ## Interpretation of a uniform rule

The operations here are on relations, with no functionality, totality
or injectivity requirement. The last operation translates the second
coordinate into a copy. All shifts in the group are taken together
before inserting the relation in the graph name. -/

def Block (B : U) (D : Frame U) (b : U) := M.mem b B ∧ D.exactAt b
def Point (X : U) (D : Frame U) (z : U) := M.mem z X ∧ D.exactAt z

def First (P : ℕ → Prop) (n : ℕ) := P n ∧ ∀ j, P j → n ≤ j

def Marked (D : Frame U) (b z w : U) : Prop :=
  (D.quiet ∧ w = z) ∨
  (¬D.quiet ∧ ∃ i, First (D.copies (D.slot (D.fixes b) 1)) i ∧
    w = D.paste (D.slot (D.fixes b) 1) i z)

inductive Rule where
  | membership
  | union (r s : Rule)
  | intersection (r s : Rule)
  | diff (r s : Rule)
  | leastInRow (r : Rule)
  | representativeRows (r : Rule)
  | translate (r : Rule)

def Rule.eval (X B : U) (D : Frame U) : Rule → U → U → Prop
  | .membership, b, z => Block M B D b ∧ Point M X D z ∧ M.mem z b
  | .union r s, b, z => eval X B D r b z ∨ eval X B D s b z
  | .intersection r s, b, z => eval X B D r b z ∧ eval X B D s b z
  | .diff r s, b, z => eval X B D r b z ∧ ¬eval X B D s b z
  | .leastInRow r, b, z =>
      eval X B D r b z ∧ ∀ w, eval X B D r b w → D.before z w
  | .representativeRows r, b, z =>
      eval X B D r b z ∧ ∀ g, D.before b (D.move g b)
  | .translate r, b, w =>
      Point M X D w ∧ ∃ z, eval X B D r b z ∧ Marked D b z w

def Close (X B : U) (D : Frame U) (R : Rule) (b z : U) :=
  ∃ c w g, R.eval M X B D c w ∧ b = D.move g c ∧ z = D.move g w

structure Charts (X B : U) where
  I : Type
  chart : I → Frame U
  data : ∀ i, (chart i).Local M X B
  cover : ∀ b, M.mem b B → ∃ i, (chart i).exactAt b
  unique : ∀ z, M.mem z X ∨ M.mem z B → ∀ i j,
    (chart i).exactAt z → (chart j).exactAt z → i = j
  -- A single rule for every component. Only its group closure is used.
  graph : ∀ R : Rule, ∃ g, ∀ p, M.mem p g ↔
    ∃ i b z, p = opair M b z ∧ Close M X B (chart i) R b z

def Presented :=
  ∀ X B, Partition M X B → Nonempty (Charts M X B)

/-! ## Algebra used to build the interpretation

A direct system of left regular sets has transition t ↦ t*d i j
for i ≤ j. A countable group H acts on the right by sending the
generator at stage i to the position leg h i at stage idx h i.
The equations are only imposed in the direct limit of the regular
sets. In particular there is no freeness or fixed-point assumption
on a state action. -/

structure ProbeInput where
  T : Type
  [mon : Monoid T]
  d : ℕ → ℕ → T
  c : ℕ → T
  e : T
  idd : ∀ i, d i i = 1
  chain : ∀ i j k, i ≤ j → j ≤ k → d i j * d j k = d i k
  anchor : ∀ i j, i ≤ j → d i j * c j = c i
  H : Type
  [grp : Group H]
  leg : H → ℕ → T
  idx : H → ℕ → ℕ
  kept : ∀ h i, leg h i * c (idx h i) = c i
  compatible : ∀ h i j, i ≤ j → ∃ N, ∀ k ≥ N,
    leg h i * d (idx h i) k = d i j * (leg h j * d (idx h j) k)
  identity : ∀ i, ∃ N, ∀ k ≥ N, leg 1 i * d (idx 1 i) k = d i k
  compose : ∀ h g i, ∃ N, ∀ k ≥ N,
    leg h i * (leg g (idx h i) * d (idx g (idx h i)) k) =
      leg (h*g) i * d (idx (h*g) i) k
  X : Type
  zero : X
  run : X → T → X
  one : ∀ x, run x 1 = x
  mul : ∀ x t u, run (run x t) u = run x (t*u)
  onto : ∀ t, Function.Surjective (fun x => run x t)
  base : ∀ t, run zero t = zero

instance probeMon (W : ProbeInput) : Monoid W.T := W.mon
instance probeGrp (W : ProbeInput) : Group W.H := W.grp

namespace ProbeInput

variable (W : ProbeInput)

def same (x : W.X) (i : ℕ) (y : W.X) (j : ℕ) :=
  ∃ N, ∀ k ≥ N, W.run x (W.d i k) = W.run y (W.d j k)

def fixed (x : W.X) :=
  ∀ h, W.same (W.run x (W.leg h 0)) (W.idx h 0) x 0

/-- The action of the added letters pᵢ. These equations are precisely
the transition, group and exit relations of the probe, with b = c₀ e. -/
def ExtendsAction (p : ℕ → W.X → W.X) :=
  (∀ i j, i ≤ j → ∀ x, p i x = p j (W.run x (W.d i j))) ∧
  (∀ h i x, p i x = p (W.idx h i) (W.run x (W.leg h i))) ∧
  (∀ i x, W.run (p i x) (W.c 0 * W.e) = W.run x (W.c i * W.e)) ∧
  (∀ i, p i W.zero = W.zero) ∧
  (∀ x, W.fixed x → W.same (p 0 x) 0 x 0)

end ProbeInput

/-- Right translation on a function space. To extend an old action
embed x as the function t ↦ x t, and keep just the subact generated
by the old states and the required solutions. -/
def readAt {T X : Type} [Monoid T] (f : T → X) (v : T) : T → X :=
  fun t => f (v*t)

def StateTools :=
  ∀ (T X : Type) [Monoid T], Nonempty X →
  (∀ a b c : T, a*b = a*c → b = c) →
  (∀ (I : Type) (u : I → T) (x : I → T → X),
    (∀ i j a b, u i * a = u j * b → x i a = x j b) →
    ∃ z : T → X, ∀ i, readAt z (u i) = x i) ∧
  (∀ s e : T, s * e = e → ∀ y : T → X,
    ∃ z, readAt z s = z ∧ readAt z e = y)


theorem main :
    StateTools ∧
    (∀ W : ProbeInput, ∃ p, W.ExtendsAction p) ∧
    (∀ (U : Type) (M : Universe U), ACfin M → FPP M) ∧
    (∀ (U : Type) (M : Universe U), Presented M → FPP M) ∧
    (∀ (U : Type) (M : Universe U) (C : Shift),
      Labels M C → ¬ACtwo M ∧ ¬ACfin M) ∧
    (∀ (U : Type) (M : Universe U) (C : Shift),
      Presented M → Labels M C → FPP M ∧ ¬ACtwo M ∧ ¬ACfin M) := by
  sorry

end OMA.S_mo_512638
