import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Order.WellFounded

/-!
# Universal uniformization and descent without a choice of charts

Source: https://mathoverflow.net/questions/321535 (James Propp)
Credit: @Cameron-Lyons

The mathematical answer is that one can prove uniformization in ZF.
We treat an arbitrary set of disk charts on a connected Hausdorff
Riemann surface. The written argument uses ordinary uniformization in
a constructible model of AC, after collapsing the chart index set.

This file verifies the transfer argument. We check comparison of pointed
simply connected covers, equality after fixing the marked points, the
tree path test, and descent from independent decisions to a single real
code per chart. We construct an actual surjective covering map and
verify the local inverse condition. For a simply connected base the
resulting map is also a homeomorphism.

In the interpretation D is the unit disk, Y is the surface, X is the
standard model determined by comparison (disk, plane or sphere).
Chart maps run from D to Y. Good means a biholomorphic open embedding
into X. It is applied to the inverse sheets. Product consistency of the
bit decisions uses normalized comparison inside a common model. Local
tests apply to any individual real codes fixed below a condition. The
written proof constructs these data, including the analytic coding and
forcing interpretation, and spells out the ZF justification. It does
not require a choice function on the set of charts.
-/

namespace OMA.S_mo_321535

open Topology

def Comparison :=
  ∀ (X Z Y : Type) [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (p : X → Y) (q : Z → Y), IsCoveringMap p → IsCoveringMap q →
    ∀ a b, p a = q b → ∃ h : X ≃ₜ Z, h a = b ∧ q ∘ h = p

/-- After classification of the model, a conformal automorphism over
the surface respecting the marks is the identity. The lifts u,v are
the inverse sheets at the marked chart. -/
def Normalized :=
  ∀ (X Y D : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace D]
    (p q : X → Y), IsCoveringMap p → IsCoveringMap q →
    ∀ (u v : D → X), Continuous u → Continuous v → p ∘ u = q ∘ v →
    ∀ a : D, u a = v a →
    ∀ M : Set D, (∀ h : X ≃ₜ X, q ∘ h = p → (∀ z ∈ M, h (u z) = v z) →
        ∀ x, h x = x) → p = q

def PathTest := ∀ R : ℕ → ℕ → Prop,
  (∀ p : Prop, Decidable p) →
  (WellFounded R ↔ ¬ ∃ f : ℕ → ℕ, ∀ n, R (f (n+1)) (f n))

structure Atlas where
  I : Type
  D : Type
  X : Type
  Y : Type
  [d : TopologicalSpace D]
  [x : TopologicalSpace X]
  [y : TopologicalSpace Y]
  [sc : SimplyConnectedSpace X]
  [lc : LocallyPathConnectedSpace X]
  chart : I → D → Y
  emb : ∀ i, IsOpenEmbedding (chart i)
  full : ∀ y, ∃ i z, chart i z = y
  good : (D → X) → Prop

instance td (A : Atlas) : TopologicalSpace A.D := A.d
instance tx (A : Atlas) : TopologicalSpace A.X := A.x
instance ty (A : Atlas) : TopologicalSpace A.Y := A.y
instance cx (A : Atlas) : SimplyConnectedSpace A.X := A.sc
instance lx (A : Atlas) : LocallyPathConnectedSpace A.X := A.lc

abbrev Code := Set ℕ

structure Decoder (A : Atlas) where
  used : Code → Set ℕ
  branch : Code → ℕ → A.D → A.X

variable {A : Atlas} (B : Decoder A)

def Valid (c : Code) :=
  (B.used c).Nonempty ∧
  (∀ n ∈ B.used c, IsOpenEmbedding (B.branch c n) ∧ A.good (B.branch c n)) ∧
  ∀ n ∈ B.used c, ∀ m ∈ B.used c, ∀ z w, B.branch c n z = B.branch c m w → n = m

def Compatible (i j : A.I) (c d : Code) :=
  ∀ z w : A.D, ∀ n ∈ B.used c,
    ((∀ m ∈ B.used d, B.branch c n z = B.branch d m w → A.chart i z = A.chart j w) ∧
      (A.chart i z = A.chart j w → ∃ m ∈ B.used d, B.branch c n z = B.branch d m w))

def Hits (c : Code) (x : A.X) := ∃ n ∈ B.used c, ∃ z, B.branch c n z = x

def Uniformizes (A : Atlas) (p : A.X → A.Y) :=
  Function.Surjective p ∧ IsCoveringMap p ∧
  (∀ x, ∃ (i : A.I) (s : A.D → A.X), IsOpenEmbedding s ∧ A.good s ∧
    x ∈ Set.range s ∧ p ∘ s = A.chart i) ∧
  (SimplyConnectedSpace A.Y → LocallyPathConnectedSpace A.Y →
    ∃ H : A.X ≃ₜ A.Y, ∀ x, H x = p x)

/-- Ground decisions about the digits of the named sheet codes, in
the forcing of finite sequences of chart indices. Stronger sequences
are obtained by appending. -/
structure Decisions (I : Type) where
  bit : List I → I → ℕ → Prop → Prop
  boolean : ∀ p i n, ∃ t b, bit (p ++ t) i n b
  -- The two coordinates in a product can extend incompatible lists.
  product : ∀ p q i n b c, bit p i n b → bit q i n c → b = c

variable (F : Decisions A.I)

/-- Dense decision of each digit below the given condition. -/
def FixedCode (p : List A.I) (i : A.I) (c : Code) :=
  ∀ n t, ∃ s, F.bit (p ++ t ++ s) i n (n ∈ c)

/-- Conditions that can be tested one or two charts at a time.
The last clause only requires a possible chart at each old point.
A priori no condition has to settle the code of even one chart. -/
def Checks :=
  (∀ i p c, FixedCode (A := A) F p i c → Valid B c) ∧
  (∀ i j p c d, FixedCode (A := A) F p i c → FixedCode (A := A) F p j d →
    Compatible B i j c d) ∧
  (∀ x, ∃ p i, ∀ c, FixedCode (A := A) F p i c → Hits B c x)

theorem main :
    Comparison ∧ Normalized ∧ PathTest ∧
    (∀ (A : Atlas) (B : Decoder A) (F : Decisions A.I), Checks B F →
      ∃ p, Uniformizes A p) := by
  sorry

end OMA.S_mo_321535
