import research.KotzigAffineAvoidance
import research.KotzigLeafMatching

/-! # Coordinates of the Case B two-colour path switcher

The five-edge cores in MPS Lemma 5.2 have increments
[c₁,a,b,-c,-d] and [c₂,d,c,-b,-a], where d=a+b-c-k and c₂=c₁+2k.
Their common endpoint is c₁+k. The finite avoidance argument works in the
odd cyclic group itself, with signed increments rather than integer lifts.
-/
namespace KotzigPathSwitchCoordinates
open Finset KotzigAffineAvoidance
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def linear (a b c : ℤ) (s : G) (x : G × G × G) : G :=
  a • x.1 + b • x.2.1 + c • x.2.2 + s

theorem fiber (a b c : ℤ) (s v : G)
    (unit : a=1 ∨ a= -1 ∨ b=1 ∨ b= -1 ∨ c=1 ∨ c= -1) :
    (univ.filter (fun x => linear a b c s x=v)).card ≤ (Fintype.card G)^2 := by
  rcases unit with h|h|h|h|h|h
  · apply first
    intro y z x x' eq
    simpa [linear,h] using eq
  · apply first
    intro y z x x' eq
    simpa [linear,h] using eq
  · apply second
    intro x z y y' eq
    simpa [linear,h] using eq
  · apply second
    intro x z y y' eq
    simpa [linear,h] using eq
  · apply third
    intro x y z z' eq
    simpa [linear,h] using eq
  · apply third
    intro x y z z' eq
    simpa [linear,h] using eq

def path (c k : G) (x : G × G × G) : Fin 6 → G :=
  ![0,c,c+x.1,c+x.1+x.2.1,c+x.1+x.2.1-x.2.2,c+k]

def alternative (c k : G) (x : G × G × G) : Fin 6 → G :=
  ![0,c+k+k,c+k+x.1+x.2.1-x.2.2,c+k+x.1+x.2.1,c+k+x.1,c+k]

def increments (k : G) (x : G × G × G) : Fin 4 → G :=
  ![x.1,x.2.1,x.2.2,x.1+x.2.1-x.2.2-k]

omit [Fintype G] [DecidableEq G] in
theorem edges (c k : G) (x : G × G × G) :
    (fun i : Fin 5 => path c k x i.succ-path c k x i.castSucc) =
      ![c,x.1,x.2.1,-x.2.2,-(increments k x 3)] ∧
    (fun i : Fin 5 => alternative c k x i.succ-alternative c k x i.castSucc) =
      ![c+k+k,increments k x 3,x.2.2,-x.2.1,-x.1] := by
  constructor <;> funext i <;> fin_cases i <;> simp [path,alternative,increments] <;> abel

theorem midpoint {n : ℕ} (c₁ c₂ : Fin (2*n+1)) :
    ∃ k, c₂=c₁+k+k := by
  have inj : Function.Injective (fun k : Fin (2*n+1) => k+k) :=
    fun _ _ eq => KotzigLeaf.midpoint_injective eq
  obtain ⟨k,hk⟩ := (Finite.surjective_of_injective inj) (c₂-c₁)
  change k+k=c₂-c₁ at hk
  exact ⟨k,by rw [add_assoc,hk]; abel⟩

end KotzigPathSwitchCoordinates
