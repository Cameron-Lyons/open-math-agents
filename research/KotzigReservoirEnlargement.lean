import research.KotzigSmallTreeOccupancy

/-! # Enlarging a product-marginal reservoir using fresh coins
The added set is a mask of the unused coordinates. Its own marginal and the
marginal of the enlarged reservoir are computed on the same probability space. -/
namespace KotzigReservoirEnlargement
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigThinning
variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

def flip (w : A → Bool) (i : A) := !(w i)
def addField (w m : A → Bool) (i : A) := w i || m i

theorem flip_law (ρ : Ω → ℝ) (W : Ω → A → Bool) (q : A → ℝ) (law : HasLaw ρ W q) :
    HasLaw ρ (fun w => flip (W w)) (fun i => 1-q i) := by
  classical
  let e : (A → Bool) ≃ (A → Bool) := ⟨flip,flip,fun w => by ext; simp [flip],fun w => by ext; simp [flip]⟩
  intro E
  rw [law (fun z => E (flip z))]
  unfold mass
  rw [← e.sum_comp (fun w => if E (flip w) then weight q w else 0)]
  apply sum_congr rfl
  intro w _
  have inv : flip (e w) = w := by ext; simp [e,flip]
  rw [inv]
  by_cases good : E w
  · simp only [good,if_true,weight]
    apply prod_congr rfl; intro i _
    cases b : w i <;> simp [e,flip,b]
  · simp [good]

theorem supplement (ρ : Ω → ℝ) (W : Ω → A → Bool) (q p : A → ℝ) (law : HasLaw ρ W q) :
    HasLaw (extend ρ p) (fun w => masked true (flip (W w.1)) w.2) (fun i => (1-q i)*p i) ∧
    HasLaw (extend ρ p) (fun w => addField (W w.1) w.2) (fun i => q i+(1-q i)*p i) := by
  let neg (w : Ω) := flip (W w)
  have l := flip_law ρ W q law
  refine ⟨by simpa using thin_law ρ neg (fun i => 1-q i) p l true,?_⟩
  have rest := thin_law ρ neg (fun i => 1-q i) p l false
  have up := flip_law (extend ρ p) _ _ rest
  have sets (w : Ω × (A → Bool)) : flip (masked false (neg w.1) w.2) = addField (W w.1) w.2 := by
    ext i; cases b : W w.1 i <;> cases m : w.2 i <;> simp [flip,masked,neg,addField,b,m]
  have rates' : (fun i => 1-(1-q i)*(if false = true then p i else 1-p i)) =
      (fun i => q i+(1-q i)*p i) := by funext i; simp; ring
  simpa only [sets,rates'] using up

theorem norm (ρ : Ω → ℝ) (W : Ω → A → Bool) (q : A → ℝ) (law : HasLaw ρ W q) :
    ∑ w, ρ w = 1 := by
  classical
  have sum := KotzigDegrees.cylinder q ∅
  have eq := law (fun _ => True)
  simpa [prob,mass,show (∑ w, weight q w) = 1 by simpa using sum] using eq

end KotzigReservoirEnlargement
