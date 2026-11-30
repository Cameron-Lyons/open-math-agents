import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Order.Antisymmetrization
import Mathlib.Tactic

/-! A filtered colimit in the category of partially ordered sets for eventual
domination. The absolute-value inequality is the usual Big-O extension at
zeros; on positive functions it is boundedness of the ratio on a tail.
Source question: https://mathoverflow.net/questions/215798 . -/
namespace TailColimit
open Filter Asymptotics
abbrev Fun := C(ℝ,ℝ)
def Bound (n : ℕ) (f g : Fun) : Prop := ∃ c : ℝ, 0≤c ∧ ∀ x : ℝ,(n:ℝ)≤x → |f x|≤c*|g x|
private theorem weak {n m : ℕ} (hn : n≤m) {f g : Fun} (h : Bound n f g) : Bound m f g := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,fun x hx => h x ((show (n:ℝ)≤m by exact_mod_cast hn).trans hx)⟩
private theorem reflB (n : ℕ) (f : Fun) : Bound n f f := ⟨1,by norm_num,fun _ _ => by simp⟩
private theorem transB {n : ℕ} {f g h : Fun} (a : Bound n f g) (b : Bound n g h) : Bound n f h := by
  obtain ⟨c,hc,hfg⟩ := a
  obtain ⟨d,hd,hgh⟩ := b
  exact ⟨c*d,mul_nonneg hc hd,fun x hx => (hfg x hx).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hgh x hx) hc)⟩

def relation (n : Option ℕ) (f g : Fun) : Prop :=
  match n with
  | some k => Bound k f g
  | none => ∃ k, Bound k f g

structure Raw (n : Option ℕ) where
  funVal : Fun

instance (n : Option ℕ) : Preorder (Raw n) where
  le a b := relation n a.funVal b.funVal
  le_refl a := by cases n with
                  | none => exact ⟨0,reflB _ _⟩
                  | some k => exact reflB _ _
  le_trans a b c h h' := by
    cases n with
    | some k => exact transB h h'
    | none =>
      obtain ⟨k,hk⟩ := h
      obtain ⟨l,hl⟩ := h'
      exact ⟨max k l,transB (weak (le_max_left k l) hk) (weak (le_max_right k l) hl)⟩

abbrev Stage (n : Option ℕ) := Antisymmetrization (Raw n) (·≤·)
def cls (n : Option ℕ) (f : Fun) : Stage n := toAntisymmetrization _ ⟨f⟩

def transition (n m : ℕ) (h : n≤m) : Stage (some n) →o Stage (some m) :=
  (show Raw (some n) →o Raw (some m) from ⟨fun x => ⟨x.funVal⟩,fun _ _ hx => weak h hx⟩).antisymmetrization

def inclusion (n : ℕ) : Stage (some n) →o Stage none :=
  (show Raw (some n) →o Raw none from ⟨fun x => ⟨x.funVal⟩,fun _ _ hx => ⟨n,hx⟩⟩).antisymmetrization

theorem cocone (n m : ℕ) (h : n≤m) (x : Stage (some n)) :
    inclusion m (transition n m h x)=inclusion n x := by
  induction x using Antisymmetrization.ind
  rfl

theorem colimit {P : Type*} [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P)
    (compatible : ∀ n m (h : n≤m) x, F m (transition n m h x)=F n x) :
    ∃! u : Stage none →o P, ∀ n x,u (inclusion n x)=F n x := by
  let e (f : Fun) := F 0 (cls (some 0) f)
  have atStage (k : ℕ) (f : Fun) : e f=F k (cls (some k) f) :=
    (compatible 0 k (Nat.zero_le _) (cls (some 0) f)).symm
  have mon {f g : Fun} (h : relation none f g) : e f≤e g := by
    obtain ⟨k,hk⟩ := h
    rw [atStage k f,atStage k g]
    exact (F k).monotone (show cls (some k) f≤cls (some k) g from hk)
  let ufun : Stage none → P := Quotient.lift (fun x : Raw none => e x.funVal)
    (fun _ _ h => le_antisymm (mon h.1) (mon h.2))
  let u : Stage none →o P := ⟨ufun,by
    intro x y
    induction x using Antisymmetrization.ind with
    | _ a =>
      induction y using Antisymmetrization.ind with
      | _ b => intro h; exact mon (show relation none a.funVal b.funVal from h)⟩
  refine ⟨u,?_,?_⟩
  · intro n x
    induction x using Antisymmetrization.ind with
    | _ a => exact atStage n a.funVal
  · intro v hv
    apply OrderHom.ext
    funext x
    induction x using Antisymmetrization.ind with
    | _ a => exact hv 0 (cls (some 0) a.funVal)

theorem bigO_iff (f g : Fun) : (f:ℝ→ℝ) =O[atTop] (g:ℝ→ℝ) ↔ cls none f≤cls none g := by
  change _ ↔ ∃ n, Bound n f g
  rw [isBigO_iff]
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨r,hr⟩ := eventually_atTop.1 h
    obtain ⟨n,hn⟩ := exists_nat_ge r
    refine ⟨n,max c 0,le_max_right _ _,fun x hx => ?_⟩
    exact (hr x (hn.trans hx)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · rintro ⟨n,c,_,h⟩
    exact ⟨c,eventually_atTop.2 ⟨(n:ℝ),h⟩⟩

theorem global_representative {f : ℝ → ℝ} {s : ℝ} (hf : ContinuousOn f (Set.Ioi s)) :
    ∃ (g : Fun) (n : ℕ), ∀ x : ℝ, (n:ℝ)≤x → g x=f x := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  refine ⟨⟨fun x => f (max (n:ℝ) x), hf.comp_continuous (continuous_const.max continuous_id)
    (fun x => hn.trans_le (le_max_left _ _))⟩, n, ?_⟩
  intro x hx
  exact congrArg f (max_eq_right hx)

theorem transition_id (n : ℕ) (x : Stage (some n)) : transition n n le_rfl x=x := by
  induction x using Antisymmetrization.ind
  rfl

theorem transition_comp (n m k : ℕ) (hn : n≤m) (hm : m≤k) (x : Stage (some n)) :
    transition m k hm (transition n m hn x)=transition n k (hn.trans hm) x := by
  induction x using Antisymmetrization.ind
  rfl

/-- The first transition identifies functions distinguished at cutoff zero. -/
theorem first_transition_not_injective : ¬ Function.Injective (transition 0 1 (by decide)) := by
  let f : Fun := ⟨fun _ => 1,continuous_const⟩
  let g : Fun := ⟨fun x => min 1 |x|,continuous_const.min continuous_abs⟩
  have eqtail (x : ℝ) (hx : 1≤x) : g x=f x := by
    change min 1 |x|=1
    rw [abs_of_nonneg (by linarith),min_eq_left hx]
  have fg : Bound 1 f g := ⟨1,by norm_num,fun x hx => by rw [eqtail x (by exact_mod_cast hx),one_mul]⟩
  have gf : Bound 1 g f := ⟨1,by norm_num,fun x hx => by rw [eqtail x (by exact_mod_cast hx),one_mul]⟩
  intro hinj
  have he : cls (some 0) f=cls (some 0) g := hinj (le_antisymm
    (show cls (some 1) f≤cls (some 1) g from fg) (show cls (some 1) g≤cls (some 1) f from gf))
  obtain ⟨c,_,hc⟩ := (show Bound 0 f g from he.le)
  have h := hc 0 (by norm_num)
  norm_num [f,g] at h

#print axioms first_transition_not_injective
#print axioms colimit
#print axioms bigO_iff
#print axioms global_representative
end TailColimit
