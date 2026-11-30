import FormalConjecturesForMathlib.Computability.TuringMachine.BusyBeavers
import Mathlib.Tactic

/-! Classifiers on the second instruction of a five-state machine whose
first instruction is 0RB. A direction-preserving blank sweep and a closed
all-zero-write loop both exclude halting. -/
namespace BBSecond
open Turing Turing.BusyBeaver
abbrev TM := Machine (Fin 2) (Fin 5)
abbrev Config := Cfg (Fin 2) (Fin 5)
abbrev A0 (M : TM) := M 0 0 = some (some 1, Stmt.write 0 Dir.right)
def blank (q : Fin 5) : Config := ⟨some q,⟨0,default,default⟩⟩
def fresh (d : Dir) (q : Fin 5) (seen : ListBlank (Fin 2)) : Config :=
  match d with
  | .left => ⟨some q,⟨0,default,seen⟩⟩
  | .right => ⟨some q,⟨0,seen,default⟩⟩

private theorem zero_cons : (default : ListBlank (Fin 2)).cons 0 = default :=
  ListBlank.cons_head_tail (default : ListBlank (Fin 2))

theorem blank_step (M : TM) (q q' : Fin 5) (d : Dir)
    (h : M q 0 = some (some q', Stmt.write 0 d)) : M.step (blank q) = some (blank q') := by
  cases d <;> simp only [blank,Machine.step,h,Option.map_some,Tape.write,Tape.move,zero_cons] <;> rfl

theorem start (M : TM) (h : A0 M) : M.multiStep (Machine.init []) 1 = some (blank 1) :=
  blank_step M 0 1 .right h

theorem invariant (M : TM) (h : A0 M) (P : Config → Prop) (init : P (blank 1))
    (closed : ∀ c, P c → ∃ c', M.step c = some c' ∧ P c') : ¬ M.IsHalting := by
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  have trace (n : ℕ) : ∃ c, M.multiStep (Machine.init []) (n+1) = some c ∧ P c := by
    induction n with
    | zero => exact ⟨_,start M h,init⟩
    | succ n ih =>
      obtain ⟨c,hc,pc⟩ := ih
      obtain ⟨y,hy,py⟩ := closed c pc
      exact ⟨y,by rw [Machine.multiStep_succ,hc]; exact hy,py⟩
  intro n
  obtain ⟨c,hc,_⟩ := trace n
  rw [hc]; rfl

theorem sweep (M : TM) (h : A0 M) (d : Dir) (Q : Fin 5 → Prop) (one : Q 1)
    (next : ∀ q, Q q → ∃ q' a, M q 0 = some (some q', Stmt.write a d) ∧ Q q') : ¬ M.IsHalting := by
  apply invariant M h (fun c => ∃ q seen, Q q ∧ c = fresh d q seen)
  · exact ⟨1,default,one,by cases d <;> rfl⟩
  · rintro _ ⟨q,seen,hq,rfl⟩
    obtain ⟨q',a,step,hq'⟩ := next q hq
    refine ⟨fresh d q' (seen.cons a),?_,q',seen.cons a,hq',rfl⟩
    cases d <;> simp only [fresh,Machine.step,step,Option.map_some,Tape.write,Tape.move] <;> rfl

theorem blank_cycle (M : TM) (h : A0 M) (d : Dir)
    (b : M 1 0 = some (some 0, Stmt.write 0 d)) : ¬ M.IsHalting := by
  apply invariant M h (fun c => c = blank 0 ∨ c = blank 1) (Or.inr rfl)
  rintro c (rfl|rfl)
  · exact ⟨_,blank_step M 0 1 .right h,Or.inr rfl⟩
  · exact ⟨_,blank_step M 1 0 d b,Or.inl rfl⟩

theorem self_sweep (M : TM) (h : A0 M) (a : Fin 2) (d : Dir)
    (b : M 1 0 = some (some 1, Stmt.write a d)) : ¬ M.IsHalting := by
  apply sweep M h d (· = 1) rfl
  rintro _ rfl
  exact ⟨1,a,b,rfl⟩

theorem right_cycle (M : TM) (h : A0 M) (a : Fin 2)
    (b : M 1 0 = some (some 0, Stmt.write a .right)) : ¬ M.IsHalting := by
  apply sweep M h .right (fun q => q=0 ∨ q=1) (Or.inr rfl)
  rintro q (rfl|rfl)
  · exact ⟨1,0,h,Or.inr rfl⟩
  · exact ⟨0,a,b,Or.inl rfl⟩

theorem immediate (M : TM) (h : A0 M) (b : M 1 0 = none) : M.haltingNumber = (1:ℕ) := by
  apply Machine.haltingNumber_def M 1 ⟨_,start M h⟩
  rw [Machine.multiStep_succ,start M h]; simp [blank,Machine.step,b]

theorem explicit_halt (M : TM) (h : A0 M) (a : Fin 2) (d : Dir)
    (b : M 1 0 = some (none,Stmt.write a d)) : M.haltingNumber = (2:ℕ) := by
  have step2 : M.multiStep (Machine.init []) 2 = some ⟨none,((blank 1).tape.write a).move d⟩ := by
    rw [Machine.multiStep_succ,start M h]; simp [blank,Machine.step,b]
  apply Machine.haltingNumber_def M 2 ⟨_,step2⟩
  rw [Machine.multiStep_succ,step2]; rfl

#print axioms self_sweep
#print axioms right_cycle
#print axioms blank_cycle
#print axioms explicit_halt
end BBSecond
