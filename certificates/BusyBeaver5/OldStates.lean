import Fresh

/-! Finite macro-steps exhaust the old-state paths after B0=1LA. -/
namespace BBSecond
open Turing Turing.BusyBeaver
abbrev back (M : TM) := M 1 0 = some (some 0,Stmt.write 1 Dir.left)
def c (q : Fin 5) (a : Fin 2) (L R : ListBlank (Fin 2)) : Config := ⟨some q,⟨a,L,R⟩⟩
private theorem hd0 : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem tl0 : (default : ListBlank (Fin 2)).tail = default := rfl
private theorem cons0 : (default : ListBlank (Fin 2)).cons 0 = default := ListBlank.cons_head_tail (default : ListBlank (Fin 2))

-- The composition proof follows the parent reduction's multiStep_add.
theorem steps_add (M : TM) (s : Config) (m n : ℕ) :
    M.multiStep s (m+n) = (M.multiStep s m).bind (fun t => M.multiStep t n) := by
  induction n with
  | zero => cases M.multiStep s m <;> rfl
  | succ n ih =>
    rw [←Nat.add_assoc,Machine.multiStep_succ,ih]
    cases M.multiStep s m <;> simp [Machine.multiStep_succ]

theorem block (M : TM) (P : Config → Prop) {t len : ℕ} (hl : 0<len)
    (init : ∃ x, M.multiStep (Machine.init []) t = some x ∧ P x)
    (next : ∀ x, P x → ∃ y, M.multiStep x len = some y ∧ P y) : ¬M.IsHalting := by
  have run (n : ℕ) : ∃ x, M.multiStep (Machine.init []) (t+n*len) = some x ∧ P x := by
    induction n with
    | zero => simpa using init
    | succ n ih =>
      obtain ⟨x,hx,px⟩ := ih
      obtain ⟨y,hy,py⟩ := next x px
      refine ⟨y,?_,py⟩
      rw [Nat.succ_mul,←Nat.add_assoc,steps_add,hx]; exact hy
  intro halt
  obtain ⟨n,hn⟩ := (Machine.isHalting_iff_exists_haltsAt _).mp halt
  obtain ⟨x,hx,_⟩ := run (n+1)
  have hle : n+1 ≤ t+(n+1)*len := by have := Nat.le_mul_of_pos_right (n+1) hl; omega
  have gone := Machine.multiStep_eq_none_mono hn hle
  rw [hx] at gone
  contradiction

theorem marked_at_three (M : TM) (h : A0 M) (b : back M) :
    M.multiStep (Machine.init []) 3 = some (c 1 1 default default) := by
  rw [Machine.multiStep_succ,Machine.multiStep_succ,start M h]
  simp only [Option.bind_some,blank,c,Machine.step,b,h,Option.map_some,Tape.write,Tape.move,
    hd0,tl0,ListBlank.head_cons,ListBlank.tail_cons,cons0]

theorem return_step (M : TM) (a : Fin 2) (d : Dir) (q : Fin 5)
    (b : M 1 1 = some (some q,Stmt.write a d)) :
    M.step (c 1 1 default default) =
      some (match d with
        | .left => c q 0 default ((default : ListBlank (Fin 2)).cons a)
        | .right => c q 0 ((default : ListBlank (Fin 2)).cons a) default) := by
  cases d <;> simp only [c,Machine.step,b,Option.map_some,Tape.write,Tape.move,hd0,tl0]

theorem erase_cycle (M : TM) (h : A0 M) (b : back M) (q : Fin 5) (d : Dir) (old : q=0 ∨ q=1)
    (z : M 1 1 = some (some q,Stmt.write 0 d)) : ¬ M.IsHalting := by
  have ret : M.multiStep (Machine.init []) 4 = some (blank q) := by
    rw [Machine.multiStep_succ,marked_at_three M h b]
    change M.step (c 1 1 default default) = some (blank q)
    rw [return_step M _ d q z]
    cases d <;> simp only [cons0] <;> rfl
  rcases old with rfl|rfl
  · apply block M (· = blank 0) (t:=0) (len:=4) (by decide) ⟨_,rfl,rfl⟩
    rintro _ rfl
    exact ⟨_,ret,rfl⟩
  · have step : M.multiStep (blank 1) 3 = some (blank 1) := by
      change M.multiStep (Machine.init []) (1+3) = _ at ret
      rw [steps_add,start M h] at ret
      exact ret
    apply block M (· = blank 1) (t:=1) (len:=3) (by decide) ⟨_,start M h,rfl⟩
    rintro _ rfl
    exact ⟨_,step,rfl⟩

theorem mark_left_A (M : TM) (h : A0 M) (b : back M)
    (z : M 1 1 = some (some 0,Stmt.write 1 .left)) : ¬M.IsHalting := by
  apply block M (· = c 1 1 default default) (t:=3) (len:=2) (by decide) ⟨_,marked_at_three M h b,rfl⟩
  rintro _ rfl
  refine ⟨_,?_,rfl⟩
  simp only [Machine.multiStep_succ,Machine.multiStep_zero,Option.bind_some,c,Machine.step,z,h,
    Option.map_some,Tape.write,Tape.move,hd0,tl0,ListBlank.head_cons,ListBlank.tail_cons,cons0]

theorem mark_right_A (M : TM) (h : A0 M) (b : back M)
    (z : M 1 1 = some (some 0,Stmt.write 1 .right)) : ¬M.IsHalting := by
  apply block M (fun x => ∃ L, x=c 0 0 L default) (t:=0) (len:=4) (by decide) ⟨_,rfl,default,rfl⟩
  rintro _ ⟨L,rfl⟩
  refine ⟨c 0 0 ((L.cons 0).cons 1) default,?_,_,rfl⟩
  simp only [Machine.multiStep_succ,Machine.multiStep_zero,Option.bind_some,c,Machine.step,h,b,z,
    Option.map_some,Tape.write,Tape.move,hd0,tl0,ListBlank.head_cons,ListBlank.tail_cons,cons0]

theorem mark_left_B (M : TM) (h : A0 M) (b : back M)
    (z : M 1 1 = some (some 1,Stmt.write 1 .left)) : ¬M.IsHalting := by
  apply block M (fun x => ∃ R, x=c 1 0 default R) (t:=1) (len:=3) (by decide) ⟨_,start M h,default,rfl⟩
  rintro _ ⟨R,rfl⟩
  refine ⟨c 1 0 default (R.cons 1),?_,_,rfl⟩
  simp only [Machine.multiStep_succ,Machine.multiStep_zero,Option.bind_some,c,Machine.step,h,b,z,
    Option.map_some,Tape.write,Tape.move,hd0,tl0,ListBlank.head_cons,ListBlank.tail_cons,cons0]

#print axioms erase_cycle
#print axioms mark_left_A
#print axioms mark_right_A
#print axioms mark_left_B
end BBSecond
