import OMAReductions.R_BusyBeaver_BB_5_R1
import Mathlib.Tactic

/-! A halting machine in the 0RB branch which runs longer than six steps
must enter its third state at step two, four, or six. The following cases
name that state C by a permutation fixing A and B. The step-composition and
permutation lemmas build on @placeholderlol's parent reduction. -/
namespace OMA.R_BusyBeaver_BB_5_R1_H1_R1
open Turing Turing.BusyBeaver
private theorem zero_cons : (default : ListBlank (Fin 2)).cons 0 = default :=
  ListBlank.cons_head_tail (default : ListBlank (Fin 2))

theorem blank_step (M : Machine (Fin 2) (Fin 5)) (q q' : Fin 5) (d : Dir)
    (h : M q 0 = some (some q', Stmt.write 0 d)) : M.step ((⟨some q, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) = some ((⟨some q', ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) := by
  cases d <;> simp only [Machine.step,h,Option.map_some,Tape.write,Tape.move,zero_cons] <;> rfl

theorem start (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) : M.multiStep (Machine.init []) 1 = some ((⟨some 1, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) :=
  blank_step M 0 1 .right h

theorem invariant (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (P : Cfg (Fin 2) (Fin 5) → Prop) (init : P ((⟨some 1, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))))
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

theorem sweep (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (d : Dir) (Q : Fin 5 → Prop) (one : Q 1)
    (next : ∀ q, Q q → ∃ q' a, M q 0 = some (some q', Stmt.write a d) ∧ Q q') : ¬ M.IsHalting := by
  let fresh (dir : Dir) (q : Fin 5) (seen : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 5) :=
    match dir with
    | .left => ⟨some q,⟨0,default,seen⟩⟩
    | .right => ⟨some q,⟨0,seen,default⟩⟩
  apply invariant M h (fun c => ∃ q seen, Q q ∧ c = fresh d q seen)
  · exact ⟨1,default,one,by cases d <;> rfl⟩
  · rintro _ ⟨q,seen,hq,rfl⟩
    obtain ⟨q',a,step,hq'⟩ := next q hq
    refine ⟨fresh d q' (seen.cons a),?_,q',seen.cons a,hq',rfl⟩
    cases d <;> simp only [fresh,Machine.step,step,Option.map_some,Tape.write,Tape.move] <;> rfl

theorem blank_cycle (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (d : Dir)
    (b : M 1 0 = some (some 0, Stmt.write 0 d)) : ¬ M.IsHalting := by
  apply invariant M h (fun c => c = (⟨some 0, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5)) ∨ c = (⟨some 1, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) (Or.inr rfl)
  rintro c (rfl|rfl)
  · exact ⟨_,blank_step M 0 1 .right h,Or.inr rfl⟩
  · exact ⟨_,blank_step M 1 0 d b,Or.inl rfl⟩

theorem self_sweep (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (a : Fin 2) (d : Dir)
    (b : M 1 0 = some (some 1, Stmt.write a d)) : ¬ M.IsHalting := by
  apply sweep M h d (· = 1) rfl
  rintro _ rfl
  exact ⟨1,a,b,rfl⟩

theorem right_cycle (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (a : Fin 2)
    (b : M 1 0 = some (some 0, Stmt.write a .right)) : ¬ M.IsHalting := by
  apply sweep M h .right (fun q => q=0 ∨ q=1) (Or.inr rfl)
  rintro q (rfl|rfl)
  · exact ⟨1,0,h,Or.inr rfl⟩
  · exact ⟨0,a,b,Or.inl rfl⟩


private theorem hd0 : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem tl0 : (default : ListBlank (Fin 2)).tail = default := rfl
private theorem cons0 : (default : ListBlank (Fin 2)).cons 0 = default := ListBlank.cons_head_tail (default : ListBlank (Fin 2))

-- The composition proof follows the parent reduction's multiStep_add.
theorem steps_add (M : Machine (Fin 2) (Fin 5)) (s : Cfg (Fin 2) (Fin 5)) (m n : ℕ) :
    M.multiStep s (m+n) = (M.multiStep s m).bind (fun t => M.multiStep t n) := by
  induction n with
  | zero => cases M.multiStep s m <;> rfl
  | succ n ih =>
    rw [←Nat.add_assoc,Machine.multiStep_succ,ih]
    cases M.multiStep s m <;> simp [Machine.multiStep_succ]

theorem block (M : Machine (Fin 2) (Fin 5)) (P : Cfg (Fin 2) (Fin 5) → Prop) {t len : ℕ} (hl : 0<len)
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

theorem marked_at_three (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (b : (M 1 0 = some (some 0, Stmt.write 1 .left))) :
    M.multiStep (Machine.init []) 3 = some ((⟨some 1, ⟨1, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) := by
  rw [Machine.multiStep_succ,Machine.multiStep_succ,start M h]
  simp only [Option.bind_some,Machine.step,b,h,Option.map_some,Tape.write,Tape.move,
    hd0,tl0,ListBlank.head_cons,ListBlank.tail_cons,cons0]

theorem return_step (M : Machine (Fin 2) (Fin 5)) (a : Fin 2) (d : Dir) (q : Fin 5)
    (b : M 1 1 = some (some q,Stmt.write a d)) :
    M.step ((⟨some 1, ⟨1, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) =
      some (match d with
        | .left => (⟨some q, ⟨0, default, ((default : ListBlank (Fin 2)).cons a)⟩⟩ : Cfg (Fin 2) (Fin 5))
        | .right => (⟨some q, ⟨0, ((default : ListBlank (Fin 2)).cons a), default⟩⟩ : Cfg (Fin 2) (Fin 5))) := by
  cases d <;> simp only [Machine.step,b,Option.map_some,Tape.write,Tape.move,hd0,tl0]

theorem erase_cycle (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (b : (M 1 0 = some (some 0, Stmt.write 1 .left))) (q : Fin 5) (d : Dir) (old : q=0 ∨ q=1)
    (z : M 1 1 = some (some q,Stmt.write 0 d)) : ¬ M.IsHalting := by
  have ret : M.multiStep (Machine.init []) 4 = some ((⟨some q, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) := by
    rw [Machine.multiStep_succ,marked_at_three M h b]
    change M.step ((⟨some 1, ⟨1, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) = some ((⟨some q, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5)))
    rw [return_step M _ d q z]
    cases d <;> simp only [cons0] <;> rfl
  rcases old with rfl|rfl
  · apply block M (· = (⟨some 0, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) (t:=0) (len:=4) (by decide) ⟨_,rfl,rfl⟩
    rintro _ rfl
    exact ⟨_,ret,rfl⟩
  · have step : M.multiStep ((⟨some 1, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) 3 = some ((⟨some 1, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) := by
      change M.multiStep (Machine.init []) (1+3) = _ at ret
      rw [steps_add,start M h] at ret
      exact ret
    apply block M (· = (⟨some 1, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) (t:=1) (len:=3) (by decide) ⟨_,start M h,rfl⟩
    rintro _ rfl
    exact ⟨_,step,rfl⟩

theorem mark_left_A (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (b : (M 1 0 = some (some 0, Stmt.write 1 .left)))
    (z : M 1 1 = some (some 0,Stmt.write 1 .left)) : ¬M.IsHalting := by
  apply block M (· = (⟨some 1, ⟨1, default, default⟩⟩ : Cfg (Fin 2) (Fin 5))) (t:=3) (len:=2) (by decide) ⟨_,marked_at_three M h b,rfl⟩
  rintro _ rfl
  refine ⟨_,?_,rfl⟩
  simp only [Machine.multiStep_succ,Machine.multiStep_zero,Option.bind_some,Machine.step,z,h,
    Option.map_some,Tape.write,Tape.move,hd0,tl0,ListBlank.head_cons,ListBlank.tail_cons,cons0]

theorem mark_right_A (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (b : (M 1 0 = some (some 0, Stmt.write 1 .left)))
    (z : M 1 1 = some (some 0,Stmt.write 1 .right)) : ¬M.IsHalting := by
  apply block M (fun x => ∃ L, x=(⟨some 0, ⟨0, L, default⟩⟩ : Cfg (Fin 2) (Fin 5))) (t:=0) (len:=4) (by decide) ⟨_,rfl,default,rfl⟩
  rintro _ ⟨L,rfl⟩
  refine ⟨(⟨some 0, ⟨0, ((L.cons 0).cons 1), default⟩⟩ : Cfg (Fin 2) (Fin 5)),?_,_,rfl⟩
  simp only [Machine.multiStep_succ,Machine.multiStep_zero,Option.bind_some,Machine.step,h,b,z,
    Option.map_some,Tape.write,Tape.move,hd0,tl0,ListBlank.head_cons,ListBlank.tail_cons,cons0]

theorem mark_left_B (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (b : (M 1 0 = some (some 0, Stmt.write 1 .left)))
    (z : M 1 1 = some (some 1,Stmt.write 1 .left)) : ¬M.IsHalting := by
  apply block M (fun x => ∃ R, x=(⟨some 1, ⟨0, default, R⟩⟩ : Cfg (Fin 2) (Fin 5))) (t:=1) (len:=3) (by decide) ⟨_,start M h,default,rfl⟩
  rintro _ ⟨R,rfl⟩
  refine ⟨(⟨some 1, ⟨0, default, (R.cons 1)⟩⟩ : Cfg (Fin 2) (Fin 5)),?_,_,rfl⟩
  simp only [Machine.multiStep_succ,Machine.multiStep_zero,Option.bind_some,Machine.step,h,b,z,
    Option.map_some,Tape.write,Tape.move,hd0,tl0,ListBlank.head_cons,ListBlank.tail_cons,cons0]


private theorem live (M : Machine (Fin 2) (Fin 5)) (k n : ℕ) (num : M.haltingNumber = k) (lt : n+1<k)
    (q : Fin 5) (a : Fin 2) (L R : ListBlank (Fin 2))
    (atN : M.multiStep (Machine.init []) n = some ((⟨some q, ⟨a, L, R⟩⟩ : Cfg (Fin 2) (Fin 5)))) :
    ∃ u v d, M q a = some (some u,Stmt.write v d) := by
  have impossible (m : ℕ) (le : m ≤ n+1) (hm : M.haltingNumber = m) : False := by
    have eq : m=k := by exact_mod_cast hm.symm.trans num
    omega
  cases e : M q a with
  | none =>
    apply (impossible n (by omega) ?_).elim
    apply Machine.haltingNumber_def M n ⟨_,atN⟩
    rw [Machine.multiStep_succ,atN]; simp [Machine.step,e]
  | some entry =>
    obtain ⟨q',⟨v,d⟩⟩ := entry
    cases q' with
    | some u => exact ⟨u,v,d,rfl⟩
    | none =>
      apply (impossible (n+1) le_rfl ?_).elim
      have h1 : M.multiStep (Machine.init []) (n+1) = some ⟨none,(((⟨some q, ⟨a, L, R⟩⟩ : Cfg (Fin 2) (Fin 5))).tape.write v).move d⟩ := by
        rw [Machine.multiStep_succ,atN]; simp [Machine.step,e]
      apply Machine.haltingNumber_def M (n+1) ⟨_,h1⟩
      rw [Machine.multiStep_succ,h1]; rfl

theorem five (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (b : (M 1 0 = some (some 0, Stmt.write 1 .left))) (f : (M 1 1 = some (some 1, Stmt.write 1 .right))) :
    M.multiStep (Machine.init []) 5 = some ((⟨some 0, ⟨1, default, ((default : ListBlank (Fin 2)).cons 1)⟩⟩ : Cfg (Fin 2) (Fin 5))) := by
  rw [Machine.multiStep_succ,Machine.multiStep_succ,marked_at_three M h b]
  have hd : (default : ListBlank (Fin 2)).head = 0 := rfl
  have tl : (default : ListBlank (Fin 2)).tail = default := rfl
  simp only [Option.bind_some,Machine.step,f,b,Option.map_some,Tape.write,Tape.move,
    hd,tl,ListBlank.head_cons,ListBlank.tail_cons]

private theorem old_closed (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (b : (M 1 0 = some (some 0, Stmt.write 1 .left))) (f : (M 1 1 = some (some 1, Stmt.write 1 .right)))
    (q : Fin 5) (a : Fin 2) (d : Dir) (old : q=0 ∨ q=1) (z : M 0 1=some (some q,Stmt.write a d)) :
    ¬ M.IsHalting := by
  let Q (u : Fin 5) := u=0 ∨ u=1
  have lookup (u : Fin 5) (hu : Q u) (v : Fin 2) :
      ∃ w cmd, M u v = some (some w,cmd) ∧ Q w := by
    rcases hu with rfl|rfl <;> fin_cases v
    · exact ⟨_,_,h,Or.inr rfl⟩
    · exact ⟨_,_,z,old⟩
    · exact ⟨_,_,b,Or.inl rfl⟩
    · exact ⟨_,_,f,Or.inr rfl⟩
  apply invariant M h (fun x => ∃ u t, Q u ∧ x = ⟨some u,t⟩)
  · exact ⟨1,_,Or.inr rfl,rfl⟩
  · rintro _ ⟨u,t,hu,rfl⟩
    obtain ⟨w,⟨v,d⟩,e,hw⟩ := lookup u hu t.head
    exact ⟨⟨some w,(t.write v).move d⟩,by simp [Machine.step,e],w,_,hw,rfl⟩

/-- Every halting run longer than six steps must enter an unused state
from B0, B1 or A1, at respectively the second, fourth or sixth step. -/
theorem new_by_six (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (halt : M.IsHalting) (k : ℕ)
    (num : M.haltingNumber=k) (long : 6<k) :
    (∃ u v d, u ≠ 0 ∧ u ≠ 1 ∧ M 1 0 = some (some u, Stmt.write v d)) ∨ (M 1 0 = some (some 0, Stmt.write 1 .left)) ∧ ((∃ u v d, u ≠ 0 ∧ u ≠ 1 ∧ M 1 1 = some (some u, Stmt.write v d)) ∨ (M 1 1 = some (some 1, Stmt.write 1 .right)) ∧ (∃ u v d, u ≠ 0 ∧ u ≠ 1 ∧ M 0 1 = some (some u, Stmt.write v d))) := by
  obtain ⟨q,a,d,e⟩ := live M k 1 num (by omega) 1 0 default default (start M h)
  by_cases fresh : q≠0 ∧ q≠1
  · exact Or.inl ⟨q,a,d,fresh.1,fresh.2,e⟩
  have old : q=0 ∨ q=1 := by tauto
  have b : (M 1 0 = some (some 0, Stmt.write 1 .left)) := by
    rcases old with rfl|rfl
    · fin_cases a <;> cases d
      · exact (blank_cycle M h _ e halt).elim
      · exact (blank_cycle M h _ e halt).elim
      · exact e
      · exact (right_cycle M h _ e halt).elim
    · exact (self_sweep M h _ _ e halt).elim
  refine Or.inr ⟨b,?_⟩
  obtain ⟨q₂,a₂,d₂,e₂⟩ := live M k 3 num (by omega) 1 1 default default (marked_at_three M h b)
  by_cases fresh₂ : q₂≠0 ∧ q₂≠1
  · exact Or.inl ⟨q₂,a₂,d₂,fresh₂.1,fresh₂.2,e₂⟩
  have old₂ : q₂=0 ∨ q₂=1 := by tauto
  have f : (M 1 1 = some (some 1, Stmt.write 1 .right)) := by
    rcases old₂ with rfl|rfl <;> fin_cases a₂ <;> cases d₂
    · exact (erase_cycle M h b _ _ (Or.inl rfl) e₂ halt).elim
    · exact (erase_cycle M h b _ _ (Or.inl rfl) e₂ halt).elim
    · exact (mark_left_A M h b e₂ halt).elim
    · exact (mark_right_A M h b e₂ halt).elim
    · exact (erase_cycle M h b _ _ (Or.inr rfl) e₂ halt).elim
    · exact (erase_cycle M h b _ _ (Or.inr rfl) e₂ halt).elim
    · exact (mark_left_B M h b e₂ halt).elim
    · exact e₂
  obtain ⟨q₃,a₃,d₃,e₃⟩ := live M k 5 num (by omega) 0 1 _ _ (five M h b f)
  have fresh₃ : q₃≠0 ∧ q₃≠1 := by
    by_contra bad
    exact old_closed M h b f _ _ _ (by tauto) e₃ halt
  exact Or.inr ⟨f,q₃,a₃,d₃,fresh₃.1,fresh₃.2,e₃⟩



-- State relabeling proof from the parent reduction, credited to @placeholderlol.
private lemma perm_states (M : Machine (Fin 2) (Fin 5)) (e : Equiv.Perm (Fin 5)) (he0 : e 0 = 0) :
    ∃ M' : Machine (Fin 2) (Fin 5),
      (∀ q t, M' q t = (M (e.symm q) t).map fun (q', cmd) => (q'.map e, cmd)) ∧
      (M'.IsHalting ↔ M.IsHalting) ∧
      M'.haltingNumber = M.haltingNumber := by
  let conf (s : Cfg (Fin 2) (Fin 5)) : Cfg (Fin 2) (Fin 5) := ⟨s.q.map e, s.tape⟩
  let M' : Machine (Fin 2) (Fin 5) := fun q t =>
    (M (e.symm q) t).map fun (q', cmd) => (q'.map e, cmd)
  have step (s : Cfg (Fin 2) (Fin 5)) : M'.step (conf s) = (M.step s).map conf := by
    obtain ⟨q, T⟩ := s
    cases q with
    | none => rfl
    | some q =>
      simp only [Machine.step, conf, Option.map_some, M', Equiv.symm_apply_apply]
      cases hM : M q T.head with
      | none => rfl
      | some z =>
        obtain ⟨q', ⟨a, d⟩⟩ := z
        rfl
  have start : conf (Machine.init []) = Machine.init [] := by
    simp [conf, Machine.init, he0]
  have trace (k : ℕ) : M'.multiStep (Machine.init []) k = (M.multiStep (Machine.init []) k).map conf := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
      cases he : M.multiStep (Machine.init []) k with
      | none => rfl
      | some s => exact step s
  have stops (k : ℕ) : M'.HaltsAfter (Machine.init []) k ↔ M.HaltsAfter (Machine.init []) k := by
    simp only [Machine.HaltsAfter, trace, Option.map_eq_none_iff]
  refine ⟨M', fun _ _ => rfl, ?_, ?_⟩
  · simp only [Machine.isHalting_iff_exists_haltsAt, stops]
  · unfold Machine.haltingNumber
    congr 1
    ext x
    constructor <;> rintro ⟨k, hk, rfl⟩
    · exact ⟨k, (stops k).mp hk, rfl⟩
    · exact ⟨k, (stops k).mpr hk, rfl⟩

theorem rename_new (M : Machine (Fin 2) (Fin 5)) (h : (M 0 0 = some (some 1, Stmt.write 0 .right))) (u : Fin 5) (hu0 : u≠0) (hu1 : u≠1) :
    ∃ T : Machine (Fin 2) (Fin 5), (T 0 0 = some (some 1, Stmt.write 0 .right)) ∧ ((M 1 0 = some (some 0, Stmt.write 1 .left)) → (T 1 0 = some (some 0, Stmt.write 1 .left))) ∧ ((M 1 1 = some (some 1, Stmt.write 1 .right)) → (T 1 1 = some (some 1, Stmt.write 1 .right))) ∧
      (∀ q, (q=0 ∨ q=1) → ∀ t v d, M q t=some (some u,Stmt.write v d) →
        T q t=some (some 2,Stmt.write v d)) ∧
      (M.IsHalting → T.IsHalting) ∧ T.haltingNumber=M.haltingNumber := by
  let e := Equiv.swap u (2:Fin 5)
  have z : e 0=0 := Equiv.swap_apply_of_ne_of_ne hu0.symm (by decide)
  have o : e 1=1 := Equiv.swap_apply_of_ne_of_ne hu1.symm (by decide)
  have cz : e.symm 0=0 := by rw [Equiv.symm_apply_eq]; exact z.symm
  have co : e.symm 1=1 := by rw [Equiv.symm_apply_eq]; exact o.symm
  have cu : e u=2 := Equiv.swap_apply_left _ _
  obtain ⟨T,tab,stops,num⟩ := perm_states M e z
  refine ⟨T,?_,?_,?_,?_,stops.mpr,num⟩
  · change T 0 0=_
    rw [tab,cz,h]; simp [o]
  · intro b
    change T 1 0=_
    rw [tab,co,b]; simp [z]
  · intro f
    change T 1 1=_
    rw [tab,co,f]; simp [o]
  · rintro q (rfl|rfl) t v d m
    · rw [tab,cz,m]; simp [cu]
    · rw [tab,co,m]; simp [cu]

/-- B0 writes zero and enters C. -/
def H1 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)) (d : Dir),
    M 0 0 = some (some 1, Stmt.write 0 .right) →
    M 1 0 = some (some 2, Stmt.write 0 d) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- B0 writes one and enters C. -/
def H2 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)) (d : Dir),
    M 0 0 = some (some 1, Stmt.write 0 .right) →
    M 1 0 = some (some 2, Stmt.write 1 d) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- B0=1LA and B1 enters C. -/
def H3 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)) (v : Fin 2) (d : Dir),
    M 0 0 = some (some 1, Stmt.write 0 .right) →
    M 1 0 = some (some 0, Stmt.write 1 .left) →
    M 1 1 = some (some 2, Stmt.write v d) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- B0=1LA, B1=1RB and A1 enters C. -/
def H4 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)) (v : Fin 2) (d : Dir),
    M 0 0 = some (some 1, Stmt.write 0 .right) →
    M 1 0 = some (some 0, Stmt.write 1 .left) →
    M 1 1 = some (some 1, Stmt.write 1 .right) →
    M 0 1 = some (some 2, Stmt.write v d) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

theorem main : H1 → H2 → H3 → H4 → OMA.R_BusyBeaver_BB_5_R1.H1 := by
  intro zeroCase oneCase fourth sixth M h halt k num
  by_cases short : k≤6
  · omega
  rcases new_by_six M h halt k num (by omega) with first | ⟨b,other⟩
  · obtain ⟨u,v,d,hu0,hu1,e⟩ := first
    obtain ⟨T,a0,_,_,jump,stops,run⟩ := rename_new M h u hu0 hu1
    have second := jump 1 (Or.inr rfl) 0 v d e
    fin_cases v
    · exact zeroCase T d a0 second (stops halt) k (run.trans num)
    · exact oneCase T d a0 second (stops halt) k (run.trans num)
  · rcases other with atB | ⟨f,atA⟩
    · obtain ⟨u,v,d,hu0,hu1,e⟩ := atB
      obtain ⟨T,a0,b0,_,jump,stops,run⟩ := rename_new M h u hu0 hu1
      exact fourth T v d a0 (b0 b) (jump 1 (Or.inr rfl) 1 v d e) (stops halt) k (run.trans num)
    · obtain ⟨u,v,d,hu0,hu1,e⟩ := atA
      obtain ⟨T,a0,b0,b1,jump,stops,run⟩ := rename_new M h u hu0 hu1
      exact sixth T v d a0 (b0 b) (b1 f) (jump 0 (Or.inl rfl) 1 v d e) (stops halt) k (run.trans num)

end OMA.R_BusyBeaver_BB_5_R1_H1_R1
