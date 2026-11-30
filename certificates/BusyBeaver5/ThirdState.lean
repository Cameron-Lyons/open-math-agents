import OldStates

namespace BBSecond
open Turing Turing.BusyBeaver
abbrev forward (M : TM) := M 1 1 = some (some 1,Stmt.write 1 Dir.right)
def newAt (M : TM) (q : Fin 5) (a : Fin 2) : Prop :=
  ∃ u v d, u ≠ 0 ∧ u ≠ 1 ∧ M q a = some (some u,Stmt.write v d)

private theorem live (M : TM) (k n : ℕ) (num : M.haltingNumber = k) (lt : n+1<k)
    (q : Fin 5) (a : Fin 2) (L R : ListBlank (Fin 2))
    (atN : M.multiStep (Machine.init []) n = some (c q a L R)) :
    ∃ u v d, M q a = some (some u,Stmt.write v d) := by
  have impossible (m : ℕ) (le : m ≤ n+1) (hm : M.haltingNumber = m) : False := by
    have eq : m=k := by exact_mod_cast hm.symm.trans num
    omega
  cases e : M q a with
  | none =>
    apply (impossible n (by omega) ?_).elim
    apply Machine.haltingNumber_def M n ⟨_,atN⟩
    rw [Machine.multiStep_succ,atN]; simp [c,Machine.step,e]
  | some entry =>
    obtain ⟨q',⟨v,d⟩⟩ := entry
    cases q' with
    | some u => exact ⟨u,v,d,rfl⟩
    | none =>
      apply (impossible (n+1) le_rfl ?_).elim
      have h1 : M.multiStep (Machine.init []) (n+1) = some ⟨none,((c q a L R).tape.write v).move d⟩ := by
        rw [Machine.multiStep_succ,atN]; simp [c,Machine.step,e]
      apply Machine.haltingNumber_def M (n+1) ⟨_,h1⟩
      rw [Machine.multiStep_succ,h1]; rfl

theorem five (M : TM) (h : A0 M) (b : back M) (f : forward M) :
    M.multiStep (Machine.init []) 5 = some (c 0 1 default ((default : ListBlank (Fin 2)).cons 1)) := by
  rw [Machine.multiStep_succ,Machine.multiStep_succ,marked_at_three M h b]
  have hd : (default : ListBlank (Fin 2)).head = 0 := rfl
  have tl : (default : ListBlank (Fin 2)).tail = default := rfl
  simp only [Option.bind_some,c,Machine.step,f,b,Option.map_some,Tape.write,Tape.move,
    hd,tl,ListBlank.head_cons,ListBlank.tail_cons]

private theorem old_closed (M : TM) (h : A0 M) (b : back M) (f : forward M)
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
theorem new_by_six (M : TM) (h : A0 M) (halt : M.IsHalting) (k : ℕ)
    (num : M.haltingNumber=k) (long : 6<k) :
    newAt M 1 0 ∨ back M ∧ (newAt M 1 1 ∨ forward M ∧ newAt M 0 1) := by
  obtain ⟨q,a,d,e⟩ := live M k 1 num (by omega) 1 0 default default (start M h)
  by_cases fresh : q≠0 ∧ q≠1
  · exact Or.inl ⟨q,a,d,fresh.1,fresh.2,e⟩
  have old : q=0 ∨ q=1 := by tauto
  have b : back M := by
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
  have f : forward M := by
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

#print axioms new_by_six
end BBSecond
