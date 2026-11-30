import FormalConjecturesForMathlib.Computability.TuringMachine.BusyBeavers
import Mathlib.Tactic.FinCases

/-! A trace-preserving comparison between the finite-blank tape semantics used
by Formal Conjectures and the two infinite Boolean streams in BusyCoq. Each
active state has two instructions; state n has no outgoing transition. -/

namespace StreamMachine
open Turing Turing.BusyBeaver

variable {n : ℕ}

structure Action (n : ℕ) where
  symbol : Bool
  direction : Dir
  target : Fin (n+1)

abbrev Table (n : ℕ) := Fin n → Bool → Action n

def bit (b : Fin 2) : Bool := decide (b = 1)
def symbol (b : Bool) : Fin 2 := if b then 1 else 0

@[simp] theorem symbol_bit (b : Fin 2) : symbol (bit b) = b := by fin_cases b <;> rfl
@[simp] theorem bit_symbol (b : Bool) : bit (symbol b) = b := by cases b <;> rfl

def active (q : Fin (n+1)) : Option (Fin n) :=
  if h : q.val < n then some ⟨q.val,h⟩ else none

def code (q : Option (Fin n)) : Fin (n+1) :=
  match q with | none => Fin.last n | some a => a.castSucc

@[simp] theorem active_code (q : Option (Fin n)) : active (code q) = q := by
  cases q with
  | none => simp [active,code]
  | some a => simp [active,code,a.isLt]

@[simp] theorem code_active (q : Fin (n+1)) : code (active q) = q := by
  unfold active
  split
  · rfl
  · apply Fin.ext
    change n = q.val
    omega

variable [NeZero n]

def machine (t : Table n) : Machine (Fin 2) (Fin n) := fun q b =>
  let a := t q (bit b)
  some (active a.target, .write (symbol a.symbol) a.direction)

@[ext] structure StreamTape where
  left : ℕ → Bool
  head : Bool
  right : ℕ → Bool

def push (b : Bool) (s : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | k+1 => s k

def translate (T : Tape (Fin 2)) : StreamTape :=
  ⟨fun k => bit (T.left.nth k), bit T.head, fun k => bit (T.right.nth k)⟩

@[simp] theorem translate_head (T : Tape (Fin 2)) : (translate T).head = bit T.head := rfl

def update (t : StreamTape) (b : Bool) : Dir → StreamTape
  | .left => ⟨fun k => t.left (k+1), t.left 0, push b t.right⟩
  | .right => ⟨push b t.left, t.right 0, fun k => t.right (k+1)⟩

theorem translateMove (T : Tape (Fin 2)) (b : Bool) (d : Dir) :
    translate ((T.write (symbol b)).move d) = update (translate T) b d := by
  cases T with
  | mk h l r =>
    cases d <;> apply StreamTape.ext
    all_goals first
      | funext k; cases k <;> simp [translate, Turing.Tape.write, Tape.move, update, push]
      | simp [translate, Turing.Tape.write, Tape.move, update]

abbrev StreamCfg (n : ℕ) := Fin (n+1) × StreamTape

def encode (c : Cfg (Fin 2) (Fin n)) : StreamCfg n := (code c.q, translate c.tape)

def next (t : Table n) (c : StreamCfg n) : Option (StreamCfg n) :=
  (active c.1).map fun q =>
    let a := t q c.2.head
    (a.target, update c.2 a.symbol a.direction)

theorem stepCommutes (t : Table n) (c : Cfg (Fin 2) (Fin n)) :
    ((machine t).step c).map encode = next t (encode c) := by
  obtain ⟨_ | q,T⟩ := c
  · simp [Machine.step,encode,next]
  · simp [Machine.step,machine,encode,next,translateMove]

def run (t : Table n) (c : StreamCfg n) : ℕ → Option (StreamCfg n)
  | 0 => some c
  | k+1 => (run t c k).bind (next t)

theorem traceCommutes (t : Table n) (c : Cfg (Fin 2) (Fin n)) (k : ℕ) :
    ((machine t).multiStep c k).map encode = run t (encode c) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ,run,← ih]
    cases (machine t).multiStep c k with
    | none => rfl
    | some u => exact stepCommutes t u

def blank : StreamCfg n := (0, ⟨fun _ => false, false, fun _ => false⟩)

theorem encodeBlank : encode (Machine.init [] : Cfg (Fin 2) (Fin n)) = blank := by
  apply Prod.ext
  · rfl
  · apply StreamTape.ext
    all_goals first
      | funext k; change bit ((ListBlank.mk ([] : List (Fin 2))).nth k) = false; rw [ListBlank.nth_mk]; rfl
      | rfl

/-- Finite reachability of a terminal configuration, as in BusyCoq's halts_in. -/
def stops (t : Table n) (c : StreamCfg n) : Prop :=
  ∃ k u, run t c k = some u ∧ next t u = none

private theorem stops_iff (t : Table n) (c : StreamCfg n) :
    stops t c ↔ ∃ k, run t c (k+1) = none := by
  constructor
  · rintro ⟨k,u,hu,hs⟩
    exact ⟨k, by simp [run,hu,hs]⟩
  · rintro ⟨k,h⟩
    induction k with
    | zero => exact ⟨0,c,rfl,h⟩
    | succ k ih =>
      cases hprev : run t c (k+1) with
      | none => exact ih hprev
      | some u =>
        change (run t c (k+1)).bind (next t) = none at h
        rw [hprev] at h
        exact ⟨k+1,u,hprev,h⟩

/-- The equivalence covers arbitrary finite traces, including the write-and-move
that enters the final state. That state has no outgoing instruction. -/
theorem halting_iff (t : Table n) : (machine t).IsHalting ↔ stops t blank := by
  rw [Machine.isHalting_iff_exists_haltsAt,stops_iff]
  apply exists_congr
  intro k
  rw [← encodeBlank, ← traceCommutes]
  simp [Machine.HaltsAfter]

#print axioms traceCommutes
#print axioms halting_iff
end StreamMachine
