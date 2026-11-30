import LiteralK230

/-! Check the fixed-width representation used in the self-contained desk
reduction against the previously checked 460 original instructions. -/

namespace K230Trace
open Turing Turing.BusyBeaver StreamMachine

def packedMachine : Machine (Fin 2) (Fin 230) := fun q b =>
    let w := ((0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b : ℕ) >>> (10 * (2*q.val+b.val))) % 1024
    some (if h : w/4 < 230 then some ⟨w/4,h⟩ else none,
      .write (Fin.ofNat 2 (w/2)) (if w%2 = 0 then .left else .right))

private instance instStmtDec : DecidableEq (Stmt (Fin 2)) := by
  intro a b
  cases a with
  | write s d =>
    cases b with
    | write t e =>
      exact decidable_of_iff (s = t ∧ d = e) (by simp)

private abbrev Out := Option (Option (Fin 230) × Stmt (Fin 2))

private def test (q : Fin 230) (b : Bool) : Bool :=
  @decide (packedMachine q (symbol b) = machine nativeTable q (symbol b))
    ((inferInstance : DecidableEq Out) _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem packed_eq : packedMachine = machine nativeTable := by
  have h : ∀ (q : Fin 230) (b : Bool), test q b = true := by decide +kernel
  funext q b
  have hc := of_decide_eq_true (show test q (bit b) = true from h q (bit b))
  simpa only [symbol_bit] using hc

theorem packed_halts_iff : packedMachine.IsHalting ↔
    ∃ k u, Steps rocqTable k blank u ∧ u.1 = Fin.last 230 := by
  rw [packed_eq, halting_iff_terminal]

#print axioms packed_eq
#print axioms packed_halts_iff
end K230Trace
