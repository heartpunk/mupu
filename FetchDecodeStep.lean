module

public import StageExecution
public import InstructionCycle
public import Ayxg.LTS.QfAbv.SymbolicStep
public import FirstFutamura

@[expose] public section

namespace Mupu.FetchDecodeStep
open _root_.Equanimity _root_.Equanimity.Ports

namespace DemandExamples

/-- One demanded byte of a long-mode encoding. A decoder may return 'done'
    instead of requesting another byte. This is not the x86 decoder. -/
def x86More {Op Fault : Type} (offset : Fin 15)
    (next : Bytes ⟨offset.val, 0⟩ → Plan Op Fault) : Plan Op Fault :=
  .need ⟨offset.val, 0⟩ next

/-- A64's fixed-width decode after any architectural entry checks. -/
def a64 {Op Fault : Type}
    (decode : Bytes ⟨0, 3⟩ → Outcome Op Fault) : Plan Op Fault :=
  .need ⟨0, 3⟩ (fun bytes => .done (decode bytes))

/-- RV64 with compressed instructions: common 16- and 32-bit encodings
    have different demand sets. Leave longer prefixes to the selected
    profile (whose admission and fault rules are separate). -/
def rv64c {Op Fault : Type}
    (short : Bytes ⟨0, 1⟩ → Outcome Op Fault)
    (word : Bytes ⟨0, 1⟩ → Bytes ⟨2, 1⟩ → Outcome Op Fault)
    (longer : Bytes ⟨0, 1⟩ → Plan Op Fault) : Plan Op Fault :=
  .need ⟨0, 1⟩ (fun first =>
    let low := (first.get ⟨0, by decide⟩).toNat
    if low % 4 != 3 then .done (short first)
    else if (low / 4) % 8 != 7 then
      .need ⟨2, 1⟩ (fun second => .done (word first second))
    else longer first)

end DemandExamples

end Mupu.FetchDecodeStep
