module

public import InstructionCycle
public import Ayxg.QfAbv.Eval

@[expose] public section

namespace Mupu.FetchDecodeStep

open Ayxg.QfAbv
set_option autoImplicit false

variable {Guest : Ctx} {Mode World Event Fault Family : Type}

/-- An external annotation may use source, DWARF and decoder control paths.
It classifies successful decodes, including their mode and observable effects.
It does not supply new instruction bytes or choose a second decoded opcode. -/
abbrev Classification (shape : Shape Guest (Env Guest) Mode World Event Fault)
    (Family : Type) :=
  Family → Env Guest → (start : Start Guest Mode) → World →
    shape.Op start.guest start.mode → World → List Event → Prop

/-- Successful recognition. Fetch faults, rejects and traps remain results
of Shape.cycle. This predicate must not be used to discard those results. -/
def recognizes {shape : Shape Guest (Env Guest) Mode World Event Fault}
    (classify : Classification shape Family) (family : Family)
    (valuation : Env Guest) (start : Start Guest Mode) (world : World) : Prop :=
  start.guest = valuation ∧
  shape.modeAt valuation start.guest world = start.mode ∧
  ∃ opcode after events,
    Driving shape.fetch valuation start (shape.decoder valuation start) world
      ⟨.ok opcode, after, events⟩ ∧
    classify family valuation start world opcode after events

/-- A proposed symbolic family predicate is checked in both directions over
the very same input valuation. Only mode and world are supplied. The start uses the valuation itself. -/
def RecognitionExact [FPInterpretation]
    {shape : Shape Guest (Env Guest) Mode World Event Fault}
    (classify : Classification shape Family) (family : Family)
    (input : Env Guest → Mode × World)
    (predicate : Expr Guest .bool) : Prop :=
  ∀ valuation,
    (Eval.evalBool valuation predicate = true ↔
      recognizes classify family valuation ⟨valuation, (input valuation).1⟩ (input valuation).2)

/-- Optional reference. Several specifications can classify the same input.
No reference is needed for recognizes or RecognitionExact. -/
structure Specification (Guest : Ctx) (Mode World Family : Type) where
  specifier : String
  document : String
  revision : String
  profile : String
  specifiedAsBy : Family → Env Guest → Start Guest Mode → World → Prop

def agreesWith {shape : Shape Guest (Env Guest) Mode World Event Fault}
    (classify : Classification shape Family)
    (reference : Specification Guest Mode World Family)
    (family : Family) (valuation : Env Guest) (start : Start Guest Mode) (world : World) : Prop :=
  recognizes classify family valuation start world ↔
    reference.specifiedAsBy family valuation start world

end Mupu.FetchDecodeStep
