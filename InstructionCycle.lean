module

public import Ports

@[expose] public section

namespace Mupu.FetchDecodeStep
open Ayxg.QfAbv (Ctx Env)
open _root_.Equanimity _root_.Equanimity.Ports

abbrev Byte := BitVec 8

/-- A demand relative to the current instruction. This is an
    architectural observation, not a cache-line read. -/
structure Demand where
  offset : Nat
  extraBytes : Nat
  deriving DecidableEq

abbrev Bytes (d : Demand) := Vector Byte (d.extraBytes + 1)

/-- An interaction with an instruction-visible memory view. The decoder can
    stop, or decide its next demand after observing the previous result.
    This is a semantic view, not another decoder that Equanimity must run. -/
inductive Plan (Op Fault : Type) where
  | done (outcome : Outcome Op Fault)
  | need (d : Demand) (next : Bytes d → Plan Op Fault)

structure Start (G : Ctx) (Mode : Type) where
  guest : Env G
  mode : Mode

/-- Each profile defines how to observe the presently executable bytes.
    The relation can report a fetch fault and thread world and effects. -/
abbrev Fetch (G : Ctx) (V Mode W E Fault : Type) :=
  (v : V) → (start : Start G Mode) → (d : Demand) → W →
    Frame W E (Bytes d) Fault → Prop

inductive Driving {G : Ctx} {V Mode W E Op Fault : Type}
    (fetch : Fetch G V Mode W E Fault) (v : V) (start : Start G Mode) :
    Plan Op Fault → W → Frame W E Op Fault → Prop where
  | done (outcome : Outcome Op Fault) (w : W) :
      Driving fetch v start (.done outcome) w ⟨outcome, w, []⟩
  | reject {d next w after events why} :
      fetch v start d w ⟨.reject why, after, events⟩ →
      Driving fetch v start (.need d next) w ⟨.reject why, after, events⟩
  | trap {d next w after events why} :
      fetch v start d w ⟨.trap why, after, events⟩ →
      Driving fetch v start (.need d next) w ⟨.trap why, after, events⟩
  | read {d next w after events bytes last} :
      fetch v start d w ⟨.ok bytes, after, events⟩ →
      Driving fetch v start (next bytes) after last →
      Driving fetch v start (.need d next) w
        ⟨last.outcome, last.world, events ++ last.events⟩

/-- The opcode type may depend on the guest environment and execution mode. The step
    receives the actual opcode returned by this execution's fetch/decode. -/
structure Shape (G : Ctx) (V Mode W E Fault : Type) where
  Op : Env G → Mode → Type
  modeAt : V → Env G → W → Mode
  fetch : Fetch G V Mode W E Fault
  decoder : (v : V) → (s : Start G Mode) → Plan (Op s.guest s.mode) Fault
  execute : (v : V) → (s : Start G Mode) → Op s.guest s.mode → W →
    Frame W E (Env G) Fault → Prop

def Shape.cycle {G : Ctx} {V Mode W E Fault : Type} (shape : Shape G V Mode W E Fault)
    (v : V) (s : Start G Mode) (w : W) (out : Frame W E (Env G) Fault) : Prop :=
  shape.modeAt v s.guest w = s.mode ∧
  Frame.bind (Driving shape.fetch v s (shape.decoder v s) w) (shape.execute v s) out

-- Review regression: the original cycle law holds for every outcome.
example {G : Ctx} {V Mode W E Fault : Type} (shape : Shape G V Mode W E Fault)
    (v : V) (s : Start G Mode) (w : W) (out : Frame W E (Env G) Fault) :
    shape.cycle v s w out ↔ (
  shape.modeAt v s.guest w = s.mode ∧
  ∃ decoded, Driving shape.fetch v s (shape.decoder v s) w decoded ∧
    match decoded.outcome with
    | .reject why => out = ⟨.reject why, decoded.world, decoded.events⟩
    | .trap why => out = ⟨.trap why, decoded.world, decoded.events⟩
    | .ok op => ∃ last, shape.execute v s op decoded.world last ∧
        out = ⟨last.outcome, last.world, decoded.events ++ last.events⟩) := by
  unfold Shape.cycle Frame.bind
  apply and_congr_right
  intro _
  apply exists_congr
  intro decoded
  cases decoded.outcome <;> rfl

/-- Each iteration obtains its next environment and mode from the previous guest
    and world, not the previous decoded op. Only successful steps recur. -/
inductive Cycles {G : Ctx} {V Mode W E Fault : Type}
    (shape : Shape G V Mode W E Fault) (v : V)
    (reenter : (guest : Env G) → W → Start G Mode → Prop) :
    Start G Mode → W → List (Frame W E (Env G) Fault) → Prop where
  | stop {s w last} : shape.cycle v s w last → Cycles shape v reenter s w [last]
  | more {s w guest after events entry tail} :
      shape.cycle v s w ⟨.ok guest, after, events⟩ →
      entry.guest = guest → reenter guest after entry →
      Cycles shape v reenter entry after tail →
      Cycles shape v reenter s w (⟨.ok guest, after, events⟩ :: tail)

end Mupu.FetchDecodeStep
