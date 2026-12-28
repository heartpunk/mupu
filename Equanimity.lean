module

public import Ayxg.QfAbv.Env

@[expose] public section

namespace Equanimity
open Ayxg.QfAbv (Ctx Env)

/-- Semantic adapters supply this relation from a projected AYXG model.
    This file neither enumerates successors nor implements UTEM or WRUH. -/
structure GuardedRun (Request Raw Guard : Type) where
  completed : Request → Raw → Guard → Raw → Prop

/-- A valuation assigns each symbolic variable a value of its declared sort. -/
structure Signature where
  Ty : Type
  Value : Ty → Type
  Var : Ty → Type

abbrev Valuation (s : Signature) := (i : s.Ty) → s.Var i → s.Value i

structure Boundary (A Raw B : Type) where
  enter : A → Raw → Prop
  leave : Raw → B → Prop

/-- X is pulled back along the supplied successor update u. -/
def splitCut {V S : Type} (g : V → Prop) (u : V → S) (X : S → Prop) :=
  ((fun v => g v ∧ X (u v)), (fun v => g v ∧ ¬ X (u v)))

theorem cut_partition {V S : Type} (g : V → Prop) (u : V → S)
    (X : S → Prop) (v : V) :
    ((splitCut g u X).1 v ∨ (splitCut g u X).2 v) ↔ g v := by
  change ((g v ∧ X (u v)) ∨ (g v ∧ ¬ X (u v))) ↔ g v
  constructor
  · intro h
    exact h.elim And.left And.left
  · intro h
    by_cases hx : X (u v)
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr ⟨h, hx⟩

def Silent {S O : Type} (retain : S → O) (start : S) (after : List S) : Prop :=
  ∀ s ∈ after, retain s = retain start

example : ¬ Silent (fun n : Nat => n) 0 [1, 0] := by
  intro h
  have bad := h 1 (by simp)
  cases bad

structure Location where
  artifact : String
  edgeIndex : Nat
  expressionPath : List Nat

inductive Outcome (A : Type) (Diagnostic : Type := String) where
  | ok (a : A)
  | reject (reason : Diagnostic)
  | trap (reason : Diagnostic)

structure Frame (W E A : Type) (Diagnostic : Type := String) where
  outcome : Outcome A Diagnostic
  world : W
  events : List E

/-- Sequence two effectful relations. The continuation closes over any
    earlier inputs and receives the actual intermediate result and world. -/
def Frame.bind {W E A B D : Type}
    (first : Frame W E A D → Prop)
    (next : A → W → Frame W E B D → Prop)
    (out : Frame W E B D) : Prop :=
  ∃ mid, first mid ∧
    match mid.outcome with
    | .reject why => out = ⟨.reject why, mid.world, mid.events⟩
    | .trap why => out = ⟨.trap why, mid.world, mid.events⟩
    | .ok value => ∃ last, next value mid.world last ∧
        out = ⟨last.outcome, last.world, mid.events ++ last.events⟩

structure Source where
  artifact : String
  bytes : ByteArray

structure Span (src : Source) where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi
  bounded : hi ≤ src.bytes.size

structure Grammar where
  dialect : String
  Rule : Type
  entryRule : Rule

inductive Tree (g : Grammar) (src : Source) where
  | token (origin : Span src)
  | form (rule : g.Rule) (children : List (Tree g src))

structure Code where
  format : String
  words : Array UInt32

structure OpAt (c : Code) (site : Fin c.words.size) where
  opcode : Nat
  operands : List Nat
  companions : List (Fin c.words.size)

structure Abi where
  interfaceName : String
  Op : Type
  Args : Op → Type
  Reply : Op → Type

inductive AbiEvent (api : Abi) where
  | request (invocation : Nat) (op : api.Op) (args : api.Args op)
  | reply (invocation : Nat) (op : api.Op) (answer : api.Reply op)

structure Lineage where
  occurrence : Location
  derivedFrom : List Location

/-- Dependent endpoint specifications anchor parse in a grammar derivation
    and decode in a mode-specific encoding relation at a particular site. -/
structure LanguageContracts (Mode : Type) where
  derives : (g : Grammar) → (src : Source) → Tree g src → Prop
  decodes : (c : Code) → (s : Fin c.words.size) → Mode → OpAt c s → Prop
  transitions : (G : Ctx) → (c : Code) → (s : Fin c.words.size) → OpAt c s → Env G → Env G → Prop

def OneGuestStep {G : Ctx} {M : Type} (model : LanguageContracts M) (c : Code)
    (s : Fin c.words.size) (op : OpAt c s) (pre post : Env G) : Prop :=
  model.transitions G c s op pre post

end Equanimity
