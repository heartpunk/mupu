module

public import Ports
public import InstructionCycle

@[expose] public section

namespace Mupu.Regions
open Ayxg.QfAbv (Ctx Env)
open Equanimity Equanimity.Ports

set_option autoImplicit false

structure Lex where
  State : Type
  Terminal : Type
  trivia : State → (source : Source) → Span source → State → Prop
  recognizes : State → (source : Source) → Span source → Terminal → State → Prop
  ends : State → (source : Source) → Nat → State → Prop
  rejects : State → Source → Nat → Diagnostic → Prop
  traps : State → Source → Nat → Diagnostic → Prop

structure Lex.Input (rules : Lex) where
  source : Source
  cursor : Fin (source.bytes.size + 1)
  state : rules.State

inductive Lex.Result (rules : Lex) where
  | terminal (source : Source) (extent : Span source) (symbol : rules.Terminal) (after : rules.State)
  | endOfInput (after : rules.State)

abbrev Lex.Output (rules : Lex) := Outcome rules.Result Diagnostic

def Lex.valid (rules : Lex) (input : rules.Input) : rules.Output → Prop
  | .ok (.terminal source extent symbol after) =>
      source = input.source ∧ input.cursor.val ≤ extent.lo ∧
      ∃ skipped : Span source, ∃ ready,
        skipped.lo = input.cursor.val ∧ skipped.hi = extent.lo ∧
        rules.trivia input.state source skipped ready ∧
        rules.recognizes ready source extent symbol after
  | .ok (.endOfInput after) =>
      ∃ skipped : Span input.source, ∃ ready,
        skipped.lo = input.cursor.val ∧ skipped.hi = input.source.bytes.size ∧
        rules.trivia input.state input.source skipped ready ∧
        rules.ends ready input.source skipped.hi after
  | .reject reason => rules.rejects input.state input.source input.cursor.val reason
  | .trap reason => rules.traps input.state input.source input.cursor.val reason

theorem Lex.terminalBounded (rules : Lex) (input : rules.Input)
    (source : Source) (extent : Span source) (symbol : rules.Terminal) (after : rules.State)
    (accepted : rules.valid input (.ok (.terminal source extent symbol after))) :
    input.cursor.val ≤ extent.hi ∧ extent.hi ≤ input.source.bytes.size := by
  obtain ⟨same, starts, _⟩ := accepted
  exact ⟨Nat.le_trans starts extent.ordered, same ▸ extent.bounded⟩

structure Parse where
  grammar : Grammar
  Context : Type
  derives : Context → (source : Source) → grammar.Rule → Span source → Ports.Syntax grammar source → Prop
  rejects : Context → Source → grammar.Rule → Nat → Diagnostic → Prop
  traps : Context → Source → grammar.Rule → Nat → Diagnostic → Prop

structure Parse.Input (rules : Parse) where
  source : Source
  cursor : Fin (source.bytes.size + 1)
  category : rules.grammar.Rule
  context : rules.Context

abbrev Parse.Output (rules : Parse) :=
  Outcome (Σ source, Span source × Ports.Syntax rules.grammar source) Diagnostic

def Parse.valid (rules : Parse) (language : LanguageContracts Mode) (input : rules.Input) :
    rules.Output → Prop
  | .ok result =>
      result.1 = input.source ∧ result.2.1.lo = input.cursor.val ∧
      rules.derives input.context result.1 input.category result.2.1 result.2.2 ∧
      (input.category = rules.grammar.entryRule → input.cursor.val = 0 →
        result.2.1.hi = input.source.bytes.size → language.derives rules.grammar result.1 result.2.2.tree)
  | .reject reason => rules.rejects input.context input.source input.category input.cursor.val reason
  | .trap reason => rules.traps input.context input.source input.category input.cursor.val reason

-- Consumed positions describe the encoding. Lookahead and physical reads
-- are separate observations, especially on a cache hit or a fault.
structure Decode (SyntaxTree : Type) where
  accessible : CodeObject SyntaxTree → Mode → Position → Prop
  encoding : DecodeInput SyntaxTree → List Site → Instruction → Prop
  rejects : DecodeInput SyntaxTree → List Site → Diagnostic → Prop
  traps : DecodeInput SyntaxTree → List Site → Diagnostic → Prop

structure Decode.Output where
  consumed : List Site
  outcome : Outcome Instruction Diagnostic

def Decode.valid {SyntaxTree : Type} (rules : Decode SyntaxTree)
    (input : DecodeInput SyntaxTree) (result : Decode.Output) : Prop :=
  (∀ site ∈ result.consumed, site.code = input.object.id ∧
    rules.accessible input.object input.mode site.pos) ∧
  match result.outcome with
  | .ok instruction => result.consumed.head? = some input.atSite ∧
      rules.encoding input result.consumed instruction
  | .reject reason => rules.rejects input result.consumed reason
  | .trap reason => rules.traps input result.consumed reason

structure Execute (G : Ctx) (interface : Abi) (SyntaxTree : Type) where
  transition : Instruction → Env G → World SyntaxTree →
    Frame (World SyntaxTree) (Event interface) (Env G) Diagnostic → Prop

def Execute.valid {G : Ctx} {interface : Abi} {SyntaxTree : Type} (rules : Execute G interface SyntaxTree)
    (instruction : Instruction) (before : Env G) (world : World SyntaxTree)
    (result : Frame (World SyntaxTree) (Event interface) (Env G) Diagnostic) : Prop :=
  rules.transition instruction before world result

-- A single active owner. The intermediate instruction is an existential
-- witness. The execution need not materialize it or stop between the roles.
structure DecodeExecute (G : Ctx) (interface : Abi) (SyntaxTree : Type) where
  cycle : FetchDecodeStep.Shape G Unit Mode (World SyntaxTree) (Event interface) Diagnostic

def DecodeExecute.valid {G : Ctx} {interface : Abi} {SyntaxTree : Type}
    (rules : DecodeExecute G interface SyntaxTree)
    (input : FetchDecodeStep.Start G Mode) (world : World SyntaxTree)
    (result : Frame (World SyntaxTree) (Event interface) (Env G) Diagnostic) : Prop :=
  rules.cycle.cycle () input world result

-- An instance is usable in a particular world. Merely recognizing file
-- headers supplies none of the postconditions about mappings or initial state.
structure Load (G : Ctx) (interface : Abi) (SyntaxTree : Type) where
  maps : ResolvedArtifact SyntaxTree → World SyntaxTree → Instance SyntaxTree → World SyntaxTree → Prop
  initial : Instance SyntaxTree → World SyntaxTree → Env G → Prop
  effects : ResolvedArtifact SyntaxTree → World SyntaxTree →
    Frame (World SyntaxTree) (Event interface) (Instance SyntaxTree × Env G) Diagnostic → Prop

def Load.valid {G : Ctx} {interface : Abi} {SyntaxTree : Type} (rules : Load G interface SyntaxTree)
    (image : ResolvedArtifact SyntaxTree) (before : World SyntaxTree)
    (result : Frame (World SyntaxTree) (Event interface) (Instance SyntaxTree × Env G) Diagnostic) : Prop :=
  rules.effects image before result ∧
  match result.outcome with
  | .ok (loaded, initial) =>
      loaded.image = image ∧ loaded ∈ result.world.instances ∧
      rules.maps image before loaded result.world ∧ rules.initial loaded result.world initial
  | .reject _ | .trap _ => True

end Mupu.Regions
