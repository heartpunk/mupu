module

public import Equanimity
public import Domains

@[expose] public section

namespace Equanimity.Ports
open EquanimityDomains

abbrev NodeId := EquanimityDomains.Id
abbrev Binding := Identifier
abbrev Core := KernelSyntax
abbrev TermQuery := Query
abbrev TermGoal := Goal

structure Phase where
  system : NodeId
  level : Int

structure Namespace where
  owner : NodeId
  name : String
  key : NodeId

structure Scope where
  id : NodeId
  phase : Phase
  encloses : List NodeId

structure GrammarContext where
  grammar : Grammar
  entryRule : grammar.Rule
  dialect : String
  declaredEntry : entryRule = grammar.entryRule
  declaredDialect : dialect = grammar.dialect

-- The checked Tree carries the grammar and bounded source spans. Syntax
-- also carries identifiers for generated occurrences, including their scopes.
structure Syntax (g : Grammar) (src : Source) where
  tree : Tree g src
  identifiers : List (Identifier × Option (Span src))

structure Context (n : Nat) where
  phase : Phase
  scope : Scope
  space : Namespace
  samePhase : scope.phase = phase
  locals : List (Core n)
  globals : List (Binding × Core n)

abbrev Judgment := Goal
structure Obligation (n : Nat) where
  id : NodeId
  context : Context n
  query : Query n
  sameLocals : query.locals = context.locals

structure MetaEntry (n : Nat) where
  id : TermMeta
  context : Context n
  expected : Intermediate n
  solution : Option (Intermediate n)

structure ElabState (n : Nat) where
  metas : List (MetaEntry n)
  levelMetas : List (UniverseMeta × Option (Level n UniverseMeta))
  pending : List (Obligation n)

structure ElabInput (g : Grammar) (src : Source) (n : Nat) where
  stx : Syntax g src
  context : Context n
  expected : Option (Intermediate n)
  state : ElabState n

structure ElabResult (n : Nat) where
  term : Intermediate n
  inferredType : Intermediate n
  state : ElabState n

inductive Value where
  | unit | bool (b : Bool) | bv (width : Nat) (bits : BitVec width)
  | integer (n : Int) | bytes (b : ByteArray) | ref (id : NodeId)
  | aggregate (layout : NodeId) (fields : List (String × Value))

structure Diagnostic where
  kind : NodeId
  origin : Option NodeId
  payload : Value

inductive CodeBody (SyntaxTree : Type) where
  | bytes (data : ByteArray)
  | tree (syntaxTree : SyntaxTree)
  | serialized (format : NodeId) (data : Value)
  | words (code : Code)

structure CodeObject (SyntaxTree : Type) where
  id : NodeId
  format : NodeId
  body : CodeBody SyntaxTree

inductive Position where
  | byte (offset : Nat) | treePath (children : List Nat) | slot (index : Nat)
  deriving DecidableEq
structure Site where
  code : NodeId
  pos : Position
  deriving DecidableEq
structure Mode where
  decoder : NodeId
  features : List (NodeId × Value)
structure DecodeInput (SyntaxTree : Type) where
  object : CodeObject SyntaxTree
  atSite : Site
  inObject : atSite.code = object.id
  mode : Mode
/-- Execution consumes the decoded operation. Decode.Output retains
    the consumed sites as metadata on the originating decode. -/
structure Instruction where
  opcode : NodeId
  operands : List (String × Value)

inductive ProgramBody (SyntaxTree : Type) (n : Nat) where
  | surface (syntaxTree : SyntaxTree)
  | core (term : Core n)
  | ir (schema : NodeId) (body : Value)
  | code (obj : CodeObject SyntaxTree)
structure Program (SyntaxTree : Type) (n : Nat) where
  id : NodeId
  system : NodeId
  body : ProgramBody SyntaxTree n
inductive Assumption where
  | pinnedArtifact (id : NodeId) (digest : String)
  | pinnedInput (port : NodeId) (value : Value)
  | requiredContract (id : NodeId) (args : List Value)
structure Target where
  format : NodeId
  abi : NodeId
  mode : Mode
structure SymbolNeed where
  occurrence : NodeId
  name : String
  abi : NodeId
structure Artifact (SyntaxTree : Type) where
  id : NodeId
  objects : List (CodeObject SyntaxTree)
  imports : List SymbolNeed
  exports : List (String × Site)
structure Provider where
  artifact : NodeId
  exportName : String
  abi : NodeId
  entry : Site
structure ResolvedArtifact (SyntaxTree : Type) where
  artifact : Artifact SyntaxTree
  bindings : List (SymbolNeed × Provider)
structure Instance (SyntaxTree : Type) where
  id : NodeId
  image : ResolvedArtifact SyntaxTree
  entries : List Site
structure World (SyntaxTree : Type) where
  contract : NodeId
  instances : List (Instance SyntaxTree)
  resources : List (NodeId × Value)
-- Reuse the dependent ABI request/reply payloads of the checked sketch.
structure Request (api : Abi) where
  invocation : Nat
  operation : api.Op
  arguments : api.Args operation
structure Reply (api : Abi) (r : Request api) where
  payload : api.Reply r.operation
abbrev Event := AbiEvent

inductive Subject (g : Grammar) (src : Source) (n : Nat) where
  | term (e : Core n) | stx (s : Syntax g src) | artifact (a : Artifact (Syntax g src))
structure CheckInput (g : Grammar) (src : Source) (n : Nat) where
  context : Context n
  subject : Subject g src n
  goal : Judgment n

end Equanimity.Ports
