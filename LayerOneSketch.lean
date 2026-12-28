module

public import Lean.Data.Json.Parser
public import FetchDecodeStep
public import Reference.NativeCar
public import Fsoa.Compiler
public import Ayxg.LTS.QfAbv.Region
public import Ayxg.LTS.QfAbv.SymbolicStep
public import Wruh.FreshExtraction

@[expose] public section

namespace Equanimity.LayerOne
open Ayxg Ayxg.QfAbv Ayxg.LTS.QfAbv
open Wruh.FreshExtraction

set_option autoImplicit false

abbrev Branch := SymbolicTransitionSystem.SymbolicSuccessor

namespace Plumbing

-- A history contains only the labelled transitions of the underlying machine.
abbrev History (Raw Label : Type) := List (Raw × Label × Raw)

variable {Raw Label : Type}

/-- The observation has only the FSOA monitor. Its two readings are AYXG environments. -/
structure Observation (C : Type) (Γ I O : Ctx) {H : Ctx}
    (original : Fsoa.SymbolicView Γ H) where
  monitor : Fsoa.Compiler.Monitor C H I O

namespace Observation
variable {C : Type} {Γ I O : Ctx} [FPInterpretation]
variable {H : Ctx} {original : Fsoa.SymbolicView Γ H} (o : Observation C Γ I O original)

def host (original : Fsoa.SymbolicView Γ H) (s : Config C Γ) : Env H := Subst.eval original s.env

def guestEnter (input : Env I) (s : Config C Γ) : Prop :=
  o.monitor.entry.Holds ⟨s.control, host original s⟩ ∧
  Subst.eval o.monitor.input (host original s) = input

def read (start s : Config C Γ) : Env O :=
  (o.monitor.readPacket (host original start) (host original s)).2

def stop (start : Config C Γ) (first : Bool) (s : Config C Γ) : Prop :=
  o.monitor.matchedExit (host original start) first ⟨s.control, host original s⟩

end Observation

namespace Observation
variable {Γ I O : Ctx} [FPInterpretation]
variable {H : Ctx} {original : Fsoa.SymbolicView Γ H} (o : Observation Unit Γ I O original)

def stopExpr (first : Bool) (now : StateUpdate Γ Γ) : Expr Γ .bool :=
  Fsoa.SymbolicView.bind
    (fun v => (original v).subst now.toSubst)
    (fun v => (o.monitor.capture v).subst original)
    ((o.monitor.exit first).formulaAt ())

theorem stopExpr_iff (v : Env Γ) (first : Bool) (now : StateUpdate Γ Γ) :
    Eval.evalBool v (o.stopExpr first now) = true ↔
      o.stop ⟨(), v⟩ first ⟨(), now.eval v⟩ := by
  have compose {U V W : Ctx} (a : Fsoa.SymbolicView U V) (b : Fsoa.SymbolicView V W) (x : Env U) :
      Subst.eval (fun i => (b i).subst a) x = Subst.eval b (Subst.eval a x) := by
    apply Fsoa.SymbolicView.env_ext
    intro d i
    rw [Subst.eval_lookup, Subst.eval_lookup, Expr.eval_subst]
  unfold stopExpr
  rw [Fsoa.SymbolicView.eval_bind, compose, compose, ← StateUpdate.eval_eq_subst_eval]
  rfl

end Observation

inductive Segment (step : Raw → Label → Raw → Prop) (stop : Bool → Raw → Prop) :
    Bool → Raw → History Raw Label → Raw → Prop where
  | here {atEntry state} : stop atEntry state → Segment step stop atEntry state [] state
  | advance {atEntry source label target tail finish} :
      ¬ stop atEntry source → step source label target → Segment step stop false target tail finish →
      Segment step stop atEntry source ((source, label, target) :: tail) finish

section
variable [FPInterpretation] {I R : Ctx} {E : Type}
open SymbolicTransitionSystem

/-- Recover the full labelled history, starting from the actual input update. -/
def historyAt (v : Env I) : Config Unit R → List (Branch E I R) → History (Config Unit R) E
  | _, [] => []
  | s, b :: bs =>
    let t := Config.mk () (b.step.update.eval v)
    (s, b.edge, t) :: historyAt v t bs

/-- Every finite labelled history is returned at its own length exactly when
    it starts in the input and reaches the first exit. -/
theorem Segment.symbolicFirstExits_iff (m : SymbolicTransitionSystem Unit R E)
    (test : Bool → StateUpdate I R → Expr I .bool) (v : Env I) (n : Nat) (a : Bool) (s : QFAbvAdapter I R)
    (stop : Bool → Config Unit R → Prop)
    (denotes : ∀ first u, Eval.evalBool v (test first u) = true ↔ stop first ⟨(), u.eval v⟩)
    (h : History (Config Unit R) E) (z : Config Unit R) :
    (∃ p ∈ m.symbolicFirstExits test n a s, historyAt v ⟨(), s.update.eval v⟩ p.1 = h ∧
      Eval.evalBool v p.2.guard = true ∧ (⟨(), p.2.update.eval v⟩ : Config Unit R) = z) ↔
    Eval.evalBool v s.guard = true ∧ h.length = n ∧
      Segment m.toLTS.Tr stop
        a ⟨(), s.update.eval v⟩ h z := by
  induction n generalizing a s h with
  | zero =>
    simp only [symbolicFirstExits, Ayxg.Enumeration.mem_ofList, List.mem_singleton, exists_eq_left, historyAt, restrictAt_iff, denotes]
    constructor
    · rintro ⟨rfl, ⟨g, stop⟩, rfl⟩
      exact ⟨g, rfl, .here stop⟩
    · rintro ⟨g, len, seg⟩
      cases seg with
      | here stop => exact ⟨rfl, ⟨g, stop⟩, rfl⟩
      | advance => simp at len
  | succ n ih =>
    let live := restrictAt s (.boolNot (test a s.update))
    have live_iff : Eval.evalBool v live.guard = true ↔
        Eval.evalBool v s.guard = true ∧ ¬ stop a ⟨(), s.update.eval v⟩ := by
      rw [restrictAt_iff]
      simp [← denotes, Eval.evalBool, Eval.eval]
    constructor
    · rintro ⟨p, mem, rfl, g, rfl⟩
      rw [symbolicFirstExits] at mem
      obtain ⟨b, hb, mapped⟩ := Ayxg.Enumeration.mem_flatMap.mp mem
      obtain ⟨tail, ht, rfl⟩ := Ayxg.Enumeration.mem_map.mp mapped
      obtain ⟨gb, len, seg⟩ := (ih false b.step (historyAt v ⟨(), b.step.update.eval v⟩ tail.1)).mp
        ⟨tail, ht, rfl, g, rfl⟩
      obtain ⟨gl, tr⟩ := (m.symbolicStep_denotes_iff live v b.edge (b.step.update.eval v)).mp
        ⟨b, hb, rfl, gb, rfl⟩
      obtain ⟨gs, cont⟩ := live_iff.mp gl
      exact ⟨gs, congrArg Nat.succ len, .advance cont tr seg⟩
    · rintro ⟨gs, len, seg⟩
      cases seg with
      | here => simp at len
      | @advance _ _ e t tail _ cont tr seg =>
        obtain ⟨b, hb, he, gb, hu⟩ := (m.symbolicStep_denotes_iff live v e t.env).mpr
          ⟨live_iff.mpr ⟨gs, cont⟩, tr⟩
        have eq : (⟨(), b.step.update.eval v⟩ : Config Unit R) = t := by
          cases t with
          | mk c env => cases c; exact congrArg (Config.mk ()) hu
        rw [← eq] at seg
        obtain ⟨p, hp, obs, g, last⟩ := (ih false b.step tail).mpr
          ⟨gb, Nat.succ.inj len, seg⟩
        refine ⟨(b :: p.1, p.2), ?_, ?_, g, last⟩
        · rw [symbolicFirstExits]
          exact Ayxg.Enumeration.mem_flatMap.mpr ⟨b, hb, Ayxg.Enumeration.mem_map.mpr ⟨p, hp, rfl⟩⟩
        · rw [eq] at obs
          simp only [historyAt, he, eq, obs]

/-- The actual stage consumer, with no depth or independent admission premise. -/
theorem Segment.guardedRun_iff {Q : Type} {J : Ctx} (r : Futamura.Sketch.Residual R J E)
    (test : Q → Bool → StateUpdate I R → Expr I .bool) (q : Q) (v : Env I) (s : QFAbvAdapter I R)
    (stop : Bool → Config Unit R → Prop)
    (denotes : ∀ first u, Eval.evalBool v (test q first u) = true ↔ stop first ⟨(), u.eval v⟩)
    (h : History (Config Unit R) E) (z : Config Unit R) :
    (∃ g last, (Mupu.guardedRun r test).completed q ([], s) g last ∧
      Eval.evalBool v g = true ∧ historyAt v ⟨(), s.update.eval v⟩ last.1 = h ∧
      (⟨(), last.2.update.eval v⟩ : Config Unit R) = z) ↔
    Eval.evalBool v s.guard = true ∧
      Segment r.system.toLTS.Tr stop
        true ⟨(), s.update.eval v⟩ h z := by
  constructor
  · rintro ⟨g, ⟨edges, last⟩, ⟨rfl, _, bs, ⟨n, mem⟩, eq⟩, hv, hist, final⟩
    change edges = [] ++ bs at eq
    subst edges
    obtain ⟨hg, _, seg⟩ := (Segment.symbolicFirstExits_iff r.system (test q) v n true s stop denotes h z).mp
      ⟨(bs, last), mem, hist, hv, final⟩
    exact ⟨hg, seg⟩
  · rintro ⟨hg, seg⟩
    obtain ⟨⟨edges, last⟩, mem, hist, hv, final⟩ :=
      (Segment.symbolicFirstExits_iff r.system (test q) v h.length true s stop denotes h z).mpr ⟨hg, rfl, seg⟩
    exact ⟨last.guard, (edges, last), ⟨rfl, ⟨v, hv⟩, edges, ⟨h.length, mem⟩, rfl⟩, hv, hist, final⟩

end

-- Regression: a return to the entry state may require one real edge.
theorem oneSelfLoop (step : Raw → Label → Raw → Prop) (state : Raw) (label : Label)
    (enabled : step state label state) :
    Segment step (fun atEntry _ => atEntry = false) true state [(state, label, state)] state :=
  .advance (by decide) enabled (.here rfl)

end Plumbing

variable [FPInterpretation]

variable {C E : Type} {Γ H : Ctx} {original : Fsoa.SymbolicView Γ H}

/- W3C Web Annotation Data Model §§3–4. IRIs and UTC dateTimes are
    lexical values here. Validation and RDF handling belong at interchange. -/
namespace WebAnnotation

abbrev IRI := String

inductive Motivation where
  | assessing | bookmarking | classifying | commenting | describing
  | editing | highlighting | identifying | linking | moderating
  | questioning | replying | tagging | other (iri : IRI)

structure Metadata where
  creator : List IRI := []
  created : Option String := none
  modified : Option String := none
  rights : List IRI := []
  canonical : Option IRI := none
  via : List IRI := []
  additionalTypes : List IRI := []

inductive Direction where
  | ltr | rtl | auto

/-- An external resource identified by IRI. -/
structure Resource extends Metadata where
  id : IRI
  format : List String := []
  language : List String := []
  processingLanguage : Option String := none
  textDirection : Option Direction := none

/-- The selector type can depend on the source. MUPU uses a single
    exact edge set. Other applications can use a family of selectors. -/
structure SpecificResource.{u, v} (Source : Type u) (Selector : Source → Type v)
    extends Metadata where
  id : Option IRI := none
  source : Source
  selector : Selector source
  state : List IRI := []
  purpose : List Motivation := []
  scope : List IRI := []
  styleClass : List String := []
  renderedVia : List IRI := []

def SpecificResource.types.{u,v} {S : Type u} {F : S → Type v} (r : SpecificResource S F) :=
  "http://www.w3.org/ns/oa#SpecificResource" :: r.additionalTypes

/-- These fields describe the annotation itself. Its target and body
    below stay typed, including a pair of targets for a handoff. -/
structure Description extends Metadata where
  id : IRI
  motivation : List Motivation
  generator : List IRI := []
  generated : Option String := none
  audience : List IRI := []
  stylesheet : Option IRI := none
  additionalContexts : List IRI := []

end WebAnnotation

structure WebAnnotation.{u, v} (Target : Type u) (Body : Target → Sort v)
    extends WebAnnotation.Description where
  target : Target
  body : Body target

namespace WebAnnotation
universe u v
variable {T : Type u} {B : T → Sort v}

def context (a : WebAnnotation T B) :=
  "http://www.w3.org/ns/anno.jsonld" :: a.additionalContexts

def types (a : WebAnnotation T B) :=
  "http://www.w3.org/ns/oa#Annotation" :: a.additionalTypes

/-- The W3C bodyValue shorthand is an alternative view of a plain
    string body, never a second independently supplied body. -/
def bodyValue (a : WebAnnotation T (fun _ => String)) := a.body

end WebAnnotation

namespace WebAnnotation

open Ayxg.Storage

def edgeCount (m : SymbolicTransitionSystem Unit Γ E) : Nat :=
  let xs := m.transAt ()
  letI := xs.inst
  letI : Std.IteratorLoop xs.State Id Id := .defaultImplementation
  xs.iter.length

/-- The finite residual is identified by the actual model. Cache only its
    size for checked coordinates, never a second copy of its edge table. -/
structure ModelSource (m : SymbolicTransitionSystem Unit Γ E) where
  size : Nat
  exactSize : size = edgeCount m

def ModelSource.ofModel (m : SymbolicTransitionSystem Unit Γ E) : ModelSource m :=
  ⟨edgeCount m, rfl⟩

variable {m : SymbolicTransitionSystem Unit Γ E}

def ModelSource.rhs {Δ : Ctx} : StateUpdate Γ Δ → List (TypedExpr Γ)
  | .nil => []
  | .cons e rest => ⟨_, e⟩ :: ModelSource.rhs rest

def ModelSource.contextKey (ctx : Ctx) : Car.Value :=
  .array (ctx.toArray.map fun d => .array #[.text d.name, .text (JsonCodec.sortJson d.sort).compress])

/-- Use the existing AYXG typed DAG writer. Local expression offsets from
    the input file never enter the key. Preserve the application edge label
    as well as the guard and every simultaneous assignment. -/
def ModelSource.edgeBlock [Lean.ToJson E] [Lean.FromJson E] [DecidableEq E]
    (_src : ModelSource m) (e : E) : IO ByteArray := do
  let tag := (Lean.toJson e).compress
  let decoded : E ← IO.ofExcept (Lean.Json.parse tag >>= Lean.fromJson?)
  unless decoded = e do throw (IO.userError "edge label does not round-trip")
  let label := m.edgeSemantics.symbolicLabel e
  let roots : List (TypedExpr Γ) := ⟨_, label.guard⟩ :: ModelSource.rhs label.update
  let payload : Car.Value := .array #[.text "ayxg/unit-edge/v1", ModelSource.contextKey Γ, .text tag]
  let artifact ← IO.ofExcept (CborArtifact.Artifact.ofRoots roots payload)
  artifact.encode

-- TODO: Check that independently loading the same complete AYXG model from JSON
-- and CBOR yields identical model and edge CIDs, including shared expressions
-- and repeated edge occurrences. The current check covers expression roots only.
/-- Residual snapshots are distinct from native WRUH archives. Stream the
    actual residual, retaining one link per page and at most 1024 edge links.
    The page layout is part of the v2 encoding. -/
def ModelSource.store [Lean.ToJson E] [Lean.FromJson E] [DecidableEq E]
    (src : ModelSource m) (emit : ByteArray → ByteArray → IO Unit) : IO ByteArray :=
  let xs := m.transAt ()
  letI := xs.inst
  letI : Std.IteratorLoop xs.State Id IO := .defaultImplementation
  do
    let write := fun (block : ByteArray) => do
      let cid ← Car.dagCborCid block
      emit cid block
      return Car.Value.link cid
    let mut pages := #[]
    let mut links := #[]
    for e in xs.iter do
      links := links.push (← write (← src.edgeBlock e))
      if links.size == 1024 then
        pages := pages.push (← write (← Car.encodeDagCbor (.array links)))
        links := #[]
    unless links.isEmpty do
      pages := pages.push (← write (← Car.encodeDagCbor (.array links)))
    let manifest ← Car.encodeDagCbor (.array #[.text "ayxg/unit-model/v2", ModelSource.contextKey Γ, .array pages])
    let root ← Car.dagCborCid manifest
    emit root manifest
    return root

/-- CIDv1, multibase lower-case hexadecimal. -/
def cidIri (cid : ByteArray) : IRI := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := "ipfs://f"
  for byte in cid.data do
    s := (s.push digits[byte.toNat / 16]!).push digits[byte.toNat % 16]!
  return s

/-- Source identity at interchange is derived from content, never supplied. -/
def ModelSource.resource [Lean.ToJson E] [Lean.FromJson E] [DecidableEq E]
    (src : ModelSource m) : IO Resource := do
  return { id := cidIri (← src.store (fun _ _ => pure ())) }

/-- An inclusive range of occurrence indices. One edge uses equal endpoints. -/
structure EdgeRange (size : Nat) where
  first : Fin size
  last : Fin size
  ordered : first.val ≤ last.val

/-- Union of inclusive ranges in the exact content-addressed edge table. -/
structure EdgeSelector (src : ModelSource m) where
  ranges : Array (EdgeRange src.size)

namespace EdgeSelector
variable {src : ModelSource m}

/-- Membership is a query on the reified selector, without enumerating states. -/
def contains (s : EdgeSelector src) (index : Nat) : Bool :=
  s.ranges.any fun r => r.first.val ≤ index && index ≤ r.last.val

def checkedRanges (size : Nat) (spans : Array (Nat × Nat)) :
    Option (Array (EdgeRange size)) :=
  spans.mapM fun (lo, hi) => do
    if h : lo ≤ hi ∧ hi < size then
      return ⟨⟨lo, lt_of_le_of_lt h.1 h.2⟩, ⟨hi, h.2⟩, h.1⟩
    else none

/-- Check coordinates once. Never silently shorten an invalid range. -/
def fromRanges? (source : ModelSource m) (spans : Array (Nat × Nat)) :
    Option (EdgeSelector source) := do
  return ⟨← checkedRanges source.size spans⟩

/-- Stream just the requested residual occurrences to the consumer, once
    each in model order even when ranges overlap. -/
def fold {α : Type} (s : EdgeSelector src) (init : α) (visit : α → Nat → E → α) : α :=
  let xs := m.transAt ()
  letI := xs.inst
  letI : Std.IteratorLoop xs.State Id Id := .defaultImplementation
  Id.run do
    let spans := s.ranges.qsort (fun a b => a.first.val < b.first.val)
    let mut acc := init
    let mut i := 0
    let mut j := 0
    for e in xs.iter do
      for _ in [j:spans.size] do
        if h : j < spans.size then
          if i ≤ spans[j].last.val then break
          j := j + 1
      if h : j < spans.size then
        if spans[j].first.val ≤ i then acc := visit acc i e
      else break
      i := i + 1
    return acc

#guard (checkedRanges 4 #[(0,0), (2,4)]).isNone
#guard (checkedRanges 4 #[(2,1)]).isNone

end EdgeSelector

abbrev EdgeTarget (model : SymbolicTransitionSystem Unit Γ E) :=
  SpecificResource (ModelSource model) EdgeSelector

def EdgeTarget.fromRanges? (source : ModelSource m) (spans : Array (Nat × Nat)) :
    Option (EdgeTarget m) := do
  return { source, selector := ← EdgeSelector.fromRanges? source spans }

/-- Hash once per model, then resolve any number of external targets against
    the same immutable source. No table traversal per annotation. -/
def EdgeTarget.resolver [Lean.ToJson E] [Lean.FromJson E] [DecidableEq E]
    (source : ModelSource m) :
    IO (IRI → Array (Nat × Nat) → Option (EdgeTarget m)) := do
  let pinned := (← source.resource).id
  return fun expected spans =>
    if expected == pinned then fromRanges? source spans else none

open Futamura.Reference

/-- Addresses are local to a particular authenticated WRUH payload.
    A whole shard can be selected without listing its occurrences. -/
inductive ShardSelection where
  | whole
  | only (ids : Std.HashSet (Nat × Nat))

/-- A native target and a projected target have different sources and
    coordinates. Neither is implicitly convertible to the other. -/
abbrev NativeTarget :=
  SpecificResource NativeCar.Key (fun _ => Std.HashMap NativeCar.Key ShardSelection)

def NativeTarget.resource (t : NativeTarget) : Resource :=
  { id := cidIri ⟨t.source.toArray⟩ }

/-- Resolve only selected payloads. Reject absent payloads, missing outcomes
    and ambiguous occurrence IDs. No partial result escapes on failure. -/
def NativeTarget.fold {α : Type} (t : NativeTarget) (image : NativeCar.LoadedObject)
    (path : System.FilePath) (init : α)
    (visit : α → NativeCar.ShardRef → {ctx : Ctx} → NativeShard.Edge ctx → α) : IO α := do
  let (result, remaining) ← NativeCar.foldLoaded image path
    (fun ref => t.selector.contains ref.payload) (init, t.selector)
    (fun (acc, pending) ref shard => do
      let some selection := pending[ref.payload]? | throw (IO.userError "unexpected shard")
      let mut seen : Std.HashSet (Nat × Nat) := {}
      let mut out := acc
      for e in shard.edges do
        let k := (e.site, e.outcome)
        if let .only ids := selection then
          unless ids.contains k do continue
        if seen.contains k then throw (IO.userError "ambiguous edge occurrence")
        seen := seen.insert k
        out := visit out ref e
      if let .only ids := selection then
        unless seen.size == ids.size do throw (IO.userError "missing edge occurrence")
      return (out, pending.erase ref.payload)) (some t.source)
  unless remaining.isEmpty do throw (IO.userError "missing shard in annotation target")
  return result

end WebAnnotation

/-- Load and Step are proposed readings. They carry no correctness evidence.
    Other annotations can use the same target with any other body. -/
inductive Operation where
  | load | step
  deriving DecidableEq

structure Proposal (role : Operation) (C : Type) (Γ I O : Ctx) {H : Ctx}
    (original : Fsoa.SymbolicView Γ H) where
  observation : Plumbing.Observation C Γ I O original

def Proposal.role {role : Operation} {I O : Ctx}
    (_ : Proposal role C Γ I O original) := role

/-- Fix the FSOA mapping at the residual and guest schemas. The original
    binary's source context need not be the residual context. -/
structure Representation (H G : Ctx) where
  hostValid : Fsoa.Constraints H
  guestValid : Fsoa.Constraints G
  quotient : Fsoa.SourceQuotient ⟨H, G, hostValid, guestValid⟩
  mapping : Fsoa.LosslessStateMapping ⟨H, G, hostValid, guestValid⟩ quotient

namespace Representation
variable {H G : Ctx} (r : Representation H G)

/-- Validity is a conclusion for each actual pair, never an admission test. -/
def Represents (host : Env H) (guest : Env G) : Prop :=
  r.hostValid.Holds host ∧ r.guestValid.Holds guest ∧ r.mapping.val.Relates host guest

theorem sameGuest_iff {s t : Env H} {x y : Env G}
    (left : r.Represents s x) (right : r.Represents t y) :
    x = y ↔ r.quotient.Relates s t := by
  obtain ⟨hs, hx, sx⟩ := left
  obtain ⟨ht, hy, ty⟩ := right
  obtain ⟨respects, bij⟩ := r.mapping.property
  constructor
  · rintro rfl
    obtain ⟨u, hu, _, unique⟩ := bij.backward x hx
    have eqv := r.quotient.equivalence
    exact eqv.trans (x := ⟨s, hs⟩) (y := ⟨u, hu⟩) (z := ⟨t, ht⟩)
      (unique s hs sx) (eqv.symm (x := ⟨t, ht⟩) (y := ⟨u, hu⟩) (unique t ht ty))
  · intro related
    obtain ⟨_, _, _, unique⟩ := bij.forward t ht
    exact (unique x hx ((respects s t x hs ht hx related).mp sx)).trans (unique y hy ty).symm

end Representation

end Equanimity.LayerOne
