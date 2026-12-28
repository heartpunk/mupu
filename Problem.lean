module

public import LayerOneSketch
public import Fsoa.Compiler
public import FirstFutamura
public import Wruh.FreshExtraction

@[expose] public section

namespace Mupu
open _root_.Equanimity _root_.Equanimity.LayerOne
open Ayxg.QfAbv Ayxg.LTS.QfAbv Futamura.Sketch Wruh.FreshExtraction

set_option autoImplicit false

variable [FPInterpretation]

/-- Fix the extractor, program and projection before interpreting the residual.
    The host graph is computed from these inputs, never supplied separately. -/
structure Extraction (sourceContext : Ctx) where
  Binary : Type
  Fixed : Type
  SourceEdge : Type
  ResidualEdge : Type
  residualContext : Ctx
  inputContext : Ctx
  adapter : Adapter Binary SourceEdge sourceContext
  binary : Binary
  projection : ProjectionSpec Fixed SourceEdge ResidualEdge sourceContext residualContext inputContext
  projector : FirstProjector (extractionSpec projection)
  fixed : Fixed
  /-- The symbolic view belongs to this exact projection. The section covers
      the full state domain, while the execution witness justifies the view
      on actual paired machine states. -/
  original : Fsoa.SymbolicView residualContext sourceContext
  embed : Env sourceContext → Env residualContext
  restore : ∀ s, Subst.eval original (embed s) = s
  correspondence : ∃ R, ProjectionCorrect (extractionSpec projection) fixed
      (extract adapter binary) (projectHost adapter projection projector binary fixed) R ∧
    ∀ s r, R s r → Subst.eval original r.env = s.env

variable {H : Ctx}

def Extraction.residual (source : Extraction H) :=
  projectHost source.adapter source.projection source.projector source.binary source.fixed

abbrev Extraction.State (source : Extraction H) := Config Unit source.residualContext
abbrev Extraction.History (source : Extraction H) := Plumbing.History source.State source.ResidualEdge

namespace Extraction

/-- A piece can be as small as one actual labelled transition. -/
abbrev Edge (s : Extraction H) :=
  { e : s.State × s.ResidualEdge × s.State // s.residual.system.toLTS.Tr e.1 e.2.1 e.2.2 }

def restrict (s : Extraction H) (piece : Set s.Edge) : Ayxg.LTS s.State s.ResidualEdge :=
  ⟨fun x label y => ∃ h, (⟨(x, label, y), h⟩ : s.Edge) ∈ piece⟩

variable (s : Extraction H) (left right : Set s.Edge)

theorem restrict_union (x label y) :
    (s.restrict (left ∪ right)).Tr x label y ↔
    (s.restrict left).Tr x label y ∨ (s.restrict right).Tr x label y := by
  simp only [restrict, Set.mem_union, exists_or]

/-- Even alternating single transitions recover the entire LTS when exhaustive.
    Equality also transports infinite executions, without a termination premise. -/
theorem recombine (cover : ∀ e : s.Edge, e ∈ left ∨ e ∈ right) :
    s.restrict (left ∪ right) = s.residual.system.toLTS := by
  unfold restrict
  congr 1
  funext x label y
  exact propext ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, cover ⟨(x, label, y), h⟩⟩⟩

end Extraction

/-- Run the actual edge system until the first match. A matched return
    carries both the monitor packet and any simultaneous native result.
    An earlier native return stays distinct. A blocked state has no return. -/
def invocation {Γ E Effect Result I O} (machine : System Γ E)
    (obs : Observations Γ E Effect Result)
    (m : Fsoa.Compiler.Monitor Unit H I O)
    (host : Config Unit Γ → Env H) (start : Config Unit Γ) :=
  let edges : Ayxg.LTS (Bool × Config Unit Γ) E :=
    ⟨fun s e t => machine.toLTS.Tr s.2 e t.2 ∧ t.1 = false⟩
  let view : Futamura.Interface (Bool × Config Unit Γ) E Unit Effect
      (Sum Result ((Env I × Env O) × Option Result)) := {
    entry := fun () => (true, start)
    observe := fun s e t => obs.effect s.2 e t.2
    result := fun s =>
      if Eval.evalBool (m.bound (host start) (host s.2)) ((m.exit s.1).formulaAt ()) then
        some (.inr (m.readPacket (host start) (host s.2), obs.result s.2))
      else (obs.result s.2).map Sum.inl }
  (Futamura.viewed edges view, view.result)

/-- A first-exit match immediately prevents another machine step, even
    if the underlying machine can loop on this very configuration. -/
theorem invocation_stops {Γ E Effect Result I O} (machine : System Γ E)
    (obs : Observations Γ E Effect Result) (m : Fsoa.Compiler.Monitor Unit H I O)
    (host : Config Unit Γ → Env H) (start now : Config Unit Γ) (first : Bool)
    (hit : m.matchedExit (host start) first ⟨(), host now⟩) :
    ¬ Ayxg.LTS.Diverges (invocation machine obs m host start).1 (first, now) := by
  rintro ⟨run, initial, next⟩
  have live := (next 0).1
  rw [initial] at live
  change Eval.evalBool (m.bound (host start) (host now)) ((m.exit first).formulaAt ()) = true at hit
  unfold Eval.evalBool at hit
  simp [hit] at live

/-- A silent self-loop diverges when neither result nor matched exit is present. -/
theorem invocation_loop {Γ E Effect Result I O} (machine : System Γ E)
    (obs : Observations Γ E Effect Result) (m : Fsoa.Compiler.Monitor Unit H I O)
    (host : Config Unit Γ → Env H) (s : Config Unit Γ) (e : E)
    (loop : machine.toLTS.Tr s e s) (silent : obs.effect s e s = none)
    (live : obs.result s = none)
    (miss : ∀ first, ¬ m.matchedExit (host s) first ⟨(), host s⟩) :
    Ayxg.LTS.Diverges (invocation machine obs m host s).1 (true,s) := by
  refine ⟨fun n => (n == 0, s), rfl, ?_⟩
  intro n
  refine ⟨?_, e, ⟨loop, rfl⟩, silent⟩
  have no := miss (n == 0)
  change ¬ Eval.evalBool (m.bound (host s) (host s)) ((m.exit (n == 0)).formulaAt ()) = true at no
  unfold Eval.evalBool at no
  simp [no, live]

def Extraction.referenceRun (source : Extraction H)
    {I O : Ctx} (m : Fsoa.Compiler.Monitor Unit H I O) (start : source.State) :=
  invocation (source.adapter.reference source.binary) source.projection.sourceObservations
    m Config.env ⟨(), Subst.eval source.original start.env⟩

def Extraction.residualRun (source : Extraction H)
    {I O : Ctx} (m : Fsoa.Compiler.Monitor Unit H I O) (start : source.State) :=
  invocation source.residual.system source.projection.residualObservations
    m (fun s => Subst.eval source.original s.env) start

/-- Every invocation pair must preserve the projection’s fixed AYXG view. -/
def Extraction.invocationAgreement (source : Extraction H)
    {I O : Ctx} (m : Fsoa.Compiler.Monitor Unit H I O)
    (start : source.State) : Prop :=
  let l := source.referenceRun m start
  let r := source.residualRun m start
  ∃ R, Ayxg.LTS.WeakBisimulation l.1 r.1 R ∧ Futamura.MatchResults l.1 r.1 l.2 r.2 R ∧
    (∀ s t, R s t → Subst.eval source.original t.2.env = s.2.env) ∧
    R (true, ⟨(), Subst.eval source.original start.env⟩) (true, start)

variable {contract : Fsoa.Compiler.Problem}

/-- Reuse the contract's entire mapping. The residual context can differ. -/
def Extraction.guestState (source : Extraction contract.source) :
    Representation source.residualContext contract.target where
  hostValid := contract.spaces.sourceValid.subst source.original
  guestValid := contract.spaces.targetValid
  quotient := contract.quotient.pullback source.original
  mapping := contract.mapping.pullback source.original source.embed source.restore

theorem Extraction.represents_iff (source : Extraction contract.source)
    (r : Env source.residualContext) (g : Env contract.target) :
    (source.guestState (contract := contract)).Represents r g ↔
      contract.Boundary (Subst.eval source.original r) g := by
  exact and_congr (Fsoa.Constraints.holds_subst source.original _ r)
    (and_congr Iff.rfl (contract.mapping.val.pullback_relates source.original r g))

/-- No separate guest-state interpretation is chosen by the projection proof. -/
theorem Extraction.projection_boundary (source : Extraction contract.source) :
    ∃ R, ProjectionCorrect (extractionSpec source.projection) source.fixed
        (extract source.adapter source.binary) source.residual R ∧
      ∀ s r, R s r → ∀ g,
        (source.guestState (contract := contract)).Represents r.env g ↔
          contract.Boundary s.env g := by
  obtain ⟨R, correct, reads⟩ := source.correspondence
  refine ⟨R, correct, fun s r paired g => ?_⟩
  rw [source.represents_iff (contract := contract), reads s r paired]

/-- Keep original edge labels until the projection reports a native result.
    A simultaneous monitor hit still reads the result at that endpoint. -/
def Extraction.running (source : Extraction H) : Ayxg.LTS source.State source.ResidualEdge :=
  ⟨fun s e t => source.projection.residualObservations.result s = none ∧
    source.residual.system.toLTS.Tr s e t⟩

theorem Extraction.residualRun_step (source : Extraction H)
    {I O : Ctx} (m : Fsoa.Compiler.Monitor Unit H I O)
    (start now next : source.State) (first : Bool) (event : Option source.projection.Effect) :
    (source.residualRun m start).1.Tr (first, now) event (false, next) ↔
      ¬ m.matchedExit (Subst.eval source.original start.env) first
          ⟨(), Subst.eval source.original now.env⟩ ∧
      ∃ e, source.running.Tr now e next ∧
        source.projection.residualObservations.effect now e next = event := by
  simp only [residualRun, invocation, Futamura.viewed, Fsoa.Compiler.Monitor.matchedExit,
    Region.Holds, running]
  split <;> simp_all [and_assoc, exists_and_left]

namespace Extraction
section
variable {source : Extraction H} {I O : Ctx}
    (o : Plumbing.Observation Unit source.residualContext I O source.original)

/-- Follow the existing symbolic execution from this physical state. -/
def exits (s : source.State) (h : source.History) (z : source.State) : Prop :=
  (∀ edge ∈ h, source.projection.residualObservations.result edge.1 = none) ∧
  ∃ guard last, (guardedRun source.residual (fun _ : Unit => o.stopExpr)).completed ()
      ([], QFAbvAdapter.identity source.residualContext) guard last ∧
    Eval.evalBool s.env guard = true ∧ Plumbing.historyAt s.env s last.1 = h ∧
    (⟨(), last.2.update.eval s.env⟩ : source.State) = z

/-- A native return cannot be skipped, even if a later state matches the monitor. -/
theorem exits_no_earlier_result {s z : source.State} {h : source.History}
    (run : exits (source := source) o s h z) {x e y}
    (edge : (x, e, y) ∈ h) : source.projection.residualObservations.result x = none :=
  run.1 _ edge

private theorem running_segment (stop : Bool → source.State → Prop) (first : Bool)
    (s : source.State) (h : source.History) (z : source.State) :
    Plumbing.Segment source.running.Tr stop first s h z ↔
      (∀ edge ∈ h, source.projection.residualObservations.result edge.1 = none) ∧
      Plumbing.Segment source.residual.system.toLTS.Tr stop first s h z := by
  constructor
  · intro seg
    induction seg with
    | here hit => exact ⟨by simp, .here hit⟩
    | advance miss edge _ ih =>
      exact ⟨List.forall_mem_cons.mpr ⟨edge.1, ih.1⟩, .advance miss edge.2 ih.2⟩
  · rintro ⟨live, seg⟩
    induction seg with
    | here hit => exact .here hit
    | advance miss edge _ ih =>
      obtain ⟨now, later⟩ := List.forall_mem_cons.mp live
      exact .advance miss ⟨now, edge⟩ (ih later)

theorem exits_iff (s : source.State) (h : source.History) (z : source.State) :
    exits (source := source) o s h z ↔ Plumbing.Segment source.running.Tr
      (o.stop s) true s h z := by
  unfold exits
  rw [running_segment (source := source)]
  apply and_congr_right
  intro _
  rcases s with ⟨⟨⟩, env⟩
  simpa only [QFAbvAdapter.identity, StateUpdate.eval_identity, Eval.evalBool,
    Eval.eval, true_and, and_true, eq_self] using
    Plumbing.Segment.guardedRun_iff source.residual (fun _ : Unit => o.stopExpr)
      () env (QFAbvAdapter.identity source.residualContext)
      (o.stop ⟨(), env⟩) (o.stopExpr_iff env) h z

end

end Extraction

/-- Compare exactly the AYXG labels represented by the current FSOA program
type. Keep the tagged system itself for label-sensitive obligations. -/
def programLabels {Context : Ctx} {Edge : Type}
    (model : SymbolicTransitionSystem Unit Context Edge) : Ayxg.Enumeration (SymbolicLabel Context) :=
  (model.transAt ()).map fun edge => model.edgeSemantics.symbolicLabel edge

/-- The extraction fixes the residual AYXG model targeted by this application. -/
structure Problem (contract : Fsoa.Compiler.Problem) where
  source : Extraction contract.source
  originalLabels :
    (programLabels (extract source.adapter source.binary)).Collects
      (contract.sourceEdges.map fun edge => edge.label)
  loadContext : Ctx

namespace Problem
abbrev guestState (p : Problem contract) := p.source.guestState (contract := contract)
abbrev Target (p : Problem contract) :=
  WebAnnotation.EdgeTarget p.source.residual.system
abbrev Load (p : Problem contract) :=
  WebAnnotation p.Target (fun _ =>
    Proposal .load Unit p.source.residualContext p.loadContext contract.target p.source.original)
abbrev Step (p : Problem contract) :=
  WebAnnotation p.Target (fun _ =>
    Proposal .step Unit p.source.residualContext contract.target contract.target p.source.original)

/-- Run the proposed monitor from an actual initializer valuation. -/
def load (p : Problem contract) (a : p.Load) (input : Env p.loadContext)
    (v : Env p.source.inputContext) (h : p.source.History) (z : p.source.State)
    (target : Env contract.target) : Prop :=
  let start : p.source.State := ⟨(), p.source.residual.entry.eval v⟩
  let o := a.body.observation
  o.guestEnter input start ∧ Extraction.exits (source := p.source) o start h z ∧ o.read start z = target

/-- Provisional. Loaded witnesses the first monitored Load exit. It does not
    certify success. A subsequent Step needs an actual path to its entry. -/
structure Loaded (p : Problem contract) where
  annotation : p.Load
  input : Env p.loadContext
  valuation : Env p.source.inputContext
  history : p.source.History
  finish : p.source.State
  ran : p.load annotation input valuation history finish
    (annotation.body.observation.read ⟨(), p.source.residual.entry.eval valuation⟩ finish)

def Loaded.state {p : Problem contract} (l : p.Loaded) :=
  l.annotation.body.observation.read ⟨(), p.source.residual.entry.eval l.valuation⟩ l.finish

/-- Query the physical execution. The selector describes a proposed region.
    It cannot drop an edge or authorize a transition. -/
def step (p : Problem contract) (a : p.Step) (input : Env contract.target)
    (start : p.source.State) (h : p.source.History) (finish : p.source.State)
    (target : Env contract.target) : Prop :=
  let o := a.body.observation
  o.guestEnter input start ∧ Extraction.exits (source := p.source) o start h finish ∧ o.read start finish = target

/-- A proposed link between actual annotations, independent of any run. -/
abbrev Handoff (p : Problem contract) :=
  WebAnnotation (p.Load × p.Step) (fun _ => WebAnnotation.Resource)

/-- A run can reach the proposed Step directly or via a real intervening
    history. A fixed FSOA exit or native termination ends this search.
    Do not infer successful loading or unchanged state from reachability. -/
def firstStep (p : Problem contract) (l : p.Loaded) (link : p.Handoff)
    (history : p.source.History) (start : p.source.State) (input : Env contract.target) : Prop :=
  let o := link.target.2.body.observation
  let host := fun s : p.source.State =>
    (⟨(), Subst.eval p.source.original s.env⟩ : Config Unit contract.source)
  let stop := fun s => contract.exit.Holds (host s) ∨
    p.source.projection.residualObservations.result s ≠ none ∨ o.monitor.entry.Holds (host s)
  link.target.1 = l.annotation ∧
    Plumbing.Segment p.source.running.Tr (Function.const Bool stop) true l.finish history start ∧
    ¬ contract.exit.Holds (host start) ∧
    p.source.projection.residualObservations.result start = none ∧ o.guestEnter input start

/-- First subsequent selected Step entry or contract exit, evaluated on the source. -/
def cut (p : Problem contract) (steps : Set p.Step) (s : Config Unit contract.source) : Prop :=
  contract.exit.Holds s ∨ ∃ a ∈ steps, a.body.observation.monitor.entry.Holds s

def boundary (p : Problem contract) (steps : Set p.Step) (s : p.source.State) : Prop :=
  p.cut steps ⟨(), Subst.eval p.source.original s.env⟩ ∨
    p.source.projection.residualObservations.result s ≠ none

end Problem

/-- Obligations for using particular proposals as a guest interface.
    No proposal or path query depends on these proofs. -/
structure PartialGuestInterface (p : Problem contract) (load : p.Load)
    (steps : Set p.Step) : Prop where
  loadInvocation : ∀ v : Env p.source.inputContext,
    let start : p.source.State := ⟨(), p.source.residual.entry.eval v⟩
    ∀ x, load.body.observation.guestEnter x start →
      p.source.invocationAgreement load.body.observation.monitor start
  loadRepresentation : ∀ x v h z y, p.load load x v h z y → p.guestState.Represents z.env y
  stepInvocation : ∀ a ∈ steps, ∀ x start, a.body.observation.guestEnter x start →
    p.source.invocationAgreement a.body.observation.monitor start
  stepEntry : ∀ a ∈ steps, ∀ x start, a.body.observation.guestEnter x start →
    p.guestState.Represents start.env x
  stepExit : ∀ a ∈ steps, ∀ x start h z y, p.step a x start h z y →
    p.guestState.Represents z.env y
  progress : ∀ a ∈ steps, ∀ x start h z y, p.step a x start h z y → h ≠ []

/-- Bootstrap obligations for the indicated Load and Step family. The Load
    input representation is fixed by the application. Test it on initializer
    outputs only, since the original reading can erase a projection tag. -/
structure Solution (p : Problem contract) (load : p.Load) (steps : Set p.Step)
    (loadInput : Representation p.source.residualContext p.loadContext) : Prop where
  extraction : SymexLaws p.source.adapter
  interface : PartialGuestInterface p load steps
  entryExact : ∀ (v : Env p.source.inputContext) x,
    let start : p.source.State := ⟨(), p.source.residual.entry.eval v⟩
    load.body.observation.guestEnter x start ↔ loadInput.Represents start.env x
  loadFeasible : ∃ v : Env p.source.inputContext, ∃ x,
    load.body.observation.guestEnter x ⟨(), p.source.residual.entry.eval v⟩
  stepsPresent : steps.Nonempty
  stepFeasible : ∀ a ∈ steps, ∃ x start, a.body.observation.guestEnter x start
  /-- Compare execution even when no subsequent entry is ever reached. -/
  continuations : ∀ finish : p.source.State,
    ((∃ x v h y, p.load load x v h finish y) ∨
     (∃ a ∈ steps, ∃ x start h y, p.step a x start h finish y)) →
    let host := fun s : p.source.State => (⟨(), Subst.eval p.source.original s.env⟩ : Config Unit contract.source)
    let spec := p.source.projection
    let src := sourceSystem spec p.source.fixed (p.source.adapter.reference p.source.binary)
    let dst := residualSystem spec p.source.residual
    let left : Ayxg.LTS.System _ spec.Effect := ⟨fun s e t => ¬ p.cut steps s ∧ src.Tr s e t⟩
    let right : Ayxg.LTS.System _ spec.Effect := ⟨fun s e t => ¬ p.cut steps (host s) ∧ dst.Tr s e t⟩
    (∃ R, Ayxg.LTS.WeakBisimulation left right R ∧
      Futamura.MatchResults left right spec.sourceObservations.result spec.residualObservations.result R ∧
      (∀ s t, R s t → host t = s) ∧ R (host finish) finish)
  /-- Only a live next Step consumes the previous reading. A terminal
      or rejected Load carries no obligation to preserve it into termination. -/
  handoff : ∀ finish : p.source.State,
    ((∃ x v h y, p.load load x v h finish y) ∨
     (∃ a ∈ steps, ∃ x start h y, p.step a x start h finish y)) →
    ∀ history next, Plumbing.Segment p.source.running.Tr
      (Function.const Bool (p.boundary steps)) true finish history next →
      ¬ contract.exit.Holds ⟨(), Subst.eval p.source.original next.env⟩ →
      p.source.projection.residualObservations.result next = none →
      p.guestState.quotient.Relates finish.env next.env

/-- The guest value at a live next entry is the preceding result. The
    segment must stop at the first boundary across the whole Step family. -/
theorem Solution.nextInput {p : Problem contract} {load : p.Load} {steps : Set p.Step}
    {input : Representation p.source.residualContext p.loadContext}
    (sol : Solution p load steps input) {finish next : p.source.State}
    {x y : Env contract.target} {history : p.source.History}
    (ran : (∃ i v h, p.load load i v h finish y) ∨
      (∃ a ∈ steps, ∃ i start h, p.step a i start h finish y))
    (path : Plumbing.Segment p.source.running.Tr
      (Function.const Bool (p.boundary steps)) true finish history next)
    (inside : ¬ contract.exit.Holds ⟨(), Subst.eval p.source.original next.env⟩)
    (live : p.source.projection.residualObservations.result next = none)
    {a : p.Step} (selected : a ∈ steps) (entered : a.body.observation.guestEnter x next) :
    y = x := by
  have before : p.guestState.Represents finish.env y := by
    rcases ran with ⟨i,v,h,r⟩ | ⟨b,hb,i,s,h,r⟩
    · exact sol.interface.loadRepresentation i v h finish y r
    · exact sol.interface.stepExit b hb i s h finish y r
  apply (p.guestState.sameGuest_iff before (sol.interface.stepEntry a selected x next entered)).mpr
  apply sol.handoff finish _ history next path inside live
  rcases ran with ⟨i,v,h,r⟩ | ⟨b,hb,i,s,h,r⟩
  · exact .inl ⟨i,v,h,y,r⟩
  · exact .inr ⟨b,hb,i,s,h,y,r⟩

namespace Extraction.invocationAgreement
variable {source : Extraction H} {I O : Ctx}
    {m : Fsoa.Compiler.Monitor Unit H I O} {start : source.State}
theorem compatible
    (agreement : source.invocationAgreement m start) :
    ∀ events, Compatibility.Compatible
      (.ofReading (fun u v => u = (true, ⟨(), Subst.eval source.original start.env⟩) ∧
         Ayxg.LTS.Trace (source.referenceRun m start).1 u events v)
        (fun u x => u.2.env = x))
      (.ofReading (fun u v => u = (true, start) ∧
         Ayxg.LTS.Trace (source.residualRun m start).1 u events v)
        (fun u x => Subst.eval source.original u.2.env = x)) := by
  obtain ⟨R, h, _, reads, rel⟩ := agreement
  intro events
  apply h.compatible _ rel events
  intro s t st x
  exact iff_of_eq (congrArg (fun y => y = x) (reads s t st).symm)

/-- Preserve and reflect divergence after every finite visible history,
    including the empty history. There need never be a completed segment. -/
theorem divergentTraces
    (agreement : source.invocationAgreement m start) :
    ∀ trace, Ayxg.LTS.DivergesAfter (source.referenceRun m start).1
      (true, ⟨(), Subst.eval source.original start.env⟩) trace ↔
      Ayxg.LTS.DivergesAfter (source.residualRun m start).1 (true, start) trace := by
  obtain ⟨R, h, _, _, rel⟩ := agreement
  exact h.divergentTraces rel

theorem returns
    (agreement : source.invocationAgreement m start) :
    ∀ effects result, Futamura.Returns (source.referenceRun m start).1 (source.referenceRun m start).2
      (true, ⟨(), Subst.eval source.original start.env⟩) effects result ↔
      Futamura.Returns (source.residualRun m start).1 (source.residualRun m start).2 (true, start) effects result := by
  obtain ⟨R, h, agree, _, rel⟩ := agreement
  exact Futamura.results_of_bisimulation h agree rel

end Extraction.invocationAgreement

end Mupu
