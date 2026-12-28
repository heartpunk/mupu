module

public import Problem
public import Fsoa.Compiler
public import Recognition

/-! First-exit correspondence for the annotated host. Constructing the
    guest executor for a second WRUH extraction remains open. -/

@[expose] public section
namespace Mupu.BootstrapSketch

open _root_.Equanimity.LayerOne
open Ayxg.QfAbv Ayxg.LTS.QfAbv Futamura.Sketch Wruh.FreshExtraction

set_option autoImplicit false
variable [FPInterpretation]

/-- Every related pair has the same guest reading under this FSOA contract. -/
theorem imageAgreement {contract : Fsoa.Compiler.Problem}
    (source : Extraction contract.source) (laws : SymexLaws source.adapter) :
    ∃ R, ProjectionCorrect source.projection source.fixed
        (source.adapter.reference source.binary) source.residual R ∧
      (∀ s r, R s r → ∀ g,
        (source.guestState (contract := contract)).Represents r.env g ↔
          contract.Boundary s.env g) ∧
      ∀ s r, R s r → ∀ events, Compatibility.Compatible
        (.ofReading (fun u v => u = s ∧ Ayxg.LTS.Trace
          (sourceSystem source.projection source.fixed (source.adapter.reference source.binary))
          u events v) (fun u => contract.Boundary u.env))
        (.ofReading (fun u v => u = r ∧ Ayxg.LTS.Trace
          (residualSystem source.projection source.residual) u events v)
          (fun u => (source.guestState (contract := contract)).Represents u.env)) := by
  obtain ⟨R, h, reads⟩ := source.projection_boundary (contract := contract)
  have cert := projected_reference_bisimilar source.adapter laws source.binary source.projection h
  refine ⟨R, cert, reads, ?_⟩
  intro s r paired events
  exact cert.bisimulation.compatible (fun a b ab g => (reads a b ab g).symm) paired events

variable {contract : Fsoa.Compiler.Problem} {p : Mupu.Problem contract}

/-- Query a proposed Step without assuming a Load, a successful outcome,
    or agreement between the proposed readings and the fixed FSOA mapping. -/
theorem guestObservation (a : p.Step) (x : Env contract.target)
    (start : p.source.State) (h : p.source.History) (z : p.source.State)
    (y : Env contract.target) :
    p.step a x start h z y ↔
      a.body.observation.guestEnter x start ∧
      Plumbing.Segment p.source.running.Tr (a.body.observation.stop start) true start h z ∧
      a.body.observation.read start z = y := by
  simp only [Problem.step, Extraction.exits_iff]

/-- Ask separately which guest pairs the fixed FSOA actually relates to
    this physical segment. Do not assert that the proposal reads those pairs. -/
def stepView (a : p.Step) (start : p.source.State)
    (h : p.source.History) (z : p.source.State) :
    Compatibility.StageView p.source.State (Env contract.target) :=
  let o := a.body.observation
  .ofReading (fun u v => u = start ∧ v = z ∧
    (∃ x, o.guestEnter x u) ∧
    Plumbing.Segment p.source.running.Tr (o.stop u) true u h v)
    (fun u => p.guestState.Represents u.env)

theorem stepView_iff (a : p.Step) (start : p.source.State)
    (h : p.source.History) (z : p.source.State) (x y : Env contract.target) :
    (stepView (p := p) a start h z).observed x y ↔
      p.guestState.Represents start.env x ∧
      (∃ i j, p.step a i start h z j) ∧ p.guestState.Represents z.env y := by
  unfold stepView
  rw [Compatibility.StageView.observed_iff]
  simp only [guestObservation (p := p)]
  constructor
  · rintro ⟨_, _, before, ⟨rfl, rfl, ⟨input, enter⟩, path⟩, after⟩
    exact ⟨before, ⟨input, _, enter, path, rfl⟩, after⟩
  · rintro ⟨before, ⟨input, _, enter, path, _⟩, after⟩
    exact ⟨start, z, before, ⟨rfl, rfl, ⟨input, enter⟩, path⟩, after⟩

omit [FPInterpretation] in
private theorem prependSilent {S E : Type} {m : Ayxg.LTS.System S E}
    {s t u : S} {es : List E} (edge : m.Tr s none t) (tail : Ayxg.LTS.Trace m t es u) :
    Ayxg.LTS.Trace m s es u := by
  cases tail with
  | nil path => exact .nil (.cons edge path)
  | cons head rest =>
    obtain ⟨a,b,first,step,last⟩ := head
    exact .cons ⟨a,b,.cons edge first,step,last⟩ rest

/-- The monitor's returned packet comes from exactly the first matching
    segment. A simultaneous native result is retained, an earlier one blocks it. -/
theorem matchedSegments {H I O : Ctx} (src : Extraction H)
    (m : Fsoa.Compiler.Monitor Unit H I O) (start : src.State)
    (events : List src.projection.Effect) (packet : Env I × Env O)
    (native : Option src.projection.Result) :
    Futamura.Returns (src.residualRun m start).1 (src.residualRun m start).2
      (true,start) events (.inr (packet,native)) ↔
    ∃ h z, Plumbing.Segment src.running.Tr
      (fun first now => m.matchedExit (Subst.eval src.original start.env) first
        ⟨(), Subst.eval src.original now.env⟩) true start h z ∧
      h.filterMap (fun (u,e,v) => src.projection.residualObservations.effect u e v) = events ∧
      m.readPacket (Subst.eval src.original start.env) (Subst.eval src.original z.env) = packet ∧
      src.projection.residualObservations.result z = native := by
  let run := src.residualRun m start
  let obs := src.projection.residualObservations
  let host := fun s : src.State => Subst.eval src.original s.env
  let stop := fun first (s : src.State) => m.matchedExit (host start) first ⟨(),host s⟩
  let reaches := fun (s : Bool × src.State) (es : List src.projection.Effect) =>
    ∃ h z, Plumbing.Segment src.running.Tr stop s.1 s.2 h z ∧
      h.filterMap (fun (u,e,v) => obs.effect u e v) = es ∧
      m.readPacket (host start) (host z) = packet ∧ obs.result z = native
  have done (b : Bool) (z : src.State) :
      run.2 (b,z) = some (.inr (packet,native)) ↔
        stop b z ∧ m.readPacket (host start) (host z) = packet ∧ obs.result z = native := by
    simp only [run, Extraction.residualRun, invocation, stop, host, obs,
      Fsoa.Compiler.Monitor.matchedExit, Region.Holds]
    split <;> simp_all
  have advance {s t : Bool × src.State} {a es}
      (edge : run.1.Tr s a t) (tail : reaches t es) :
      reaches s (a.toList ++ es) := by
    obtain ⟨b,u⟩ := s
    obtain ⟨c,v⟩ := t
    have hc : c = false := by
      obtain ⟨_, _, ⟨_,hc⟩, _⟩ := edge
      exact hc
    subst c
    obtain ⟨miss,e,step,rfl⟩ := (src.residualRun_step m start u v b a).mp edge
    obtain ⟨h,z,seg,rfl,read,result⟩ := tail
    refine ⟨_, z, .advance miss step seg, ?_, read, result⟩
    simp [List.filterMap_cons, obs]
    cases src.projection.residualObservations.effect u e v <;> rfl
  constructor
  · rintro ⟨t,tr,ret⟩
    have back {u v es} (path : Ayxg.LTS.SilentPath run.1 u v) :
        reaches v es → reaches u es := by
      induction path with
      | refl => exact id
      | cons e _ ih => exact fun h => advance e (ih h)
    have base : reaches t [] := by
      obtain ⟨hit,read,result⟩ := (done t.1 t.2).mp ret
      exact ⟨[],t.2,.here hit,rfl,read,result⟩
    suffices ∀ u es, Ayxg.LTS.Trace run.1 u es t → reaches u es from this _ _ tr
    intro u es path
    clear tr ret
    induction path with
    | nil p => exact back p base
    | cons e _ ih =>
      obtain ⟨_,_,pre,step,post⟩ := e
      exact back pre (advance step (back post (ih base)))
  · rintro ⟨h,z,seg,rfl,read,result⟩
    change Plumbing.Segment _ stop _ _ _ _ at seg
    suffices ∀ b u h, Plumbing.Segment src.running.Tr stop b u h z →
        Futamura.Returns run.1 run.2 (b,u)
          (h.filterMap fun (x,e,y) => obs.effect x e y) (.inr (packet,native)) by
      exact this true start h seg
    intro first u hist path
    clear seg
    induction path with
    | here hit => exact ⟨_,.nil (.refl _),(done _ _).mpr ⟨hit,read,result⟩⟩
    | @advance first u e v tail finish miss step _ ih =>
      obtain ⟨t,tr,ret⟩ := ih read result
      have edge := (src.residualRun_step m start u v first (obs.effect u e v)).mpr
        ⟨miss,e,step,rfl⟩
      refine ⟨t,?_,ret⟩
      simp only [List.filterMap_cons]
      cases he : obs.effect u e v <;> rw [he] at edge
      · exact prependSilent edge tr
      · exact .cons (Ayxg.LTS.weakStep_single edge) tr

/-- Exactly the residual monitor outcomes, including effects and native status.
    A claim about the original interpreter needs separate evidence. -/
theorem stepOutcomes (a : p.Step) (start : p.source.State)
    (x y : Env contract.target) (entered : a.body.observation.guestEnter x start)
    (events : List p.source.projection.Effect) (native : Option p.source.projection.Result) :
    let run := p.source.residualRun a.body.observation.monitor start
    Futamura.Returns run.1 run.2 (true, start) events (.inr ((x,y),native)) ↔
    ∃ h z, p.step a x start h z y ∧
      h.filterMap (fun (u,e,v) => p.source.projection.residualObservations.effect u e v) = events ∧
      p.source.projection.residualObservations.result z = native := by
  intro run
  refine (matchedSegments p.source a.body.observation.monitor start events (x,y) native).trans ?_
  constructor
  · rintro ⟨h,z,seg,eff,packet,result⟩
    exact ⟨h,z,(guestObservation (p := p) a x start h z y).mpr
      ⟨entered, seg, congrArg Prod.snd packet⟩,eff,result⟩
  · rintro ⟨h,z,view,eff,result⟩
    rw [guestObservation (p := p)] at view
    exact ⟨h,z,view.2.1,eff,Prod.ext entered.2 view.2.2,result⟩

variable {load : p.Load} {steps : Set p.Step}
    {loadInput : Representation p.source.residualContext p.loadContext}

/-- A bootstrap claim about reference outcomes uses the solution. Provisional
    queries alone establish only what happened in the residual model. -/
theorem referenceStepOutcomes (sol : Solution p load steps loadInput)
    (a : p.Step) (selected : a ∈ steps) (start : p.source.State)
    (x y : Env contract.target) (entered : a.body.observation.guestEnter x start)
    (events : List p.source.projection.Effect) (native : Option p.source.projection.Result) :
    let run := p.source.referenceRun a.body.observation.monitor start
    Futamura.Returns run.1 run.2 (true, ⟨(), Subst.eval p.source.original start.env⟩)
      events (.inr ((x,y),native)) ↔
    ∃ h z, p.step a x start h z y ∧ h ≠ [] ∧
      (stepView (p := p) a start h z).observed x y ∧
      h.filterMap (fun (u,e,v) => p.source.projection.residualObservations.effect u e v) = events ∧
      p.source.projection.residualObservations.result z = native := by
  intro run
  have agreement := sol.interface.stepInvocation a selected x start entered
  refine (Extraction.invocationAgreement.returns agreement events (.inr ((x,y),native))).trans ?_
  refine (stepOutcomes (p := p) a start x y entered events native).trans ?_
  constructor
  · rintro ⟨h,z,ran,effects,result⟩
    refine ⟨h,z,ran,sol.interface.progress a selected x start h z y ran,?_,effects,result⟩
    exact (stepView_iff (p := p) a start h z x y).mpr
      ⟨sol.interface.stepEntry a selected x start entered, ⟨x,y,ran⟩,
        sol.interface.stepExit a selected x start h z y ran⟩
  · rintro ⟨h,z,ran,_,_,effects,result⟩
    exact ⟨h,z,ran,effects,result⟩

end Mupu.BootstrapSketch
