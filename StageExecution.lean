module

public import Ports
public import Regions
public import Ayxg.LTS.QfAbv.SymbolicStep
public import Wruh.FreshExtraction
public import FirstFutamura

@[expose] public section

namespace Mupu
open Equanimity
open Ayxg.QfAbv Ayxg.LTS.QfAbv Futamura.Sketch Wruh.FreshExtraction

variable [FPInterpretation]
variable {H R I : Ctx} {Binary Fixed HE E : Type}

/-- Feed the actual WRUH extraction to UTEM with lifted host-edge observations. -/
def projectHost (host : Adapter Binary HE H)
    (spec : ProjectionSpec Fixed HE E H R I)
    (projector : FirstProjector (extractionSpec spec)) (binary : Binary) (fixed : Fixed) :=
  projector.specialize fixed (extract host binary)

def entry (r : Residual R I E) : QFAbvAdapter I R :=
  ⟨.boolLit true, r.entry⟩

def projectedEntry (host : Adapter Binary HE H)
    (spec : ProjectionSpec Fixed HE E H R I)
    (projector : FirstProjector (extractionSpec spec)) (binary : Binary) (fixed : Fixed) :=
  entry (projectHost host spec projector binary fixed)

/-- The path payload already used by stage execution. -/
abbrev Raw (I R : Ctx) (E : Type) :=
  List (SymbolicTransitionSystem.SymbolicSuccessor E I R) × QFAbvAdapter I R

/-- The current symbolic input can describe an internal operation entry
    even when the residual initializer uses a different context. -/
def Path {J : Ctx} (r : Residual R J E) (test : Bool → StateUpdate I R → Expr I .bool) (s : QFAbvAdapter I R)
    (edges : List (SymbolicTransitionSystem.SymbolicSuccessor E I R)) (last : QFAbvAdapter I R) : Prop :=
  ∃ n, (edges, last) ∈ r.system.symbolicFirstExits test n true s

def guardedRun {Q : Type} {J : Ctx} (r : Residual R J E) (exitTest : Q → Bool → StateUpdate I R → Expr I .bool) :
    GuardedRun Q (Raw I R E) (Expr I .bool) where
  completed q s guard last := last.2.guard = guard ∧
    (∃ v : Env I, Eval.evalBool v guard = true) ∧
    ∃ edges, Path r (exitTest q) s.2 edges last.2 ∧ last.1 = s.1 ++ edges

def evalRaw (v : Env I) (s : Raw I R E) : List (E × Env R) × Env R :=
  (s.1.map (fun e => (e.edge, e.step.update.eval v)), s.2.update.eval v)

end Mupu
