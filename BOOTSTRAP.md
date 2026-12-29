# MUPU design checkpoint · 2026-12-13

Read this before changing the types. This records design intent and open proofs.
The November sketch and the current Lean files are evidence of particular
definitions, not demonstrations that QEMU already realizes them.

## The composition we want

MUPU implements FSOA. WRUH extracts an interpreter into AYXG. UTEM binds
known code and data. Equanimity observes the resulting AYXG paths at typed
boundaries. WRUH runs **again**, using that Equanimity interface, to emit
guest AYXG. Keep both WRUH calls visible in the types.

```mermaid
flowchart TD
  Host["Equanimity layer n"] --> First["WRUH.extract interpreter"]
  Host --> Debug["WRUH.extract debugger"]
  Debug --> Project["UTEM sketch over debugger AYXG"]
  Expressions["Debugger expressions, layouts and witnessed inputs"] --> Project
  Project --> Mapping["FSOA mapping constraints and proof obligations"]
  First --> Original["Interpreter AYXG"]
  Original --> Image["UTEM specialized image"]
  Bindings["Fixed inputs"] --> Image
  Mapping --> Roles["Typed regions, plumbing and observations"]
  Image --> Roles
  Roles --> Guest["Equanimity layer n+1"]
  Guest --> Second["WRUH.extract via guest interface"]
  Second --> Output["Guest AYXG"]
  Original -. "fixed FSOA problem, behavior and origin" .-> Output
```

The FSOA problem fixes source, validity domains, source quotient, mapping,
entry origin, region and exit before the candidate is supplied. The derived
mapping must be fixed for that problem. A candidate cannot weaken it.
Nested machines may use A→B→C or A→B plus A→C with compatible witnesses.
Either way identify the actual machines and justify every correspondence.
UTEM's existential relation between viewed systems does not imply FSOA's
fixed boundary relation or source-chunk provenance. Show the connection.

## What Equanimity does

Today's x86 L0 is angr with a thin shim for our fixes. Higher layers follow
AYXG symbolic successors and repack guarded paths as typed observations.
A step is relative to the implementation and level being examined. Load and
step suit an interpreter. Other systems can use different operation regions.
Use one vocabulary for host and guest. Allow nesting, fusion and re-entry.
One atomic update can contribute to multiple observations. A subexpression
witness doesn't create a new physical state. No independent executor or
second guest store. Keep continuations distinct from guest machine state.

At each operation entry, preserve the actual first-exit guard, trace including
intermediate observations, effects, result and continuation under the same
valuation. A nested return need not terminate the outer observation. A zero
length observation may be legitimate. A claimed guest step must make physical
progress. An unknown bound, rejection, fault and divergence are different.
Re-entry must use the actual previous endpoint or a justified adapter path.
Distinct cuts are fine if the witnessed delta supports the claim.

## What goes into the second WRUH

Immediate priority is L0→L1 for QEMU/x86. At L1→L2 recover instruction
families, including their MMU behavior. No new workload abstraction. The
choice of symbolic and bound inputs determines what one extraction covers.
Do not require enumerating examples followed by anti-unification. Binding
only binary and environment consequences is safe for the general stage.
The proof covers every valuation of the remaining inputs.

Use source, DWARF, manuals and catalogs to identify recognition regions.
Follow the implementation to determine the actual predicate. It can be a
disjunction over multiple forms, mode, features and symbolic bytes. An ADD
form may constrain just the ModR/M extension while leaving operands symbolic.
CMP and SUB can share a generator and differ in writeback. Preserve that
dependence without adding an independent free bit. Do not pin host details
that vary with guest inputs. Distinguish disk bytes, loaded image and current
instruction-visible world. Fetch on demand, preserve fault priority, execute
the opcode actually decoded at this site and mode, then re-evaluate from
the resulting world. A cached or fused path must realize that same cycle.

Keep recognition separate from optional specifiedAsBy, indexed by specifier,
specification, revision and relevant profile. No spec ingestion project.
QEMU v10.2.4 target/i386/tcg/decode-new.c.inc lines 503–529 swapped ABM
and BMI1 checks for LZCNT/TZCNT. Upstream fix dfc64f28096acce4180a63e649290eb447a60311.
A useful extraction can disagree with the architecture. Retain that evidence.

## Trust and type boundaries

* Put provisional SymexLaws for the actual L0 adapter at the outer theorem
  boundary. Preserve that conditional dependency explicitly. Each next
  adapter and law come from the preceding exact guest interface. Never ask
  the candidate to pick or assume a replacement source law.
* WRUH's reference must be the intended semantics. SymexLaws alone gives
  agreement with that reference. It does not certify the reference itself.
  Build from the actual upstream adapter, projector and annotations. Avoid
  a parallel set of freely chosen types or proofs about unrelated artifacts.
* AYXG keeps control (PC, errors, etc.) in the environment when structural
  control is Unit. Distinguish QFAbvStep from QFAbvAdapter even on equal
  contexts. Updates are total and simultaneous. Keep all successor labels.
* Guest-typed outputs exclude free host variables. A constant can still
  encode a particular witness. Prove equal guest observations across all
  host representatives of the same guest state, with adequate coverage and faithful bindings.
  This is semantic independence, not syntactic elimination of all host detail.
* GDB is a legitimate permanent route for its domain. Model GDB itself
  through WRUH. UTEM projects the expressions **through that model**.
  The live debugger supplies witnesses. A decision-free Python pipe and
  Lean driver may transport/select them. No handwritten expression semantics,
  register patches, relocation slides or edge rewrites. A zero-budget sketch
  can simply fix values at entry. Opaque images are acceptable. Establish
  lift/lower adjunctions and step correspondence separately. A witness alone
  proves neither. GDB implementation and FSOA generation remain separate work.
* Loading and relocation belong to Equanimity/WRUH. Model partial objects
  deliberately, enforce enumerable dependencies at merge. The shared Bazel
  graph must track the exact inputs. A green construction of an IO Prop
  does not establish the proposition. Comparator is deferred.

## Review map and open gaps

Problem.lean derives load and step observations from the residual via
StageExecution's guardedRun. The AYXG traversal handles path lengths
internally. No caller lists depths or supplies an executable FSOA projection.

A proposed Load or Step is a Web Annotation targeting the actual residual
AYXG system. ModelSource counts the finite Unit-control enumeration once.
Each selector is a union of inclusive, zero-based ranges in enumeration order.
The fold visits overlapping occurrences once and preserves repeated positions.
It scans the enumeration without copying the edge table. Only use this snapshot
operation for finite models.

For interchange, ModelSource.store streams AYXG DAG-CBOR edge blocks into
pages of 1024 links (the last page may be shorter). The v2 manifest retains
one CID per page in occurrence order. CIDv1 uses SHA-256.
The context, edge label, guard and simultaneous update belong to edge identity.
The model IRI names this snapshot, not a file that preceded specialization.
Changing the ordering changes the model CID. A reader checks the source once
before resolving its ranges. The monitor describes a proposed interpretation.
Its first-exit query uses the real model without filtering execution by the selector.

For native WRUH archives, NativeTarget pins the CAR root and names payload
CIDs. Each selection covers either a whole shard or explicit (site, outcome)
pairs within it. NativeTarget.fold checks the root in both passes through the
archive and decodes selected shards. The standalone SailSelection.lean
example takes the path to an external sail.car archive as its only argument.
A native selection never selects any residual edge implicitly.

Problem.Loaded records a monitored Load exit. Problem.firstStep queries a real
path from that exit to the linked Step entry. Neither implies successful loading.
BootstrapSketch.stepOutcomes collects residual effects and native status.
stepView asks for the fixed FSOA readings on the same segment.

Mupu.Solution restores the bootstrap obligations for a given Load, its input
representation and the selected Steps. It requires the adapter laws, agreement
at actual initialized Load entries, feasible entries, the fixed FSOA readings,
physical Step progress, invocation and continuation bisimulation and matching
results. Solution.nextInput uses the actual first boundary across that family.
BootstrapSketch.referenceStepOutcomes relates reference results to nonempty
residual histories and the fixed FSOA readings. These obligations apply to
the application of the annotations. Proposals remain independent of them.
This contract alone cannot establish that the selected family covers the
intended instruction set or that a monitored Load exit signals success.

The next construction must derive the guest executor from these annotations
and preserve effects and provenance. How to present the resulting behavior
to WRUH remains open. The second extraction and its FSOA correctness and
source-chunk provenance proofs remain unimplemented.

### Historical references

The revisions and line numbers below refer to the original development
archives. They may be unavailable in the imported repositories.

* wruh f278562 Wruh/FreshExtraction.lean:18–85, Adapter, extract, SymexLaws.
* utem e3fb7e8 FirstFutamura.lean:46–59,114–118,202–216, ProjectionSpec,
  Residual, FirstProjector and projected_reference_bisimilar.
* fsoa 9fb372f Fsoa/Compiler.lean:38–58,224,328–351,415–427. BuiltProgram
  requires correctness and construction provenance.
* ayxg 91478b0 Ayxg/LTS/QfAbv/SymbolicStep.lean, equanimity 812ae3a README.
* Original design discussion
  and equanimity 84e5921402468a0fda2e34fc363af1e98509ef9b
  EquanimitySketch/{STARTING-PROMPT.md,StageExecution.lean,FetchDecodeStep.lean}.


The partial VM1 Linux lock/wait/wake bridge has to be grounded before L1.
The stronger executable Linux from L1 plus GDB comes later. Then extract
Linux, derive Linux L1, re-extract QEMU for QEMU L2, then Linux L2.
RV64/Sail is a parallel grounding experiment. TinyEMU nested Linux reached
userspace. Neither is a proof of MUPU. Use native, emulator and
spec comparisons for corrigibility at each layer.

Review sketches are disposable. Keep questions about changes of meaning
in plain conversation, one concrete issue at a time. Avoid speculative
new requirements. Review the types together before replacing the challenge.

## Reading the December type sketch

The separate Bazel target `//:BootstrapSketch` extends `//:mupu`. The
comparison revision dc45a01 belongs to the original MUPU archive. The first
diagram above gives the intended architecture. Below, solid arrows connect
definitions in Problem.lean and BootstrapSketch.lean. Dotted arrows mark
obligations, including links that still need an implementation.

```mermaid
flowchart TD
  host["host · Wruh.FreshExtraction.Adapter"] --> extract["extract host program"]
  extract --> residual["Extraction.residual"]
  laws["SymexLaws host"] --> imageAgreement
  residual --> imageAgreement
  residual --> load["Problem.Loaded"]
  link["Problem.Handoff"] --> firstStep
  load --> firstStep
  residual --> step["Problem.step"]
  step --> guestObservation --> stepView_iff
  guestObservation --> stepOutcomes
  extract --> labels["Problem.originalLabels"]
  contract["Fixed FSOA problem"] --> labels
  firstStep -.-> guest["Derive guest execution from annotations"]
  guest -.-> second["Second WRUH extraction"]
  second -.-> proof["FSOA behavior and provenance"]
  labels -.-> proof
```

FSOA's `Program` pairs each target symbolic label with a list of source
chunks. MUPU's `Problem.originalLabels` checks the source labels in order.
This check does not identify distinct occurrences with the same label,
derive the mapping from GDB or prove FSOA correspondence.
Only the original tagged models carry all the occurrence information.
The first-exit proofs do not establish agreement between distinct host
representatives or completeness of the annotated entries.

```mermaid
flowchart LR
  Shape["Shape · modeAt, fetch, decoder"] --> Driving
  Driving --> recognizes
  Classification["Classification · annotated successful decodes"] --> recognizes
  recognizes --> RecognitionExact
  predicate["predicate · AYXG Boolean expression"] --> RecognitionExact
  recognizes --> agreesWith
  Specification["Specification.specifiedAsBy · optional"] --> agreesWith
```

Recognition.lean describes a successful family match. Its predicate is
checked for equivalence for every valuation. A fetch trap
can precede recognition. Keep the full Shape.cycle when asking which
faults or effects an instruction attempt can produce. No guest semantics
are inferred from an external specification.
