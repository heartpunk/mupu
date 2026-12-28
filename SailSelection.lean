import LayerOneSketch
open Equanimity.LayerOne Equanimity.LayerOne.WebAnnotation Futamura.Reference

-- The Sail RV64 C++ WRUH archive with SHA-256
-- 79911f7caeae69618dd79cd445770a58c79fbda8eb94129b9c4db8f24c069a1f.
def image : NativeCar.LoadedObject :=
  ⟨"54009c2ff07c95017db277b41d131d925cafba132843eded4e29f1a60e84ca83",
   "2e6047b535ae7f0bc1f109a381eb3d62f811019a610dd006da94cb0530c72429"⟩

def root : NativeCar.Key := [1, 113, 18, 32, 194, 116, 197, 66, 226, 2, 214, 182, 9, 198, 68, 116, 41, 107, 88, 42, 164, 196, 127, 249, 196, 198, 26, 234, 31, 176, 230, 154, 0, 130, 199, 37]

-- Payload CID and loaded static occurrence. No assumption that an occurrence
-- identifier always equals a PC outside this fixture.
def anchors : List (NativeCar.Key × Nat) := [
  ([1, 113, 18, 32, 248, 225, 111, 234, 41, 122, 186, 51, 244, 218, 51, 208, 253, 25, 240, 122, 70, 159, 108, 234, 21, 56, 129, 169, 88, 50, 51, 85, 253, 220, 233, 46], 0x427bfe),
  ([1, 113, 18, 32, 147, 7, 116, 82, 165, 11, 91, 206, 34, 124, 227, 40, 135, 246, 38, 247, 80, 209, 185, 210, 132, 217, 19, 180, 38, 28, 162, 164, 142, 32, 216, 251], 0x42b820),
  ([1, 113, 18, 32, 74, 254, 39, 14, 184, 14, 167, 45, 2, 134, 168, 17, 94, 7, 137, 119, 15, 239, 4, 34, 145, 20, 53, 10, 19, 70, 255, 12, 166, 166, 214, 46], 0x93c0ea),
  ([1, 113, 18, 32, 137, 237, 64, 9, 249, 51, 166, 61, 63, 143, 49, 227, 83, 164, 16, 155, 206, 26, 129, 254, 48, 247, 175, 188, 144, 208, 62, 155, 57, 111, 227, 6], 0x93cd7a)]

def targets : NativeTarget :=
  { source := root
    selector := Std.HashMap.ofList (anchors.map fun (cid,site) =>
      (cid, ShardSelection.only (Std.HashSet.ofList [(site,0)]))) }

def readSites (path : System.FilePath) (target : NativeTarget) :=
  NativeTarget.fold target image path (#[] : Array (Nat × Nat × Nat))
    fun acc _ {_} e => acc.push (e.source,e.site,e.outcome)

def expectFailure (path : System.FilePath) (target : NativeTarget) (msg : String) : IO Unit := do
  try
    let _ ← readSites path target
  catch e =>
    if e.toString.contains msg then return
    throw e
  throw (IO.userError s!"expected {msg}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected path to sail.car")
  let found ← readSites path targets
  IO.println s!"{targets.resource.id} {found}"
  unless found.size == anchors.length && anchors.all (fun (_,s) => found.contains (s,s,0)) do
    throw (IO.userError "incorrect occurrence selection")
  let some (cid,site) := anchors.head? | throw (IO.userError "missing fixture")
  expectFailure path {targets with source := cid} "root CID mismatch"
  expectFailure path {targets with selector := Std.HashMap.ofList [(cid, ShardSelection.only (Std.HashSet.ofList [(site,0),(site,999999)]))]} "missing edge occurrence"
  let all ← readSites path {targets with selector := Std.HashMap.ofList [(cid, ShardSelection.whole)]}
  unless all.size == 407 do throw (IO.userError "incorrect whole-shard selection")
  IO.println "PASS: four exact edges, wrong root, missing outcome, whole shard"
