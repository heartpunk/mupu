#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
# Override the developer sibling paths only for this invocation.
modules=(
  "--override_module=ifrl=${MUPU_IFRL:?run inside nix develop}"
  "--override_module=ayxg=${MUPU_AYXG:?run inside nix develop}"
  "--override_module=fsoa=${MUPU_FSOA:?run inside nix develop}"
  "--override_module=myvu=${MUPU_MYVU:?run inside nix develop}"
  "--override_module=oqqo=${MUPU_OQQO:?run inside nix develop}"
  "--override_module=utem=${MUPU_UTEM:?run inside nix develop}"
  "--override_module=wruh=${MUPU_WRUH:?run inside nix develop}"
)

# StageExecution needs AYXG symbolicFirstExits. LayerOneSketch also needs
# UTEM Reference.NativeCar. The flake pins both review revisions.
case "${1:-public}" in
  public)
    echo 'Checking the public MUPU graph through Recognition and Regions'
    bazel test "${modules[@]}" --jobs=2 --test_output=all //:public_lean_test
    ;;
  all)
    bazel build "${modules[@]}" --jobs=2 //:all
    bazel test "${modules[@]}" --jobs=2 --test_output=all //:public_lean_test
    ;;
  *) echo 'usage: .ci/lean.sh [public|all]' >&2; exit 2 ;;
esac
