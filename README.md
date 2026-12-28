# MUPU

MUPU models the recovery of guest semantics from an interpreter.
Start with BOOTSTRAP.md and Problem.lean. The sketches describe proposed
operations and proof obligations. They do not establish a working bootstrap.

Use Bazel 9.2.0 with sibling checkouts of IFRL, AYXG, Equanimity, WRUH, UTEM
and FSOA under their lowercase names. Run `bazel build //:mupu` for Problem
and `bazel build //:all` for other declared targets. The module currently
resolves siblings by path. See BUILD.bazel for the exact target coverage.
Historical revision references in the design notes may require the original archive.

## License

SPDX-License-Identifier: GPL-3.0-or-later

Original project work is available under the GNU GPL version 3 or later (LICENSE).
External dependencies retain their respective licenses.
