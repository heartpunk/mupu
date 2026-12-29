# MUPU

MUPU models the recovery of guest semantics from an interpreter.
Start with BOOTSTRAP.md and Problem.lean. The sketches describe proposed
operations and proof obligations. They do not establish a working bootstrap.

## Building

Use Bazel 9.2.0. MODULE.bazel resolves IFRL, AYXG, Equanimity, WRUH, UTEM
and FSOA as sibling directories with lowercase names. It does not pin their
revisions.

**Both builds require a compatible UTEM checkout.** At the time of this
import, the upstream UTEM `main` branch lacked the required MODULE.bazel
and Bazel targets `//:FirstFutamura` and `//Reference:NativeCar`. Check for
those targets in `../utem` and for `symbolicFirstExits` in `../ayxg` before
building.

With compatible siblings, run `bazel build //:mupu` for Problem or
`bazel build //:all` for all declared targets, including BootstrapSketch
and Recognition. The standalone SailSelection.lean example has no Bazel
target and requires an external `sail.car` archive.

## License

SPDX-License-Identifier: GPL-3.0-or-later

Original project work is available under the GNU GPL version 3 or later (LICENSE).
External dependencies retain their respective licenses.
