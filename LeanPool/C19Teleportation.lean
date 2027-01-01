/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.History
public import LeanPool.C19Teleportation.QuantumAlgComparison

/-!
# Teleportation algebra from cubical Bell readouts

Source: url:https://github.com/gpartin/LeanTeleportationDerivation/tree/2ce5cec9443dea9d4963b02dd38afdae9751f388
Authors: G. D. Partin
Status: verified
Main declarations: `C19Teleportation.orthonormal`, `C19Teleportation.decomposition`,
  `C19Teleportation.recoverable_iff`, `C19Teleportation.exact_recovery`,
  `C19Teleportation.line_capacity`, `C19Teleportation.decoupling`,
  `C19Teleportation.reference_channel`, `C19Teleportation.teleportation`,
  `C19Teleportation.native_channel`, `C19Teleportation.example_launch`,
  `C19Teleportation.native_branch_eq_external`, `C19Teleportation.native_external_factor_norm`,
  `C19Teleportation.native_external_correction`, `C19Teleportation.native_external_matched_decode`,
  `C19Teleportation.native_pair_eq_external_bell`
Tags: mathematical-physics, quantum-information, teleportation
MSC: 81P45, 81P40
-/

/-
A nonzero alternating record from one freely evolving C19 history supplies a normalized pair.
Four one-sided cubical rotations give a complete orthonormal basis. Contracting a spin input
with this basis gives four equal weights. For these four branches, a two-bit label suffices for
exact recovery, and a deterministic branch label allowing recovery of every nonzero input line
requires at least four values. Without the label the receiver matrix is independent of a
normalized input. Conditional rotations preserve arbitrary finite reference correlations. The
results concern joint coefficients and specified protocol operations. They do not establish
physical measurement outcomes or a communication mechanism.
-/

/-
Upstream MIT notice for the teleportation proofs

MIT License

Copyright (c) 2026 G. D. Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
