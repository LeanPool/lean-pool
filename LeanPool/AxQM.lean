/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/- Lean Pool ported this file to its pinned dependencies and module paths. -/

/-
AxQM — a Lean 4 formalization of Nielsen & Chuang grounded in the
postulates of quantum mechanics
Copyright (c) 2026 Axiomatic AI

Licensed under the Apache License, Version 2.0. The full terms are in the file
LICENSE. SPDX-License-Identifier: Apache-2.0

Original to Axiomatic AI: AxQM/ and ToMathlib/.


THIRD-PARTY MATERIAL

The library depends on Mathlib (https://github.com/leanprover-community/mathlib4),
Copyright (c) the mathlib4 authors, licensed under the Apache License, Version
2.0. Lake fetches it at build time, at the revision recorded in
lake-manifest.json; no Mathlib file is included in this repository.

ToMathlib/ holds general mathematics written for this library. Where a file
there extends a Mathlib file, it has the same relative path and contains only
the additions.


NIELSEN AND CHUANG

The library formalizes results and exercises from Quantum Computation and
Quantum Information by Michael A. Nielsen and Isaac L. Chuang (Cambridge
University Press), each cited by item number and page. The book is not
reproduced: each item is stated in Lean and summarised in a sentence of our
own, and comments quote short phrases of the book only where its wording bears
on how a statement should be read. Rights in the book remain with its rights
holders, and nothing granted above extends to them.
-/

module

public import LeanPool.AxQM.Core.UniversalityReduction
public import LeanPool.AxQM.NC.Ch9.Theorem2
public import LeanPool.AxQM.NC.Ch9.Theorem4
public import LeanPool.AxQM.NC.Ch12.Theorem1
public import LeanPool.AxQM.NC.Ch12.Theorem6
public import LeanPool.AxQM.NC.Ch12.Theorem8
public import LeanPool.AxQM.NC.Ch12.Theorem15

/-!
# Finite-dimensional quantum information

Source: arxiv:2612.02353, url:https://github.com/Axiomatic-AI/AxQMLib/tree/1bc3602193961227cad4f5fd3ae794fb584c05b6
Authors: Weichen Winston Yin, Frank H. L. Koppens
Status: verified
Main declarations: `AxQM.traceDistance_channel_le`,
  `AxQM.State.isGreatest_norm_overlap_purification`, `AxQM.holevo_bound`,
  `AxQM.State.reliablyCompressible_iff_vonNeumannEntropy_lt`,
  `AxQM.channelHolevoChi_eq_productStateCapacity`
Tags: quantum-information, quantum-channels, quantum-entropy, coding-theory
MSC: 81P45, 81P68, 94A17
-/
