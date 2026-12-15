/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Main

/-!
# A power lower bound for the Hilbert numbers of planar polynomial vector fields

Source: arxiv:2611.37789, url:https://github.com/AscendFoam/hilbert16-power-lower-bound-lean/tree/45c42d03ac134216ecc9f448831e73edfd129331
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
Status: verified
Main declarations: `hilbert16_power_lower_bound`, `Hilbert16.Paper.finite_witnesses`,
  `Hilbert16.root_certification`
Tags: dynamical-systems, polynomial-vector-fields, limit-cycles, interval-arithmetic
MSC: 34C07, 34C05, 37C27
-/

/-!
## Upstream attribution

This development accompanies the preprint by Jihao Liu, Chaoyang Qin and Xiaoming Sun.
The authors credit Liu with the Lean formalization and disclose SHEAF assistance.
The port changes module paths, imports, and proofs for Lean Pool.
The [published proof map](https://github.com/AscendFoam/hilbert16-power-lower-bound-lean/blob/45c42d03ac134216ecc9f448831e73edfd129331/docs/proof-map.md)
associates the published statements with the original Lean declarations.
Implementation docstrings retain source draft line numbers and proof-plan labels.
Use the pinned proof map for the published theorem numbering.
-/
