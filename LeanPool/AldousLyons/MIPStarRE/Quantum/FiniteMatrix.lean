/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.Quantum.FiniteMatrix.Basic
public import LeanPool.AldousLyons.MIPStarRE.Quantum.FiniteMatrix.Order
public import LeanPool.AldousLyons.MIPStarRE.Quantum.FiniteMatrix.TracePairing
public import LeanPool.AldousLyons.MIPStarRE.Quantum.FiniteMatrix.BlockDiagonal
public import LeanPool.AldousLyons.MIPStarRE.Quantum.FiniteMatrix.NormalizedTrace

/-!
# Finite-dimensional matrix layer for the MIP*=RE project

This aggregate module preserves the historical `MIPStarRE.Quantum.FiniteMatrix`
import path while the underlying facts are organized into mathematical leaves:
basic operator and trace facts, positive-semidefinite order and cone facts,
real trace-pairing representation, block-diagonal order facts, and normalized
trace/projector material.

## References

The declarations re-exported here collect the finite-dimensional matrix and PSD
facts from Mathlib for the project's quantum layer and the LDT development
formalizing `references/ldt-paper/`.
-/
