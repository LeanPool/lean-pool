/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusMath
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusBlocks
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusTrig
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusUnim
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusSimplex

/-!
# LpCompact L2+ Soundness & Mathematical Bridge Umbrella

Re-exports all 5 modular L2+ bridge sub-modules (each <= 1,100 lines):
- `BridgesL2PlusMath`: weighted unimodality, 1D/2D/3D Fermat, `cosPoly10`/`sinPoly9`,
`SolTan`/`RhazimCos`, `M_only`/`M/u`/`u/y²`/`PureConc` calculus;
- `BridgesL2PlusBlocks`: shared block folds (`scaleBlock`, `negSinPoly11Block`, `cosSinPolyBlock`,
`deltaFromABlock`, `d4Block_gen`, `mMpBlock`);
- `BridgesL2PlusTrig`: `mkRhazimCosNodes`, `mkSolTanNodes`, and L2+ wrappers for the 4 Wave-W0
adapters;
- `BridgesL2PlusUnim`: `mkMOnlyNodes`, `mkMuNodes`, `mkUy2Nodes`, `mkCleanDerivLinNodes`,
`mkPureConcNodes`;
- `BridgesL2PlusSimplex`: `mkSimplexConcNodes` (`7761782916`).
-/

@[expose] public section
