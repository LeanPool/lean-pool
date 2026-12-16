/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
module

public import LeanPool.EffectiveBGT.BoxRoot
public import LeanPool.EffectiveBGT.CentralRank
public import LeanPool.EffectiveBGT.Embedding
public import LeanPool.EffectiveBGT.ExplicitCorollaries
public import LeanPool.EffectiveBGT.FixedRank
public import LeanPool.EffectiveBGT.LatticeObstruction
public import LeanPool.EffectiveBGT.LongRoot
public import LeanPool.EffectiveBGT.ProgressionObstruction
public import LeanPool.EffectiveBGT.Proof
public import LeanPool.EffectiveBGT.QuasipolyBGT
public import LeanPool.EffectiveBGT.QuasipolyGrowth
public import LeanPool.EffectiveBGT.StepQuasipoly
public import LeanPool.EffectiveBGT.Torsion

/-!
# Quasipolynomial structure of approximate groups

Source: url:https://github.com/agupta/effective-approximate-groups/tree/ad950e5137cd9e9b883ff79a61a70d6c1cac9c65
Authors: Anish Gupta
Status: verified
Main declarations: `BGT.theorem11Quasipoly`, `BGT.corollary12Quasipoly`, `BGT.theorem11LogStep`,
  `BGT.corollary12LogStep`, `BGT.corollary12ModuloTorsion`, `BGT.corollary12TorsionFree`,
  `BGT.corollary12CentralRank`, `BGT.longRoot`, `BGT.globalLongRoot`, `BGT.factorialObstruction`,
  `BGT.factorialProgressionObstruction`, `BGT.quadraticRootObstruction`, `BGT.corollary14Quasipoly`
Tags: approximate groups, nilprogressions, additive combinatorics
MSC: 20N99, 11B30, 20F18
-/
