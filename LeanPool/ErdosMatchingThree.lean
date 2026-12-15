/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
module

public import LeanPool.ErdosMatchingThree.Biased.Remarks
public import LeanPool.ErdosMatchingThree.Uniform.Corollary

/-!
# The Erdős matching conjecture for families with no three pairwise disjoint sets

Source: doi:10.5281/zenodo.25019517, url:https://github.com/bence-muk/emc-three-disjoint/tree/bb5bce14e0ce6e09da767f16950c9037cb50c616
Authors: Daniel-Antoniu Bence-Muk
Status: verified
Main declarations: `UniformEMC.U1`, `UniformEMC.U2`, `FullEMC.emc_p_le_third`, `FullEMC.emc_eq_iff`,
  `FullEMC.csoka_countable`, `UniformEMC.EMC_all_n`, `FullEMC.csoka_near_diagonal`
Tags: extremal set theory, matchings, biased measure
MSC: 05D05, 60C05
-/
