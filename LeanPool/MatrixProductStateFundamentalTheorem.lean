/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors, QICLean contributors
-/
module

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.FundamentalTheorem.Sectors.AfterBlockingUnconditional

/-!
# The after-blocking fundamental theorem for matrix product states

Source: arxiv:2607.07857, url:https://github.com/LionSR/TNLean/pull/11172
Authors: Sirui Lu, TNLean contributors, QICLean contributors
Status: verified
Main declarations: `MPSTensor.fundamentalTheorem_equal_afterBlocking_unconditional`,
  `MPSTensor.fundamentalTheorem_proportional_afterBlocking_unconditional`,
  `MPSTensor.exists_common_blockInjective_bnt_presentations_pair`
Tags: tensor-networks, matrix-product-states, quantum-channels, canonical-form
MSC: 81P45, 15B48
-/

/-!
The source is the dependency closure of the TNLean after-blocking theorem and its pinned
QICLean sources at commit `d163194f2d6392fc9584b837da68b15f5f46b419`.
The project uses the existing Brouwer fixed-point theorem for products of simplices
from `LeanPool.Brouwer.BrouwerProduct`.
-/
