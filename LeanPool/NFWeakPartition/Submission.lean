/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NFWeakPartition.NFStandard.NotWPP
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_NF_proves_not_WPP :
    NFChoice.Foundation.NF.sprovable (NFChoice.Fol.bdNot NFChoice.Foundation.NFStandard.WPP) :=
  _root_.NFChoice.Foundation.NFStandard.NF_proves_not_WPP
