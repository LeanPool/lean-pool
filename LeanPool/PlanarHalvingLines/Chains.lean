/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Chains.Lemma5_3
public import LeanPool.PlanarHalvingLines.Chains.Lemma6_2
public import LeanPool.PlanarHalvingLines.Core.Lemma4_1

/-! # The sweep estimate for weighted chains -/

@[expose] public section

namespace Halving.Chains

theorem hyp_lemma4_1 : Lemma62.Hyp_lemma4_1 := fun hξ b₁ => lemma4_1_sparse hξ b₁

theorem lemma6_2 (p : ℝ) (hp : 1 < p) (h4 : Lemma62.Hyp_eq2_1 p) (h5 : Lemma62.Hyp_lemma2_2 p) :
    type_of% (Lemma62.lemma6_2_bridge p hp h4 h5 hyp_lemma4_1) :=
  Lemma62.lemma6_2_bridge p hp h4 h5 hyp_lemma4_1

end Halving.Chains
