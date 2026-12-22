/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData0
import all LeanPool.HadwigerNelsonBounds.PartsGadgetReplay -- shake: keep
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-! Kernel checks for hard-case certificate group 0. -/

@[expose] public section

namespace HadwigerNelsonBounds

private theorem partsGadgetHardCertificate0_replay :
    partsGadgetReplay partsGadgetHardCertificate0 = true := by
  decide +kernel

theorem partsGadgetHardCertificate0_verifies :
    partsGadgetHardCertificate0.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate0.verifies_of_replay partsGadgetHardCertificate0_replay

private theorem partsGadgetHardCertificate1_replay :
    partsGadgetReplay partsGadgetHardCertificate1 = true := by
  decide +kernel

theorem partsGadgetHardCertificate1_verifies :
    partsGadgetHardCertificate1.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate1.verifies_of_replay partsGadgetHardCertificate1_replay

private theorem partsGadgetHardCertificate2_replay :
    partsGadgetReplay partsGadgetHardCertificate2 = true := by
  decide +kernel

theorem partsGadgetHardCertificate2_verifies :
    partsGadgetHardCertificate2.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate2.verifies_of_replay partsGadgetHardCertificate2_replay

private theorem partsGadgetHardCertificate3_replay :
    partsGadgetReplay partsGadgetHardCertificate3 = true := by
  decide +kernel

theorem partsGadgetHardCertificate3_verifies :
    partsGadgetHardCertificate3.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate3.verifies_of_replay partsGadgetHardCertificate3_replay

end HadwigerNelsonBounds
