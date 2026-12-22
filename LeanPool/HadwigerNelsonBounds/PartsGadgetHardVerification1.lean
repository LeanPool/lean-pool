/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData0
public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData1
import all LeanPool.HadwigerNelsonBounds.PartsGadgetReplay -- shake: keep
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-! Kernel checks for hard-case certificate group 1. -/

@[expose] public section

namespace HadwigerNelsonBounds

private theorem partsGadgetHardCertificate4_replay :
    partsGadgetReplay partsGadgetHardCertificate4 = true := by
  decide +kernel

theorem partsGadgetHardCertificate4_verifies :
    partsGadgetHardCertificate4.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate4.verifies_of_replay partsGadgetHardCertificate4_replay

private theorem partsGadgetHardCertificate5_replay :
    partsGadgetReplay partsGadgetHardCertificate5 = true := by
  decide +kernel

theorem partsGadgetHardCertificate5_verifies :
    partsGadgetHardCertificate5.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate5.verifies_of_replay partsGadgetHardCertificate5_replay

private theorem partsGadgetHardCertificate6_replay :
    partsGadgetReplay partsGadgetHardCertificate6 = true := by
  decide +kernel

theorem partsGadgetHardCertificate6_verifies :
    partsGadgetHardCertificate6.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate6.verifies_of_replay partsGadgetHardCertificate6_replay

private theorem partsGadgetHardCertificate7_replay :
    partsGadgetReplay partsGadgetHardCertificate7 = true := by
  decide +kernel

theorem partsGadgetHardCertificate7_verifies :
    partsGadgetHardCertificate7.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate7.verifies_of_replay partsGadgetHardCertificate7_replay

end HadwigerNelsonBounds
