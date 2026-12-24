/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData3
import all LeanPool.HadwigerNelsonBounds.PartsGadgetReplay -- shake: keep
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-! Kernel checks for hard-case certificate group 3. -/

@[expose] public section

namespace HadwigerNelsonBounds

private theorem partsGadgetHardCertificate12_replay :
    partsGadgetReplay partsGadgetHardCertificate12 = true := by
  decide +kernel

theorem partsGadgetHardCertificate12_verifies :
    partsGadgetHardCertificate12.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate12.verifies_of_replay partsGadgetHardCertificate12_replay

private theorem partsGadgetHardCertificate13_replay :
    partsGadgetReplay partsGadgetHardCertificate13 = true := by
  decide +kernel

theorem partsGadgetHardCertificate13_verifies :
    partsGadgetHardCertificate13.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate13.verifies_of_replay partsGadgetHardCertificate13_replay

private theorem partsGadgetHardCertificate14_replay :
    partsGadgetReplay partsGadgetHardCertificate14 = true := by
  decide +kernel

theorem partsGadgetHardCertificate14_verifies :
    partsGadgetHardCertificate14.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate14.verifies_of_replay partsGadgetHardCertificate14_replay

private theorem partsGadgetHardCertificate15_replay :
    partsGadgetReplay partsGadgetHardCertificate15 = true := by
  decide +kernel

theorem partsGadgetHardCertificate15_verifies :
    partsGadgetHardCertificate15.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate15.verifies_of_replay partsGadgetHardCertificate15_replay

end HadwigerNelsonBounds
