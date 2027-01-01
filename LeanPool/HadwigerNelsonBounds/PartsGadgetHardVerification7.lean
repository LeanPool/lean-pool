/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData6
import all LeanPool.HadwigerNelsonBounds.PartsGadgetReplay -- shake: keep
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-! Kernel checks for hard-case certificate group 7. -/

@[expose] public section

namespace HadwigerNelsonBounds

private theorem partsGadgetHardCertificate28_replay :
    partsGadgetReplay partsGadgetHardCertificate28 = true := by
  decide +kernel

theorem partsGadgetHardCertificate28_verifies :
    partsGadgetHardCertificate28.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate28.verifies_of_replay partsGadgetHardCertificate28_replay

private theorem partsGadgetHardCertificate29_replay :
    partsGadgetReplay partsGadgetHardCertificate29 = true := by
  decide +kernel

theorem partsGadgetHardCertificate29_verifies :
    partsGadgetHardCertificate29.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate29.verifies_of_replay partsGadgetHardCertificate29_replay

private theorem partsGadgetHardCertificate30_replay :
    partsGadgetReplay partsGadgetHardCertificate30 = true := by
  decide +kernel

theorem partsGadgetHardCertificate30_verifies :
    partsGadgetHardCertificate30.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate30.verifies_of_replay partsGadgetHardCertificate30_replay

end HadwigerNelsonBounds
