/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData4
import all LeanPool.HadwigerNelsonBounds.PartsGadgetReplay -- shake: keep
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-! Kernel checks for hard-case certificate group 5. -/

@[expose] public section

namespace HadwigerNelsonBounds

private theorem partsGadgetHardCertificate20_replay :
    partsGadgetReplay partsGadgetHardCertificate20 = true := by
  decide +kernel

theorem partsGadgetHardCertificate20_verifies :
    partsGadgetHardCertificate20.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate20.verifies_of_replay partsGadgetHardCertificate20_replay

private theorem partsGadgetHardCertificate21_replay :
    partsGadgetReplay partsGadgetHardCertificate21 = true := by
  decide +kernel

theorem partsGadgetHardCertificate21_verifies :
    partsGadgetHardCertificate21.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate21.verifies_of_replay partsGadgetHardCertificate21_replay

private theorem partsGadgetHardCertificate22_replay :
    partsGadgetReplay partsGadgetHardCertificate22 = true := by
  decide +kernel

theorem partsGadgetHardCertificate22_verifies :
    partsGadgetHardCertificate22.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate22.verifies_of_replay partsGadgetHardCertificate22_replay

private theorem partsGadgetHardCertificate23_replay :
    partsGadgetReplay partsGadgetHardCertificate23 = true := by
  decide +kernel

theorem partsGadgetHardCertificate23_verifies :
    partsGadgetHardCertificate23.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate23.verifies_of_replay partsGadgetHardCertificate23_replay

end HadwigerNelsonBounds
