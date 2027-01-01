/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData5
import all LeanPool.HadwigerNelsonBounds.PartsGadgetReplay -- shake: keep
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-! Kernel checks for hard-case certificate group 6. -/

@[expose] public section

namespace HadwigerNelsonBounds

private theorem partsGadgetHardCertificate24_replay :
    partsGadgetReplay partsGadgetHardCertificate24 = true := by
  decide +kernel

theorem partsGadgetHardCertificate24_verifies :
    partsGadgetHardCertificate24.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate24.verifies_of_replay partsGadgetHardCertificate24_replay

private theorem partsGadgetHardCertificate25_replay :
    partsGadgetReplay partsGadgetHardCertificate25 = true := by
  decide +kernel

theorem partsGadgetHardCertificate25_verifies :
    partsGadgetHardCertificate25.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate25.verifies_of_replay partsGadgetHardCertificate25_replay

private theorem partsGadgetHardCertificate26_replay :
    partsGadgetReplay partsGadgetHardCertificate26 = true := by
  decide +kernel

theorem partsGadgetHardCertificate26_verifies :
    partsGadgetHardCertificate26.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate26.verifies_of_replay partsGadgetHardCertificate26_replay

private theorem partsGadgetHardCertificate27_replay :
    partsGadgetReplay partsGadgetHardCertificate27 = true := by
  decide +kernel

theorem partsGadgetHardCertificate27_verifies :
    partsGadgetHardCertificate27.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate27.verifies_of_replay partsGadgetHardCertificate27_replay

end HadwigerNelsonBounds
