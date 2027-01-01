/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData3
public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData4
import all LeanPool.HadwigerNelsonBounds.PartsGadgetReplay -- shake: keep
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-! Kernel checks for hard-case certificate group 4. -/

@[expose] public section

namespace HadwigerNelsonBounds

private theorem partsGadgetHardCertificate16_replay :
    partsGadgetReplay partsGadgetHardCertificate16 = true := by
  decide +kernel

theorem partsGadgetHardCertificate16_verifies :
    partsGadgetHardCertificate16.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate16.verifies_of_replay partsGadgetHardCertificate16_replay

private theorem partsGadgetHardCertificate17_replay :
    partsGadgetReplay partsGadgetHardCertificate17 = true := by
  decide +kernel

theorem partsGadgetHardCertificate17_verifies :
    partsGadgetHardCertificate17.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate17.verifies_of_replay partsGadgetHardCertificate17_replay

private theorem partsGadgetHardCertificate18_replay :
    partsGadgetReplay partsGadgetHardCertificate18 = true := by
  decide +kernel

theorem partsGadgetHardCertificate18_verifies :
    partsGadgetHardCertificate18.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate18.verifies_of_replay partsGadgetHardCertificate18_replay

private theorem partsGadgetHardCertificate19_replay :
    partsGadgetReplay partsGadgetHardCertificate19 = true := by
  decide +kernel

theorem partsGadgetHardCertificate19_verifies :
    partsGadgetHardCertificate19.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate19.verifies_of_replay partsGadgetHardCertificate19_replay

end HadwigerNelsonBounds
