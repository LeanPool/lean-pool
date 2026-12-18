/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData1
public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData2
public import LeanPool.HadwigerNelsonBounds.PartsGadgetHardCasesData3
import all LeanPool.HadwigerNelsonBounds.PartsGadgetReplay -- shake: keep
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-! Kernel checks for hard-case certificate group 2. -/

@[expose] public section

namespace HadwigerNelsonBounds

private theorem partsGadgetHardCertificate8_replay :
    partsGadgetReplay partsGadgetHardCertificate8 = true := by
  decide +kernel

theorem partsGadgetHardCertificate8_verifies :
    partsGadgetHardCertificate8.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate8.verifies_of_replay partsGadgetHardCertificate8_replay

private theorem partsGadgetHardCertificate9_replay :
    partsGadgetReplay partsGadgetHardCertificate9 = true := by
  decide +kernel

theorem partsGadgetHardCertificate9_verifies :
    partsGadgetHardCertificate9.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate9.verifies_of_replay partsGadgetHardCertificate9_replay

private theorem partsGadgetHardCertificate10_replay :
    partsGadgetReplay partsGadgetHardCertificate10 = true := by
  decide +kernel

theorem partsGadgetHardCertificate10_verifies :
    partsGadgetHardCertificate10.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate10.verifies_of_replay partsGadgetHardCertificate10_replay

private theorem partsGadgetHardCertificate11_replay :
    partsGadgetReplay partsGadgetHardCertificate11 = true := by
  decide +kernel

theorem partsGadgetHardCertificate11_verifies :
    partsGadgetHardCertificate11.Verifies := by
  as_aux_lemma =>
    exact partsGadgetHardCertificate11.verifies_of_replay partsGadgetHardCertificate11_replay

end HadwigerNelsonBounds
