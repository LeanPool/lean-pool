/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Rationality
public import LeanPool.OQP34.Realisation
public import LeanPool.OQP34.PaperLib.ApproxSubsetCommuting

/-!
# Theorem A

For two parties with three settings and three outcomes each, every set `C` of correlations with
`C_q ⊆ C ⊆ C_qc` fails to be semialgebraic. In particular `C_q` and `C_qc` are not
semialgebraic.

The closure `C_qa` of `C_q` is the set Open Quantum Problem 34 asks about. PaperLib proves
`C_qa ⊆ C_qc` (`CStarAlgebra.approxTensorCorrelations_subset_commutingOperatorCorrelations`,
copied in `OQP34.PaperLib.ApproxSubsetCommuting`), so the theorem below applies to it: `C_qa` is
not semialgebraic either (`OQP34.not_isSemialgebraic_cqa`).

Here `C_q` is PaperLib's projective, pure-state model: PVMs on `ℂ^dA` and `ℂ^dB` and a unit
vector. It is contained in the POVM and density-operator `C_q` of the written proof (`PROOF.md`),
and equal to it by Naimark dilation and purification (not formalised). Because `C_q` enters only
through the hypothesis `C_q ⊆ C`, every set between the written proof's `C_q` and `C_qc` satisfies
the hypotheses of the theorem below without that equality.

Proof. If `C` were semialgebraic, `Γ(C)` would be a finite union of points and open intervals
(Lemma 3). `Γ(C) ⊆ Γ(C_qc) ⊆ ℚ` (Lemmas 5 and 6), so `Γ(C)` is finite. But
`Γ(C) ⊇ Γ(C_q) ∋ 3 - 1/m` for every `m ≥ 1` (Lemmas 7 and 8).
-/

@[expose] public section

namespace OQP34

open CStarAlgebra

/-- Theorem A: for two parties with 3 settings and 3 outcomes each, no set `C` with
`C_q ⊆ C ⊆ C_qc` is semialgebraic. -/
theorem not_isSemialgebraic_of_cq_subset_of_subset_cqc
    (C : Set (BipartiteCorrelation Setting Setting Outcome Outcome))
    (hq : FiniteTensorCorrelations Setting Setting Outcome Outcome ⊆ C)
    (hqc : C ⊆ CommutingOperatorCorrelations Setting Setting Outcome Outcome) :
    ¬IsSemialgebraicBehaviorSet C := by
  intro hC
  have hfin : (gammaSet C).Finite :=
    gammaSet_finite hC fun γ hγ => gammaSet_cqc_rational (gammaSet_mono hqc hγ)
  have hinj : Function.Injective fun m : ℕ => 3 - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m m' h
    simp only [sub_right_inj, one_div, inv_inj, Nat.cast_inj] at h
    omega
  exact Set.infinite_of_injective_forall_mem hinj
    (fun m => gammaSet_mono hq (ladder_mem_gammaSet_cq (m + 1) (by omega))) hfin

/-- `C_q` with 3 settings and 3 outcomes is not semialgebraic. -/
theorem not_isSemialgebraic_cq :
    ¬IsSemialgebraicBehaviorSet (FiniteTensorCorrelations Setting Setting Outcome Outcome) :=
  not_isSemialgebraic_of_cq_subset_of_subset_cqc _ subset_rfl
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _)

/-- `C_qc` with 3 settings and 3 outcomes is not semialgebraic. -/
theorem not_isSemialgebraic_cqc :
    ¬IsSemialgebraicBehaviorSet
      (CommutingOperatorCorrelations Setting Setting Outcome Outcome) :=
  not_isSemialgebraic_of_cq_subset_of_subset_cqc _
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _) subset_rfl

/-- `C_qa`, the closure of `C_q`, with 3 settings and 3 outcomes is not semialgebraic. It lies
between `C_q` and `C_qc` by PaperLib's
`approxTensorCorrelations_subset_commutingOperatorCorrelations`. -/
theorem not_isSemialgebraic_cqa :
    ¬IsSemialgebraicBehaviorSet (ApproxTensorCorrelations Setting Setting Outcome Outcome) :=
  not_isSemialgebraic_of_cq_subset_of_subset_cqc _ subset_closure
    (approxTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _)

end OQP34
