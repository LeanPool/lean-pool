/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Results
public import LeanPool.OQP34.Controls

/-!
# Nonsemialgebraicity of quantum correlations with three settings and outcomes

Source: url:https://github.com/zblore/oqp34-lean/tree/d991cc4e8455b649a28aba074c483db08861b991
Authors: Zayn Blore
Status: verified
Main declarations: `QuantumCorrelations.theorem_A`, `QuantumCorrelations.theorem_A_closure`,
  `QuantumCorrelations.theorem_B`, `QuantumCorrelations.theorem_B_closure`
Tags: quantum correlations, semialgebraic sets, projective measurements
MSC: 81P40, 14P10
-/

/-
Upstream attribution from https://github.com/zblore/oqp34-lean/tree/d991cc4e8455b649a28aba074c483db08861b991/NOTICE.

oqp34-lean
Copyright 2026 Zayn Blore

This product includes code adapted from Google DeepMind's formalization of
M. Gao, Z. Ji and C. Liu, "Quantum Behaviors Are Not Semialgebraic" (arXiv:2609.18865),
repository https://github.com/google-deepmind/formal-papers-2026 at commit
74af66e0efa81b88015ad1a417c9749fe05e2636, licensed under the Apache License 2.0:

- OQP34/Defs.lean: behaviorFlattenEquiv, IsSynchronous, IsSemialgebraicBehaviorSet
  (from Models.lean and QuadraticCurve.lean).
- OQP34/ThreeProjections.lean: mem_spectrum_sub_of_eq_smul_sub,
  nontrivial_clm_of_nontrivial (from FourProjections.lean).
- OQP34/Extraction.lean: the restriction to the closed span of Bob-words follows
  exists_four_projections_of_synchronous_cqc_witnessF_zero (from ExactSlice.lean).

Each file says what was copied or adapted and what was changed. The files of that formalization
carry this notice, kept here:

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.

It also includes code copied from PaperLib (Copyright 2026 The PaperLib contributors),
repository https://github.com/google-deepmind/formal-papers, tag v4.36.0, commit
73c76b4ba5589d4214cc55baeacc7d3984d29c86, licensed under the Apache License 2.0:

- OQP34/PaperLib/QuantumCorrelations.lean: the two-party correlation sets C_q, C_qa and C_qc
  (from Analysis/OperatorAlgebraClassification/QuantumCorrelations.lean).
- OQP34/PaperLib/ApproxSubsetCommuting.lean: C_qa is contained in C_qc
  (from Analysis/OperatorAlgebraClassification/QwepTsirelson.lean).
- OQP34/PaperLib/WeylCriterion.lean: the spectrum of a sum of two projections
  (from Analysis/Spectral/WeylCriterion.lean).
- OQP34/PaperLib/Intervals.lean: one-variable semialgebraic sets
  (from ModelTheory/Geometric/OMinimal/IntervalAlgebra.lean, ModelTheory/OMinimality/Basic.lean
  and ModelTheory/OMinimality/RealClosedField.lean).

Only the declarations used are kept; their proofs and docstrings are unchanged.

It depends on TauCeti (https://github.com/TauCetiProject/TauCeti) and Mathlib, both under the
Apache License 2.0.
-/
