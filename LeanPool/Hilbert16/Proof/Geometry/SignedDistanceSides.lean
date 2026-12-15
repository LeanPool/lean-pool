/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Signs of distance to an open set

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 166–250, and the regular transition discussion at lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4.
DAG node: `G08_SignedDistanceSides`.

This generic metric-topology lemma supplies the sign detector used for the original
source domain. It expands an omitted step in the section argument; the manuscript
does not state it as a separate theorem. The difference between distance to the
closure and distance to the complement is negative inside, zero on the frontier,
and positive outside the closure. No smoothness of that difference is required.

All distance, topology and continuity notions are Mathlib's existing definitions.
The proof is a stage 2 placeholder with its complete natural-language proof below.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set

/-- Signed distance detects the interior, frontier and exterior of a nonempty proper open set.

Source: the source TeX §§2.1–2.3, lines 166–250, and lines 269–274;
DAG `G08_SignedDistanceSides`, expanding the source-section crossing argument.

Both nonemptiness hypotheses are necessary because real-valued `Metric.infDist`
to the empty set is zero. The set may be disconnected or unbounded, and its frontier
may be empty. No compactness, completeness, vector-space structure, differentiability
or regularity of the frontier is assumed.

Proof relative to the named DAG dependencies:
1. Put A = closure U and B = complement U. The set A is closed and contains the
   nonempty U, so it is nonempty. The set B is closed because U is open, and is
   nonempty by hypothesis. By `M_G01T_OpenFrontier` (IsOpen.frontier_eq), the
   frontier of U is precisely A minus U.
2. Apply `M_G08_InfDistContinuous` (Metric.continuous_infDist_pt) separately to
   A and B. Subtraction of these continuous real functions proves continuity
   of b. This step itself needs neither closedness nor nonemptiness.
3. If x belongs to U, then x belongs to A, so `M_G08_InfDistZeroOfMem` gives
   infDist x A = 0. The point x is outside B; `M_G08_ClosedInfDistPositive`
   applied to the closed nonempty B gives infDist x B > 0. Thus b(x) < 0.
4. If x is outside A, it is outside U and hence belongs to B. The same zero
   distance lemma gives infDist x B = 0, while the closed-set positivity lemma
   for the closed nonempty A gives infDist x A > 0. Therefore b(x) > 0.
5. If x belongs to A but not to U, it belongs to both A and B. Apply the zero
   distance lemma to both memberships to obtain b(x) = 0. By step 1 this region
   is exactly the frontier of U.
6. Since U is a subset of A, the three regions U, A minus U, and the complement
   of A are disjoint and exhaustive. Steps 3, 5 and 4 compute their signs as
   negative, zero and positive. If b(x) is negative, the latter two regions
   are impossible, and conversely step 3 supplies the negative sign in U.
   If b(x) is zero, both strict-sign regions are impossible, and conversely
   step 5 supplies zero on the frontier. If b(x) is positive, the negative
   and zero regions are impossible, and conversely step 4 supplies positivity
   outside A. These are all three equivalences; combine them with step 2.
-/
theorem signedDistanceSides {E : Type*} [MetricSpace E] (U : Set E)
    (hU : IsOpen U) (hne : U.Nonempty) (hcomp : (Uᶜ).Nonempty) :
    let b : E → ℝ := fun x ↦ Metric.infDist x (closure U) - Metric.infDist x Uᶜ
    Continuous b ∧ ∀ x : E,
      (b x < 0 ↔ x ∈ U) ∧
      (b x = 0 ↔ x ∈ frontier U) ∧
      (0 < b x ↔ x ∉ closure U) := by
  classical
  let b : E → ℝ := fun x ↦ Metric.infDist x (closure U) - Metric.infDist x Uᶜ
  change Continuous b ∧ ∀ x : E,
    (b x < 0 ↔ x ∈ U) ∧ (b x = 0 ↔ x ∈ frontier U) ∧
      (0 < b x ↔ x ∉ closure U)
  refine ⟨(Metric.continuous_infDist_pt (closure U)).sub
    (Metric.continuous_infDist_pt Uᶜ), ?_⟩
  intro x
  rw [hU.frontier_eq]
  by_cases hx : x ∈ U
  · have hxcl : x ∈ closure U := subset_closure hx
    have hd : 0 < Metric.infDist x Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos hcomp).mp (by simpa using hx)
    have hb : b x < 0 := by
      simpa [b, Metric.infDist_zero_of_mem hxcl] using neg_neg_of_pos hd
    simp [hx, hxcl, hb, ne_of_lt hb, not_lt_of_ge hb.le]
  · have hxcomp : x ∈ Uᶜ := hx
    by_cases hxcl : x ∈ closure U
    · have hb : b x = 0 := by
        simp [b, Metric.infDist_zero_of_mem hxcl, Metric.infDist_zero_of_mem hxcomp]
      simp [hx, hxcl, hb]
    · have hd : 0 < Metric.infDist x (closure U) :=
        (isClosed_closure.notMem_iff_infDist_pos hne.closure).mp hxcl
      have hb : 0 < b x := by
        simpa [b, Metric.infDist_zero_of_mem hxcomp] using hd
      simp [hx, hxcl, hb, ne_of_gt hb, not_lt_of_ge hb.le]

end Hilbert16
