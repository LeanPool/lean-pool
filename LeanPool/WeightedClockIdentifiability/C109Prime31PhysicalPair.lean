/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.C109Prime31SurvivorV

/-!
C109 / C109-review-026 DRE21: conditional reconstruction of the actual
source-oriented A/B pair. The source Recovery pair definitions are retained;
the source Closure reconstruction joins the accepted same-model u/r/v.
No compatible-model existence or fitted desired pair is assumed.
-/

@[expose] public section

namespace C109DRE21.Prime31Recovery
open Matrix
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.Compatible31NumeratorSources
open C109DRE20.Compatible31JointPairNecessity
open C109DRE21.Prime31Data C109DRE21.Prime31Rows
noncomputable section

-- Exact source Recovery definitions, in the original five-edge order.
/-- The isolated off-diagonal response entry at row 0 and column 3. -/
def u0 : ℝ := -609/11338
/-- The recovered first coordinate of the normalized potential chart. -/
def r0 : ℝ := 1580/1701
/-- The recovered second coordinate of the normalized potential chart. -/
def v0 : ℝ := 5/189
/-- The normalized potential vector in the source five-edge order. -/
def potential23 : Fin 5 → ℝ := ![1, r0, r0-1, v0, v0-r0+1]
/-- The recovered killed response matrix in the source 23 orientation. -/
def B23 : Matrix (Fin 5) (Fin 5) ℝ := rationalMatrix primeData x0 q0 z0 u0
/-- The recovered normalized response from the rank-one update of B23. -/
def A23 : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => B23 i j + gap primeData i * potential23 j / potential23 i

/-- Source arithmetic guard for the only coordinate divisions in reconstruction. -/
theorem positive_hitting_chart : 0 < r0 ∧ 0 < 1+v0 ∧
    (∀ i : Fin 5, potential23 i ≠ 0) := by
  refine ⟨by norm_num [r0], by norm_num [v0], ?_⟩
  intro i; fin_cases i <;> norm_num [potential23, r0, v0]

end
end C109DRE21.Prime31Recovery

namespace C109DRE21.Prime31Closure
open Matrix
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.Compatible31NumeratorSources
open C109DRE20.Compatible31JointPairNecessity
open C109DRE20.PhysicalJointPair
open C109DRE20.PhysicalFirstElimination
open C109DRE20.PhysicalSecondElimination
open C109DRE21.Prime31Data C109DRE21.Prime31Rows C109DRE21.Prime31Recovery
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Source rank-one reconstruction, with divisions only by checked p entries. -/
theorem pair_from_rank_one (A B : Matrix (Fin 5) (Fin 5) ℝ)
    (J H g p : Fin 5 → ℝ) (t : ℝ)
    (hAB : ∀ i j, A i j = B i j + J i * H j)
    (hg : ∀ i, g i = J i * H i)
    (hchart : ∀ i, H i = t * p i)
    (hp : ∀ i, p i ≠ 0) :
    A = fun i j => B i j + g i * p j / p i := by
  ext i j
  rw [hAB i j, hg i, hchart i, hchart j]
  field_simp [hp i]

/-- Every actual compatible model has exactly the source-oriented 23 pair.
The hypotheses contain no branch, rationality, desired pair equality or existence
claim. The ambient finite graph/state types remain arbitrary. -/
theorem compatible_PRIME31_unique23 (m : PhysicalTwoPort n E)
    (hc : Compatible31 PRIME31 m) : m.A = A23 ∧ m.B = B23 := by
  have hn := prime_numerator_at_survivor m hc
  have hB : m.B = B23 := by
    rw [prime_forces_u m hc] at hn
    exact hn.matrix_eq
  have he := compatible31_extracts_invariants PRIME31 m hc prime_nonflat
  have hg : ∀ i, gap primeData i = physicalJ m i * physicalH m i := by
    intro i
    exact gap_of_rank_one primeData m.A m.B (physicalJ m) (physicalH m)
      i (physical_common_pair m i i) (he.1 i).1 (he.1 i).2
  obtain ⟨_, hchart⟩ := physicalH_affine PRIME31 m hc prime_nonflat (all_signal_guards 0)
  have hchart' : ∀ i, physicalH m i = physicalH m 0 * potential23 i := by
    intro i
    rw [hchart i, prime_forces_r m hc, prime_forces_v m hc]
    fin_cases i <;> norm_num [sourceA, sourceB, potential23, r0, v0]
  have hA := pair_from_rank_one m.A m.B (physicalJ m) (physicalH m)
    (gap primeData) potential23 (physicalH m 0) (physical_common_pair m)
    hg hchart' positive_hitting_chart.2.2
  rw [hB] at hA
  exact ⟨hA, hB⟩

end
end C109DRE21.Prime31Closure
