/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.Preparation.SlowAssembly
public import LeanPool.FixedSunPlanetaryKAM.Planetary.Preparation.SlowData
public import LeanPool.FixedSunPlanetaryKAM.Planetary.Preparation.FastSigned

/-!
# Signed `P11SlowSpec`, `avg_slow`, `p11SlowConstant`, `p11SlowData`

Verbatim signed statements (long lines re-wrapped); `avg_slow` is a wrapper over the core
`avg_slow_of_spec` at `p11SecularData D` (from `holo_chart`) and `p11FastData D` (from the
signed `avg_fast`), `P11SlowSpec` unfolding to `P11SlowSpecOf` by `rfl`.
-/

@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology ContDiff
namespace KAM.Planetary

/-- The coordinate identity and bounds supplied by the slow preparation. -/
def P11SlowSpec {n : ℕ} (D : P11Physical n) (nu eps c : ℝ) (A : P11SlowData n) : Prop :=
  P11SlowSpecOf (p11SecularData D) (p11FastData D eps) nu eps c A

theorem avg_slow {n : ℕ} (D : P11Physical n) {nu : ℝ} (hnu : 1 ≤ nu) :
    ∃ eps2 c2 : ℝ, 0 < eps2 ∧ eps2 < 1 ∧ 1 ≤ c2 ∧
      ∀ eps, 0 < eps → eps ≤ eps2 → ∃ A, P11SlowSpec D nu eps c2 A := by
  obtain ⟨eps1, h0, h1, hfast⟩ := avg_fast D
  have hF : ∀ eps, 0 < eps → eps ≤ eps1 → P11FastSpec (p11SecularData D) eps (p11FastData D eps) :=
    fun eps he hle => by
      have h := (hfast eps he hle).2
      unfold p11FastData
      rw [dite_eq_left h]
      exact h.choose_spec
  exact avg_slow_of_spec (holo_chart D).choose_spec.1 hnu h0 (fun eps => p11FastData D eps) hF
open Classical in
/-- Common coefficient in the estimates for the slow preparation. -/
def p11SlowConstant {n : ℕ} (D : P11Physical n) (nu : ℝ) : ℝ :=
  if h : 1 ≤ nu then ((avg_slow D h).choose_spec).choose else 1
open Classical in
/-- The slow normal form and remainder obtained from the fast-averaged data. -/
def p11SlowData {n : ℕ} (D : P11Physical n) (nu eps : ℝ) : P11SlowData n :=
  if h : ∃ A, P11SlowSpec D nu eps (p11SlowConstant D nu) A then h.choose else default

end KAM.Planetary

end
