/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.IntervalDefect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.Translation

/-! # Physical translation and occurrence rebasing preserve the cost

Integer primitives avoid any
assumption that the clock is affine or strictly increasing on an edge.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem integerPrimitive_reindex (w v : ℤ → ℝ) (k : ℤ)
    (hwv : ∀ j, w (j + k) = v j) (j : ℤ) :
    integerPrimitive w (j + k) = integerPrimitive v j + integerPrimitive w k := by
  induction j using Int.induction_on with
  | zero => simp only [zero_add, integerPrimitive_zero]
  | succ j ih =>
    rw [show j + 1+k = (j + k)+1 by omega, integerPrimitive_add_one,
      integerPrimitive_add_one, ih, hwv]
    ring
  | pred j ih =>
    have hh := integerPrimitive_add_one w (-(j : ℤ)-1+k)
    have hh' := integerPrimitive_add_one v (-(j : ℤ)-1)
    rw [show -(j : ℤ)-1+k+1 = -(j : ℤ)+k by omega, hwv] at hh
    rw [show -(j : ℤ)-1+1 = -(j : ℤ) by omega] at hh'
    linarith only [hh, hh', ih]

theorem edgeWeight_reindex (ω : Config) {R S : ParametrizedWalk} (k : ℤ) (z : ℤ × ℤ)
    (hv : ∀ j, R.val.1 (j + k) = S.val.1 j + z) (j : ℤ) :
    (ω ⟨s(R.val.1 (j + k), R.val.1 (j + k + 1)), R.property.1 _⟩ : ℝ) =
      (Shape.shift z ω ⟨s(S.val.1 j, S.val.1 (j + 1)), S.property.1 _⟩ : ℝ) := by
  simp only [Shape.shift_apply, Function.comp_apply]
  apply congrArg (fun e : Edge => (ω e : ℝ))
  apply Subtype.ext
  change s(R.val.1 (j + k), R.val.1 (j + k + 1)) =
    Sym2.map (fun x => x + z) s(S.val.1 j, S.val.1 (j + 1))
  rw [hv, show j + k + 1 = (j + 1)+k by omega, hv]
  rfl

theorem fractionalOccurrenceCost_reindex (ω : Config) {R S : ParametrizedWalk}
    (k : ℤ) (z : ℤ × ℤ) (hv : ∀ j, R.val.1 (j + k) = S.val.1 j + z)
    {a b : ℝ} (hab : a ≤ b) :
    fractionalOccurrenceCost ω R (a + k) (b + k) =
      fractionalOccurrenceCost (Shape.shift z ω) S a b :=
      by
  rw [fractionalOccurrenceCost_eq_primitive ω R (by linarith only [hab]),
    fractionalOccurrenceCost_eq_primitive _ S hab]
  have he (j : ℤ) : costPrimitive ω R (j + k) =
      costPrimitive (Shape.shift z ω) S j + costPrimitive ω R k :=
    integerPrimitive_reindex _ _ k (edgeWeight_reindex ω k z hv) j
  rw [interpolateSequence_reindex _ _ k _ he, interpolateSequence_reindex _ _ k _ he]
  ring

theorem roadPeriodCost_reindex (ω : Config) {R S : ParametrizedWalk}
    (k : ℤ) (z : ℤ × ℤ) (c : ℝ)
    (hv : ∀ j, R.val.1 (j + k) = S.val.1 j + z)
    (hc : ∀ u : ℝ, R.val.2 (u + k) = S.val.2 u + c) (a : ℤ) :
    roadPeriodCost ω R a = fractionalOccurrenceCost (Shape.shift z ω) S
      (cutParameter S ((a : ℝ)-c)) (cutParameter S ((a : ℝ)+1-c)) := by
  change fractionalOccurrenceCost ω R (cutParameter R a) (cutParameter R (a+1)) = _
  have h0 := cutParameter_rebase R S k c hc ((a : ℝ)-c)
  have h1 := cutParameter_rebase R S k c hc ((a : ℝ)+1-c)
  rw [sub_add_cancel] at h0 h1
  rw [h0, h1]
  exact fractionalOccurrenceCost_reindex ω k z hv
    (cutParameter_mono S (by linarith))

theorem intervalDefect_reindex {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {ω : Config}
    (ha : ∀ x y z, B ω x z = B ω x y + B ω y z)
    (hc : ∀ z x y, B (Shape.shift z ω) x y = B ω (x + z) (y + z))
    {R S : ParametrizedWalk} (k : ℤ) (z : ℤ × ℤ)
    (hv : ∀ j, R.val.1 (j + k) = S.val.1 j + z) {a b : ℝ} (hab : a ≤ b) :
    intervalDefect B ω R (a + k) (b + k) = intervalDefect B (Shape.shift z ω) S a b := by
  rw [intervalDefect, intervalDefect, fractionalOccurrenceCost_reindex ω k z hv hab,
    occurrencePotential_reindex ha hc k z hv, occurrencePotential_reindex ha hc k z hv]
  ring

end AhlbergHoffman.Strict.Roads
