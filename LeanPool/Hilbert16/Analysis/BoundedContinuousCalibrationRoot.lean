/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

/-!
# A bounded continuous calibration equation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 276–280,
and the intermediate-value repair in `coord/PROOF_ROUTE.md`, Section 2, item 5.
This is the elementary real-analysis input to the exact-root clause of scalar calibration:
take `h = Real.log ∘ K` and `L = -γ * Real.log σ` after obtaining a positive uniform bound
on a fixed interval. The theorem asserts existence and a bound for every root; it requires
neither differentiability nor a choice of roots depending continuously on the parameters.
-/

@[expose] public section

namespace Hilbert16

/-- A bounded continuous function meets a sufficiently steep linear function in the interior
of a symmetric interval, and every root in the closed interval has absolute value at most `M / L`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 276–280;
the exact-root IVT alternative in `coord/PROOF_ROUTE.md`, Section 2, item 5;
DAG node `G10_BoundedContinuousCalibrationRoot`.

Proof: Set `f(t) = h(t) - L * t`. Continuity of `h` implies continuity of `f` on
`[-δ, δ]`. The endpoint bounds give `f(-δ) ≥ -M + L * δ > 0` and
`f(δ) ≤ M - L * δ < 0`. Apply Mathlib's `intermediate_value_Icc'` to `f`
on this interval with target value zero. It gives a root in the closed interval;
the strict endpoint signs exclude both endpoints, so this root lies in `(-δ, δ)`.
For any root `t` in the closed interval, its equation gives `L * t = h(t)`.
Taking absolute values and using `L > 0` yields `L * |t| = |h(t)| ≤ M`.
Divide by the positive number `L` to obtain `|t| ≤ M / L`.

The case `M = 0` is allowed: then `h` vanishes on the interval and the root is zero.
The strict inequality `M < L * δ` is essential for an interior root: at equality,
the constant function `h(t) = M` can have its only root at `δ`.
-/
theorem bounded_continuous_calibration_root
    (h : ℝ → ℝ) (δ M L : ℝ)
    (hδ : 0 < δ) (_hM : 0 ≤ M) (hL : 0 < L)
    (hcont : ContinuousOn h (Set.Icc (-δ) δ))
    (hbound : ∀ t ∈ Set.Icc (-δ) δ, |h t| ≤ M)
    (hsteep : M < L * δ) :
    (∃ t ∈ Set.Ioo (-δ) δ, h t - L * t = 0) ∧
      (∀ t ∈ Set.Icc (-δ) δ, h t - L * t = 0 → |t| ≤ M / L) := by
  have hab : -δ ≤ δ := neg_le_self hδ.le
  have hleft : 0 < h (-δ) - L * (-δ) := by
    have hh := (abs_le.mp (hbound (-δ) ⟨le_rfl, hab⟩)).1
    rw [mul_neg]
    linarith
  have hright : h δ - L * δ < 0 := by
    have hh := (abs_le.mp (hbound δ ⟨hab, le_rfl⟩)).2
    linarith
  have hf : ContinuousOn (fun t : ℝ ↦ h t - L * t) (Set.Icc (-δ) δ) :=
    hcont.sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' hab hf ⟨hright.le, hleft.le⟩
  refine ⟨⟨t, ⟨?_, ?_⟩, hzero⟩, ?_⟩
  · refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    exact hleft.ne' hzero
  · refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    exact hright.ne hzero
  · intro s hs hroot
    apply (le_div_iff₀ hL).2
    calc
      |s| * L = |L * s| := by rw [abs_mul, abs_of_pos hL, mul_comm]
      _ = |h s| := congrArg abs (sub_eq_zero.mp hroot).symm
      _ ≤ M := hbound s hs

end Hilbert16
