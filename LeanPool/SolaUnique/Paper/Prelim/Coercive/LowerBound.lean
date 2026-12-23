/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms

/-! # Coercive: Lower Bound -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `lem:coercive#lower-bound`: growth gives inhomogeneous coercivity
with coefficient `ν / 2` and an additive constant depending only on `p`, `ν`, and `Λ`. -/
theorem lem_coercive.lower_bound (p : ℝ) (hp : 2 < p)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ {n : ℕ} (hpn : p < n) (Q : TopologicalSpace.Opens (Fin n → ℝ))
        (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCaratheodory Q a → SatisfiesGrowth Q p hp hpn ν Λ hν hνΛ a →
          ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
            ν / 2 * len z ^ p - C₀ ≤ dot (a x z) z := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    Real.HolderConjugate.conjExponent (by linarith)
  obtain ⟨c, _, hYoung⟩ :=
    young_mul_le_with_constant hpq (ε := ν / 2) (by positivity)
  have hΛ : 0 ≤ Λ := hν.le.trans hνΛ.le
  refine ⟨max 1 (c * Λ ^ (p / (p - 1))), le_max_left _ _, ?_⟩
  intro n hpn Q a _ hGrowth
  unfold SatisfiesGrowth at hGrowth
  filter_upwards [hGrowth] with x hx z
  have hOrigin := (hx 0 z 0).1
  have hLenZero : len (0 : Fin n → ℝ) = 0 := by simp [len, dot]
  rw [hLenZero, Real.zero_rpow (by linarith : p - 1 ≠ 0), add_zero, mul_one] at hOrigin
  have hMonotone := (hx 0 z 0).2
  rw [sub_zero, dot_sub_left] at hMonotone
  have hDot : - (Λ * len z) ≤ dot (a x 0) z := by
    have hAbs := (abs_dot_le (a x 0) z).trans
      (mul_le_mul_of_nonneg_right hOrigin (len_nonneg z))
    exact (neg_le_neg hAbs).trans (neg_abs_le _)
  have hAbsorb := hYoung (len z) Λ (len_nonneg z) hΛ
  rw [mul_comm (len z) Λ] at hAbsorb
  linarith [le_max_right 1 (c * Λ ^ (p / (p - 1)))]

end PLaplace.Paper

end
