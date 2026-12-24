/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.Step1
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Centerlem: Outside Pair -/

public section

open MeasureTheory

namespace PLaplace.Paper.centerlem

/-- `centerlem#outside-pair`: for both points outside the open ball
of radius three, the radial term preserves the monotonicity bound of the rescaled field. -/
theorem outside_pair (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (haGrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (H : (Fin n → ℝ) → ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (hHm : AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hξm : AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hAdmissible : ∀ x ∈ (Ω : Set (Fin n → ℝ)), 1 ≤ H x ∧ len (ξ x) ≤ H x)
    (M₁ : ℝ) (hM₁ : 0 ≤ M₁) :
    let aScaled := fun x z => H x ^ (1 - p) • a x (ξ x + H x • z)
    let bScaled := fun x z =>
      cutoff (len z) • (aScaled x z - aScaled x 0) + M₁ • cappedPower p z
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ u v, 3 ≤ len u → 3 ≤ len v →
      dot (aScaled x u - aScaled x v) (u - v) ≤ dot (bScaled x u - bScaled x v) (u - v) ∧
      ν * len (u - v) ^ p ≤ dot (aScaled x u - aScaled x v) (u - v) := by
  intro aScaled bScaled
  obtain ⟨_, hGrowth, _⟩ := construction p hp ν Λ hν hνΛ hpn Ω hΩb hΩc hΩL
    a ha haGrowth H ξ hHm hξm hAdmissible 1 le_rfl
  unfold SatisfiesGrowth at hGrowth
  filter_upwards [hGrowth] with x hx u v hu hv
  refine ⟨?_, (hx 0 u v).2⟩
  have hcut (r : ℝ) (hr : 3 ≤ r) : cutoff r = 1 :=
    min_eq_left ((by linarith only [hr] : 1 ≤ r - 1).trans (le_max_right _ _))
  have hb : bScaled x u - bScaled x v =
      (aScaled x u - aScaled x v) + M₁ • (cappedPower p u - cappedPower p v) := by
    ext i
    simp only [bScaled, hcut _ hu, hcut _ hv, one_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hadd (e f d : Fin n → ℝ) : dot (e + M₁ • f) d = dot e d + M₁ * dot f d := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, Finset.mul_sum]
  have hT := (step1 p hp u v).2.1.trans (step1 p hp u v).1
  rw [hb, hadd]
  exact le_add_of_nonneg_right (mul_nonneg hM₁ hT)

end PLaplace.Paper.centerlem

end
