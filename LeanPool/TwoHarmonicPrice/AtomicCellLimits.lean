/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.AtomicCellResponse

/-! # Equation (10) from the actual atomic response, not from a supplied moment law -/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace C201.AppendixB.Cell

/-- The real part of the actual complex inverse. -/
theorem atomicResponse_re (n : ℕ) (m ell u : ℝ) :
    (atomicResponse n m ell u).re =
      (1 + m * frontierMoment n ell u) /
        ((1 + m * frontierMoment n ell u) ^ 2 + (m * imaginaryRate n ell u) ^ 2) := by
  rw [atomicResponse, Complex.inv_re]
  simp [responseDenominator, Complex.normSq_apply, pow_two]

/-- Exact finite-m normalized deficit; all complex-inverse algebra remains explicit. -/
theorem atomic_normalized_deficit (n : ℕ) {m ell u : ℝ} (hm : 0 < m) (hu : 0 ≤ u) :
    (1 - (atomicResponse n m ell u).re) / m =
      (frontierMoment n ell u +
          m * ((frontierMoment n ell u) ^ 2 + (imaginaryRate n ell u) ^ 2)) /
        ((1 + m * frontierMoment n ell u) ^ 2 + (m * imaginaryRate n ell u) ^ 2) := by
  have hA := frontierMoment_nonneg n ell hu
  have hQ : (1 + m * frontierMoment n ell u) ^ 2 + (m * imaginaryRate n ell u) ^ 2 ≠ 0 := by
    have hR : 1 ≤ 1 + m * frontierMoment n ell u :=
      le_add_of_nonneg_right (mul_nonneg hm.le hA)
    have hs := sq_nonneg (m * imaginaryRate n ell u)
    nlinarith
  rw [atomicResponse_re]
  field_simp
  ring

/-- The actual response deficit tends to the original native frontierMoment at fixed ell,u. -/
theorem atomic_normalized_deficit_tendsto {ι : Type*} {f : Filter ι} (n : ℕ) {mass : ι → ℝ}
    {ell u : ℝ} (hu : 0 ≤ u) (hm : Tendsto mass f (𝓝 0)) (hmpos : ∀ᶠ i in f, 0 < mass i) :
    Tendsto (fun i => (1 - (atomicResponse n (mass i) ell u).re) / mass i) f
      (𝓝 (frontierMoment n ell u)) := by
  let A := frontierMoment n ell u
  let B := imaginaryRate n ell u
  have hc :
    ContinuousAt (fun x : ℝ => (A + x * (A ^ 2 + B ^ 2)) / ((1 + x * A) ^ 2 + (x * B) ^ 2))
      0 :=
    by fun_prop (disch := norm_num)
  have hlim :
    Tendsto
      (fun i => (A + mass i * (A ^ 2 + B ^ 2)) / ((1 + mass i * A) ^ 2 + (mass i * B) ^ 2)) f
      (𝓝 A) := by
    simpa only [Function.comp_def, zero_mul, mul_zero, add_zero, zero_add, one_pow,
      zero_pow (by decide : (2 : ℕ) ≠ 0), div_one] using hc.tendsto.comp hm
  apply hlim.congr'
  filter_upwards [hmpos] with i hi
  exact (atomic_normalized_deficit n hi hu).symm

/-- The literal one-sided small-m' limit advertised in equation (10). -/
theorem atomic_normalized_deficit_small_m (n : ℕ) (ell : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun m : ℝ => (1 - (atomicResponse n m ell u).re) / m) (𝓝[>] 0)
      (𝓝 (frontierMoment n ell u)) := by
  apply atomic_normalized_deficit_tendsto n hu
  · exact (tendsto_id : Tendsto (fun m : ℝ => m) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  · exact self_mem_nhdsWithin

/-- Exact source entropy/mobility ratio of the cell's stated drift. -/
theorem atomic_normalized_energy {m ell u : ℝ} (hm : m ≠ 0) (hell : ell ≠ 0) :
    (drift m ell u) ^ 2 / m ^ 2 = 4 * u ^ 2 / ell ^ 2 ∧
      (drift m ell u) ^ 2 / m ^ 2 = frontierEnergy ell u := by
  have he : (drift m ell u) ^ 2 / m ^ 2 = 4 * u ^ 2 / ell ^ 2 := by
    dsimp [drift]
    field_simp [hm, hell]
    ring
  exact ⟨he, by simpa only [frontierEnergy] using he⟩

/-- The zero-drift resonance is regular: the atom value is exactly one. -/
theorem atomicResponse_zero_resonance (n : ℕ) {m ell : ℝ} (hm : 0 < m) (hell : 0 < ell)
    (hphase : phase n ell = 1) : atomicResponse n m ell 0 = 1 := by
  have h := (atomic_jump_iff_response n (u := 0) hm hell (by norm_num) (1 : ℂ)).mp ?_
  · exact h.symm
  · rw [rightMomentum_zero, leftMomentum_zero, hphase]
    simp

end C201.AppendixB.Cell
