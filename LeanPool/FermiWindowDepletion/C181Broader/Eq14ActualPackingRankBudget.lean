/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPackingAperture
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPackingFrequency
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eq14 Actual Packing Rank Budget -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

private theorem eq14_near_full_packing_fractions {d : ℕ} {x V W : ℝ}
    (hx : 0 < x) (hV : 0 ≤ V) (hW : 0 ≤ W) (h : x < V * W) :
    ∃ (a b q : ℝ), 0 < a ∧ a < V ∧ 0 < b ∧ b < W ∧ 1 / 2 < q ∧ q < 1 ∧ x < a * b * q^d := by
  have hVW : 0 < V * W := hx.trans h
  have hVp : 0 < V := pos_of_mul_pos_left hVW hW
  have hWp : 0 < W := pos_of_mul_pos_right hVW hV
  have hC : ContinuousAt (fun q : ℝ => (q * V) * (q * W) * q^d) 1 :=
    (((continuous_id.mul continuous_const).mul (continuous_id.mul continuous_const)).mul
      (continuous_id.pow d)).continuousAt
  have ht : Tendsto (fun q : ℝ => (q * V) * (q * W) * q^d) (𝓝 1) (𝓝 (V * W)) := by
    simpa only [one_mul, one_pow, mul_one] using hC.tendsto
  have hRel : ∀ᶠ q : ℝ in 𝓝[Iio (1 : ℝ)] 1, x < (q * V) * (q * W) * q^d :=
    (ht.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds h)
  have hHalf : ∀ᶠ q : ℝ in 𝓝[Iio (1 : ℝ)] 1, 1 / 2 < q :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  have hOne : ∀ᶠ q : ℝ in 𝓝[Iio (1 : ℝ)] 1, q < 1 := eventually_mem_nhdsWithin
  obtain ⟨q, hq₀, hq₁, hq⟩ := (hHalf.and (hOne.and hRel)).exists
  have hp : 0 < q := (by norm_num : (0 : ℝ) < 1 / 2).trans hq₀
  have lessV : q * V < V := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hq₁ hVp
  have lessW : q * W < W := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hq₁ hWp
  exact ⟨q * V, q * W, q, mul_pos hp hVp, lessV, mul_pos hp hWp, lessW, hq₀, hq₁, hq⟩

/-- Rank pressure from the true diametrically unchanged spatial mesh and
actual angular cycle grid; the only geometric loss factor is qi^d,
which can approach one. Works at all sufficiently large real R. -/
theorem eq14_actual_packing_rank_budget {d : ℕ} (A F : Set (PhysicalSpace d))
    (hA : IsCompact A) (hF : IsCompact F) (ca : Convex ℝ A) (cf : Convex ℝ F)
    (iF : (interior F).Nonempty) {x : ℝ} (hx : 0 < x)
    (hxν : x < volume.real A * volume.real (eq10CycleBand F)) :
    ∃ (h qi qm qo b₀ p : ℝ) (E : Set (PhysicalSpace d)) (J : Finset (Fin d → ℤ)),
      0 < h ∧ 1 / 2 < qi ∧ qi < qm ∧ qm < qo ∧ qo < 1 ∧ 0 < b₀ ∧ 2 * Real.pi * b₀ ≤ p ∧
      (∀ u ∈ E, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ p) → u + v ∈ F) ∧
      (∀ R : ℝ, 0 < R →
        (∀ i : J, eq14ConcentricPhysicalSubcube (R * h) i.val qo ⊆ R • A) ∧
        (∀ i j : J, i ≠ j → Disjoint (eq14ConcentricPhysicalSubcube (R * h) i.val qo)
          (eq14ConcentricPhysicalSubcube (R * h) j.val qo))) ∧
      ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∃ K : Finset (Fin d → ℤ),
        (∀ i ∈ K, (2 * Real.pi) • forwardCycleMode (qi * (R * h))⁻¹ i ∈ E) ∧
        x < ((J.card * K.card : ℕ) : ℝ) / R^d := by
  obtain ⟨a, b, q, ha, haV, hb, hbV, hq₀, hq₁, hxq⟩ := eq14_near_full_packing_fractions (d:=d)
    hx (measureReal_nonneg (μ:=volume)) (measureReal_nonneg (μ:=volume)) hxν
  obtain ⟨h, hh, J, hJ, hD⟩ := eq14_actual_packing_aperture A hA ca ha.le haV
  obtain ⟨E, p, b₀, ρ, hb₀, hρ, hp, hPad, hModes⟩ := eq14_actual_packing_frequency F hF cf iF
    hb.le hbV
  let qm := (q + 1) / 2
  let qo := (qm + 1) / 2
  have hqm : q < qm := by dsimp [qm]; linarith
  have hqm₁ : qm < 1 := by dsimp [qm]; linarith
  have hqo : qm < qo := by dsimp [qo]; linarith
  have hqo₁ : qo < 1 := by dsimp [qo]; linarith
  have hqp : 0 < q := (by norm_num : (0 : ℝ) < 1 / 2).trans hq₀
  refine ⟨h, q, qm, qo, b₀, p, E, J, hh, hq₀, hqm, hqo, hqo₁, hb₀, hp, hPad,
    fun _ hR => hD hR hqo₁, ?_⟩
  have hL : Tendsto (fun R : ℝ => q * (R * h)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hqp).2 ((tendsto_mul_const_atTop_of_pos hh).2 tendsto_id)
  have hGrid : ∀ᶠ R : ℝ in atTop, (q * (R * h))⁻¹ < ρ :=
    (tendsto_inv_atTop_zero.comp hL).eventually (Iio_mem_nhds hρ)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hGrid] with R hR hFine
  have hRp := zero_lt_one.trans_le hR
  have hL₀ := mul_pos hqp (mul_pos hRp hh)
  obtain ⟨K, hK, hC⟩ := hModes (inv_pos.mpr hL₀) hFine
  refine ⟨hR, K, hK, (lt_div_iff₀ (pow_pos hRp _)).2 ?_⟩
  rw [inv_pow, ← div_eq_mul_inv] at hC
  have hK' : b * (q * (R * h))^d < (K.card : ℝ) := (lt_div_iff₀ (pow_pos hL₀ _)).1 hC
  push_cast
  calc
    _ < (a * b * q^d) * R^d := mul_lt_mul_of_pos_right hxq (pow_pos hRp _)
    _ = a * (b * q^d * R^d) := by ring
    _ < ((J.card : ℝ) * h^d) * (b * q^d * R^d) :=
      mul_lt_mul_of_pos_right hJ (by positivity)
    _ = (J.card : ℝ) * (b * (q * (R * h))^d) := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK'.le (Nat.cast_nonneg J.card)

end C181Broader
