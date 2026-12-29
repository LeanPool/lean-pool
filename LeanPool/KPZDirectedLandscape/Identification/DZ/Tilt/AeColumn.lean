/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Dov
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldColumn

import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Shape
import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab
import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Profiles
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Superlinear decay of the columns of a pre-landscape

DZ (arXiv:2412.13032) §3.4 use "the tail bounds in Proposition 2.5/Corollary 3.6 on `M, L`":
almost surely, for fixed `y`, the column `x ↦ K(x, 0; y, 1)` satisfies
`K(x, 0; y, 1) + A |x| → -∞` for every `A`, so it is bounded above (`ColumnDecay`).
For the directed landscape this is the shape theorem (DZ Proposition 2.5 = DOV Corollary 10.7,
`landscape_shape_theorem`); for a pre-landscape it follows because its columns have the
directed landscape's laws (`map_fieldColumn_eq_dov`).
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ.Tilt

open KPZDirectedLandscape KPZIdentification.Transport KPZIdentification.Existence
  PathLaws.DL PathLaws.DL.Draft

/-- The column decays faster than any linear function: `g z + A |z|` is bounded above for every
`A ∈ ℕ`. -/
@[expose] def ColumnDecay (g : C(ℝ, ℝ)) : Prop :=
  ∀ A : ℕ, BddAbove (range fun z => g z + A * |z|)

theorem ColumnDecay.bddAbove {g : C(ℝ, ℝ)} (hg : ColumnDecay g) (A : ℝ) :
    BddAbove (range fun z => g z + A * |z|) := by
  obtain ⟨n, hn⟩ := exists_nat_ge A
  obtain ⟨M, hM⟩ := hg n
  refine ⟨M, ?_⟩
  rintro _ ⟨z, rfl⟩
  have := hM ⟨z, rfl⟩
  have : A * |z| ≤ n * |z| := mul_le_mul_of_nonneg_right hn (abs_nonneg z)
  simp only at *
  linarith

private theorem bddAbove_iff_rat (g : C(ℝ, ℝ)) (A : ℝ) :
    BddAbove (range fun z => g z + A * |z|) ↔
      ∃ M : ℕ, ∀ q : ℚ, g q + A * |(q : ℝ)| ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_ge M
    exact ⟨n, fun q => (hM ⟨q, rfl⟩).trans hn⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hcl : IsClosed {w : ℝ | g w + A * |w| ≤ M} :=
      isClosed_le (g.continuous.add (continuous_const.mul continuous_abs)) continuous_const
    exact hcl.closure_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hM q) (Rat.denseRange_cast z)

theorem measurableSet_columnDecay : MeasurableSet {g : C(ℝ, ℝ) | ColumnDecay g} := by
  have : {g : C(ℝ, ℝ) | ColumnDecay g} =
      ⋂ A : ℕ, ⋃ M : ℕ, ⋂ q : ℚ, {g | g q + A * |(q : ℝ)| ≤ M} := by
    ext g
    simp only [ColumnDecay, bddAbove_iff_rat, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [this]
  exact MeasurableSet.iInter fun A => MeasurableSet.iUnion fun M => MeasurableSet.iInter fun q =>
    measurableSet_le ((continuous_eval_const _).measurable.add_const _) measurable_const

private theorem polylog_le (r : ℝ) (hr : 0 ≤ r) :
    Real.log (2 * (2 + r)) ^ ((4 : ℝ) / 3) * Real.log (2 + r) ^ ((2 : ℝ) / 3) ≤ 8 * (2 + r) := by
  set w := 2 * (2 + r)
  have hw : 4 ≤ w := by simp only [w]; linarith
  have hL : 0 < Real.log w := Real.log_pos (by linarith)
  have hL' : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have hLL' : Real.log (2 + r) ≤ Real.log w := by
    apply Real.log_le_log (by linarith)
    dsimp [w]
    linarith
  have h1 : Real.log (2 + r) ^ ((2 : ℝ) / 3) ≤ Real.log w ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hL' hLL' (by norm_num)
  have h2 : Real.log w ^ ((4 : ℝ) / 3) * Real.log w ^ ((2 : ℝ) / 3) = Real.log w ^ 2 := by
    rw [← Real.rpow_add hL, show (4 : ℝ) / 3 + 2 / 3 = 2 by norm_num, Real.rpow_two]
  have hsq : Real.log w ≤ 2 * Real.sqrt w := by
    have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by linarith)
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at this
    linarith
  have h3 : Real.log w ^ 2 ≤ 4 * w :=
    calc Real.log w ^ 2 ≤ (2 * Real.sqrt w) ^ 2 := pow_le_pow_left₀ hL.le hsq 2
      _ = 4 * w := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  calc Real.log w ^ ((4 : ℝ) / 3) * Real.log (2 + r) ^ ((2 : ℝ) / 3)
      ≤ Real.log w ^ ((4 : ℝ) / 3) * Real.log w ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL.le _)
    _ = Real.log w ^ 2 := h2
    _ ≤ 4 * w := h3
    _ = 8 * (2 + r) := by simp only [w]; ring

/-- The shape bound at time `(0, 1)` makes every column decay faster than linearly. -/
private theorem columnDecay_of_shape {g : C(DirectedLandscapeDomain, ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ p : DirectedLandscapeDomain,
      |g p + (p.val 0 - p.val 1) ^ 2 / (p.val 3 - p.val 2)| ≤
        R * (p.val 3 - p.val 2) ^ ((1 : ℝ) / 3) *
          (Real.log (2 * (2 + Real.sqrt (∑ j, (p.val j) ^ 2)) / (p.val 3 - p.val 2))) ^
              ((4 : ℝ) / 3) *
          (Real.log (2 + Real.sqrt (∑ j, (p.val j) ^ 2))) ^ ((2 : ℝ) / 3)) (y : ℝ) :
    ColumnDecay (fieldColumn 0 1 zero_lt_one y (dovToField g)) := by
  intro A
  set B : ℝ := 8 * R + A
  have hB : 0 ≤ B := by positivity
  refine ⟨B ^ 2 / 4 + B * |y| + 8 * R * (3 + |y|), ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p, p = continuumMetricPoint z y 0 1 zero_lt_one := ⟨_, rfl⟩
  have hp0 : p.val 0 = z := by rw [hpdef]; rfl
  have hp1 : p.val 1 = y := by rw [hpdef]; rfl
  have hp2 : p.val 2 = 0 := by rw [hpdef]; rfl
  have hp3 : p.val 3 = 1 := by rw [hpdef]; rfl
  have hsum : (∑ j, (p.val j) ^ 2) = z ^ 2 + y ^ 2 + 1 := by
    rw [Fin.sum_univ_four, hp0, hp1, hp2, hp3]; ring
  have hval : fieldColumn 0 1 zero_lt_one y (dovToField g) z = g p := by rw [hpdef]; rfl
  have hp := hg p
  rw [hsum, hp0, hp1, hp2, hp3] at hp
  simp only [sub_zero, div_one, Real.one_rpow, mul_one] at hp
  have hr : Real.sqrt (z ^ 2 + y ^ 2 + 1) ≤ |z| + |y| + 1 := by
    rw [show z ^ 2 + y ^ 2 + 1 = |z| ^ 2 + |y| ^ 2 + 1 by rw [sq_abs, sq_abs]]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg z, abs_nonneg y]
  set r := Real.sqrt (z ^ 2 + y ^ 2 + 1)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hpoly := polylog_le r hr0
  have hprod : R * Real.log (2 * (2 + r)) ^ ((4 : ℝ) / 3) * Real.log (2 + r) ^ ((2 : ℝ) / 3) ≤
      R * (8 * (2 + r)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpoly hR
  have hup := (abs_le.mp hp).2
  change fieldColumn 0 1 zero_lt_one y (dovToField g) z + A * |z| ≤ _
  rw [hval]
  have hzy : |z| ≤ |z - y| + |y| := by
    have := abs_add_le (z - y) y; rwa [sub_add_cancel] at this
  have hsq : (z - y) ^ 2 = |z - y| ^ 2 := (sq_abs _).symm
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  nlinarith [sq_nonneg (|z - y| - B / 2), mul_le_mul_of_nonneg_left hzy hB,
    mul_le_mul_of_nonneg_left hr hR, abs_nonneg z]

/-- **The shape theorem on columns** for the transported DOV landscape. -/
theorem ae_dov_columnDecay {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (y : ℝ) :
    ∀ᵐ K ∂(dovFieldLaw P : Measure Field), ColumnDecay (fieldColumn 0 1 zero_lt_one y K) := by
  obtain ⟨-, -, -, -, R, -, hR0, -, hshape⟩ := LandscapeFacts.landscape_shape_theorem hP
  rw [dovFieldLaw, ProbabilityMeasure.toMeasure_map,
    ae_map_iff (p := fun K => ColumnDecay (fieldColumn 0 1 zero_lt_one y K))
      dovToField.continuous.measurable.aemeasurable
      ((measurable_fieldColumn 0 1 zero_lt_one y) measurableSet_columnDecay)]
  filter_upwards [hshape] with g hg
  exact columnDecay_of_shape (hR0 g) hg y

/-- **DZ Corollary 3.6 on columns**: the columns of a pre-landscape decay superlinearly. -/
theorem ae_columnDecay {μ : FieldLaw} (hμ : IsDLLaw μ)
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) (y : ℝ) :
    ∀ᵐ K ∂(μ : Measure Field), ColumnDecay (fieldColumn 0 1 zero_lt_one y K) := by
  have hcol := measurable_fieldColumn 0 1 zero_lt_one y
  have h := ae_dov_columnDecay hP y
  rw [← ae_map_iff hcol.aemeasurable measurableSet_columnDecay] at h ⊢
  rwa [DZ.map_fieldColumn_eq_dov hμ hP hM zero_lt_one y]

end KPZIdentification.DZ.Tilt

end
