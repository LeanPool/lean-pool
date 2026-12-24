/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleGridIsometry
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Native time integral of the bracket density -/
@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory

namespace C201.AppendixB.Path

variable {Ω ι : Type*}

/-- Native entrywise time integral on the same sample. -/
def nativeMartingaleCompensator (a : ℝ≥0 → Ω → ι → ι → ℝ) (i j : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ), a u.toNNReal ω i j

/-- Each entrywise increment is bounded by the actual cell length. -/
theorem native_martingale_compensator_cell_norm {a : ℝ≥0 → Ω → ι → ι → ℝ} {K : ℝ}
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (i j : ι) (s t : ℝ≥0) (ω : Ω) :
    ‖∫ u in (s : ℝ)..(t : ℝ), a u.toNNReal ω i j‖ ≤ K * |(t : ℝ) - (s : ℝ)| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => cap u.toNNReal ω i j)

variable [mΩ : MeasurableSpace Ω]

theorem native_martingale_density_section_measurable {a : ℝ≥0 → Ω → ι → ι → ℝ}
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (i j : ι) (ω : Ω) :
    Measurable (fun u : ℝ => a u.toNNReal ω i j) :=
  (am i j).comp (continuous_real_toNNReal.measurable.prodMk measurable_const)

theorem native_intervalIntegrable_of_measurable_bound {f : ℝ → ℝ} (fm : Measurable f) (C : ℝ)
    (fb : ∀ u, ‖f u‖ ≤ C) (s t : ℝ) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  let : IsFiniteMeasure (volume.restrict (uIoc s t)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  exact (integrable_const C).mono' fm.aestronglyMeasurable (Eventually.of_forall fb)

/-- Adjacent intervals split the literal compensator. -/
theorem native_martingale_compensator_sub {a : ℝ≥0 → Ω → ι → ι → ℝ}
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ)
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (i j : ι) (s t : ℝ≥0) (ω : Ω) :
    nativeMartingaleCompensator a i j t ω - nativeMartingaleCompensator a i j s ω =
      ∫ u in (s : ℝ)..(t : ℝ), a u.toNNReal ω i j := by
  have int (l r : ℝ) : IntervalIntegrable (fun u => a u.toNNReal ω i j) volume l r :=
    native_intervalIntegrable_of_measurable_bound
      (native_martingale_density_section_measurable am i j ω) K
      (fun u => cap u.toNNReal ω i j) l r
  unfold nativeMartingaleCompensator
  rw [←
    intervalIntegral.integral_add_adjacent_intervals (int 0 (s : ℝ)) (int (s : ℝ) (t : ℝ)),
    add_sub_cancel_left]

/-- The parameterized integral is measurable in the original sample. -/
theorem native_martingale_compensator_measurable {a : ℝ≥0 → Ω → ι → ι → ℝ}
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (i j : ι) (t : ℝ≥0) :
    Measurable (nativeMartingaleCompensator a i j t) := by
  let f (x : ℝ × Ω) := a x.1.toNNReal x.2 i j
  have fm : Measurable f :=
    (am i j).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  unfold nativeMartingaleCompensator
  simp only [intervalIntegral.integral_of_le t.coe_nonneg]
  exact
    (fm.stronglyMeasurable.integral_prod_left' (μ :=
        volume.restrict (Ioc 0 (t : ℝ)))).measurable

/-- Compensator integrability follows from joint measurability and the
bounded actual density. -/
theorem native_martingale_compensator_integrable {P : Measure Ω} [IsFiniteMeasure P]
    {a : ℝ≥0 → Ω → ι → ι → ℝ} (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j))
    (K : ℝ) (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (i j : ι) (t : ℝ≥0) :
    Integrable (nativeMartingaleCompensator a i j t) P := by
  refine
    (integrable_const (K * (t : ℝ))).mono'
      (native_martingale_compensator_measurable am i j t).aestronglyMeasurable ?_
  exact
    Eventually.of_forall fun ω => by
      simpa only [nativeMartingaleCompensator, NNReal.coe_zero, sub_zero,
        abs_of_nonneg t.coe_nonneg] using
        native_martingale_compensator_cell_norm cap i j 0 t ω

/-- The native density version of the exact finite-grid isometry. -/
theorem native_martingale_density_grid_isometry [Fintype ι] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {M : ι → ℝ≥0 → Ω → ℝ}
    {a : ℝ≥0 → Ω → ι → ι → ℝ} (hM : ∀ i, Martingale (M i) F P)
    (hQ :
      ∀ i j,
        Martingale (fun t ω => M i t ω * M j t ω - nativeMartingaleCompensator a i j t ω) F P)
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ)
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (t : ℕ → ℝ≥0) (tm : Monotone t) (H : ℕ → ι → Ω → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (Hm : ∀ k i, StronglyMeasurable[F (t k)] (H k i))
    (HC : ∀ k i ω, ‖H k i ω‖ ≤ C) (n : ℕ) :
    let d k i := M i (t (k + 1)) - M i (t k)
    MemLp (nativeAdaptedCurrent H d n) 2 P ∧
      (∫ ω, (nativeAdaptedCurrent H d n ω) ^ 2 ∂P) =
        ∑ k ∈ range n,
          ∫ ω,
            ∑ i,
              ∑ j,
                H k i ω * H k j ω *
                  (∫ u in (t k : ℝ)..(t (k + 1) : ℝ), a u.toNNReal ω i j) ∂P := by
  have hB := native_martingale_compensator_integrable (P := P) am K cap
  simpa only [native_martingale_compensator_sub am K cap] using
    native_martingale_grid_isometry hM hQ hB t tm H C hC Hm HC n

end C201.AppendixB.Path
