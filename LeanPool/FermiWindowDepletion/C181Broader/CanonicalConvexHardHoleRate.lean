/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ArbitraryConvexFermiHole
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalCompactCount
import all LeanPool.FermiWindowDepletion.C181Broader.TrueAngularTranslation
import all LeanPool.FermiWindowDepletion.C181Broader.ArbitraryConvexFermiHole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Canonical Convex Hard Hole Rate -/

public section
noncomputable section
open MeasureTheory Set Filter C182Fredholm
open scoped ENNReal Pointwise Topology
namespace C181Broader

/-- The fixed positive hard series and the ORIGINAL aperture action for
compact sets, before introducing any gas, random law, or limit. -/
theorem actual_compact_hard_series {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R : ℝ} (hR : 1 ≤ R) :
    0 < eq10AngularSeries F (R • A) 0 ∧ IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0
      (-Real.log (eq10AngularSeries F (R • A) 0)) := by
  classical
  obtain ⟨MA, hMA⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  obtain ⟨MF, hMF⟩ := hF.isBounded.subset_closedBall (0 : PhysicalSpace d)
  have pi₂ : 0 < 2 * Real.pi := by positivity
  let Amax := max 1 MA
  let M := max 1 (MF / (2 * Real.pi))
  have Apos : 0 < Amax := zero_lt_one.trans_le (le_max_left _ _)
  have Abound (x : PhysicalSpace d) (hx : x ∈ A) : ‖x‖ ≤ Amax := by
    have h : ‖x‖ ≤ MA := by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMA hx
    exact h.trans (le_max_right _ _)
  have Fbound (p : PhysicalSpace d) (hp : p ∈ eq10CycleBand F) : ‖p‖ ≤ M := by
    have h : ‖(2 * Real.pi) • p‖ ≤ MF := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMF hp
    rw [norm_smul, Real.norm_of_nonneg pi₂.le] at h
    exact ((le_div_iff₀ pi₂).2 (by linarith only [h])).trans (le_max_right _ _)
  have fF : volume (eq10CycleBand F) ≠ ⊤ := by
    have he : eq10CycleBand F = ((2 * Real.pi)⁻¹ : ℝ) • F := by
      ext p
      change (2 * Real.pi) • p ∈ F ↔ p ∈ ((2 * Real.pi)⁻¹ : ℝ) • F
      rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero pi₂.ne'), inv_inv]
    rw [he]
    exact (hF.smul ((2 * Real.pi)⁻¹ : ℝ)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := isFiniteMeasure_restrict.mpr fF
  let : IsFiniteMeasure (volume.restrict (R • A)) := isFiniteMeasure_restrict.mpr (hA.smul
    R).measure_lt_top.ne
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have pos := ((eq10Angular_series_saturation hd (le_max_left 1 _) Apos.le hR hF.measurableSet
    (hA.smul R).measurableSet Fbound Abound).1 0 hz).1
  have ac := UnitaryWindow.true_action hd (le_max_left 1 _) Apos.le hR hF.measurableSet
    (hA.smul R).measurableSet Fbound Abound 0 hz
  exact ⟨pos, to_original_action _ 0 _ ((eq10Original_action_iff _ _ _ _).2 ac)⟩

/-- Convergence of the normalized hard-hole logarithm to the canonical rate. -/
@[expose] def IsCanonicalHardHoleRate {d : ℕ} (A F : Set (PhysicalSpace d)) (J : ℝ) : Prop :=
  Tendsto (fun R : ℝ => -Real.log (eq10AngularSeries F (R • A) 0) / R^(d + 1)) atTop (𝓝 J)

/-- True G*G aperture action and the explicit angular Fredholm sum assign the
same canonical physical rate, without assuming non-vacuity of a stochastic
model or selecting a probability measure to define J. -/
theorem plane_action_rate_canonical {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) {a : ℝ → ℝ} {J : ℝ}
    (act : ∀ R ≥ (1 : ℝ), IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 (a R))
    (lim : Tendsto (fun R : ℝ => a R / R^(d + 1)) atTop (𝓝 J)) :
    IsCanonicalHardHoleRate A F J := by
  classical
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  obtain ⟨I, e, _⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace
    d)).restrict (R • A)))
  exact congrArg (fun u : ℝ => u / R^(d + 1)) (tendsto_nhds_unique (act R hR e)
    ((actual_compact_hard_series hd A F hA hF hR).2 e))

theorem canonical_rate_translate {d : ℕ} (a b : PhysicalSpace d) (A F : Set (PhysicalSpace d)) (J
  : ℝ) :
    IsCanonicalHardHoleRate (physicalTranslate a A) (physicalTranslate b F) J ↔
      IsCanonicalHardHoleRate A F J := by
  have eq (R : ℝ) : eq10AngularSeries (physicalTranslate b F) (R • physicalTranslate a A) 0 =
      eq10AngularSeries F (R • A) 0 := by
    rw [translate_smul]
    unfold eq10AngularSeries
    exact tsum_congr fun n => congrArg ((0-1 : ℝ)^n * ·) (true_angular_coefficient_translate (R •
      a) b (R • A) F n)
  unfold IsCanonicalHardHoleRate
  simp_rw [eq]

theorem canonical_rate_count_law {d : ℕ} (hd : 0 < d) (A F : Set (PhysicalSpace d)) (hA :
  IsCompact A)
    (hF : IsCompact F) {J : ℝ} (rate : IsCanonicalHardHoleRate A F J) (ρ : ℝ → Measure ℕ)
    (law : ∀ R : ℝ, 1 ≤ R → ∀ n : ℕ, Integrable (fun k : ℕ => (k.choose n : ℝ)) (ρ R) ∧
      (∫ k : ℕ, (k.choose n : ℝ) ∂(ρ R)) = coefficient (volume.restrict (R • A))
        (eq10AngularCountKernel F) n) :
    Tendsto (fun R : ℝ => -Real.log ((ρ R).real {0}) / R^(d + 1)) atTop (𝓝 J) := by
  classical
  change Tendsto _ atTop (𝓝 J) at rate
  apply rate.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  obtain ⟨I, e, _⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace
    d)).restrict (R • A)))
  exact congrArg (fun u : ℝ => u / R^(d + 1)) (tendsto_nhds_unique
    ((actual_compact_hard_series hd A F hA hF hR).2 e)
    ((eq10Original_compact_count hd A F hA hF hR (ρ R) (law R hR)).2.2 e))

end C181Broader
