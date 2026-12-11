/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NearFullInteriorMeshFamily
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPhysicalPeriodTiling
public import LeanPool.FermiWindowDepletion.C181Broader.ForwardSincSpectrum
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! # Eq14 Actual Near Full Forward Grid -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise

namespace C181Broader

private theorem eq14_mesh_center_in_closed {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (j : Fin d → ℤ) :
    eq14PhysicalPeriodTranslate h j ∈ eq14ClosedPhysicalMeshCell h j := by
  intro i _
  change (j i : ℝ) * h-h / 2 ≤ h * (j i : ℝ) ∧ h * (j i : ℝ) ≤ (j i : ℝ) * h + h / 2
  constructor <;> linarith only [hh, mul_comm h (j i : ℝ)]

private theorem eq14_mesh_center_eq_actual_forward_mode {d : ℕ} (h : ℝ) (j : Fin d → ℤ) :
    eq14PhysicalPeriodTranslate h j = forwardCycleMode h j := by
  ext i
  change h * (j i : ℝ) = (j i : ℝ) * h
  exact mul_comm _ _

/-- Genuine near-full lower count in the actual native physical-frequency
grid, for every sufficiently fine positive real mesh. A finite subset of
the modes is enough for the original min–max argument; no guessed count
asymptotic, reindexed domain, or orthogonality assumption is used. -/
theorem eq14_actual_forward_grid_near_full_lower {d : ℕ} (E : Set (PhysicalSpace d))
    (hE : IsCompact E) (hc : Convex ℝ E) {b : ℝ≥0∞} (hb : b < volume E) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ ⦃h : ℝ⦄, 0 < h → h < h₀ →
      ∃ K : Finset (Fin d → ℤ), (∀ j ∈ K, forwardCycleMode h j ∈ interior E) ∧
        b < (K.card : ℝ≥0∞) * ENNReal.ofReal (h^d) := by
  classical
  have hVol : volume (interior E) = volume E :=
    measure_interior_of_null_frontier (hc.addHaar_frontier volume)
  obtain ⟨B, hBE, hB, hBvol⟩ := isOpen_interior.measurableSet.exists_lt_isCompact_of_ne_top
    (by rw [hVol]; exact hE.measure_lt_top.ne) (hVol.symm ▸ hb)
  obtain ⟨r, hr, hR⟩ := hB.exists_thickening_subset_open isOpen_interior hBE
  let D := Real.sqrt (d : ℝ)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hden : 0 < D + 1 := by linarith only [hD]
  let h₀ := r / (D + 1)
  refine ⟨h₀, div_pos hr hden, ?_⟩
  intro h hh hFine
  have hc' : D * h < r := by
    have h' := (lt_div_iff₀ hden).mp hFine
    nlinarith only [h', hh]
  let T : Set (Fin d → ℤ) := {j | forwardCycleMode h j ∈ interior E}
  let V (J : Finset T) := ⋃ k ∈ J, frequencyCell h k.val
  have hMono : Monotone V := by
    intro J K hJK x hx
    rcases mem_iUnion.1 hx with ⟨j, hj⟩
    rcases mem_iUnion.1 hj with ⟨hj, hx'⟩
    exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hJK hj, hx'⟩⟩
  have hCover : B ⊆ ⋃ J, V J := by
    intro x hx
    obtain ⟨hCell, hClosed⟩ := eq14_native_centered_mesh_closed_subset_ball hh x hc'
    let j := eq14PhysicalMeshFloor h x
    have hGood : forwardCycleMode h j ∈ interior E := by
      rw [← eq14_mesh_center_eq_actual_forward_mode]
      exact hR (Metric.ball_subset_thickening hx r
        (hClosed (eq14_mesh_center_in_closed hh.le j)))
    let j' : T := ⟨j, hGood⟩
    exact mem_iUnion.2 ⟨{j'}, mem_iUnion.2 ⟨j', mem_iUnion.2 ⟨Finset.mem_singleton_self _, hCell⟩⟩⟩
  have hV : b < volume (⋃ J, V J) := hBvol.trans_le (measure_mono hCover)
  rw [hMono.measure_iUnion] at hV
  obtain ⟨J, hJ⟩ := lt_iSup_iff.1 hV
  let K := J.map (Function.Embedding.subtype fun j => j ∈ T)
  have hCard : K.card = J.card := by simp [K]
  have hP : (↑J : Set T).PairwiseDisjoint (fun k => frequencyCell h k.val) := by
    intro i _ j _ hij
    exact disjoint_frequencyCell hh (fun he => hij (Subtype.ext he))
  have hVolK : volume (V J) = (K.card : ℝ≥0∞) * ENNReal.ofReal (h^d) := by
    change volume (⋃ k ∈ J, frequencyCell h k.val) = _
    rw [measure_biUnion_finset hP (fun k _ => frequencyCell_measurable h k.val)]
    simp only [frequencyCell_volume hh, Finset.sum_const, nsmul_eq_mul, hCard]
  refine ⟨K, ?_ , hJ.trans_eq hVolK⟩
  intro j hj
  obtain ⟨j', _, rfl⟩ := Finset.mem_map.1 hj
  exact j'.property

end C181Broader
