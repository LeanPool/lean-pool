/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-! Internal covers of a finite observation set and separation at a finite dyadic level. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open Set
open scoped NNReal

/-- An ambient cover at half the radius gives an internal cover by keeping one
observation from each occupied ball. -/
theorem exists_fieldInternalNet {K : Type*} [MetricSpace K] (s : Finset K)
    (C₀ Q r : ℝ) (hr : 0 < r) (hrD : r ≤ Metric.diam (univ : Set K))
    (hcover : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ Metric.diam (univ : Set K) →
      ∃ v : Finset K, (v.card : ℝ) ≤ C₀ * (t : ℝ) ^ (-Q) ∧
        ∀ x : K, ∃ y ∈ v, dist x y ≤ t) :
    ∃ v : Finset s, (v.card : ℝ) ≤ C₀ * (r / 2) ^ (-Q) ∧
      ∀ x : s, ∃ y ∈ v, dist x y ≤ r := by
  classical
  let t : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  have ht : 0 < t := half_pos hr
  have htD : (t : ℝ) ≤ Metric.diam (univ : Set K) :=
    (half_le_self hr.le).trans hrD
  obtain ⟨w, hwcard, hw⟩ := hcover t ht htD
  let occupied := w.filter (fun z => ∃ x : s, dist (x : K) z ≤ t)
  have pick : ∀ z : occupied, ∃ x : s, dist (x : K) (z : K) ≤ t :=
    fun z => (Finset.mem_filter.mp z.property).2
  choose representative hrep using pick
  refine ⟨occupied.attach.image representative, ?_, ?_⟩
  · have hcard : (occupied.attach.image representative).card ≤ w.card :=
      Finset.card_image_le.trans (Finset.card_attach.trans_le
        (Finset.card_le_card (Finset.filter_subset _ _)))
    exact (Nat.cast_le.mpr hcard).trans hwcard
  · intro x
    obtain ⟨z, hz, hxz⟩ := hw (x : K)
    let center : occupied := ⟨z, Finset.mem_filter.mpr ⟨hz, x, hxz⟩⟩
    refine ⟨representative center, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
    change dist (x : K) (representative center : K) ≤ r
    calc
      _ ≤ dist (x : K) z + dist z (representative center : K) := dist_triangle _ _ _
      _ ≤ (t : ℝ) + t := add_le_add hxz (by
        rw [dist_comm]
        exact hrep center)
      _ = r := add_halves r

private theorem exists_field_separation {K : Type*} [MetricSpace K] (s : Finset K)
    (hs : ∃ x y : s, x ≠ y) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y : s, x ≠ y → d ≤ dist x y := by
  classical
  obtain ⟨x, y, hxy⟩ := hs
  let distinct := (s ×ˢ s).filter (fun e => e.1 ≠ e.2)
  let distances := distinct.image (fun e => dist e.1 e.2)
  have mem_distances (u v : s) (huv : u ≠ v) : dist (u : K) (v : K) ∈ distances := by
    have hp : ((u : K), (v : K)) ∈ distinct :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨u.property, v.property⟩,
        fun h => huv (Subtype.ext h)⟩
    exact Finset.mem_image_of_mem _ hp
  have hne : distances.Nonempty := ⟨_, mem_distances x y hxy⟩
  refine ⟨distances.min' hne, ?_, ?_⟩
  · obtain ⟨e, he, hed⟩ := Finset.mem_image.mp (Finset.min'_mem distances hne)
    rw [← hed]
    exact dist_pos.mpr (Finset.mem_filter.mp he).2
  · intro u v huv
    exact Finset.min'_le distances _ (mem_distances u v huv)

/-- At a sufficiently fine dyadic scale every observation is separated from all
other observations by more than the covering radius. -/
theorem exists_fieldDyadicTerminal {K : Type*} [MetricSpace K] (s : Finset K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ x y : s, dist x y ≤ δ * (1 / 2 : ℝ) ^ N → x = y := by
  classical
  by_cases hs : ∀ x y : s, x = y
  · exact ⟨0, fun x y _ => hs x y⟩
  push Not at hs
  obtain ⟨d, hd, hsep⟩ := exists_field_separation s hs
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsmall := (tendsto_order.mp hpow).2 (d / δ) (div_pos hd hδ)
  obtain ⟨N, hN⟩ := hsmall.exists
  have hN' : δ * (1 / 2 : ℝ) ^ N < d := by
    rw [mul_comm]
    exact (lt_div_iff₀ hδ).mp hN
  refine ⟨N, fun u v huv => ?_⟩
  by_contra hne
  exact (hN'.trans_le (hsep u v hne)).not_ge huv

end KPZDirectedLandscape.FieldProbability
