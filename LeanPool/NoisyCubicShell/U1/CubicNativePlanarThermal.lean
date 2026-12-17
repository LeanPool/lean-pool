/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeHitCensus
public import LeanPool.NoisyCubicShell.U1.ThermalRootedActivity
public import LeanPool.NoisyCubicShell.U1.ThermalContestMixture

/-! # Cubic Native Planar Thermal -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Sum of localized fills in physical spin coordinates; overlapping corrections
are combined in the original binary field, not counted as independent faults. -/
def torusGasFill (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (G : Finset (TorusSmallSpec N ell)) : TorusSpin N :=
  ∑ U ∈ G, torusSmallFill N ell hEll U

/-- The summed physical fill is an exact syndrome section on admissible
collections. Its binary sum also seats overlapping physical corrections. -/
theorem torusGasFill_syndrome (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (G : TorusSmallGas N ell) :
    torusSyndrome N (torusGasFill N ell hEll G.val) =
      (torusSmallGasToGoodSyndrome N ell G).val.val :=
  by
  have ha := torusSmallGas_allowed_support N ell G
  have hDisj :
    (↑(G.val.image Subtype.val) : Set (Finset (TypedTorusCheck N))).Pairwise Disjoint :=
    by
    intro A hA B hB hne
    exact torusContourConflict_disjoint N (ha A hA B hB hne)
  change
    torusSyndrome N (∑ U ∈ G.val, torusSmallFill N ell hEll U) =
      torusTypedBitmap N ((G.val.image Subtype.val).biUnion id)
  rw [map_sum, ← torusBitmap_sum_disjoint N _ hDisj, sum_image Subtype.val_injective.injOn]
  exact sum_congr rfl fun U _ => torusSmallFill_syndrome N ell hEll U

/-- A localized species reaches a physical site precisely when the corresponding
correction bit is nonzero. -/
def torusFillHits (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (U : TorusSmallSpec N ell) (p : TorusSite N) : Bool :=
  decide (torusSmallFill N ell hEll U p ≠ 0)

/-- A point where the total parity is nonzero has at least one occupied fill.
This is a domination of the actual parity support, not its equality with coverage. -/
theorem torusGasFill_fault_count_le (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (G : Finset (TorusSmallSpec N ell)) (E : Finset (TorusSite N)) :
    (E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card ≤
      ∑ U ∈ G, fillCoverage E (torusFillHits N ell hEll) U :=
  by
  let reached (U : TorusSmallSpec N ell) :=
    E.filter (fun p => torusSmallFill N ell hEll U p ≠ 0)
  have h : E.filter (fun p => torusGasFill N ell hEll G p ≠ 0) ⊆ G.biUnion reached :=
    by
    intro p hp
    obtain ⟨hpE, hpfill⟩ := mem_filter.mp hp
    by_contra hn
    apply hpfill
    have hZero (U : TorusSmallSpec N ell) (hU : U ∈ G) : torusSmallFill N ell hEll U p = 0 :=
      by
      by_contra h
      exact hn (mem_biUnion.mpr ⟨U, hU, mem_filter.mpr ⟨hpE, h⟩⟩)
    simpa only [torusGasFill, Finset.sum_apply] using sum_eq_zero hZero
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  exact le_of_eq (sum_congr rfl fun _ _ => by simp [reached, fillCoverage, torusFillHits])

theorem torusGasFill_fault_le_charge (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (G : Finset (TorusSmallSpec N ell)) (E : Finset (TorusSite N)) :
    ((E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card : ℝ) ≤
      gasCharge (fun U => fillCoverage E (torusFillHits N ell hEll) U) (gasOcc G) :=
  by
  have h :
    ((E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card : ℝ) ≤
      ∑ U ∈ G, (fillCoverage E (torusFillHits N ell hEll) U : ℝ) :=
    by exact_mod_cast torusGasFill_fault_count_le N ell hEll G E
  simp only [gasCharge, gasOcc, decide_eq_true_eq]
  refine h.trans_eq ?_
  calc
    _ = ∑ U ∈ G, if U ∈ G then (fillCoverage E (torusFillHits N ell hEll) U : ℝ) else 0 :=
      sum_congr rfl fun U hU => (ite_eq_left hU).symm
    _ = ∑ U, if U ∈ G then (fillCoverage E (torusFillHits N ell hEll) U : ℝ) else 0 :=
      sum_subset (subset_univ _) fun U _ hU => ite_eq_right hU

/-- Quantitative contour-derived activity and coverage on any actual physical
torus plane. This is uniform in the plane and the system size. -/
theorem native_planar_thermal_bounds (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (E : Finset (TorusSite N)) (axis : CubicPrime) (b : ZMod N)
    (hPlane : ∀ p ∈ E, torusAxis N axis p = b) (u B : ℝ) (hu : 0 ≤ u)
    (hSmall : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) :
    (∀ U : TorusSmallSpec N ell,
        (fillCoverage E (torusFillHits N ell hEll) U : ℝ) ≤
          3 * (U.val.card : ℝ) * Real.sqrt E.card) ∧
      (∑ U : TorusSmallSpec N ell,
          u ^ U.val.card * (fillCoverage E (torusFillHits N ell hEll) U : ℝ) *
            Real.exp (8 * 3 * B * U.val.card)) ≤
        (E.card : ℝ) / 8 :=
  by
  constructor
  · intro U
    apply planar_min_cap _ _ _ _ (by positivity) (by norm_num) (by positivity) (by positivity)
    · exact_mod_cast card_filter_le E (fun p => torusFillHits N ell hEll U p = true)
    · have hcap := torusSmallFill_planar_count N ell hEll U E axis b hPlane
      have hEq :
        fillCoverage E (torusFillHits N ell hEll) U =
          (E.filter (fun p => torusSmallFill N ell hEll U p ≠ 0)).card :=
        by simp [fillCoverage, torusFillHits]
      rw [hEq]
      exact_mod_cast hcap
  · apply
      rooted_planar_activity E (torusFillHits N ell hEll) (fun U => U.val.card)
        (fun U => card_pos.mpr U.property.2.1.1) 157464 u 3 B (by norm_num) hu hSmall
    intro p _ k
    simpa [torusFillHits] using
      (show
        (((univ : Finset (TorusSmallSpec N ell)).filter
                (fun U => torusSmallFill N ell hEll U p ≠ 0 ∧ U.val.card = k)).card :
            ℝ) ≤
          (157464 : ℝ) ^ k
        by exact_mod_cast nativeSmallFill_hit_census N ell hEll p k)

/-- Uniform dense parity-fault tail in the exact good finite torus thermal law.
The threshold counts actual bad spin coordinates, not contour multiplicities. -/
theorem native_planar_thermal_fault_tail (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (E : Finset (TorusSite N)) (hE : E.Nonempty) (axis : CubicPrime) (b : ZMod N)
    (hPlane : ∀ p ∈ E, torusAxis N axis p = b) (u B : ℝ) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hSmall : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) :
    finiteEventMass
        (gasMass
          (pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val))
          (fun U => u ^ U.val.card))
        (fun G =>
          (E.card : ℝ) / 4 ≤
            ((E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card : ℝ)) ≤
      Real.exp (-B * Real.sqrt E.card) :=
  by
  let C (U V : TorusSmallSpec N ell) := torusContourConflict N U.val V.val
  let a (U : TorusSmallSpec N ell) : ℝ := fillCoverage E (torusFillHits N ell hEll) U
  let m (U : TorusSmallSpec N ell) : ℝ := U.val.card
  let t (U : TorusSmallSpec N ell) : ℝ := u ^ U.val.card
  have ht (U : TorusSmallSpec N ell) : 0 ≤ t U := pow_nonneg hu _
  have hprob := gasMass_nonneg _ (pairAllowed_empty C) t ht
  obtain ⟨hcap, hroots⟩ :=
    native_planar_thermal_bounds N ell hEll E axis b hPlane u B hu hSmall
  have htail :=
    planar_fault_tail (gasMass (pairAllowed C) t) hprob gasOcc t a m 3 B E.card
      (by exact_mod_cast hE.card_pos) hB (by norm_num) (fun U => Nat.cast_nonneg _) ht hcap
      (gas_delete _ (pairAllowed_empty C) (pairAllowed_hereditary C) t ht) hroots
  exact
    (finiteEventMass_mono_pred _ hprob
          (fun G h => h.trans (torusGasFill_fault_le_charge N ell hEll G E))).trans
      htail

end
end U1.Chi
