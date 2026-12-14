/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxEntryLocalPack
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking

/-!
# `entryExit_local`: the entry and exit terms read only the inputs outside the observation region

Source: Part V, Section 7.2. The entry term `X_in` and the exit term `X_out` (`entryTerm`,
`exitTerm`) are read
off the grid roads on the sides `ξ₂ = z₂ ∓ S/2` and `ξ₁ = z₁ ∓ S/2` of the box and the transverse
road of the label,
near their canonical crossings. With `S/2 ≥ r_obs + 70` all the windows used are at `(A, B)`
distance more than
`rObs + 60` from the cell `z` (`AccountingAuxEntryLocalBasic`), so for a world `y` in which the grid
roads track their
nominal lines, the terms of `mergeWorld I x y` (which equals `y` outside `I`) are those of `y`
(`AccountingAuxEntryLocalPack`). The tracking holds almost surely, simultaneously for the countably
many grid roads.

* `entryTerm_merge_eq`, `exitTerm_merge_eq`: the pathwise statements, in a world `y` with tracking
grid roads.
* `entryExit_local`: the statement `EntryExitLocal`, with `q = 1` and `N = ⌈K_lat⌉ + 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.GridJourneyLocalAux (Tracks)

namespace AhlbergHoffman.Strict.Improvement.AccountingAux

namespace EntryLocal

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ} {g :
  RoadGeometry f}
  {n : ℕ+}

theorem far_sub (z : ℤ) (H : ℕ) : (H : ℝ) ≤ |((z - (H : ℤ) : ℤ) : ℝ) - z| := by simp

theorem far_add (z : ℤ) (H : ℕ) : (H : ℝ) ≤ |((z + (H : ℤ) : ℤ) : ℝ) - z| := by simp

/-- The entry term of `mergeWorld I x y` is that of `y`, if the grid roads track their lines in `y`.
-/
theorem entryTerm_merge_eq (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (S rObs : ℕ) (z : ℤ ×
  ℤ)
    (hh : (rObs : ℝ) + 70 ≤ ((S / 2 : ℕ) : ℝ)) (ℓ : Bool × ℤ) (x y : World π.U (Bool × ℤ))
    (hy : ∀ ℓ : Bool × ℤ, Tracks g n π (gridRoad g n 0 ℓ) y) :
    entryTerm π S z ℓ (mergeWorld (observationRegion g n rObs z) x y) = entryTerm π S z ℓ y := by
  obtain ⟨b, ℓ2⟩ := ℓ
  cases b
  · -- an `A`-road: the fixed road is the `B`-road on `ξ₁ = z₁ - S/2`
    obtain ⟨κB, κ₁, κ₂, hc₁, hc₂, hrest⟩ := pack_B hn π (observationRegion g n rObs z)
      (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) ℓ2
      (geomB_fixed hn z rObs _ hh _ (far_sub z.1 (S / 2)))
      (geomA_long z rObs _ hh _ _ (far_sub z.1 (S / 2))).1 (geomA_long z rObs _ hh _ _ (far_sub z.1
        (S / 2))).2
      (geomA_long z rObs _ hh _ _ (far_sub z.1 (S / 2))).1 (geomA_long z rObs _ hh _ _ (far_sub z.1
        (S / 2))).2
      x y (hy _) (hy _) (hy _)
    simp only [entryTerm, Bool.false_eq_true, ↓reduceIte]
    rw [hc₁, hc₂]
    rcases h1 : gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) y with _ | p <;>
      rcases h2 : gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) ℓ2 y with _ | e
      <;> simp only [Option.map_some, Option.map_none]
    obtain ⟨e1, -, -, e4⟩ := hrest p e h1 h2
    simp only [Int.cast_add]
    rw [e1, e4]
  · -- a `B`-road: the fixed road is the `A`-road on `ξ₂ = z₂ - S/2`
    obtain ⟨κA, κ₁, κ₂, hc₁, hc₂, hrest⟩ := pack_A hn π (observationRegion g n rObs z)
      (z.2 - ((S / 2 : ℕ) : ℤ)) (z.1 - ((S / 2 : ℕ) : ℤ)) ℓ2
      (geomA_fixed hn z rObs _ hh _ (far_sub z.2 (S / 2)))
      (geomB_long z rObs _ hh _ _ (far_sub z.2 (S / 2))).1 (geomB_long z rObs _ hh _ _ (far_sub z.2
        (S / 2))).2
      (geomB_long z rObs _ hh _ _ (far_sub z.2 (S / 2))).1 (geomB_long z rObs _ hh _ _ (far_sub z.2
        (S / 2))).2
      x y (hy _) (hy _) (hy _)
    simp only [entryTerm, ↓reduceIte]
    rw [hc₁, hc₂]
    rcases h1 : gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) y with _ | p <;>
      rcases h2 : gridCrossing π ℓ2 (z.2 - ((S / 2 : ℕ) : ℤ)) y with _ | e
      <;> simp only [Option.map_some, Option.map_none]
    obtain ⟨e1, -, -, e4⟩ := hrest p e h1 h2
    simp only [Int.cast_add]
    rw [e1, e4]

/-- The exit term of `mergeWorld I x y` is that of `y`, if the grid roads track their lines in `y`.
-/
theorem exitTerm_merge_eq (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (S rObs : ℕ) (z : ℤ × ℤ)
    (hh : (rObs : ℝ) + 70 ≤ ((S / 2 : ℕ) : ℝ)) (ℓ : Bool × ℤ) (x y : World π.U (Bool × ℤ))
    (hy : ∀ ℓ : Bool × ℤ, Tracks g n π (gridRoad g n 0 ℓ) y) :
    exitTerm π S z ℓ (mergeWorld (observationRegion g n rObs z) x y) = exitTerm π S z ℓ y := by
  obtain ⟨b, ℓ2⟩ := ℓ
  cases b
  · -- an `A`-road: the fixed road is the `B`-road on `ξ₁ = z₁ + S/2`
    obtain ⟨κB, κ₁, κ₂, hc₁, hc₂, hrest⟩ := pack_B hn π (observationRegion g n rObs z)
      (z.1 + ((S / 2 : ℕ) : ℤ)) ℓ2 (z.2 + ((S / 2 : ℕ) : ℤ))
      (geomB_fixed hn z rObs _ hh _ (far_add z.1 (S / 2)))
      (geomA_long z rObs _ hh _ _ (far_add z.1 (S / 2))).1 (geomA_long z rObs _ hh _ _ (far_add z.1
        (S / 2))).2
      (geomA_long z rObs _ hh _ _ (far_add z.1 (S / 2))).1 (geomA_long z rObs _ hh _ _ (far_add z.1
        (S / 2))).2
      x y (hy _) (hy _) (hy _)
    simp only [exitTerm, Bool.false_eq_true, ↓reduceIte]
    rw [hc₁, hc₂]
    rcases h1 : gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) ℓ2 y with _ | e <;>
      rcases h2 : gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) y with _ | q
      <;> simp only [Option.map_some, Option.map_none]
    obtain ⟨e1, -, e3, -⟩ := hrest e q h1 h2
    simp only [Int.cast_add]
    rw [e1, e3]
  · -- a `B`-road: the fixed road is the `A`-road on `ξ₂ = z₂ + S/2`
    obtain ⟨κA, κ₁, κ₂, hc₁, hc₂, hrest⟩ := pack_A hn π (observationRegion g n rObs z)
      (z.2 + ((S / 2 : ℕ) : ℤ)) ℓ2 (z.1 + ((S / 2 : ℕ) : ℤ))
      (geomA_fixed hn z rObs _ hh _ (far_add z.2 (S / 2)))
      (geomB_long z rObs _ hh _ _ (far_add z.2 (S / 2))).1 (geomB_long z rObs _ hh _ _ (far_add z.2
        (S / 2))).2
      (geomB_long z rObs _ hh _ _ (far_add z.2 (S / 2))).1 (geomB_long z rObs _ hh _ _ (far_add z.2
        (S / 2))).2
      x y (hy _) (hy _) (hy _)
    simp only [exitTerm, ↓reduceIte]
    rw [hc₁, hc₂]
    rcases h1 : gridCrossing π ℓ2 (z.2 + ((S / 2 : ℕ) : ℤ)) y with _ | e <;>
      rcases h2 : gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) y with _ | q
      <;> simp only [Option.map_some, Option.map_none]
    obtain ⟨e1, -, e3, -⟩ := hrest e q h1 h2
    simp only [Int.cast_add]
    rw [e1, e3]

end EntryLocal

/-- (c) The entry and exit terms read only inputs outside the observation region. -/
theorem entryExit_local : EntryExitLocal := by
  intro P _ F _ hPF p hp hMoment hAtom μ hμ f g r₀ ap hap
  obtain ⟨hm, hH, hK, hobs, hev, hSr⟩ := hap
  have hnat : ap.rObs + 300 ≤ ap.S / 2 := by omega
  have hh : (ap.rObs : ℝ) + 70 ≤ ((ap.S / 2 : ℕ) : ℝ) := by
    have : ((ap.rObs + 300 : ℕ) : ℝ) ≤ ((ap.S / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    linarith
  refine ⟨1, ⟨⌈latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩, fun n _ hn π z => ?_⟩
  have hK : latticeConstant g ≤ (n : ℝ) := by
    have h0 : ⌈latticeConstant g⌉₊ + 1 ≤ (n : ℕ) := hn
    have h1 : ((⌈latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
    have h2 := Nat.le_ceil (latticeConstant g)
    push_cast at h1
    linarith
  filter_upwards [] with x
  filter_upwards [(ae_all_iff (ι := Bool × ℤ)).2 fun ℓ =>
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 ℓ)] with y hy ℓ ℓ'
  exact ⟨EntryLocal.entryTerm_merge_eq hK π ap.S ap.rObs z hh ℓ x y hy,
    EntryLocal.exitTerm_merge_eq hK π ap.S ap.rObs z hh ℓ' x y hy⟩

end AhlbergHoffman.Strict.Improvement.AccountingAux
