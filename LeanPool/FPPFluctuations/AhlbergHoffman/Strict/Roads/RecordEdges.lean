/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.RebaseRecord
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.FiniteWalk
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! # The finite physical walk determined by a nondegenerate road record

The full edges meeting a nominal
window are recovered from the record. Global occurrence labels do
not enter this recovery, including when the clock pauses at an endpoint.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem occurrenceLeft_lt_right_iff {R : ParametrizedWalk} {l r : ℝ}
    (hlr : l < r) (k : ℕ) :
    occurrenceLeft (R, l, r) k < occurrenceRight (R, l, r) k ↔
      k < (⌈r⌉ - ⌊l⌋).toNat := by
  have hfc : ⌊l⌋ < ⌈r⌉ := Int.floor_lt_ceil_of_lt hlr
  have hN : ((⌈r⌉ - ⌊l⌋).toNat : ℤ) = ⌈r⌉ - ⌊l⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hkl : l < (⌊l⌋ + k : ℤ) + 1 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hh := Int.lt_floor_add_one l
    push_cast
    linarith only [hk, hh]
  have hki : (⌊l⌋ + k : ℤ) < ⌈r⌉ ↔ k < (⌈r⌉ - ⌊l⌋).toNat := by omega
  change max l ((⌊l⌋ + k : ℤ) : ℝ) < min r (((⌊l⌋ + k : ℤ) : ℝ) + 1) ↔ _
  rw [max_lt_iff, lt_min_iff, lt_min_iff]
  constructor
  · intro h
    exact hki.mp (Int.lt_ceil.mpr h.2.1)
  · intro h
    exact ⟨⟨hlr, hkl⟩, Int.lt_ceil.mp (hki.mpr h), by linarith⟩

theorem occurrenceRecord_list {R : ParametrizedWalk} {l r : ℝ} (hlr : l < r) :
    (occurrenceRecord R l r).2 =
      (List.range (⌈r⌉ - ⌊l⌋).toNat).map (occurrenceEntry (R, l, r)) := by
  classical
  unfold occurrenceRecord
  rw [List.range_succ, List.filterMap_append]
  have hlast : occurrenceOption (R, l, r) (⌈r⌉ - ⌊l⌋).toNat = none := by
    simp only [occurrenceOption, occurrenceLeft_lt_right_iff hlr, lt_self_iff_false,
      ite_false]
  rw [List.filterMap_cons, hlast, List.filterMap_nil, List.append_nil]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro k hk
  simp only [occurrenceOption, occurrenceLeft_lt_right_iff hlr,
    List.mem_range.mp hk, ite_true]

/-- The integer endpoints of all complete edges meeting an occurrence interval. -/
def windowWalk (R : ParametrizedWalk) (l r : ℝ) :
    grid.Walk (R.val.1 ⌊l⌋) (R.val.1 (⌊l⌋ + (⌈r⌉ - ⌊l⌋).toNat)) :=
  occurrenceWalk R ⌊l⌋ (⌈r⌉ - ⌊l⌋).toNat

theorem windowWalk_darts (R : ParametrizedWalk) (l r : ℝ) :
    (windowWalk R l r).darts.map Dart.toProd =
      (List.range (⌈r⌉ - ⌊l⌋).toNat).map
        (fun (k : ℕ) => (R.val.1 (⌊l⌋ + k), R.val.1 (⌊l⌋ + k + 1))) := by
  apply List.ext_getElem
  · simp only [List.length_map, Walk.length_darts, windowWalk,
      occurrenceWalk_length, List.length_range]
  · intro k hk hk'
    have hkm : k < (⌈r⌉ - ⌊l⌋).toNat := by
      simpa only [List.length_map, List.length_range] using hk'
    simp only [List.getElem_map, List.getElem_range, Walk.darts_getElem_eq_getVert]
    apply Prod.ext
    · exact occurrenceWalk_getVert R ⌊l⌋ _ k hkm.le
    · simpa only [windowWalk, Nat.cast_add, Nat.cast_one, add_assoc] using
        occurrenceWalk_getVert R ⌊l⌋ _ (k + 1) hkm

theorem occurrenceRecord_edges {R : ParametrizedWalk} {l r : ℝ} (hlr : l < r) :
    (occurrenceRecord R l r).2.map Prod.fst = (windowWalk R l r).darts.map Dart.toProd := by
  rw [occurrenceRecord_list hlr, List.map_map, windowWalk_darts]
  rfl

theorem cutParameter_lt_lastParameter (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    cutParameter R a < lastParameter R b := by
  apply lt_of_not_ge
  intro h
  have hh := clock_monotone R h
  rw [clock_cutParameter, clock_lastParameter] at hh
  exact hab.not_ge hh

theorem roadRecord_edges (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    (roadRecord R a b hab.le).2.map Prod.fst =
      (windowWalk R (cutParameter R a) (lastParameter R b)).darts.map Dart.toProd := by
  rw [roadRecord_eq_occurrenceRecord]
  exact occurrenceRecord_edges (cutParameter_lt_lastParameter R hab)

end AhlbergHoffman.Strict.Roads
