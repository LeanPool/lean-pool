/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Probability.Notation

/-!
# Lattice wedge envelope

Every cone has the parity of the observation site. The finite envelope
inherits that parity from any cone attaining the maximum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The maximum of lattice wedges in the frame of the rightmost peak. -/
noncomputable def packedInitialHeight {k : ℕ} (h : PackedWedge k) (ε : Positive) (z : ℤ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => latticePeakHeight h ε i - |z - latticePeak h ε i|)

open Classical in
theorem packed_cone_le_initialHeight {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℤ) (i : Fin (k + 1)) :
    latticePeakHeight h ε i - |z - latticePeak h ε i| ≤ packedInitialHeight h ε z :=
  Finset.le_sup' (fun i => latticePeakHeight h ε i - |z - latticePeak h ε i|)
    (Finset.mem_univ i)

open Classical in
theorem packedInitialHeight_exists_cone {k : ℕ} (h : PackedWedge k) (ε : Positive) (z : ℤ) :
    ∃ i, packedInitialHeight h ε z = latticePeakHeight h ε i - |z - latticePeak h ε i| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) Finset.univ_nonempty (fun i => latticePeakHeight h ε i - |z - latticePeak h ε
      i|)
  exact ⟨i, hi⟩

open Classical in
private theorem packed_cone_mod_two {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℤ) (i : Fin (k + 1)) :
    (latticePeakHeight h ε i - |z - latticePeak h ε i|) % 2 = z % 2 := by
  let c : ℤ := latticePeak h ε i
  change (2 * ⌊(h.height i / Real.sqrt ε.val - c) / 2⌋ + c - |z - c|) % 2 = z % 2
  rcases le_total z c with hzc | hcz
  · rw [abs_of_nonpos (sub_nonpos.mpr hzc)]
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr hcz)]
    omega

open Classical in
theorem packedInitialHeight_mod_two {k : ℕ} (h : PackedWedge k) (ε : Positive) (z : ℤ) :
    packedInitialHeight h ε z % 2 = z % 2 := by
  obtain ⟨i, hi⟩ := packedInitialHeight_exists_cone h ε z
  rw [hi]
  exact packed_cone_mod_two h ε z i

end KPZDirectedLandscape.TASEP
