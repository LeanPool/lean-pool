/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Pack.LatticeHeight
public import Mathlib.Data.Int.Interval
import LeanPool.KPZDirectedLandscape.TASEP.Pack.LatticeHeight2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Probability.Notation

/-!
# Finite packed occupations

An occupied site is the left endpoint of an ascending edge, as in the
height convention of Matetski–Quastel–Remenik §2. Cutting off the far left
leaves a full interval of occupied sites before the leftmost rounded peak.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Left endpoint of the retained full padding before the leftmost peak. -/
noncomputable def packedLeft {k : ℕ} (h : PackedWedge k) (ε : Positive) : ℤ :=
  latticePeak h ε (Fin.last k) - 1 - ⌈ε.val⁻¹ ^ 2⌉

open Classical in
/-- Keep the particles where the initial height rises, stopping far to the left. -/
noncomputable def packedSites {k : ℕ} (h : PackedWedge k) (ε : Positive) : Finset ℤ := by
  classical
  exact (Finset.Ico (packedLeft h ε) 0).filter
    (fun z => packedInitialHeight h ε z < packedInitialHeight h ε (z + 1))

open Classical in
theorem packedLeft_lt_last {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    packedLeft h ε < latticePeak h ε (Fin.last k) := by
  have hn := Int.ceil_nonneg (sq_nonneg ε.val⁻¹)
  unfold packedLeft
  omega

open Classical in
theorem packedLeft_lt_zero {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    packedLeft h ε < 0 :=
  (packedLeft_lt_last h ε).trans_le (latticePeak_nonpos h ε (Fin.last k))

open Classical in
theorem mem_packedSites {k : ℕ} (h : PackedWedge k) (ε : Positive) (z : ℤ) :
    z ∈ packedSites h ε ↔
      (packedLeft h ε ≤ z ∧ z < 0) ∧ packedInitialHeight h ε z < packedInitialHeight h ε (z + 1)
        := by
  simp only [packedSites, Finset.mem_filter, Finset.mem_Ico]

open Classical in
private theorem packed_padding_subset_sites {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    Finset.Ico (packedLeft h ε) (latticePeak h ε (Fin.last k)) ⊆ packedSites h ε := by
  intro z hz
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hz
  have hstep := packedInitialHeight_step_of_lt_last h ε z hr
  have hneg := hr.trans_le (latticePeak_nonpos h ε (Fin.last k))
  exact (mem_packedSites h ε z).mpr ⟨⟨hl, hneg⟩, by omega⟩

open Classical in
theorem packedSites_card_lower {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    ⌈ε.val⁻¹ ^ 2⌉ ≤ ((packedSites h ε).card : ℤ) := by
  have hcard : ((Finset.Ico (packedLeft h ε) (latticePeak h ε (Fin.last k))).card : ℤ) ≤
      ((packedSites h ε).card : ℤ) :=
    Int.ofNat_le.mpr (Finset.card_le_card (packed_padding_subset_sites h ε))
  rw [Int.card_Ico_of_le _ _ (packedLeft_lt_last h ε).le, packedLeft] at hcard
  omega

end KPZDirectedLandscape.TASEP
