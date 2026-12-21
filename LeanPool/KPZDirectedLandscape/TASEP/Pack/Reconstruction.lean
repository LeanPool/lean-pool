/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Particles
import LeanPool.KPZDirectedLandscape.TASEP.Pack.LatticeHeight2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Probability.Notation

/-!
# Reconstruction from retained particles

Each occupied site contributes an ascending edge from that site to its
successor. Summing from the left cutoff to the observation uses exactly
the particles strictly to the left of the observation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Height intercept at the left endpoint of the retained occupations. -/
noncomputable def packedHeightOffset {k : ℕ} (h : PackedWedge k) (ε : Positive) : ℤ :=
  packedInitialHeight h ε (packedLeft h ε) + packedLeft h ε

open Classical in
private theorem packed_step_eq_occupation {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (w : ℤ) (hw : packedLeft h ε ≤ w) :
    packedInitialHeight h ε (w + 1) - packedInitialHeight h ε w =
      -1 + 2 * (if w ∈ packedSites h ε then 1 else 0) := by
  rcases packedInitialHeight_step h ε w with hup | hdown
  · have hneg : w < 0 := by
      by_contra! hnonneg
      have hstep := packedInitialHeight_step_of_nonneg h ε w hnonneg
      omega
    have hmem := (mem_packedSites h ε w).mpr ⟨⟨hw, hneg⟩, by omega⟩
    norm_num [hmem, hup]
  · have hnot : w ∉ packedSites h ε := by
      intro hmem
      have hrise := ((mem_packedSites h ε w).mp hmem).2
      omega
    norm_num [hnot, hdown]

open Classical in
private theorem packed_sum_height_steps (f : ℤ → ℤ) (a z : ℤ) (haz : a ≤ z) :
    (∑ w ∈ Finset.Ico a z, (f (w + 1) - f w)) = f z - f a := by
  induction z, haz using Int.leInduction with
  | base => simp
  | succ z haz ih =>
    have hIco : Finset.Ico a (z + 1) = insert z (Finset.Ico a z) := by
      ext w
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : z ∉ Finset.Ico a z := fun hz => (lt_irrefl z) (Finset.mem_Ico.mp hz).2
    rw [hIco, Finset.sum_insert hnot, ih]
    omega

open Classical in
theorem packedInitialHeight_eq_count {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℤ) (hz : packedLeft h ε ≤ z) :
    packedInitialHeight h ε z = packedHeightOffset h ε - z +
      2 * (((packedSites h ε).filter (fun w => w < z)).card : ℤ) := by
  have hfilter : ((Finset.Ico (packedLeft h ε) z).filter (fun w => w ∈ packedSites h ε)) =
      (packedSites h ε).filter (fun w => w < z) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · exact fun ⟨⟨_, hwz⟩, hw⟩ => ⟨hw, hwz⟩
    · exact fun ⟨hw, hwz⟩ => ⟨⟨((mem_packedSites h ε w).mp hw).1.1, hwz⟩, hw⟩
  have hcount :
      (∑ w ∈ Finset.Ico (packedLeft h ε) z, (if w ∈ packedSites h ε then (1 : ℤ) else 0)) =
        (((packedSites h ε).filter (fun w => w < z)).card : ℤ) := by
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum : packedInitialHeight h ε z - packedInitialHeight h ε (packedLeft h ε) =
      ∑ w ∈ Finset.Ico (packedLeft h ε) z, (-1 + 2 * (if w ∈ packedSites h ε then 1 else 0)) := by
    rw [← packed_sum_height_steps (packedInitialHeight h ε) (packedLeft h ε) z hz]
    exact Finset.sum_congr rfl fun w hw => packed_step_eq_occupation h ε w (Finset.mem_Ico.mp hw).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcount, Finset.sum_const,
    nsmul_eq_mul, mul_neg_one, Int.card_Ico_of_le _ _ hz] at hsum
  unfold packedHeightOffset
  omega

end KPZDirectedLandscape.TASEP
