/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gluing smooth germs on a closed real interval

DAG node: `G01E_SmoothClosedIntervalExtension`.
This endpoint patching lemma supports the smooth roof construction in §2.1.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- A function with ambient smooth germs on a nondegenerate closed real interval has
one ambient extension smooth at every point of that interval.
Source: endpoint patching used in §2.1, Lemma `lem:geom` (3)–(4).
Proof: use the left endpoint germ to the left, the given function on the interval,
and the right endpoint germ to the right. Near each endpoint the patched function
agrees with that endpoint germ. Interior points have a neighborhood contained in
the interval and hence agree with their supplied germ. -/
theorem exists_smoothClosedIntervalExtension {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ∀ u ∈ Icc a b, ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g u ∧
      ∀ᶠ v in 𝓝 u, v ∈ Icc a b → g v = f v) :
    ∃ g : ℝ → ℝ, EqOn g f (Icc a b) ∧ ∀ u ∈ Icc a b, ContDiffAt ℝ ∞ g u := by
  classical
  obtain ⟨gl, hgl, hel⟩ := hf a ⟨le_rfl, hab.le⟩
  obtain ⟨gr, hgr, her⟩ := hf b ⟨hab.le, le_rfl⟩
  let g := fun v ↦ if v < a then gl v else if b < v then gr v else f v
  have heq : EqOn g f (Icc a b) := by
    intro v hv
    simp [g, not_lt.mpr hv.1, not_lt.mpr hv.2]
  refine ⟨g, heq, ?_⟩
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hlu
  · apply hgl.congr_of_eventuallyEq
    filter_upwards [hel, Iio_mem_nhds hab] with v hv hvb
    dsimp [g]
    split_ifs with h
    · rfl
    · exact False.elim (not_lt.mpr hvb.le ‹b < v›)
    · exact (hv ⟨not_lt.mp h, hvb.le⟩).symm
  rcases eq_or_lt_of_le hu.2 with rfl | hub
  · apply hgr.congr_of_eventuallyEq
    filter_upwards [her, Ioi_mem_nhds hab] with v hv hav
    dsimp [g]
    split_ifs with h h'
    · exact False.elim (not_lt.mpr hav.le h)
    · rfl
    · exact (hv ⟨hav.le, not_lt.mp h'⟩).symm
  · obtain ⟨gu, hgu, heu⟩ := hf u hu
    apply hgu.congr_of_eventuallyEq
    filter_upwards [heu, Ioo_mem_nhds hlu hub] with v hv hvab
    exact (heq (Ioo_subset_Icc_self hvab)).trans (hv (Ioo_subset_Icc_self hvab)).symm

end Hilbert16
