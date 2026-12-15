/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth representatives of half-line solution families

Source: §2.3, lines 239–249, and §2.4, lines 265–274 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
This is the finite-time extension step in G06A_SeparatrixBranchRealization.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- After restricting parameters near one base point, local smooth extensions of a
half-line family give one total representative smooth at every point of that half-line.
Source: the smooth anchored orbit construction implicit in §2.3, lines 239–249.
Choose a local extension at the base point and time zero, then an open parameter
neighborhood whose zero slice lies in its domain. Keep the old family on the half-line
and use this extension on the other side. At zero the two definitions agree locally
with the extension. At every other half-time the half-line contains a neighborhood,
so any local extension supplies the required smooth germ. No gluing at infinite time
and no smoothness outside the asserted parameter/half-time set are claimed. -/
theorem smoothHalfLineRepresentative
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set Q) (hW : IsOpen W) (q₀ : Q) (hq₀ : q₀ ∈ W)
    (J : Set ℝ) (hJ : J = Iic 0 ∨ J = Ici 0) (x : Q → ℝ → E)
    (hext : ∀ q ∈ W, ∀ t ∈ J,
      ∃ (O : Set (Q × ℝ)) (y : Q × ℝ → E),
        IsOpen O ∧ (q, t) ∈ O ∧ O ⊆ W ×ˢ univ ∧
        ContDiffOn ℝ ∞ y O ∧ EqOn y (fun qt ↦ x qt.1 qt.2) (O ∩ (W ×ˢ J))) :
    ∃ (U : Set Q) (y : Q → ℝ → E), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ W ∧
      (∀ q ∈ U, ∀ t ∈ J, y q t = x q t) ∧
      (∀ q ∈ U, ∀ t ∈ J, ContDiffAt ℝ ∞ (fun qt : Q × ℝ ↦ y qt.1 qt.2) (q, t)) := by
  classical
  have hz : (0 : ℝ) ∈ J := by rcases hJ with rfl | rfl <;> simp
  obtain ⟨O, f, hO, hbase, hOW, hf, heq⟩ := hext q₀ hq₀ 0 hz
  let U := {q | (q, (0 : ℝ)) ∈ O}
  have hU : IsOpen U := hO.preimage (continuous_id.prodMk continuous_const)
  have hUW : U ⊆ W := fun q hq ↦ (hOW hq).1
  let y : Q → ℝ → E := fun q t ↦ if t ∈ J then x q t else f (q, t)
  have hy : ∀ q, ∀ t ∈ J, y q t = x q t := by
    intro q t ht
    simp only [y, ite_eq_left ht]
  refine ⟨U, y, hU, hbase, hUW, fun q _ t ht ↦ hy q t ht, ?_⟩
  intro q hq t ht
  by_cases ht0 : t = 0
  · subst t
    apply (hf.contDiffAt (hO.mem_nhds hq)).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hq] with p hp
    dsimp only [y]
    split_ifs with hpJ
    · exact (heq ⟨hp, (hOW hp).1, hpJ⟩).symm
    · rfl
  · have hti : t ∈ interior J := by
      rcases hJ with rfl | rfl
      · simpa only [interior_Iic, mem_Iio] using lt_of_le_of_ne ht ht0
      · simpa only [interior_Ici, mem_Ioi] using lt_of_le_of_ne ht (Ne.symm ht0)
    obtain ⟨P, g, hP, hp, _, hg, heg⟩ := hext q (hUW hq) t ht
    apply (hg.contDiffAt (hP.mem_nhds hp)).congr_of_eventuallyEq
    filter_upwards [hP.mem_nhds hp,
      (hW.prod isOpen_interior).mem_nhds (show (q, t) ∈ W ×ˢ interior J from
        ⟨hUW hq, hti⟩)] with p hp hpJ
    exact (hy p.1 p.2 (interior_subset hpJ.2)).trans
      (heg ⟨hp, hpJ.1, interior_subset hpJ.2⟩).symm

end Hilbert16
