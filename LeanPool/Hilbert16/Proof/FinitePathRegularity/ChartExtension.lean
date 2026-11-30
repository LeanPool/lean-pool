/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Extending compact word representations of analytic charts

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–68,
and §3.3, lines 330–355. The extension preserves the supplied words and chart.
-/

@[expose] public section

namespace Hilbert16.FinitePathRegularity

open Set

/-- A compact word representation of an analytic chart extends to an open neighborhood.

Source: §1.1, lines 53–68, and the finite freezing argument of §3.3, lines 330–355.
Proof: intersect the maximal legal domain of each word with the corresponding chart
domain. These intersections are open and order connected. The forward equality holds
on the nonempty open interval `(a,b)`. The inverse equality holds on its image, which
is nonempty and open because the chart is an open partial homeomorphism. Analytic
uniqueness extends each equality over the corresponding intersection. Finally restrict
the forward intersection to the inverse image of the inverse intersection. This is open,
contains `[a,b]`, and supplies legality and the two representation equalities there.
No monotonicity or positivity of the chart derivative is required for this extension.
-/
theorem chart_word_extension (B : OpenPartialHomeomorph ℝ ℝ) (W G : PositiveWord)
    (a b : ℝ) (hab : a < b) (hI : Icc a b ⊆ B.source)
    (hS : OrdConnected B.source) (hT : OrdConnected B.target)
    (hBa : AnalyticOnNhd ℝ (fun x ↦ B x) B.source)
    (hGa : AnalyticOnNhd ℝ (fun x ↦ B.symm x) B.target)
    (hW : W.LegalOn (Icc a b)) (hG : G.LegalOn (B '' Icc a b))
    (heW : EqOn W.eval (fun x ↦ B x) (Icc a b))
    (heG : EqOn G.eval (fun x ↦ B.symm x) (B '' Icc a b)) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧ U ⊆ B.source ∧
      W.LegalOn U ∧ G.LegalOn (B '' U) ∧
      EqOn W.eval (fun x ↦ B x) U ∧
      EqOn G.eval (fun x ↦ B.symm x) (B '' U) := by
  let D : Set ℝ := {x | W.LegalOn {x}}
  let E : Set ℝ := {x | G.LegalOn {x}}
  obtain ⟨_, hDo, _, _, hDc, _, hDl, _, hDa, _, _⟩ :=
    PositiveWord.word_legal_domain W
  obtain ⟨_, hEo, _, _, hEc, _, hEl, _, hEa, _, _⟩ :=
    PositiveWord.word_legal_domain G
  have hID : Icc a b ⊆ D := fun x hx ↦ hW.mono (singleton_subset_iff.mpr hx)
  have hJE : B '' Icc a b ⊆ E := fun x hx ↦ hG.mono (singleton_subset_iff.mpr hx)
  obtain ⟨z, hz⟩ := nonempty_Ioo.mpr hab
  have hzI := Ioo_subset_Icc_self hz
  have hWe : EqOn W.eval (fun x ↦ B x) (D ∩ B.source) := by
    apply (hDa.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hBa.mono inter_subset_right) (hDc.inter hS).isPreconnected
      (show z ∈ D ∩ B.source from ⟨hID hzI, hI hzI⟩)
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    exact heW (Ioo_subset_Icc_self hx)
  have hGe : EqOn G.eval (fun x ↦ B.symm x) (E ∩ B.target) := by
    apply (hEa.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hGa.mono inter_subset_right) (hEc.inter hT).isPreconnected
      (show B z ∈ E ∩ B.target from
        ⟨hJE ⟨z, hzI, rfl⟩, B.map_source (hI hzI)⟩)
    have ho := B.isOpen_image_of_subset_source isOpen_Ioo
      (Ioo_subset_Icc_self.trans hI)
    filter_upwards [ho.mem_nhds (mem_image_of_mem B hz)] with y hy
    exact heG (image_mono Ioo_subset_Icc_self hy)
  let U := (D ∩ B.source) ∩ B ⁻¹' (E ∩ B.target)
  have hUo : IsOpen U :=
    (B.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (hDo.inter B.open_source) (hEo.inter B.open_target)
  refine ⟨U, hUo, ?_, fun x hx ↦ hx.1.2,
    hDl.mono (fun x hx ↦ hx.1.1), ?_, hWe.mono inter_subset_left, ?_⟩
  · intro x hx
    exact ⟨⟨hID hx, hI hx⟩, hJE ⟨x, hx, rfl⟩, B.map_source (hI hx)⟩
  · apply hEl.mono
    rintro y ⟨x, hx, rfl⟩
    exact hx.2.1
  · rintro y ⟨x, hx, rfl⟩
    exact hGe hx.2

end Hilbert16.FinitePathRegularity
