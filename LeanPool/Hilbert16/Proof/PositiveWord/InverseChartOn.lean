/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Analytic inverse charts on prescribed open legal sets

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 61–78,
and §3.3, lines 330–355. Node `C09_WordInverseChartOn`.
The source set can be disconnected or empty. The target is the actual moving image;
neither a self-map condition nor an exponent-product condition is used.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

open Set

/-- A legal positive-power word maps any open legal set to an open set.
Source: §1.1, lines 53–68, local positive-coordinate convention.
Proof: the maximal legal domain gives continuity and strict increase. Around each
input point choose a closed interval inside the given open set. The intermediate
value theorem puts the interval between its endpoint images inside the image.
Strict increase puts the image of the original point in that interval's interior. -/
theorem LegalOn.isOpen_image {W : PositiveWord} {U : Set ℝ}
    (hW : W.LegalOn U) (hU : IsOpen U) : IsOpen (W.eval '' U) := by
  have hsub : U ⊆ {x | W.LegalOn {x}} := fun x hx ↦
    hW.mono (singleton_subset_iff.mpr hx)
  obtain ⟨_, _, _, _, _, _, _, _, ha, hm, _⟩ := word_legal_domain W
  have hc := (ha.mono hsub).continuousOn
  have hmono := hm.mono hsub
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨l, r, _, hnhds, hI⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds hx)
  obtain ⟨hlx, hxr⟩ := Icc_mem_nhds_iff.mp hnhds
  have hl : l ∈ U := hI ⟨le_rfl, (hlx.trans hxr).le⟩
  have hr : r ∈ U := hI ⟨(hlx.trans hxr).le, le_rfl⟩
  apply Filter.mem_of_superset (Ioo_mem_nhds (hmono hl hx hlx) (hmono hx hr hxr))
  intro z hz
  obtain ⟨t, ht, htz⟩ := intermediate_value_Ioo (hlx.trans hxr).le (hc.mono hI) hz
  exact ⟨t, hI (Ioo_subset_Icc_self ht), htz⟩

/-- Supplied legal inverse words give an analytic open partial homeomorphism with
exactly the prescribed source and its actual image as target.
Source: §1.1, lines 61–78, and §3.3, lines 330–355.
Proof: openness of the forward image follows from `LegalOn.isOpen_image`.
Both maps are analytic by their word legality. The given left inverse implies
the right inverse and inverse-image containment by representing each target point
as an image. Package these functions and identities directly as a chart; the
maps agree globally with the supplied total evaluators, even off their domains. -/
theorem inverse_chart_on (W G : PositiveWord) (U : Set ℝ) (hU : IsOpen U)
    (hW : W.LegalOn U) (hG : G.LegalOn (W.eval '' U))
    (hleft : ∀ x ∈ U, G.eval (W.eval x) = x) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      e.source = U ∧ e.target = W.eval '' U ∧
      (∀ x, e x = W.eval x) ∧ (∀ y, e.symm y = G.eval y) ∧
      e.source ⊆ Ioi 0 ∧ e.target ⊆ Ioi 0 ∧
      AnalyticOnNhd ℝ (fun x ↦ e x) e.source ∧
      AnalyticOnNhd ℝ (fun y ↦ e.symm y) e.target := by
  have hWsub : U ⊆ {x | W.LegalOn {x}} := fun x hx ↦
    hW.mono (singleton_subset_iff.mpr hx)
  have hGsub : W.eval '' U ⊆ {x | G.LegalOn {x}} := fun x hx ↦
    hG.mono (singleton_subset_iff.mpr hx)
  obtain ⟨_, _, _, hWp, _, _, _, _, hWa, _, _⟩ := word_legal_domain W
  obtain ⟨_, _, _, hGp, _, _, _, _, hGa, _, _⟩ := word_legal_domain G
  have hright : ∀ y ∈ W.eval '' U, W.eval (G.eval y) = y := by
    rintro y ⟨x, hx, rfl⟩
    rw [hleft x hx]
  let e : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := W.eval
      invFun := G.eval
      source := U
      target := W.eval '' U
      map_source' := fun x hx ↦ ⟨x, hx, rfl⟩
      map_target' := by
        rintro y ⟨x, hx, rfl⟩
        simpa only [hleft x hx] using hx
      left_inv' := hleft
      right_inv' := hright
      continuousOn_toFun := (hWa.mono hWsub).continuousOn
      continuousOn_invFun := (hGa.mono hGsub).continuousOn
      open_source := hU
      open_target := hW.isOpen_image hU }
  exact ⟨e, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    hWsub.trans hWp, hGsub.trans hGp, hWa.mono hWsub, hGa.mono hGsub⟩

end Hilbert16.PositiveWord
