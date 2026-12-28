/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Crossings

`notes-review/Bounds-blueprint.md`, W3 (`DL-waves.md`, Lemma 5). A curve that starts in the part
`Z ∩ A` of a closed set `Z ⊆ A ∪ B` and ends in the part `Z ∩ B` contains an arc from one part to
the other
whose interior does not meet `Z`.
-/

public section

open Set Filter Topology

namespace MLC.Wv

/-- **The crossing lemma**, for a set `X` in which `Z` is closed. The arc goes from `A` to `B`. -/
theorem crossing' {X A B Z : Set ℂ} {g : ℝ → ℂ} {s t : ℝ} (hst : s < t) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hZ : Z ⊆ A ∪ B) (hZc : IsClosed ((↑) ⁻¹' Z : Set X))
    (hg : ContinuousOn g (Icc s t)) (hm : MapsTo g (Icc s t) X) (h1 : g s ∈ Z ∩ A)
        (h2 : g t ∈ Z ∩ B) :
    ∃ s' t', s ≤ s' ∧ s' < t' ∧ t' ≤ t ∧ (∀ r ∈ Ioo s' t', g r ∉ Z) ∧ g s' ∈ Z ∩ A ∧ g t' ∈ Z ∩ B
        := by
  obtain ⟨F, hF, hFe⟩ := isClosed_induced_iff.1 hZc
  have hFZ : ∀ x ∈ X, (x ∈ F ↔ x ∈ Z) := fun x hx => Set.ext_iff.1 hFe ⟨x, hx⟩
  have cA : ∀ u ≤ t, IsCompact (Icc s u ∩ g ⁻¹' (F ∩ Bᶜ)) := fun u hu =>
    isCompact_Icc.of_isClosed_subset ((hg.mono (Icc_subset_Icc_right
        hu)).preimage_isClosed_of_isClosed isClosed_Icc (hF.inter hB.isClosed_compl))
        inter_subset_left
  have cB : IsCompact (Icc s t ∩ g ⁻¹' (F ∩ Aᶜ)) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc (hF.inter
        hA.isClosed_compl)) inter_subset_left
  -- `t'` = the first time in `Z ∩ B`, `s'` = the last time before it in `Z ∩ A`
  obtain ⟨t', ⟨⟨t1, t2⟩, t3, t4⟩, t5⟩ := cB.exists_isLeast ⟨t, ⟨hst.le, le_rfl⟩, (hFZ _ (hm
      ⟨hst.le, le_rfl⟩)).2 h2.1, disjoint_right.1 hAB h2.2⟩
  obtain ⟨s', ⟨⟨s1, s2⟩, s3, s4⟩, s5⟩ := (cA t' t2).exists_isGreatest ⟨s, ⟨le_rfl, t1⟩,
      (hFZ _ (hm ⟨le_rfl, hst.le⟩)).2 h1.1, disjoint_left.1 hAB h1.2⟩
  have ht : g t' ∈ Z ∩ B := have h := (hFZ _ (hm ⟨t1, t2⟩)).1 t3; ⟨h, (hZ h).resolve_left t4⟩
  have hs : g s' ∈ Z ∩ A := have h := (hFZ _ (hm ⟨s1, s2.trans t2⟩)).1 s3; ⟨h, (hZ
      h).resolve_right s4⟩
  refine ⟨s', t', s1, lt_of_le_of_ne s2 fun e => s4 (e ▸ ht.2), t2, fun r hr hZr => ?_, hs, ht⟩
  have hrm : r ∈ Icc s t := ⟨s1.trans hr.1.le, hr.2.le.trans t2⟩
  have hrF := (hFZ _ (hm hrm)).2 hZr
  rcases hZ hZr with h | h
  · exact absurd (s5 ⟨⟨hrm.1, hr.2.le⟩, hrF, disjoint_left.1 hAB h⟩) (not_le.2 hr.1)
  · exact absurd (t5 ⟨hrm, hrF, disjoint_right.1 hAB h⟩) (not_le.2 hr.2)

end MLC.Wv
