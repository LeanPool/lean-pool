/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Appendix.A1
public import LeanPool.SolaUnique.Paper.Prelim.Charts
public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! # No Excessp: Step3 -/

public section

open MeasureTheory

namespace PLaplace.Paper.no_excessp

private theorem null_off_union {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) (O : ι → Set X) (hc : ∀ x, ∃ i, x ∈ O i)
    (N : ι → Set X) (h : ∀ i, μ (O i \ N i) = 0) : μ (⋃ i, N i)ᶜ = 0 := by
  apply measure_mono_null _ (measure_iUnion_null h)
  intro x hx
  obtain ⟨i, hi⟩ := hc x
  exact Set.mem_iUnion.mpr ⟨i, hi, fun hn => hx (Set.mem_iUnion.mpr ⟨i, hn⟩)⟩

/-- `no-excessp#step3`. The Neumann interior
and chart conclusions give one polar carrier and a Borel separator on the closure. -/
theorem step3 {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (βp βm : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (hint : let U :
          Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := Subtype.val ⁻¹' (Ω : Set (Fin (k + 1) → ℝ));
      (∃ N ⊆ U, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        βp (U \ N) = 0 ∧ βm (U \ N) = 0) ∧ βp.restrict U ⟂ₘ βm.restrict U)
    (hchart : ∀ Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ),
      IsBoundaryChart Ω Ψ →
      let U : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := Subtype.val ⁻¹' Ψ.target
      (∃ N ⊆ U, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        βp (U \ N) = 0 ∧ βm (U \ N) = 0) ∧ βp.restrict U ⟂ₘ βm.restrict U) :
    (∃ N : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))), MeasurableSet N ∧
      IsPolar p (Subtype.val '' N) ∧ βp Nᶜ = 0 ∧ βm Nᶜ = 0) ∧ βp ⟂ₘ βm := by
  obtain ⟨m, Ψ, hcov, hΨ⟩ := eq_charts Ω hΩb hΩc hΩL
  let O : Option (Fin m) → Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))
    | none => Subtype.val ⁻¹' (Ω : Set (Fin (k + 1) → ℝ))
    | some i => Subtype.val ⁻¹' (Ψ i).target
  have hc : ∀ x, ∃ i, x ∈ O i := by
    intro x
    by_cases h : x.val ∈ (Ω : Set (Fin (k + 1) → ℝ))
    · exact ⟨none, h⟩
    · have hfr : x.val ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)) :=
        ⟨x.property, fun ha => h (interior_subset ha)⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hfr)
      exact ⟨some i, hi⟩
  have hm : ∀ i, MeasurableSet (O i) := by
    rintro (_ | i)
    · exact Ω.isOpen.measurableSet.preimage measurable_subtype_coe
    · exact (Ψ i).open_target.measurableSet.preimage measurable_subtype_coe
  have hl : ∀ i, (∃ N ⊆ O i, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
      βp (O i \ N) = 0 ∧ βm (O i \ N) = 0) ∧ βp.restrict (O i) ⟂ₘ βm.restrict (O i) := by
    rintro (_ | i)
    · exact hint
    · exact hchart (Ψ i) (hΨ i)
  constructor
  · choose N _ hN hpN hpos hneg using fun i => (hl i).1
    refine ⟨⋃ i, N i, MeasurableSet.iUnion hN, ?_, null_off_union βp O hc N hpos,
      null_off_union βm O hc N hneg⟩
    rw [Set.image_iUnion]
    refine le_antisymm (((A1 hp hpn).1.2.1 _ _).trans ?_) bot_le
    simp only [show ∀ i, capacity p (Subtype.val '' N i) = 0 from hpN, tsum_zero, le_refl]
  · have hs : ∀ i, ∃ E, MeasurableSet E ∧ βp (O i \ E) = 0 ∧ βm E = 0 := by
      intro i
      obtain ⟨E, hE, h1, h2⟩ := (hl i).2
      rw [Measure.restrict_apply hE] at h1
      rw [Measure.restrict_apply hE.compl] at h2
      refine ⟨Eᶜ ∩ O i, hE.compl.inter (hm i), measure_mono_null ?_ h1, h2⟩
      exact fun _ hx => ⟨Classical.byContradiction fun hn => hx.2 ⟨hn, hx.1⟩, hx.1⟩
    choose E hE hpos hneg using hs
    exact (show βm ⟂ₘ βp from ⟨⋃ i, E i, MeasurableSet.iUnion hE,
      measure_iUnion_null hneg, null_off_union βp O hc E hpos⟩).symm

end PLaplace.Paper.no_excessp

end
