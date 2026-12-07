/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.FourHostCriticalNullLow
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # High Critical Values Borel

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic.HighCriticalValuesBorel
open Set Module MeasureTheory MeasureTheory.Measure RecurrenceCountableAtlas
  FourHostOriginalFitSections FourHostCriticalNullLow

private theorem surjective_open (m k : ℕ) :
    IsOpen {L : Coord m →L[ℝ] Coord k | Function.Surjective L} := by
  have he : {L : Coord m →L[ℝ] Coord k | Function.Surjective L} =
      {L : Coord m →L[ℝ] Coord k | (k : Cardinal) ≤ L.toLinearMap.rank} := by
    ext L
    change Function.Surjective L ↔ (k : Cardinal) ≤ Module.rank ℝ (LinearMap.range L.toLinearMap)
    rw [← Module.finrank_eq_rank, Nat.cast_le]
    constructor
    · intro hs
      rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fin_fun]
    · intro h
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      have hle := Submodule.finrank_le (LinearMap.range L.toLinearMap)
      exact le_antisymm (by simpa only [Module.finrank_fin_fun] using hle) h
  rw [he]
  exact isOpen_setOfPred_nat_le_rank k

/-- For analytic maps on open Euclidean charts, even the critical-value
image itself (not a completion or a measurable superset) is σ-compact. -/
theorem actual_critical_image_sigmaCompact {m k} {W : Set (Coord m)} {F : Coord m → Coord k}
    (hW : IsOpen W) (hF : AnalyticOnNhd ℝ F W) :
    IsSigmaCompact (F '' {z ∈ W | ¬ Function.Surjective (fderiv ℝ F z)}) := by
  let V := W ∩ (fderiv ℝ F) ⁻¹' {L : Coord m →L[ℝ] Coord k | Function.Surjective L}
  have hV : IsOpen V := hF.fderiv.continuousOn.isOpen_inter_preimage hW (surjective_open m k)
  let C := {z ∈ W | ¬ Function.Surjective (fderiv ℝ F z)}
  have hC : IsLocallyClosed C := by
    refine ⟨W,Vᶜ,hW,hV.isClosed_compl,?_⟩
    ext x
    change (_ ∧ _) ↔ _ ∧ ¬ (_ ∧ _)
    tauto
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  have hc : IsSigmaCompact C := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  exact hc.image_of_continuousOn (hF.continuousOn.mono (fun _ hx => hx.1))

/-- For the very same low-null-hull atlas, the exact unresolved high-chart
critical union is Borel, σ-compact and defined before choosing a measured fit. -/
theorem four_host_section_with_borel_high_critical_obstruction {U : Set (Coord 8)}
    (hU : IsOpen U) (Y : Fin 13 → Coord 8 → ℝ) (hY : ∀ j, AnalyticOnNhd ℝ (Y j) U)
    (μ : Measure (Coord 4)) [IsAddHaarMeasure μ] :
    ∃ (N H : Set (Coord 4)), MeasurableSet N ∧ μ N = 0 ∧ IsSigmaCompact H ∧ MeasurableSet H ∧
      (∃ (A : Set (Set (Coord 8))), A.Countable ∧ ⋃₀ A = fits U Y ∧
        ∃ (m : A → ℕ) (W : (i : A) → Set (Coord (m i))) (φ : (i : A) → Coord (m i) → Coord 8),
          (∀ i, m i ≤ 8 ∧ IsOpen (W i) ∧ AnalyticOnNhd ℝ (φ i) (W i) ∧ φ i '' W i = i.val) ∧
          H = ⋃ i : {j : A // 4 < m j}, (host ∘ φ i.val) ''
            {z ∈ W i.val | ¬ Function.Surjective (fderiv ℝ (host ∘ φ i.val) z)}) ∧
      ∀ x ∈ fits U Y, host x ∉ N → host x ∉ H →
        ∃ (B : Set (Coord 4)) (σ : Coord 4 → Coord 8), IsOpen B ∧ host x ∈ B ∧
          AnalyticOnNhd ℝ σ B ∧ σ (host x) = x ∧ ∀ s ∈ B, σ s ∈ fits U Y ∧ host (σ s) = s := by
  classical
  obtain ⟨A,hAc,hunion,m,W,φ,hcharts,N,hNm,hNz,_,hfit⟩ :=
    original_fit_section_modulo_high_dimensional_critical_values hU Y hY μ
  let : Countable A := hAc.to_subtype
  let I := {j : A // 4 < m j}
  let J (i : I) := (host ∘ φ i.val) '' {z ∈ W i.val | ¬ Function.Surjective (fderiv ℝ (host ∘ φ
    i.val) z)}
  let H := ⋃ i : I, J i
  have hH : IsSigmaCompact H := by
    apply isSigmaCompact_iUnion
    intro i
    apply actual_critical_image_sigmaCompact (hcharts i.val).2.1
    intro z hz
    have hh : AnalyticAt ℝ host (φ i.val z) := by
      apply analyticAt_pi_iff.mpr
      intro j
      exact (ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd 4 j) : Coord 8 →L[ℝ] ℝ).analyticAt (φ
        i.val z)
    exact hh.comp ((hcharts i.val).2.2.1 z hz)
  have hHm : MeasurableSet H := by
    obtain ⟨K,hK,he⟩ := hH
    rw [← he]
    exact MeasurableSet.iUnion (fun n => (hK n).measurableSet)
  refine ⟨N,H,hNm,hNz,hH,hHm,⟨A,hAc,hunion,m,W,φ,hcharts,rfl⟩,?_⟩
  intro x hx hn hh
  rcases hfit x hx hn with ⟨i,hi,hic⟩ | hs
  · exact (hh (mem_iUnion.mpr ⟨⟨i,hi⟩,hic⟩)).elim
  · exact hs

end C179Analytic.HighCriticalValuesBorel
