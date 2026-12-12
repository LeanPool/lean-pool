/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16ActualCountPGFNatIndex
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16BernoulliPrefixNoGap
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16BernoulliPrefixLimitPGF
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16PGFCoeffUnique

/-! # Eq16 Original Count Mass Structure -/

public section
noncomputable section
open Set Filter MeasureTheory C182Fredholm
open scoped Pointwise Topology

namespace C181Broader

/-- Interval support and discrete log concavity of the actual observed
original physical aperture count in frozen Eq. (16), not only of an
auxiliary Bernoulli sequence or its approximants. No pressure premise. -/
theorem eq16_original_count_mass_logConcave_interval {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R : ℝ} (hR : 0 ≤ R)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → Finset (PhysicalSpace d)) (hN : AEMeasurable (fun ω => (S ω).card) P)
    (law : CampbellWindow.IsOrderedDeterminantal P S
      (volume.restrict (R • A)) (eq10AngularCountKernel F)) :
    let ρ := Measure.map (fun ω => (S ω).card) P
    IsProbabilityMeasure ρ ∧
    (∀ k : ℕ, ρ.real {k} * ρ.real {k + 2} ≤ (ρ.real {k + 1})^2) ∧
    ∀ i k j : ℕ, i ≤ k → k ≤ j → 0 < ρ.real {i} → 0 < ρ.real {j} → 0 < ρ.real {k} := by
  intro ρ
  obtain ⟨_, _, eigen, _, hEigen, hSumm, hNativePGF⟩ :=
    eq16_original_count_pgf_native_spectrum A F hA hF hR P S hN law
  obtain ⟨hPr, emb, hSummP, h01, hPGF⟩ :=
    eq16_actual_count_pgf_nat_index eigen (fun i => (hEigen i).1) (fun i => (hEigen i).2)
      hSumm ρ hNativePGF
  let p := Function.extend (fun i => emb i) (fun i : Function.support eigen => eigen i.val) 0
  have hp₀ (i : ℕ) : 0 ≤ p i := (h01 i).1
  have hp₁ (i : ℕ) : p i ≤ 1 := (h01 i).2
  obtain ⟨q, hq, hBounds, hLC⟩ := eq16_bernoulli_prefix_coeff_limit p hp₀ hp₁ hSummP
  let : IsProbabilityMeasure ρ := hPr
  let bs (k : ℕ) := ρ.real {k}
  have hb (k : ℕ) : 0 ≤ bs k ∧ bs k ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hEq : q = bs := by
    apply eq16_pgf_coeff_unique q bs hBounds hb
    intro z hz₀ hz₁
    have hz := hPGF z hz₀.le hz₁.le
    exact eq16_bernoulli_prefix_limit_pgf_natural p q hp₀ hp₁ hBounds hq ρ hz₀.le hz₁ hz.1 hz.2
  refine ⟨hPr, ?_, ?_⟩
  · simpa only [hEq] using hLC
  · intro i k j hi hj hqi hqj
    have hn := eq16_bernoulli_prefix_limit_noGap p q hp₀ hp₁ hSummP hq hi hj
      (by simpa only [hEq] using hqi) (by simpa only [hEq] using hqj)
    simpa only [hEq] using hn

end C181Broader
