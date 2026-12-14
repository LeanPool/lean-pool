/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! Mark mass on an exceptional event and at the sites that fail the radius tests. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

/-- Sitewise witness sets obtained by retaining positive mass sites that pass the tests.
The discarded mass is bounded using a second moment and the expected count of failed sites. -/
theorem good_mass_witness {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Finset ι) (mass : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (mass i)) (hn : ∀ i ω, 0 ≤ mass i ω)
    (E : Set Ω) (hE : MeasurableSet E) (B : Ω → Finset ι)
    (hB : ∀ i, MeasurableSet {ω | i ∈ B ω})
    (hcount : Measurable (fun ω => ((B ω).card : ℝ≥0∞)))
    (K a : ℝ) (ha : 0 < a)
    (hcap : ∀ ω ∈ E, ∀ i ∈ S, i ∈ B ω → mass i ω ≤ K)
    (hI : Integrable (fun ω => (∑ i ∈ S, mass i ω) ^ 2) P) :
    ∃ G : ι → Set Ω, (∀ i, MeasurableSet (G i)) ∧
      (∀ i ω, ω ∈ G i → ω ∈ E ∧ i ∉ B ω ∧ 0 < mass i ω) ∧
      ∑ i ∈ S, ∫⁻ ω in (G i)ᶜ, ENNReal.ofReal (mass i ω) ∂P ≤
        ENNReal.ofReal a * P Eᶜ +
          ENNReal.ofReal (a⁻¹ * ∫ ω, (∑ i ∈ S, mass i ω) ^ 2 ∂P) +
          ENNReal.ofReal K * ∫⁻ ω, ((B ω).card : ℝ≥0∞) ∂P := by
  classical
  let G (i : ι) : Set Ω := E ∩ {ω | i ∉ B ω} ∩ {ω | 0 < mass i ω}
  have hG (i : ι) : MeasurableSet (G i) :=
    (hE.inter (hB i).compl).inter (measurableSet_lt measurable_const (hm i))
  refine ⟨G, hG, fun i ω hω => ⟨hω.1.1, hω.1.2, hω.2⟩, ?_⟩
  let f (ω : Ω) : ℝ := ∑ i ∈ S, mass i ω
  have hf : Measurable f := Finset.measurable_sum S (fun i _ => hm i)
  have hfpos ω : 0 ≤ f ω := Finset.sum_nonneg fun i _ => hn i ω
  have hsplit (ω : Ω) :
      ∑ i ∈ S, (G i)ᶜ.indicator (fun ω => ENNReal.ofReal (mass i ω)) ω ≤
        Eᶜ.indicator (fun _ => ENNReal.ofReal a) ω +
          ENNReal.ofReal (a⁻¹ * f ω ^ 2) + ENNReal.ofReal K * (B ω).card := by
    by_cases he : ω ∈ E
    · have hterms (i : ι) (hi : i ∈ S) :
          (G i)ᶜ.indicator (fun ω => ENNReal.ofReal (mass i ω)) ω ≤
            if i ∈ B ω then ENNReal.ofReal K else 0 := by
        by_cases hb : i ∈ B ω
        · rw [ite_eq_left hb]
          by_cases hgi : ω ∈ (G i)ᶜ
          · rw [Set.indicator_of_mem hgi]
            exact ENNReal.ofReal_le_ofReal (hcap ω he i hi hb)
          · rw [Set.indicator_of_notMem hgi]
            exact zero_le
        · rw [ite_eq_right hb]
          by_cases hp : 0 < mass i ω
          · exact le_of_eq (Set.indicator_of_notMem (not_not_intro (show ω ∈ G i from ⟨⟨he,hb⟩,hp⟩))
          _)
          · by_cases hg : ω ∈ (G i)ᶜ
            · rw [Set.indicator_of_mem hg, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp)]
            · rw [Set.indicator_of_notMem hg]
      calc
        _ ≤ ∑ i ∈ S, if i ∈ B ω then ENNReal.ofReal K else 0 := Finset.sum_le_sum hterms
        _ = ENNReal.ofReal K * ↑(S.filter (· ∈ B ω)).card := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ENNReal.ofReal K * (B ω).card :=
          mul_le_mul_right (Nat.cast_le.mpr (Finset.card_le_card fun i hi => (Finset.mem_filter.mp
          hi).2)) _
        _ ≤ _ := le_add_left le_rfl
    · have hs : ∑ i ∈ S, (G i)ᶜ.indicator (fun ω => ENNReal.ofReal (mass i ω)) ω ≤
          ENNReal.ofReal (f ω) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hn i ω]
        exact Finset.sum_le_sum fun i _ => Set.indicator_le_self _ _ _
      rw [Set.indicator_of_mem (show ω ∈ Eᶜ from he)]
      have hy : f ω ≤ a + a⁻¹ * f ω ^ 2 := by
        calc
          f ω ≤ (a ^ 2 + f ω ^ 2) / a := by
            apply (le_div_iff₀ ha).mpr
            nlinarith only [sq_nonneg (a - f ω), mul_nonneg ha.le (hfpos ω)]
          _ = _ := by field_simp
      refine hs.trans ((ENNReal.ofReal_le_ofReal hy).trans ?_)
      rw [ENNReal.ofReal_add ha.le (by positivity)]
      exact le_self_add
  simp_rw [← lintegral_indicator (hG _).compl]
  rw [← lintegral_finsetSum S (fun i _ => (hm i).ennreal_ofReal.indicator (hG i).compl)]
  refine (lintegral_mono hsplit).trans_eq ?_
  have hm₁ : Measurable (Eᶜ.indicator (fun _ => ENNReal.ofReal a)) :=
    measurable_const.indicator hE.compl
  have hm₂ : Measurable (fun ω => ENNReal.ofReal (a⁻¹ * f ω ^ 2)) :=
    ((hf.pow_const 2).const_mul a⁻¹).ennreal_ofReal
  rw [lintegral_add_left (f := fun ω => Eᶜ.indicator (fun _ => ENNReal.ofReal a) ω +
      ENNReal.ofReal (a⁻¹ * f ω ^ 2)) (hm₁.add hm₂),
    lintegral_add_left hm₁, lintegral_indicator hE.compl, lintegral_const,
    Measure.restrict_apply_univ,
    lintegral_const_mul _ hcount]
  congr 2
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul a⁻¹)
    (Filter.Eventually.of_forall fun _ => by positivity), integral_const_mul]

end FPPCurvature
