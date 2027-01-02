/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Independence.Basic

/-!
# Independence from a law invariant under translations

Let `Y` and `R` be random variables, `R` with values in a group `G` that carries a left-invariant
probability `μ`. If the joint law of `(Y, R)` is unchanged when `R` is translated, then `R` has the
law `μ` and is independent of `Y`; so `R` is not a function of `Y`, unless `μ` is a `0`-`1` law.

## Main results

* `map_prod_eq_prod_of_forall_map_add_eq`, `indepFun_of_forall_map_add_eq`: the joint law is
  `law(Y) ⊗ μ`.
* `not_exists_measurable_comap_ae_eq_of_indepFun`: `R` has no `σ(Y)`-measurable version.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω β G : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace β] [MeasurableSpace G]
  {P : Measure Ω} {μ : Measure G}

/-- **Averaging over a group.** Let `μ` be a left-invariant probability measure on a measurable
group `G`. If, for every `c`, the pair `(Y, R + c)` has the law of `(Y, R)`, then `(Y, R)` has the
law `law(Y) ⊗ μ`. The proof averages the hypothesis over `c` with `μ` (Fubini). -/
theorem map_prod_eq_prod_of_forall_map_add_eq [AddGroup G] [MeasurableAdd₂ G]
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] {Y : Ω → β}
    {R : Ω → G} (hY : Measurable Y) (hR : Measurable R)
    (h : ∀ c, P.map (fun ω => (Y ω, R ω + c)) = P.map fun ω => (Y ω, R ω)) :
    P.map (fun ω => (Y ω, R ω)) = (P.map Y).prod μ := by
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  set S : Set (Ω × G) := {p | Y p.1 ∈ A ∧ R p.1 + p.2 ∈ B} with hSdef
  have hS : MeasurableSet S :=
    (hY.comp measurable_fst hA).inter ((hR.comp measurable_fst).add measurable_snd hB)
  have hYR : Measurable fun ω => (Y ω, R ω) := hY.prodMk hR
  have h1 : (P.prod μ) S = P (Y ⁻¹' A) * μ B := by
    rw [Measure.prod_apply hS]
    have e : ∀ ω, μ (Prod.mk ω ⁻¹' S) = (Y ⁻¹' A).indicator (fun _ => μ B) ω := fun ω => by
      by_cases hω : Y ω ∈ A
      · rw [indicator_of_mem (show ω ∈ Y ⁻¹' A from hω)]
        have e' : Prod.mk ω ⁻¹' S = (fun c => R ω + c) ⁻¹' B := by
          ext c
          simp [hSdef, hω]
        rw [e', ← Measure.map_apply (measurable_const_add (R ω)) hB, map_add_left_eq_self]
      · rw [indicator_of_notMem (show ω ∉ Y ⁻¹' A from hω)]
        have e' : Prod.mk ω ⁻¹' S = ∅ := by
          ext c
          simp [hSdef, hω]
        rw [e', measure_empty]
    simp_rw [e]
    rw [lintegral_indicator_const (hY hA), mul_comm]
  have h2 : (P.prod μ) S = P.map (fun ω => (Y ω, R ω)) (A ×ˢ B) := by
    rw [Measure.prod_apply_symm hS]
    have e : ∀ c, P ((fun ω => (ω, c)) ⁻¹' S) = P.map (fun ω => (Y ω, R ω)) (A ×ˢ B) :=
      fun c => by
        rw [← h c, Measure.map_apply (hY.prodMk (hR.add_const c)) (hA.prod hB)]
        rfl
    simp_rw [e]
    rw [lintegral_const, measure_univ, mul_one]
  rw [← h2, h1, Measure.map_apply hY hA]

/-- **Averaging over a group, independence form**: under the hypotheses of
`map_prod_eq_prod_of_forall_map_add_eq`, `R` has the law `μ` and is independent of `Y`. -/
theorem indepFun_of_forall_map_add_eq [AddGroup G] [MeasurableAdd₂ G]
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] {Y : Ω → β}
    {R : Ω → G} (hY : Measurable Y) (hR : Measurable R)
    (h : ∀ c, P.map (fun ω => (Y ω, R ω + c)) = P.map fun ω => (Y ω, R ω)) :
    IndepFun Y R P ∧ P.map R = μ := by
  have hprod := map_prod_eq_prod_of_forall_map_add_eq (μ := μ) hY hR h
  have hR' : P.map R = μ := by
    have e := congrArg Measure.snd hprod
    rwa [Measure.snd_map_prodMk hY, Measure.snd_prod] at e
  refine ⟨(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hR.aemeasurable).2 ?_, hR'⟩
  rw [hR', hprod]

/-- **No version measurable for `Y`.** If `R` is independent of `Y` and its law `μ` takes a
value other than `0` and `1`, then `R` is not almost surely equal to a `σ(Y)`-measurable
function. -/
theorem not_exists_measurable_comap_ae_eq_of_indepFun [IsProbabilityMeasure P] {Y : Ω → β}
    {R : Ω → G} (hR : Measurable R) (hind : IndepFun Y R P) (hlaw : P.map R = μ)
    (hμ : ∃ B, MeasurableSet B ∧ μ B ≠ 0 ∧ μ B ≠ 1) :
    ¬ ∃ g : Ω → G, Measurable[MeasurableSpace.comap Y inferInstance] g ∧ g =ᵐ[P] R := by
  rintro ⟨g, hg, hgR⟩
  obtain ⟨B, hB, h0, h1⟩ := hμ
  have hgind : IndepFun g R P := indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht => by
    obtain ⟨u, hu, hue⟩ := hg hs
    rw [← hue]
    exact hind.measure_inter_preimage_eq_mul u t hu ht
  have hRR : IndepFun R R P := hgind.congr hgR (ae_eq_refl R)
  have e := hRR.measure_inter_preimage_eq_mul B B hB hB
  rw [inter_self, ← Measure.map_apply hR hB, hlaw] at e
  have hne : μ B ≠ ∞ := by
    rw [← hlaw]
    exact measure_ne_top _ _
  exact h1 ((ENNReal.mul_eq_left h0 hne).1 e.symm)

end ProbabilityTheory
