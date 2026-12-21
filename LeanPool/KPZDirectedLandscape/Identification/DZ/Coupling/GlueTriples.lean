/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.Glue

/-!
# Gluing two copies of a triple

`exists_glue_triples`: for a law `α` of triples `(R, L, M)` and readouts `f`, `g` with the same law,
glue a copy `ω = (R, L, M)` to a copy `ω' = (R', L', M')` along `f ω = g ω'` and keep `(R, L', M)`.
This is the coupling of Dauvergne–Zhang (arXiv:2412.13032, proof of Proposition 3.9).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

variable {A B W Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] [MeasurableSpace W]
  [StandardBorelSpace W] [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Glue two copies of a triple along readouts with the same law and keep `(R, L', M)`. -/
theorem exists_glue_triples {α : Measure (A × B × B)} [IsProbabilityMeasure α]
    {f g : A × B × B → W} (hf : Measurable f) (hg : Measurable g) (hfg : α.map f = α.map g)
    {I J : A × B × B → Y} (hI : Measurable I) (hJ : Measurable J)
    (hA : ∀ ω ω', f ω = g ω' → ω.1 = ω'.1)
    (hIe : ∀ ω ω', f ω = g ω' → I (ω.1, ω'.2.1, ω.2.2) = I ω)
    (hJe : ∀ ω ω', f ω = g ω' → J (ω.1, ω'.2.1, ω.2.2) = J ω')
    {G G' : Set (A × B × B)} (hgood : ∀ ω ∈ G, ∀ ω' ∈ G', f ω = g ω' → I ω = J ω') :
    ∃ γ : Measure (A × B × B), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = α.map Prod.fst ∧
      γ.map (fun ω => ω.2.1) = α.map (fun ω => ω.2.1) ∧
      γ.map (fun ω => ω.2.2) = α.map (fun ω => ω.2.2) ∧
      γ.map (fun ω => (ω.1, I ω)) = α.map (fun ω => (ω.1, I ω)) ∧
      γ.map (fun ω => (ω.1, J ω)) = α.map (fun ω => (ω.1, J ω)) ∧
      γ {ω | I ω ≠ J ω} ≤ α Gᶜ + α G'ᶜ := by
  obtain ⟨γ₀, hγ₀, hfst, hsnd, hglue⟩ := exists_coupling_glue hf hg hfg
  set Ψ : (A × B × B) × (A × B × B) → A × B × B := fun p => (p.1.1, p.2.2.1, p.1.2.2)
  have hΨ : Measurable Ψ := by fun_prop
  have m1 : Measurable fun ω : A × B × B => ω.2.1 := by fun_prop
  have m2 : Measurable fun ω : A × B × B => ω.2.2 := by fun_prop
  have mI : Measurable fun ω : A × B × B => (ω.1, I ω) := measurable_fst.prodMk hI
  have mJ : Measurable fun ω : A × B × B => (ω.1, J ω) := measurable_fst.prodMk hJ
  refine ⟨γ₀.map Ψ, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΨ, ← hfst, Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [Measure.map_map m1 hΨ, ← hsnd, Measure.map_map m1 measurable_snd]
    rfl
  · rw [Measure.map_map m2 hΨ, ← hfst, Measure.map_map m2 measurable_fst]
    rfl
  · rw [Measure.map_map mI hΨ, ← hfst, Measure.map_map mI measurable_fst]
    refine Measure.map_congr ?_
    filter_upwards [hglue] with p hp
    exact Prod.ext rfl (hIe _ _ hp)
  · rw [Measure.map_map mJ hΨ, ← hsnd, Measure.map_map mJ measurable_snd]
    refine Measure.map_congr ?_
    filter_upwards [hglue] with p hp
    exact Prod.ext (hA _ _ hp) (hJe _ _ hp)
  · have hne : MeasurableSet {ω | I ω ≠ J ω} := (measurableSet_eq_fun hI hJ).compl
    rw [Measure.map_apply hΨ hne]
    have hsub : Ψ ⁻¹' {ω | I ω ≠ J ω} ≤ᵐ[γ₀] (Prod.fst ⁻¹' Gᶜ ∪ Prod.snd ⁻¹' G'ᶜ : Set _) := by
      filter_upwards [hglue] with p hp hne
      by_contra hc
      have h1 : p.1 ∈ G := by_contra fun h => hc (Or.inl h)
      have h2 : p.2 ∈ G' := by_contra fun h => hc (Or.inr h)
      exact hne ((hIe _ _ hp).trans ((hgood _ h1 _ h2 hp).trans (hJe _ _ hp).symm))
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · rw [← hfst]; exact Measure.le_map_apply measurable_fst.aemeasurable _
    · rw [← hsnd]; exact Measure.le_map_apply measurable_snd.aemeasurable _

end KPZIdentification.DZ.Coupling

end
