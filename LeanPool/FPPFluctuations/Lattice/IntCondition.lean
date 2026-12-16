/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import LeanPool.FPPFluctuations.Lattice.IntCondition.Covariance
import LeanPool.FPPFluctuations.Lattice.IntCondition.Product

/-!
# Monotone coupling for local decreasing events

Successive conditional weights are obtained by integrating out the unseen coordinates.
The same uniform samples each original weight and the corresponding conditional weight.
-/

public noncomputable section

open MeasureTheory Set Function
open scoped NNReal ENNReal

namespace FPPLattice

private theorem map_densityLaw_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {g : β → ℝ≥0∞} (hg : Measurable g) :
    (intDensityLaw μ (g ∘ e)).map e = intDensityLaw ν g := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, intDensityLaw, intDensityLaw,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  rw [show (∫⁻ a, (g ∘ e) a ∂μ) = ∫⁻ b, g b ∂ν from he.lintegral_comp hg,
    show (∫⁻ a in e ⁻¹' s, (g ∘ e) a ∂μ) = ∫⁻ b in s, g b ∂ν
      from he.setLIntegral_comp_preimage hs hg]

private theorem transport_density_coupling {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Preorder α] [Preorder β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (hmono : Monotone e) (horder : MeasurableSet {z : β × β | z.2 ≤ z.1})
    {g : β → ℝ≥0∞} (hg : Measurable g)
    (J : Measure (α × α)) [IsProbabilityMeasure J]
    (hfst : J.map Prod.fst = μ) (hsnd : J.map Prod.snd = intDensityLaw μ (g ∘ e))
    (hord : ∀ᵐ z ∂J, z.2 ≤ z.1) :
    ∃ K : Measure (β × β), IsProbabilityMeasure K ∧ K.map Prod.fst = ν ∧
      K.map Prod.snd = intDensityLaw ν g ∧ (∀ᵐ z ∂K, z.2 ≤ z.1) := by
  have hm := e.measurable.prodMap e.measurable
  let K := J.map (Prod.map e e)
  have hK : IsProbabilityMeasure K :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm]
    change J.map (e ∘ Prod.fst) = ν
    rw [← Measure.map_map e.measurable measurable_fst, hfst, he.map_eq]
  · rw [Measure.map_map measurable_snd hm]
    change J.map (e ∘ Prod.snd) = intDensityLaw ν g
    rw [← Measure.map_map e.measurable measurable_snd, hsnd,
      map_densityLaw_equiv e he hg]
  · rw [ae_map_iff hm.aemeasurable horder]
    exact hord.mono (fun _ hz => hmono hz)

private theorem measurable_pi_order {ι : Type*} [Countable ι] :
    MeasurableSet {z : (ι → ℝ≥0) × (ι → ℝ≥0) | z.2 ≤ z.1} := by
  rw [show {z : (ι → ℝ≥0) × (ι → ℝ≥0) | z.2 ≤ z.1} =
      ⋂ i : ι, {z | z.2 i ≤ z.1 i} by ext z; simp [Pi.le_def]]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)

private theorem fin_density_coupling (F : Measure ℝ≥0) [IsProbabilityMeasure F] (n : ℕ)
    (g : (Fin n → ℝ≥0) → ℝ≥0∞) (hg : Measurable g) (hb : ∀ x, g x ≤ 1)
    (ha : Antitone g) (hpos : (∫⁻ x, g x ∂Measure.pi (fun _ : Fin n => F)) ≠ 0) :
    ∃ J : Measure ((Fin n → ℝ≥0) × (Fin n → ℝ≥0)), IsProbabilityMeasure J ∧
      J.map Prod.fst = Measure.pi (fun _ : Fin n => F) ∧
      J.map Prod.snd = intDensityLaw (Measure.pi (fun _ : Fin n => F)) g ∧
      (∀ᵐ z ∂J, z.2 ≤ z.1) := by
  induction n with
  | zero =>
    let x : Fin 0 → ℝ≥0 := 0
    have hπ : Measure.pi (fun _ : Fin 0 => F) = Measure.dirac x := Measure.pi_of_empty _ _
    have hp : g x ≠ 0 := by rwa [hπ, lintegral_dirac' x hg] at hpos
    have hfin : g x ≠ ∞ := ((hb x).trans_lt ENNReal.one_lt_top).ne
    refine ⟨Measure.dirac (x, x), inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.map_dirac' measurable_fst, hπ]
    · rw [Measure.map_dirac' measurable_snd, hπ, intDensityLaw, lintegral_dirac' x hg,
        dirac_withDensity' hg, smul_smul, ENNReal.inv_mul_cancel hp hfin, one_smul]
    · exact ae_of_all _ (fun z i => Fin.elim0 i)
  | succ n ih =>
    let i := Fin.last n
    let e : (Fin (n + 1) → ℝ≥0) ≃ᵐ (Fin n → ℝ≥0) × ℝ≥0 :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ≥0) i).trans MeasurableEquiv.prodComm
    let μ := Measure.pi (fun _ : Fin n => F)
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => F)) (μ.prod F) :=
      Measure.measurePreserving_swap.comp
        (measurePreserving_piFinSuccAbove (fun _ => F) i)
    have hm : Monotone e.symm := by
      intro a b hab
      change ∀ j, Fin.insertNth (α := fun _ => ℝ≥0) i a.2 a.1 j ≤
        Fin.insertNth (α := fun _ => ℝ≥0) i b.2 b.1 j
      rw [Fin.forall_iff_succAbove i]
      simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
        (show a.2 ≤ b.2 ∧ (∀ j, a.1 j ≤ b.1 j) from ⟨hab.2, fun j => hab.1 j⟩)
    let f := g ∘ e.symm
    have hf : Measurable f := hg.comp e.symm.measurable
    have hfb : ∀ p, f p ≤ 1 := fun p => hb (e.symm p)
    have hfa : Antitone f := ha.comp_monotone hm
    have hp : (∫⁻ x, intPrefixDensity F f x ∂μ) ≠ 0 := by
      rw [← int_prefix_density_mass μ hf]
      exact (he.symm e).lintegral_comp hg ▸ hpos
    obtain ⟨J, hJ, hfst, hsnd, hord⟩ := ih _ (int_measurable_prefix_density hf)
      (int_prefix_density_le_one hfb) (int_prefix_density_antitone hfa) hp
    obtain ⟨K, hK, hkfst, hksnd, hkord⟩ :=
      int_extend_density_coupling measurable_pi_order μ hf hfb hfa J hfst hsnd hord
    exact transport_density_coupling e.symm (he.symm e) hm measurable_pi_order hg
      K hkfst hksnd hkord

/-- A positive-probability decreasing event on finitely many independent weights can be
conditioned on by lowering the original weights in a joint realization. -/
theorem int_exists_ordered_conditioning_coupling {ι : Type*} [Fintype ι]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (A : Set (ι → ℝ≥0))
    (hA : MeasurableSet A) (hlower : IsLowerSet A)
    (hpos : 0 < Measure.pi (fun _ : ι => F) A) :
    ∃ J : Measure ((ι → ℝ≥0) × (ι → ℝ≥0)), IsProbabilityMeasure J ∧
      J.map Prod.fst = Measure.pi (fun _ : ι => F) ∧
      J.map Prod.snd = (Measure.pi (fun _ : ι => F) A)⁻¹ •
        (Measure.pi (fun _ : ι => F)).restrict A ∧
      (∀ᵐ z ∂J, z.2 ≤ z.1) := by
  classical
  let k := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ≥0) k
  let g : (ι → ℝ≥0) → ℝ≥0∞ := A.indicator 1
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (Fintype.card ι) => F))
      (Measure.pi (fun _ : ι => F)) := measurePreserving_piCongrLeft (fun _ => F) k
  have hm : Monotone e := by
    intro x y h i
    obtain ⟨j, rfl⟩ := k.surjective i
    simpa only [e, MeasurableEquiv.piCongrLeft_apply_apply] using h j
  have hg : Measurable g := measurable_const.indicator hA
  have hgb : ∀ x, g x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le) x
  have hga : Antitone g := by
    intro x y hxy
    by_cases hy : y ∈ A
    · simp [g, hy, hlower hxy hy]
    · simp [g, hy]
  have hmass : (∫⁻ x, g x ∂Measure.pi (fun _ : ι => F)) =
      Measure.pi (fun _ : ι => F) A := lintegral_indicator_one hA
  have hp : (∫⁻ x, (g ∘ e) x ∂Measure.pi (fun _ : Fin (Fintype.card ι) => F)) ≠ 0 := by
    change (∫⁻ x, g (e x) ∂Measure.pi (fun _ : Fin (Fintype.card ι) => F)) ≠ 0
    rw [he.lintegral_comp hg, hmass]
    exact hpos.ne'
  obtain ⟨J, hJ, hfst, hsnd, hord⟩ := fin_density_coupling F _ _ (hg.comp e.measurable)
    (fun p => hgb (e p)) (hga.comp_monotone hm) hp
  obtain ⟨K, hK, hkfst, hksnd, hkord⟩ :=
    transport_density_coupling e he hm measurable_pi_order hg J hfst hsnd hord
  rw [intDensityLaw, hmass, withDensity_indicator_one hA] at hksnd
  exact ⟨K, hK, hkfst, hksnd, hkord⟩

end FPPLattice
