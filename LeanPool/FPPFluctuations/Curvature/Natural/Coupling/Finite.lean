/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Natural.Coupling.Transition
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Successive conditional quantile updates on a finite list of independent weights. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open FPPLattice

private noncomputable def couplingSplit (n : ℕ) (β : Type*) [MeasurableSpace β] :
    (Fin (n + 1) → β) ≃ᵐ (Fin n → β) × β :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => β) (Fin.last n)).trans MeasurableEquiv.prodComm

private theorem couplingSplit_preserving {β : Type*} [MeasurableSpace β] (n : ℕ)
    (ρ : Measure β) [SigmaFinite ρ] :
    MeasurePreserving (couplingSplit n β) (Measure.pi (fun _ : Fin (n + 1) => ρ))
      ((Measure.pi (fun _ : Fin n => ρ)).prod ρ) :=
  Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _ => ρ) (Fin.last n))

private theorem couplingSplit_symm_mono {β : Type*} [Preorder β] [MeasurableSpace β] (n : ℕ) :
    Monotone (couplingSplit n β).symm := by
  intro a b hab
  change ∀ j, Fin.insertNth (α := fun _ => β) (Fin.last n) a.2 a.1 j ≤
    Fin.insertNth (α := fun _ => β) (Fin.last n) b.2 b.1 j
  rw [Fin.forall_iff_succAbove (Fin.last n)]
  simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
    (show a.2 ≤ b.2 ∧ (∀ j, a.1 j ≤ b.1 j) from ⟨hab.2, fun j => hab.1 j⟩)

/-- An antitone probability density on a finite product can be sampled by lowering each paired
input weight, using the associated independent uniform at each step. -/
theorem exists_coupling_fin (F : Measure ℝ≥0) [IsProbabilityMeasure F] (n : ℕ)
    (g : (Fin n → ℝ≥0) → ℝ≥0∞) (hg : Measurable g) (ha : Antitone g)
    (hnorm : (∫⁻ v, g v ∂Measure.pi (fun _ : Fin n => F)) = 1) :
    ∃ T : (Fin n → ℝ≥0 × unitInterval) → (Fin n → ℝ≥0),
      Measurable T ∧ (∀ q i, T q i ≤ (q i).1) ∧
        (Measure.pi (fun _ : Fin n => F.prod (volume : Measure unitInterval))).map T =
          (Measure.pi (fun _ : Fin n => F)).withDensity g := by
  let ρ := F.prod (volume : Measure unitInterval)
  induction n with
  | zero =>
    let x : Fin 0 → ℝ≥0 := 0
    have hπ : Measure.pi (fun _ : Fin 0 => F) = Measure.dirac x := Measure.pi_of_empty _ _
    have hx : g x = 1 := by rwa [hπ, lintegral_dirac' x hg] at hnorm
    refine ⟨fun _ => x, measurable_const, fun _ i => Fin.elim0 i, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, hπ, dirac_withDensity' hg, hx, one_smul]
  | succ n ih =>
    let e := couplingSplit n ℝ≥0
    let d := couplingSplit n (ℝ≥0 × unitInterval)
    let μ := Measure.pi (fun _ : Fin n => F)
    let f := g ∘ e.symm
    have hf : Measurable f := hg.comp e.symm.measurable
    have hfa : Antitone f := ha.comp_monotone (couplingSplit_symm_mono n)
    have hμ : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => F)) (μ.prod F) :=
      couplingSplit_preserving n F
    have hd := couplingSplit_preserving n ρ
    have hmass : (∫⁻ p, f p ∂μ.prod F) = 1 :=
      ((hμ.symm e).lintegral_comp hg).trans hnorm
    have hp : (∫⁻ p, intPrefixDensity F f p ∂μ) = 1 :=
      (int_prefix_density_mass μ hf).symm.trans hmass
    obtain ⟨T, hT, hle, hmap⟩ :=
      ih _ (int_measurable_prefix_density hf) (int_prefix_density_antitone hfa) hp
    let next : (Fin n → ℝ≥0 × unitInterval) × (ℝ≥0 × unitInterval) →
        (Fin n → ℝ≥0) × ℝ≥0 := couplingStep F f ∘ Prod.map T id
    have hnext : Measurable next := (measurable_couplingStep F hf).comp (hT.prodMap measurable_id)
    refine ⟨e.symm ∘ next ∘ d, e.symm.measurable.comp (hnext.comp d.measurable), ?_, ?_⟩
    · intro q j
      have heq : e (fun i => (q i).1) = ((fun i => ((d q).1 i).1), (d q).2.1) := rfl
      have hstep : next (d q) ≤ e (fun i => (q i).1) := by
        rw [heq]
        exact ⟨hle (d q).1, couplingStep_snd_le F hf hfa (T (d q).1, (d q).2)⟩
      have hr := couplingSplit_symm_mono n hstep
      exact (e.symm_apply_apply _ ▸ hr) j
    · rw [← Measure.map_map e.symm.measurable (hnext.comp d.measurable),
        ← Measure.map_map hnext d.measurable, hd.map_eq]
      change (((Measure.pi (fun _ : Fin n => ρ)).prod ρ).map
        (couplingStep F f ∘ Prod.map T id)).map e.symm = _
      rw [← Measure.map_map (measurable_couplingStep F hf) (hT.prodMap measurable_id),
        ← Measure.map_prod_map _ _ hT measurable_id, hmap, Measure.map_id,
        map_couplingStep F μ hf (hmass.trans_ne ENNReal.one_ne_top),
        coupling_map_withDensity _ e.symm.measurable hg, (hμ.symm e).map_eq]

end FPPCurvature
