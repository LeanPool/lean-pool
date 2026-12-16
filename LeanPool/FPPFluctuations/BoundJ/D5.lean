/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.RegionalDensity
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Resampling.ConditionalPair
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Resampling.Sigma

/-!
# D5: simultaneous agreement off the replaced region (BOUNDJ.md §1)

Lands with BOUNDJ-0 as `BoundJ/D5.lean` (every proof here is complete). The gate (`Gate.gate`) asks
the replaced
density to agree with the old one at *every* point off `ℬ = cthickening 2 ℛ`. The AB field
`Setting.determined_joint` makes the whole density on an open set `U` a function of one countable
code `Φ : Ω → ℕ → Bool` that is `info U`-measurable (`Infra.Slab.exists_factor_of_measurable_prod`);
retaining this one code retains the density at all points of `U` on one full-measure event. AB
proves this for the pair law (`resampleLaw_ae_density_eq_on_open`); here the same argument is given
for the conditional kernel of the fresh test, and both are specialized to `x ∉ cthickening 2 K`.

All lemmas below are proved (no `sorry`, axioms `propext, Classical.choice, Quot.sound`): this is
the evidence that the route elaborates.
-/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.BoundJ

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- A point at distance more than `2` from `S` has its unit ball outside the closed
one-neighborhood of `S`. -/
theorem closedBall_subset_compl_cthickening {α : Type*} [PseudoMetricSpace α] {S : Set α}
    {x : α} (hx : x ∉ cthickening 2 S) : closedBall x 1 ⊆ (cthickening 1 S)ᶜ := by
  intro y hy hyS
  apply hx
  have h1 : x ∈ cthickening 1 (cthickening 1 S) :=
    mem_cthickening_of_dist_le x y 1 _ hyS (by rw [dist_comm]; exact hy)
  have h2 := cthickening_cthickening_subset zero_le_one zero_le_one S h1
  rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h2

/-- **D5, kernel form.** For `P`-a.e. old field `ω`, a fresh draw `ω'` from the conditional
kernel given the information outside `K` agrees with `ω` at every point whose unit ball lies in
the open set `U ⊆ Kᶜ`, simultaneously, for kernel-a.e. `ω'`. -/
theorem ae_ae_sigmaKernel_density_eq_on_open {m : ℕ} (X : Setting.{u} m) {K U : Set (Pt m)}
    (hU : IsOpen U) (hUK : U ⊆ Kᶜ) :
    ∀ᵐ ω ∂X.P, ∀ᵐ ω' ∂Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P ω,
      ∀ x : Pt m, closedBall x 1 ⊆ U → X.ρ ω' x = X.ρ ω x := by
  obtain ⟨Φ, hΦ, h, _hh, hfh⟩ :=
    Infra.Slab.exists_factor_of_measurable_prod (X.determined_joint U hU)
  have hΦ' : Measurable[X.info Kᶜ] Φ := hΦ.mono (X.info_mono hUK) le_rfl
  have hπ : @Measurable X.Ω X.Ω _ (X.info Kᶜ) id := measurable_id.mono le_rfl (X.info_le _)
  have hf : Measurable[X.info Kᶜ] (fun ω => embeddingReal (ℕ → Bool) (Φ ω)) :=
    (measurable_embeddingReal _).comp hΦ'
  have key := @Infra.Resampling.ae_labelKernel_real_eq X.Ω X.Ω _ _ _ (X.info Kᶜ) X.P _ id hπ _ hf
  have hπae := @Measurable.aemeasurable X.Ω X.Ω _ (X.info Kᶜ) id X.P hπ
  filter_upwards [ae_of_ae_map (mβ := X.info Kᶜ) hπae key] with ω hω
  filter_upwards [hω] with ω' hω' x hx
  have hcode : Φ ω' = Φ ω := (measurableEmbedding_embeddingReal _).injective hω'
  have hOld := hfh ω' (⟨x, hx⟩ : {x : Pt m // closedBall x 1 ⊆ U})
  have hNew := hfh ω (⟨x, hx⟩ : {x : Pt m // closedBall x 1 ⊆ U})
  exact hOld.trans ((congrArg (fun z => h (z, ⟨x, hx⟩)) hcode).trans hNew.symm)

/-- **D5, kernel form off the closed two-neighborhood.** -/
theorem ae_ae_sigmaKernel_density_eq_off_cthickening {m : ℕ} (X : Setting.{u} m)
    (K : Set (Pt m)) :
    ∀ᵐ ω ∂X.P, ∀ᵐ ω' ∂Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P ω,
      ∀ x ∉ cthickening 2 K, X.ρ ω' x = X.ρ ω x := by
  filter_upwards [ae_ae_sigmaKernel_density_eq_on_open X (K := K) (U := (cthickening 1 K)ᶜ)
    isClosed_cthickening.isOpen_compl
    (compl_subset_compl.mpr (self_subset_cthickening K))] with ω hω
  filter_upwards [hω] with ω' hω' x hx
  exact hω' x (closedBall_subset_compl_cthickening hx)

/-- **D5 for the gate** (GATE.md R1): the fresh draw in `ℛ` agrees with the old field at every
point off `ℬ`, for `P`-a.e. old field and kernel-a.e. new field. This is exactly the frame
hypothesis `∀ x ∉ gateBox …, Fr'.σ x = Fr.σ x` of `Gate.gate` with `Fr = frameOf … ω`,
`Fr' = frameOf … ω'`. -/
theorem ae_ae_sigmaKernel_density_eq_off_gateBox (X : Setting.{u} 1) (p : Pt 1)
    (θ σ K P ℓ H : ℝ) :
    ∀ᵐ ω ∂X.P, ∀ᵐ ω' ∂Infra.Resampling.sigmaKernel
        (X.info (Gate.gateRect p θ σ K P ℓ H)ᶜ) X.P ω,
      ∀ x ∉ Gate.gateBox p θ σ K P ℓ H, X.ρ ω' x = X.ρ ω x :=
  ae_ae_sigmaKernel_density_eq_off_cthickening X _

/-- **D5 consumer.** For `P`-a.e. old field `ω`, simultaneously for all sets `G, W` of new
fields: if every `ω' ∈ G` that agrees with `ω` off `cthickening 2 K` lies in `W`, then the
kernel mass of `G` is at most that of `W`. No measurability of `G` or `W` is needed (kernel
measures are outer measures). This is how `goodint_of_gate` turns the fresh test into a lower
bound for the kernel probability of the end-window event. -/
theorem ae_sigmaKernel_le_of_agree {m : ℕ} (X : Setting.{u} m) (K : Set (Pt m)) :
    ∀ᵐ ω ∂X.P, ∀ G W : Set X.Ω,
      (∀ ω' ∈ G, (∀ x ∉ cthickening 2 K, X.ρ ω' x = X.ρ ω x) → ω' ∈ W) →
      Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P ω G ≤
        Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P ω W := by
  filter_upwards [ae_ae_sigmaKernel_density_eq_off_cthickening X K] with ω hω G W hGW
  apply measure_mono_ae
  filter_upwards [hω] with ω' hω' hG
  exact hGW ω' hG hω'

/-- **D5, pair form off the closed two-neighborhood** (for the erase step, l.765–782): under
the resampling law of `K` the two fields agree at every point off `cthickening 2 K`. For
`K = closedBall z R₀` this set is `closedBall z (R₀ + 2)` (`cthickening_closedBall`). -/
theorem resampleLaw_ae_density_eq_off_cthickening {m : ℕ} (X : Setting.{u} m)
    (K : Set (Pt m)) :
    ∀ᵐ q ∂Infra.Noise.resampleLaw X.toNoiseModel K,
      ∀ x ∉ cthickening 2 K, X.ρ q.1 x = X.ρ q.2 x := by
  filter_upwards [Proofs.Classical.resampleLaw_ae_density_eq_on_open X (K := K)
    (U := (cthickening 1 K)ᶜ) isClosed_cthickening.isOpen_compl
    (compl_subset_compl.mpr (self_subset_cthickening K))] with q hq x hx
  exact hq x (closedBall_subset_compl_cthickening hx)

end FPPFluctuations.BoundJ
