/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralPhysicalProfileLimit
public import LeanPool.C149.C149GeneralProfileRegularity
public import LeanPool.C149.C149CompactPathUniformConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Local uniform convergence of all four actual coherent physical profiles
for a fixed arbitrary faithful helper and a fixed SourceNoise family. The
strong moving-input limit is derived from genuine arbitrary real-path
convergence, followed by compact subsequence contradiction. Exact finite-time
profiles are never presumed monotone or continuous in their input. -/

@[expose] public section


noncomputable section
open Matrix Filter Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.GeneralPhysicalLocalUniform
open C149.DRE41.FixedOutputUmegaki
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.GeneralRateProfile C149.GeneralPhysicalProfileLimit
open C149.GeneralProfileRegularity C149.CompactPathUniformConvergence
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The all-path physical theorem applies to the normalized input a(T)
without a positive limiting-rate assumption. It includes a(T)->0. -/
theorem four_scaled_paths_tendsto
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (a : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi) (hapos : ∀ T, 0 ≤ a T)
    (halim : Tendsto a atTop (𝓝 xi)) :
    ∀ mode : InputMode,
      Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T) tau mode (T*a T)/T)
        atTop (𝓝 (profile tau c alpha beta xi)) ∧
      Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (T*a T)/T)
        atTop (𝓝 (profile tau c alpha beta xi)) := by
  have hnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ T*a T := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    exact mul_nonneg hT (hapos T)
  have hratio : Tendsto (fun T : ℝ => (T*a T)/T) atTop (𝓝 xi) := by
    apply halim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (mul_div_cancel_left₀ (a T) (ne_of_gt hT)).symm
  exact four_physical_profiles_tendsto tau htau htrace alpha beta ha hab c hc hc1
    kappa K hkappa hK sigma0 sigma1 hnoise (fun T => T*a T) xi hxi hnonneg hratio

/-- Strong sampled moving-input limit for every divergent real time sequence
and every convergent nonnegative input-rate sequence. Times may repeat. This
is the required input stability for exact as well as budget profiles. -/
theorem four_moving_inputs_tendsto
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (time u : ℕ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (ht : Tendsto time atTop atTop) (hu : Tendsto u atTop (𝓝 xi))
    (hupos : ∀ n, 0 ≤ u n) :
    ∀ mode : InputMode,
      Tendsto (fun n => noisyProfile (sigma0 (time n)) (sigma1 (time n)) tau mode
        (time n*u n)/time n) atTop (𝓝 (profile tau c alpha beta xi)) ∧
      Tendsto (fun n => faithfulNoisyProfile (sigma0 (time n)) (sigma1 (time n)) tau mode
        (time n*u n)/time n) atTop (𝓝 (profile tau c alpha beta xi)) := by
  intro mode
  have hpaths := four_scaled_paths_tendsto tau htau htrace alpha beta ha hab c hc hc1
    kappa K hkappa hK sigma0 sigma1 hnoise
  constructor
  · exact moving_inputs_tendsto
      (fun T z => noisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
      (profile tau c alpha beta)
      (fun a xi hxi hapos halim => (hpaths a xi hxi hapos halim mode).1)
      time u xi hxi ht hu hupos
  · exact moving_inputs_tendsto
      (fun T z => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
      (profile tau c alpha beta)
      (fun a xi hxi hapos halim => (hpaths a xi hxi hapos halim mode).2)
      time u xi hxi ht hu hupos

/-- All four physical profiles converge uniformly on every compact subset
of the entire nonnegative input half-line, under the original SourceNoise
quantifiers and arbitrary finite faithful prescribed helper spectrum. -/
theorem four_physical_profiles_uniformlyOn_compact
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (S : Set ℝ) (hS : IsCompact S) (hSpos : S ⊆ Ici 0) :
    ∀ mode : InputMode,
      TendstoUniformlyOn
        (fun T z => noisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
        (profile tau c alpha beta) atTop S ∧
      TendstoUniformlyOn
        (fun T z => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
        (profile tau c alpha beta) atTop S := by
  intro mode
  have hcont := profile_continuousOn tau c alpha beta htau.posSemidef hc.le hc1 ha.le hab
  have hmove := four_moving_inputs_tendsto tau htau htrace alpha beta ha hab c hc hc1
    kappa K hkappa hK sigma0 sigma1 hnoise
  constructor
  · exact uniformlyOn_compact_of_moving _ _ hcont
      (fun time u xi hxi ht hu hupos => (hmove time u xi hxi ht hu hupos mode).1) S hS hSpos
  · exact uniformlyOn_compact_of_moving _ _ hcont
      (fun time u xi hxi ht hu hupos => (hmove time u xi hxi ht hu hupos mode).2) S hS hSpos

/-- Literal locally uniform convergence on xi>=0, including the zero
endpoint in its relative topology, for exact/budget and faithful/supported. -/
theorem four_physical_profiles_locallyUniformlyOn
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1) :
    ∀ mode : InputMode,
      TendstoLocallyUniformlyOn
        (fun T z => noisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
        (profile tau c alpha beta) atTop (Ici 0) ∧
      TendstoLocallyUniformlyOn
        (fun T z => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (T*z)/T)
        (profile tau c alpha beta) atTop (Ici 0) := by
  intro mode
  have hlocal (f : ℝ → ℝ → ℝ)
      (h : ∀ S : Set ℝ, IsCompact S → S ⊆ Ici 0 →
        TendstoUniformlyOn f (profile tau c alpha beta) atTop S) :
      TendstoLocallyUniformlyOn f (profile tau c alpha beta) atTop (Ici 0) := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x hx
    refine ⟨Icc 0 (x+1),?_,h _ isCompact_Icc (fun _ hy => hy.1)⟩
    apply Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0:ℝ))
      (Iio_mem_nhds (show x < x+1 by linarith)))
    intro y hy
    exact ⟨hy.1,hy.2.le⟩
  have hcompact := four_physical_profiles_uniformlyOn_compact tau htau htrace
    alpha beta ha hab c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise
  exact ⟨hlocal _ (fun S hS hSpos => (hcompact S hS hSpos mode).1),
    hlocal _ (fun S hS hSpos => (hcompact S hS hSpos mode).2)⟩

end C149.GeneralPhysicalLocalUniform
