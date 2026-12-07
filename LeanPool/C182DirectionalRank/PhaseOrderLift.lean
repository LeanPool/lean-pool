/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseWhitening
import all LeanPool.C182DirectionalRank.C182FiniteTagNormalized.Spectrum
import all LeanPool.C182DirectionalRank.C182FiniteTagTangent.NativeSlice
import all LeanPool.C182DirectionalRank.C182FiniteTagCap.ActualFloor
import all LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import LeanPool.C182DirectionalRank.C182Rank.FourierRepresentative

/-! # Phase Order Lift -/

@[expose] public section
noncomputable section

open MeasureTheory Set ContinuousLinearMap C182TriadOp
open scoped ENNReal InnerProductSpace CStarAlgebra

namespace C182FiniteTag

/-- A finite scalar-synthesis inequality lifts to the actual CFC-normalized
quadratic forms on the same marked physical probe space. -/
theorem actualNormalizedB_form_le_of_scalar_synthesis_le
    {d m k : ℕ} (hd : 0 < d) (u v : Tags m k)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) (α β : ℝ)
    (hfinite : ∀ c : S → ℂ,
      (∑ s : Fin k, ‖∑ i : S, u i.val s * c i‖ ^ 2) ≤
        α * (∑ i : S, ‖c i‖ ^ 2) +
        β * (∑ s : Fin k, ‖∑ i : S, v i.val s * c i‖ ^ 2))
    (f : H2 (probeMeasure S Ω)) :
    (⟪f, actualNormalizedB u hu S Ω A bound hA R f⟫_ℂ).re ≤
      α * ‖f‖ ^ 2 + β * (⟪f, actualNormalizedB v hv S Ω A bound hA R f⟫_ℂ).re := by
  classical
  let W := (actualTagBlocks S Ω).blockInverseRoot (actualModeCovariance u hu S Ω A bound hA R)
  let μ := (volume : Measure (Site d)).restrict Aᶜ
  let F (i : S) (x : Site d) := ‖actualScalarWave (W f) R i x‖ ^ 2
  let G (a : Tags m k) (s : Fin k) (x : Site d) := ‖fullTaggedWave (W f) R a s x‖ ^ 2
  have hF (i : S) : Integrable (F i) μ := by
    obtain ⟨h₁,h₂⟩ := cycle_density_L1_L2 meas bound (W f) hR i
    exact ((C182Rank.inverse_memLp_of_L1_L2 h₁ h₂).mono_measure
      Measure.restrict_le_self).integrable_norm_pow (p := 2) (by norm_num)
  have hG (a : Tags m k) (ha : ∀ i, ‖a i‖ = 1) (s : Fin k) : Integrable (G a s) μ :=
    (fullTaggedWave_row_energy_int meas bound (W f) hR a ha s).restrict
  have raw (a : Tags m k) (ha : ∀ i, ‖a i‖ = 1) :
      (⟪f, actualNormalizedB a ha S Ω A bound hA R f⟫_ℂ).re =
        ∑ s : Fin k, ∫ x, G a s x ∂μ := by
    let K := actualModeCovariance a ha S Ω A bound hA R
    let V := (actualTagBlocks S Ω).blockInverseRoot K
    have hV : V = W := actualModeCovariance_blockInverseRoot_eq a u ha hu S Ω A bound hA R hR
    have Vself : V.adjoint = V := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
    change (⟪f, V ((1 - K) (V f))⟫_ℂ).re = _
    rw [← Vself, adjoint_inner_right, Vself, hV]
    exact raw_actual_exterior_form a ha S Ω A meas bound sep hA ma hR (W f)
  have mass : (∑ i : S, ∫ x, F i x ∂μ) = ‖f‖ ^ 2 :=
    actual_scalar_exterior_mass_normalized hd u hu A meas bound sep hA ma ab hR f
  have pt (x : Site d) :
      (∑ s : Fin k, G u s x) ≤ α * (∑ i : S, F i x) + β * (∑ s : Fin k, G v s x) := by
    simpa only [F, G, actual_tagged_wave_eq_sum_scalar meas bound (W f) hR u hu,
      actual_tagged_wave_eq_sum_scalar meas bound (W f) hR v hv] using
      hfinite (fun i => actualScalarWave (W f) R i x)
  have intF : Integrable (fun x => ∑ i : S, F i x) μ := integrable_finsetSum _ fun i _ => hF i
  have intU : Integrable (fun x => ∑ s : Fin k, G u s x) μ :=
    integrable_finsetSum _ fun s _ => hG u hu s
  have intV : Integrable (fun x => ∑ s : Fin k, G v s x) μ :=
    integrable_finsetSum _ fun s _ => hG v hv s
  have inequality := integral_mono intU ((intF.const_mul α).add (intV.const_mul β)) pt
  change (∫ x, ∑ s : Fin k, G u s x ∂μ) ≤
    ∫ x, α * (∑ i : S, F i x) + β * (∑ s : Fin k, G v s x) ∂μ at inequality
  rw [integral_add (intF.const_mul α) (intV.const_mul β), integral_const_mul,
    integral_const_mul, integral_finsetSum _ (fun s _ => hG u hu s),
    integral_finsetSum _ (fun i _ => hF i), integral_finsetSum _ (fun s _ => hG v hv s),
    mass] at inequality
  rw [raw u hu, raw v hv]
  exact inequality

end C182FiniteTag
