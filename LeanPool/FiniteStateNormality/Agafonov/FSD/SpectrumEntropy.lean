/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.EnergyPressure
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompleteDeterminism

/-!
# Entropy of the cylinder law for the rational dimension spectrum

Dai, Lathrop, Lutz and Mayordomo (2004), Theorem 6.2.
The mixture of fair binary cylinders and the all-zero cylinder has entropy
rate equal to its fair mass times `log 2`. The empirical dimension formula
identifies the dimension once the sliding cylinder limits are known.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology
open scoped BigOperators

/-- The sliding cylinder mass of the mixture with fair mass `r`. -/
noncomputable def spectrumMass (r : ℝ) (k : ℕ) (w : Fin k → Fin 2) : ℝ :=
  r * ((2 : ℝ) ^ k)⁻¹ + if w = (fun _ => 0) then 1 - r else 0

private theorem uniform_atom_entropy (k : ℕ) :
    Real.negMulLog (((2 : ℝ) ^ k)⁻¹) =
      ((2 : ℝ) ^ k)⁻¹ * ((k : ℝ) * Real.log 2) := by
  unfold Real.negMulLog
  rw [Real.log_inv, Real.log_pow]
  ring

/-- Separating off the all-zero word leaves (2^k-1) identical terms. -/
theorem spectrum_blockEntropy (r : ℝ) (μ : BlockFamily (Fin 2)) (k : ℕ)
    (h : ∀ w, μ.law k w = spectrumMass r k w) :
    μ.blockEntropy k =
      (1 - ((2 : ℝ) ^ k)⁻¹) * (Real.negMulLog r + r * ((k : ℝ) * Real.log 2)) +
      Real.negMulLog (1 - r + r * ((2 : ℝ) ^ k)⁻¹) := by
  classical
  let z : Fin k → Fin 2 := fun _ => 0
  let d := ((2 : ℝ) ^ k)⁻¹
  let g : (Fin k → Fin 2) → ℝ := fun w =>
    Real.negMulLog (μ.law k w)
  change (∑ w, g w) = _
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin k → Fin 2))
    g (Finset.mem_univ z)
  have hz : g z = Real.negMulLog (1 - r + r * d) := by
    change Real.negMulLog (μ.law k z) = _
    rw [h]
    unfold spectrumMass
    change Real.negMulLog (r * d + if z = z then 1 - r else 0) = _
    rw [ite_eq_left rfl, add_comm]
  have hother : ∀ w ∈ (Finset.univ : Finset (Fin k → Fin 2)).erase z,
      g w = Real.negMulLog (r * d) := by
    intro w hw
    have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
    change Real.negMulLog (μ.law k w) = _
    rw [h]
    simp only [spectrumMass, ← show z = (fun _ : Fin k => (0 : Fin 2)) from rfl,
      ite_eq_right hwz, add_zero, d]
  have hsum : (∑ w ∈ (Finset.univ : Finset (Fin k → Fin 2)).erase z, g w) =
      (2 ^ k - 1 : ℝ) * Real.negMulLog (r * d) := by
    rw [Finset.sum_congr rfl hother, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fun]
    simp only [Fintype.card_fin]
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← hsplit, hz, hsum, Real.negMulLog_mul]
  change (2 ^ k - 1) * (d * Real.negMulLog r + r * Real.negMulLog d) + _ = _
  have hd : (2 : ℝ) ^ k * d = 1 := mul_inv_cancel₀ (by positivity)
  have hlog : Real.negMulLog d = d * ((k : ℝ) * Real.log 2) := uniform_atom_entropy k
  rw [hlog]
  change (2 ^ k - 1) * (d * Real.negMulLog r + r * (d * ((k : ℝ) * Real.log 2))) +
      Real.negMulLog (1 - r + r * d) =
    (1 - d) * (Real.negMulLog r + r * ((k : ℝ) * Real.log 2)) +
      Real.negMulLog (1 - r + r * d)
  rw [show ((2 : ℝ) ^ k - 1) * (d * Real.negMulLog r +
        r * (d * ((k : ℝ) * Real.log 2))) =
      ((2 ^ k - 1) * d) * (Real.negMulLog r + r * ((k : ℝ) * Real.log 2)) by ring,
    sub_mul, hd, one_mul]

/-- The all-zero atom contributes a vanishing entropy per symbol. -/
theorem spectrum_entropyRate (r : ℝ) (μ : BlockFamily (Fin 2))
    (h : ∀ k w, μ.law k w = spectrumMass r k w) :
    μ.entropyRate = r * Real.log 2 := by
  have hD : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k : ℕ => Nat.le_succ k) tendsto_id)
  have hP : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (k + 1))⁻¹) atTop (𝓝 0) := by
    simp only [← inv_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
      (tendsto_atTop_mono (fun k : ℕ => Nat.le_succ k) tendsto_id)
  have h₁ : Tendsto (fun k : ℕ => 1 - ((2 : ℝ) ^ (k + 1))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hP
  have h₂ : Tendsto (fun k : ℕ => Real.negMulLog r / ((k + 1 : ℕ) : ℝ) + r * Real.log 2)
      atTop (𝓝 (r * Real.log 2)) := by
    simpa using ((tendsto_const_nhds (x := Real.negMulLog r)).div_atTop hD).add
      (tendsto_const_nhds (x := r * Real.log 2))
  have h₃ : Tendsto (fun k : ℕ => Real.negMulLog (1 - r + r * ((2 : ℝ) ^ (k + 1))⁻¹) /
      ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := 1 - r)).add (hP.const_mul r)
    exact ((Real.continuous_negMulLog.continuousAt (x := 1 - r +
      r * 0)).tendsto.comp hh).div_atTop hD
  have ht := (h₁.mul h₂).add h₃
  have hlimit : Tendsto (fun k : ℕ => μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (r * Real.log 2)) := by
    simp only [one_mul, add_zero] at ht
    refine ht.congr (fun k => ?_)
    rw [spectrum_blockEntropy r μ (k + 1) (h (k + 1))]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  exact tendsto_nhds_unique (Kamae1973.entropyRate_tendsto μ) hlimit

/-- A binary sequence with these sliding cylinder limits has weighted dimension `r`. -/
theorem dimension_of_spectrumMass (x : ℕ → Fin 2) (r : ℝ)
    (h : ∀ k w, Tendsto (fun n => empiricalLaw x n k w) atTop (𝓝 (spectrumMass r k w))) :
    finiteStateDimension (LetterDistribution.uniform 2 (by decide)) x = r := by
  let rates : Set ℝ :=
    {v | ∃ T μ, IsLimitProfile x T μ ∧ v = μ.entropyRate / Real.log 2}
  have hr (T : Set ℕ) (μ : BlockFamily (Fin 2)) (hμ : IsLimitProfile x T μ) :
      μ.entropyRate / Real.log 2 = r := by
    have : NeBot (atTop ⊓ principal T) := Nat.cofinite_eq_atTop ▸ hμ.1.cofinite_inf_principal_neBot
    rw [spectrum_entropyRate r μ (fun k w =>
      tendsto_nhds_unique (hμ.2 k w) ((h k w).mono_left inf_le_left))]
    exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))
  have hrates : rates = {r} := by
    ext v
    constructor
    · rintro ⟨T, μ, hμ, rfl⟩
      exact hr T μ hμ
    · intro hv
      have he : v = r := hv
      obtain ⟨T, _, μ, hμ⟩ := exists_isLimitProfile_subset x Set.univ Set.infinite_univ
      exact ⟨T, μ, hμ, he.trans (hr T μ hμ).symm⟩
  have hd : finiteStateDimension (LetterDistribution.uniform 2 (by decide)) x = sInf rates :=
    (Algthermo.empiricalDimension 2 (by decide) x).1
  rw [hd, hrates, csInf_singleton]

end Agafonov.FSD
