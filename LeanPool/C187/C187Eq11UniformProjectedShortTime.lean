/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11PhysicalEigenForcing
public import LeanPool.C187.C187Eq11JointMehlerMeasurability

/-! Uniform vanishing of the actual centered and ground-subtracted small-time
integral, with the supremum taken after integrating the absolute value. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

variable {N M : ℕ}
local notation "X" => Configuration N M

theorem tendsto_physical_groundSubtracted_harmonicRow_short
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ωx ωy : ℝ) {E : ℝ} (hE : 0 ≤ E) (c : ℝ)
    (φ : X → ℝ) {B : ℝ} (hφ : ∀ x, |φ x| ≤ B)
    (hShort : ∀ (x : X) (δ : ℝ),
      (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |∫ y : X,
        @configurationHarmonicMehler N M ωx ωy t x y *
          (@configurationPairWeight N M w y * φ y)|) ≤
        ENNReal.ofReal B * configurationKato (N + M) w δ) :
    Tendsto (fun δ => ⨆ x : X, ∫⁻ t in Ioc 0 δ, ENNReal.ofReal
      |Real.exp (t * E) * (∫ y : X, @configurationHarmonicMehler N M ωx ωy t x y *
        (@configurationPairWeight N M w y * φ y)) - c * φ x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let k := ENNReal.ofReal (Real.exp E) * ENNReal.ofReal B * ((N + M).choose 2 : ℝ≥0∞)
  have hk : k ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _)
  have hK : Tendsto (fun δ => k * planarKato w δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := k) hKato (Or.inr hk)
  have hAffine : Tendsto (fun δ : ℝ => ENNReal.ofReal (δ * (|c| * B)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ * (|c| * B)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h₀ : ContinuousAt (fun δ : ℝ => δ * (|c| * B)) 0 :=
        (continuous_id.mul continuous_const).continuousAt
      simpa only [zero_mul] using h₀.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h
  have hsum := hK.add hAffine
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  have hSmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with δ hδ hδ'
    exact ⟨hδ, hδ'.le⟩
  filter_upwards [hSmall] with δ hδ
  refine iSup_le fun x => ?_
  let q (t : ℝ) := ∫ y : X, @configurationHarmonicMehler N M ωx ωy t x y *
    (@configurationPairWeight N M w y * φ y)
  have hExp : ENNReal.ofReal (Real.exp (δ * E)) ≤ ENNReal.ofReal (Real.exp E) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ.2 hE))
  have hTerm : δ * |c * φ x| ≤ δ * (|c| * B) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφ x) (abs_nonneg _)) hδ.1.le
  calc
    _ ≤ ENNReal.ofReal (Real.exp (δ * E)) * (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |q t|) +
        ENNReal.ofReal (δ * |c * φ x|) :=
      groundSubtracted_heat_short_abs_bound q c (φ x) hE
    _ ≤ ENNReal.ofReal (Real.exp E) * (ENNReal.ofReal B * configurationKato (N + M) w δ) +
        ENNReal.ofReal (δ * (|c| * B)) :=
      add_le_add (mul_le_mul' hExp (hShort x δ)) (ENNReal.ofReal_le_ofReal hTerm)
    _ ≤ _ := by
      simp only [k, mul_assoc]
      gcongr
      exact configurationKato_le (L := N + M) hw δ

end C187.PassB
