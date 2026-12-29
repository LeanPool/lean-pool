/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.BoxDimension
public import LeanPool.NoisyCubicShell.U1.CubicQuadrantPadicRisk
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Cubic Quadrant Risk Dimension -/

@[expose] public section

namespace U1.N5

open Filter MeasureTheory Set
open scoped ENNReal NNReal PadicInt Topology

noncomputable section

private def residueCenter (f : ℤ_[2] → ℝ) (s : ℕ) (i : ZMod (2 ^ s)) : ℝ :=
  f (i.val : ℤ_[2])

private def residueRadius (C : ℝ) (hC : 0 ≤ C) (k s : ℕ) : ℝ≥0 :=
  ⟨C / ((2 : ℝ) ^ s) ^ (k + 1), by positivity⟩

private theorem residueCover {f : ℤ_[2] → ℝ} {C : ℝ} (hC : 0 ≤ C) (k s : ℕ)
    (hosc :
      ∀ a b : ℤ_[2],
        PadicInt.toZModPow s a = PadicInt.toZModPow s b →
          |f a - f b| ≤ C / ((2 : ℝ) ^ s) ^ (k + 1)) :
    range f ⊆
      ⋃ i : ZMod (2 ^ s), Metric.closedBall (residueCenter f s i) (residueRadius C hC k s) :=
  by
  rintro x ⟨a, rfl⟩
  let i := PadicInt.toZModPow s a
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq]
  apply hosc
  rw [map_natCast, ZMod.natCast_zmod_val]

private theorem residueCoverNumber {f : ℤ_[2] → ℝ} {C : ℝ} (hC : 0 ≤ C) (k s : ℕ)
    (hosc :
      ∀ a b : ℤ_[2],
        PadicInt.toZModPow s a = PadicInt.toZModPow s b →
          |f a - f b| ≤ C / ((2 : ℝ) ^ s) ^ (k + 1)) :
    Metric.externalCoveringNumber (residueRadius C hC k s) (range f) ≤ ((2 ^ s : ℕ) : ℕ∞) :=
  by
  have hc :
    Metric.IsCover (residueRadius C hC k s : ℝ≥0) (range f) (range (residueCenter f s)) :=
    by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (residueCover hC k s hosc hx)
    exact
      ⟨residueCenter f s i, mem_range_self i,
        by
        change edist x _ ≤ _
        rw [edist_dist, ENNReal.ofReal_le_coe]
        exact hi⟩
  refine hc.externalCoveringNumber_le_encard.trans ?_
  rw [← image_univ]
  refine (encard_image_le _ _).trans ?_
  simp [ZMod.card]

private theorem upperBoxDimension_le_of_residue_oscillation {f : ℤ_[2] → ℝ} {C : ℝ}
    (hC : 0 < C) (k : ℕ)
    (hosc :
      ∀ (s : ℕ) (a b : ℤ_[2]),
        PadicInt.toZModPow s a = PadicInt.toZModPow s b →
          |f a - f b| ≤ C / ((2 : ℝ) ^ s) ^ (k + 1)) :
    upperBoxDimension (range f) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
  by
  let d : ℝ≥0 := ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hd : (d : ℝ≥0∞) = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    exact (ENNReal.ofReal_coe_nnreal (p := d)).symm
  rw [← hd]
  apply iInf₂_le (f := fun (d : ℝ≥0) _ => (d : ℝ≥0∞)) d
  refine ⟨2 * C ^ (d : ℝ), by positivity, ⟨C, hC.le⟩, hC, ?_⟩
  intro r hr hr₀
  have hr' : (0 : ℝ) < (r : ℝ) := hr
  have hr₀' : (r : ℝ) ≤ C := hr₀
  have hbase : 1 < (2 : ℝ) ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨s, hs, hs'⟩ := exists_nat_pow_near ((one_le_div₀ hr').2 hr₀') hbase
  have hrad : residueRadius C hC.le k (s + 1) ≤ r :=
    by
    change C / ((2 : ℝ) ^ (s + 1)) ^ (k + 1) ≤ (r : ℝ)
    rw [← pow_mul, mul_comm (s + 1), pow_mul]
    exact
      (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using ((div_lt_iff₀ hr').1 hs').le)
  refine
    ⟨2 ^ (s + 1),
      (Metric.externalCoveringNumber_anti hrad).trans
        (residueCoverNumber hC.le k (s + 1) (hosc (s + 1))),
      ?_⟩
  have hpow : (2 : ℝ) ^ s ≤ (C / (r : ℝ)) ^ (d : ℝ) :=
    calc
      (2 : ℝ) ^ s = (((2 : ℝ) ^ (k + 1)) ^ s) ^ (d : ℝ) :=
        by
        rw [← pow_mul, mul_comm (k + 1), pow_mul, ← Real.rpow_natCast_mul (by positivity)]
        have hmul : (((k + 1 : ℕ) : ℝ) * (d : ℝ)) = 1 :=
          by
          change (((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1))) = 1
          push_cast
          field_simp
        rw [hmul, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hs d.val_nonneg
  calc
    ((2 ^ (s + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ s := by simp [pow_succ, mul_comm]
    _ ≤ 2 * (C / (r : ℝ)) ^ (d : ℝ) := by gcongr
    _ = 2 * C ^ (d : ℝ) * (r : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.div_rpow hC.le hr'.le, Real.rpow_neg hr'.le, div_eq_mul_inv, mul_assoc]

private theorem volume_range_zero_of_residue_oscillation {f : ℤ_[2] → ℝ} {C : ℝ} (hC : 0 < C)
    (hosc :
      ∀ (s : ℕ) (a b : ℤ_[2]),
        PadicInt.toZModPow s a = PadicInt.toZModPow s b →
          |f a - f b| ≤ C / ((2 : ℝ) ^ s) ^ 2) :
    volume (range f) = 0 :=
  by
  have hbound (s : ℕ) : volume (range f) ≤ ENNReal.ofReal (2 * C / (2 : ℝ) ^ s) :=
    calc
      volume (range f) ≤
          volume
            (⋃ i : ZMod (2 ^ s),
              Metric.closedBall (residueCenter f s i) (residueRadius C hC.le 1 s)) :=
        measure_mono (residueCover hC.le 1 s (hosc s))
      _ ≤ ∑' (_ : ZMod (2 ^ s)), ENNReal.ofReal (2 * (residueRadius C hC.le 1 s : ℝ)) := by
        simpa only [Real.volume_closedBall] using
          (measure_iUnion_le (μ := volume) fun i : ZMod (2 ^ s) =>
            Metric.closedBall (residueCenter f s i) (residueRadius C hC.le 1 s))
      _ = _ :=
        by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ←
          ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        change (2 : ℝ) ^ s * (2 * (C / ((2 : ℝ) ^ s) ^ 2)) = 2 * C / (2 : ℝ) ^ s
        field_simp
  have ht : Tendsto (fun s : ℕ => 2 * C / (2 : ℝ) ^ s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  exact le_antisymm (ge_of_tendsto' ht' hbound) bot_le

variable (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
variable (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
include hδ₀ hδ₁

/-- The actual risk image is covered by at most 2^s intervals at the stated radius,
for every power of the cutoff. The centers are the risks of the ordinary residue
representatives. -/
theorem quadrantPadicRisk_residueCover (k : ℕ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ s : ℕ,
          range (quadrantPadicRisk u hu hs δ) ⊆
            ⋃ i : ZMod (2 ^ s),
              Metric.closedBall (quadrantPadicRisk u hu hs δ (i.val : ℤ_[2]))
                (C / ((2 : ℝ) ^ s) ^ (k + 1)) :=
  by
  obtain ⟨C, hC, hosc⟩ := quadrantPadicRisk_oscillation u hu hs δ hδ₀ hδ₁ k
  exact ⟨C, hC, fun s => residueCover hC.le k s (hosc s)⟩

/-- The actual risk image has zero upper box dimension. -/
theorem quadrantPadicRisk_upperBoxDimension :
    upperBoxDimension (range (quadrantPadicRisk u hu hs δ)) = 0 :=
  by
  have hbound (k : ℕ) :
    upperBoxDimension (range (quadrantPadicRisk u hu hs δ)) ≤
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    by
    obtain ⟨C, hC, hosc⟩ := quadrantPadicRisk_oscillation u hu hs δ hδ₀ hδ₁ k
    exact upperBoxDimension_le_of_residue_oscillation hC k hosc
  have ht : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  exact le_antisymm (ge_of_tendsto' ht' hbound) bot_le

theorem quadrantPadicRisk_range_volume_zero :
    volume (range (quadrantPadicRisk u hu hs δ)) = 0 :=
  by
  obtain ⟨C, hC, hosc⟩ := quadrantPadicRisk_oscillation u hu hs δ hδ₀ hδ₁ 1
  exact volume_range_zero_of_residue_oscillation hC hosc

end
end U1.N5
