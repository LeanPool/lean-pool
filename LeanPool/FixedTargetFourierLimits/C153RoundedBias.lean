/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153PoissonAsymmetry
public import LeanPool.FixedTargetFourierLimits.C153RoundedSecondMoment

/-! # Bias of the prepared-clock rounding
A direct paired-factor estimate and the Poisson centered moments give a
uniform first-moment bound.
-/

@[expose] public section

open scoped NNReal BigOperators ProbabilityTheory
open ProbabilityTheory MeasureTheory

namespace C153.PoissonRounding

private noncomputable def centeredMass (l : ℕ) (d : ℤ) : ℝ :=
  if 0 ≤ d + l then mass l (d + l).toNat else 0

private theorem centeredMass_of_nat (l d : ℕ) :
    centeredMass l (d : ℤ) = upperMass l d := by
  have h : 0 ≤ (d : ℤ) + l := by omega
  have he : ((d : ℤ) + l).toNat = l+d := by omega
  simp [centeredMass, h, upperMass, he]

private theorem centeredMass_neg_nat (l d : ℕ) :
    centeredMass l (-(d : ℤ)) = lowerMass l d := by
  by_cases h : d ≤ l
  · have hz : 0 ≤ -(d : ℤ) + l := by omega
    have he : (-(d : ℤ) + l).toNat = l-d := by omega
    simp [centeredMass, lowerMass, h, hz, he]
  · have hz : ¬0 ≤ -(d : ℤ) + l := by omega
    simp [centeredMass, lowerMass, h, hz]

private theorem hasSum_centeredMass {l : ℕ} {f : ℤ → ℝ} {s : ℝ}
    (h : HasSum (fun k : ℕ ↦ mass l k * f ((k : ℤ)-l)) s) :
    HasSum (fun d : ℤ ↦ centeredMass l d * f d) s := by
  let i : ℕ → ℤ := fun k ↦ (k : ℤ)-l
  have hi : Function.Injective i := by intro a b hab; dsimp [i] at hab; omega
  apply (hi.hasSum_iff (f := fun d ↦ centeredMass l d * f d) ?_).1
  · convert h using 1
    funext k
    dsimp [i]
    have he : (k : ℤ) - l + l = k := by omega
    simp [centeredMass, he]
  · intro d hd
    have hn : ¬ 0 ≤ d + (l : ℤ) := by
      intro hnon
      apply hd
      exact ⟨(d+l).toNat, by dsimp [i]; omega⟩
    simp [centeredMass, hn]

private theorem rounded_mean_summable (m l : ℕ) :
    Summable (fun k : ℕ ↦ mass l k * (roundedCount m l k : ℝ)) := by
  let q : ℝ := 2 * (m : ℝ) + 1
  have hq : 0 < q := by dsimp [q]; positivity
  have hMass : HasSum (mass (l : ℝ≥0)) 1 := hasSum_one_poissonMeasure _
  have hDom := (hMass.add (hasSum_centered_sq (l : ℝ≥0))).mul_left (2/q)
  apply hDom.summable.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mass_nonneg _ _)]
  have hRound : |(roundedCount m l k : ℝ)| ≤ (2/q) * |(k : ℝ)-l| := by
    simpa only [roundedCount, Int.cast_sub, Int.cast_natCast, q, div_mul_eq_mul_div] using
      nearest_abs_le m ((k : ℤ)-l)
  have hAbs : |(k : ℝ)-l| ≤ 1 + ((k : ℝ)-l)^2 := by
    nlinarith [sq_nonneg (|(k : ℝ)-l| - 1), sq_abs ((k : ℝ)-l)]
  have hRhs := mul_le_mul_of_nonneg_left hAbs (show 0 ≤ 2/q by positivity)
  change _ ≤ (2/q) * (mass l k + mass l k * ((k : ℝ)-l)^2)
  calc
    _ ≤ mass l k * ((2/q) * (1 + ((k : ℝ)-l)^2)) :=
      mul_le_mul_of_nonneg_left (hRound.trans hRhs) (mass_nonneg _ _)
    _ = _ := by ring

/-- The rounded count has a finite first moment under the integer-mean Poisson measure. -/
theorem rounded_mean_integrable (m l : ℕ) :
    Integrable (fun k ↦ (roundedCount m l k : ℝ)) (Po((l : ℝ≥0))) := by
  rw [integrable_poissonMeasure_iff]
  change Summable (fun k ↦ mass l k * ‖(roundedCount m l k : ℝ)‖)
  exact (rounded_mean_summable m l).abs.congr fun k ↦ by
    rw [abs_mul, abs_of_nonneg (mass_nonneg l k), Real.norm_eq_abs]

private theorem roundedMean_pair_sum (m l : ℕ) :
    HasSum (fun j : ℕ ↦
      (nearest m ((j : ℤ)+1) : ℝ) * (upperMass l (j+1) - lowerMass l (j+1)))
      (∑' k : ℕ, mass l k * (roundedCount m l k : ℝ)) := by
  let f : ℤ → ℝ := fun d ↦ centeredMass l d * (nearest m d : ℝ)
  have hInt : HasSum f _ :=
    hasSum_centeredMass (rounded_mean_summable m l).hasSum
  have hPair := hInt.nat_add_neg_add_one
  have hPos : Summable (fun j : ℕ ↦ f (j : ℤ)) :=
    hInt.summable.comp_injective Nat.cast_injective
  have h0 : f 0 = 0 := by
    have h := nearest_neg m 0
    rw [neg_zero] at h
    have hNear : nearest m 0 = 0 := by omega
    simp [f, hNear]
  have hPosShift : HasSum (fun j : ℕ ↦ f ((j+1 : ℕ) : ℤ)) (∑' j : ℕ, f ↑j) := by
    apply (hasSum_nat_add_iff (f := fun j : ℕ ↦ f (j : ℤ)) 1).2
    simpa only [Finset.sum_range_one, Nat.cast_zero, h0, add_zero] using hPos.hasSum
  have hNeg : HasSum (fun j : ℕ ↦ f (-(↑j + 1)))
      ((∑' k : ℕ, mass l k * (roundedCount m l k : ℝ)) - ∑' j : ℕ, f ↑j) := by
    convert hPair.sub hPos.hasSum using 1
    funext j
    ring
  convert hPosShift.add hNeg using 1
  · funext j
    have hj : ((j+1 : ℕ) : ℤ) = (j : ℤ)+1 := by push_cast; rfl
    have hUpper : centeredMass l ((j : ℤ)+1) = upperMass l (j+1) := by
      rw [← hj, centeredMass_of_nat]
    have hLower : centeredMass l (-((j : ℤ)+1)) = lowerMass l (j+1) := by
      rw [← hj, centeredMass_neg_nat]
    simp only [f, hj, hUpper, hLower, nearest_neg, Int.cast_neg]
    ring
  · ring

/-- Actual bias bound for a positive integer-mean Poisson variable, with any
odd clock length. The constant (14/3) strengthens Appendix E's (86/9). -/
theorem rounded_bias_integer_mean_le (m l : ℕ) (hl : 0 < l) :
    |∫ k, (roundedCount m l k : ℝ) ∂Po((l : ℝ≥0))| ≤
      14 / (3 * (2 * (m : ℝ) + 1)) := by
  let q : ℝ := 2 * (m : ℝ) + 1
  let c : ℝ := 2/q
  let v : ℝ := (l : ℝ)
  let p : ℕ → ℝ := fun j ↦
    (nearest m ((j : ℤ)+1) : ℝ) * (upperMass l (j+1) - lowerMass l (j+1))
  let g : ℕ → ℝ := fun k ↦
    c * ((1/v) * (mass l k * ((k : ℝ)-v)^2) + (1/(3*v^2)) * (mass l k * ((k : ℝ)-v)^4))
  let i : ℕ → ℕ := fun j ↦ l + (j+1)
  have hv : 0 < v := by dsimp [v]; exact_mod_cast hl
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 0 < c := div_pos (by norm_num) hq
  have hi : Function.Injective i := by intro a b hab; dsimp [i] at hab; omega
  have hg₀ : ∀ k, 0 ≤ g k := by
    intro k
    dsimp [g]
    have hm := mass_nonneg (l : ℝ≥0) k
    positivity
  have hDom : ∀ j, ‖p j‖ ≤ g (i j) := by
    intro j
    have hD : 0 ≤ (j : ℝ) + 1 := by positivity
    have hRound : |(nearest m ((j : ℤ)+1) : ℝ)| ≤ c * ((j : ℝ)+1) := by
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_nonneg hD, q, c,
        div_mul_eq_mul_div] using nearest_abs_le m ((j : ℤ)+1)
    rw [Real.norm_eq_abs]
    dsimp [p]
    rw [abs_mul]
    have hp := mul_nonneg hc.le hD
    calc
      _ ≤ (c * ((j : ℝ)+1)) * |upperMass l (j+1) - lowerMass l (j+1)| :=
        mul_le_mul_of_nonneg_right hRound (abs_nonneg _)
      _ = c * (((j : ℝ)+1) * |upperMass l (j+1) - lowerMass l (j+1)|) := by ring
      _ ≤ c * (upperMass l (j+1) * (((j : ℝ)+1)^2/v + ((j : ℝ)+1)^4/(3*v^2))) := by
        exact mul_le_mul_of_nonneg_left (by
          simpa only [Nat.cast_add, Nat.cast_one, v] using weighted_mass_gap_le hl (j+1)) hc.le
      _ = g (i j) := by
        dsimp [g, i, v, upperMass]
        push_cast
        ring
  have hg : HasSum g (c * ((1/v) * v + (1/(3*v^2)) * (3*v^2+v))) := by
    exact (((hasSum_centered_sq (l : ℝ≥0)).mul_left (1/v)).add
      ((hasSum_centered_fourth (l : ℝ≥0)).mul_left (1/(3*v^2)))).mul_left c
  have hp : Summable (fun j ↦ ‖p j‖) :=
    (hg.summable.comp_injective hi).of_norm_bounded (fun j ↦ by simpa using hDom j)
  have hIntEq : (∑' j, p j) = ∫ k, (roundedCount m l k : ℝ) ∂Po((l : ℝ≥0)) := by
    rw [integral_poissonMeasure]
    exact (roundedMean_pair_sum m l).tsum_eq
  rw [← hIntEq, ← Real.norm_eq_abs]
  calc
    ‖∑' j, p j‖ ≤ ∑' j, ‖p j‖ := norm_tsum_le_tsum_norm hp
    _ ≤ ∑' k, g k := Summable.tsum_le_tsum_of_inj i hi (fun k _ ↦ hg₀ k) hDom hp hg.summable
    _ = c * ((1/v) * v + (1/(3*v^2)) * (3*v^2+v)) := hg.tsum_eq
    _ ≤ _ := by
      have hv1 : 1 ≤ v := by dsimp [v]; exact_mod_cast (show 1 ≤ l by omega)
      change 2/q * ((1/v) * v + (1/(3*v^2)) * (3*v^2+v)) ≤ 14/(3*q)
      have hmain : (1/v) * v + (1/(3*v^2)) * (3*v^2+v) ≤ 7/3 := by
        field_simp
        nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hv1)]
      calc
        _ ≤ 2/q * (7/3) := mul_le_mul_of_nonneg_left hmain hc.le
        _ = _ := by ring_nf

end C153.PoissonRounding
