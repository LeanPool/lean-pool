/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153PreparedRingLaw

/-! The centered rounding and shifted-target mixture in C153 v0.11, (13). -/

@[expose] public section

noncomputable section

namespace C153.PreparedRing

open C153.FiniteSampleCH C153.PhysicalTimeK C153.NoisyTargetPMF
open scoped BigOperators

/-- The defect between the cumulative wrap count and the integer observation
time. Under the Poisson clock this is the random variable `Aₙ` in (13). -/
def roundingDefect {q : ℕ} (hq : 0 < q) (n k : ℕ) : ℤ :=
  (wraps (center hq) k : ℤ) - (n : ℤ)

theorem roundingDefect_eq_intDiv {q : ℕ} (hq : 0 < q) (n k : ℕ) :
    roundingDefect hq n k =
      ((k : ℤ) - (n : ℤ) * q + (((q - 1) / 2 : ℕ) : ℤ)) / (q : ℤ) := by
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [roundingDefect, wraps, center, Int.natCast_div, Nat.cast_add]
  have ha : ((((q - 1) / 2 : ℕ) : ℤ) + (k : ℤ)) =
      (k - (n : ℤ) * q + (((q - 1) / 2 : ℕ) : ℤ)) + (n : ℤ) * q := by ring
  simp only [Int.natCast_div] at ha
  rw [ha, Int.add_mul_ediv_right _ _ hq']
  omega

/-- The defect is the nearest integer to the mean-centered normalized
Poisson count, with odd period as in (13). -/
theorem roundingDefect_eq_round {q : ℕ} (hq : 0 < q) (ho : Odd q) (n k : ℕ) :
    roundingDefect hq n k = round (((k : ℝ) - (n : ℝ) * q) / (q : ℝ)) := by
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hc : 2 * (center hq).val + 1 = q := by
    rcases ho with ⟨m, hm⟩
    simp only [center]
    omega
  have hc' : (2 : ℝ) * ((center hq).val : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hc
  let r := ((center hq).val + k) % q
  have hr : r < q := Nat.mod_lt _ hq
  have hr' : (r : ℝ) ≤ (q : ℝ) - 1 := by
    have hr₁ : r + 1 ≤ q := by omega
    have hr₂ : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hr₁
    linarith
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hdiv : q * wraps (center hq) k + r = (center hq).val + k :=
    Nat.div_add_mod _ _
  have hdiv' : (q : ℝ) * (wraps (center hq) k : ℝ) + (r : ℝ) =
      ((center hq).val : ℝ) + (k : ℝ) := by exact_mod_cast hdiv
  symm
  apply (round_eq_iff).mpr
  constructor
  · apply (le_div_iff₀ hq').mpr
    push_cast [roundingDefect]
    nlinarith
  · apply (div_lt_iff₀ hq').mpr
    push_cast [roundingDefect]
    nlinarith

/-- The Poisson law of the centered wrap defect. -/
def roundingDefectLaw {q : ℕ} (hq : 0 < q) (n : ℕ) : PMF ℤ :=
  (poissonPMF (clockRate q n)).map (roundingDefect hq n)

private theorem shifted_pmf_apply (p : PMF ℤ) (a x : ℤ) :
    (p.map (fun y : ℤ => y + a)) x = p (x - a) := by
  rw [PMF.map_apply]
  have ha (y : ℤ) : x = y + a ↔ y = x - a := by omega
  simp_rw [ha]
  exact tsum_ite_eq (x - a) p

/-- The true physical law is the target law translated by the independent
centered wrap defect and averaged over its actual Poisson PMF. -/
theorem physicalTimeLaw_eq_defect_mixture {q : ℕ} (hq : 0 < q) (D : ℝ)
    (hD : 0 ≤ D) (n : ℕ) :
    physicalTimeLaw (model hq D hD) n =
      (roundingDefectLaw hq n).bind (fun a : ℤ =>
        (noisyShiftLaw D hD n).map (fun y : ℤ => y + a)) := by
  rw [physicalTimeLaw_eq_independentCountLaw, roundingDefectLaw, PMF.bind_map]
  unfold independentCountLaw noisyShiftLaw
  dsimp only
  apply congrArg ((poissonPMF (clockRate q n)).bind)
  funext k
  simp only [Function.comp_apply, PMF.map_bind, PMF.map_comp]
  congr 1
  funext a
  congr 1
  funext b
  simp only [Function.comp_apply, roundingDefect]
  omega

/-- The exact mixture equation, as real point masses suitable for the total
variation and discrete-difference estimates. -/
theorem physicalTimeLaw_toReal_defect_mixture {q : ℕ} (hq : 0 < q) (D : ℝ)
    (hD : 0 ≤ D) (n : ℕ) (x : ℤ) :
    (physicalTimeLaw (model hq D hD) n x).toReal =
      ∑' a : ℤ, (roundingDefectLaw hq n a).toReal *
        (noisyShiftLaw D hD n (x - a)).toReal := by
  rw [physicalTimeLaw_eq_defect_mixture, PMF.bind_apply]
  simp only [shifted_pmf_apply]
  rw [ENNReal.tsum_toReal_eq]
  · simp only [ENNReal.toReal_mul]
  · intro a
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- The one-sided Poisson law of integer displacements, with zero mass below zero. -/
def integerPoissonLaw (t : NNReal) : PMF ℤ :=
  (poissonPMF t).map (fun a : ℕ => (a : ℤ))

private theorem reflected_pmf_apply (p : PMF ℤ) (a x : ℤ) :
    (p.map (fun y : ℤ => a - y)) x = p (a - x) := by
  rw [PMF.map_apply]
  have ha (y : ℤ) : x = a - y ↔ y = a - x := by omega
  simp_rw [ha]
  exact tsum_ite_eq (a - x) p

/-- The exact target point mass, in convolution form over integer counts. -/
theorem noisyShiftLaw_toReal_convolution (D : ℝ) (hD : 0 ≤ D) (n : ℕ) (x : ℤ) :
    (noisyShiftLaw D hD n x).toReal =
      ∑' a : ℤ, (integerPoissonLaw (noiseRate D hD n) a).toReal *
        (integerPoissonLaw (noiseRate D hD n) ((n : ℤ) + a - x)).toReal := by
  let p := integerPoissonLaw (noiseRate D hD n)
  have he : noisyShiftLaw D hD n = p.bind (fun a : ℤ =>
      p.map (fun b : ℤ => (n : ℤ) + a - b)) := by
    simp only [p, integerPoissonLaw, PMF.bind_map, PMF.map_comp]
    rfl
  rw [he, PMF.bind_apply]
  dsimp only [p]
  simp only [reflected_pmf_apply]
  rw [ENNReal.tsum_toReal_eq]
  · simp only [ENNReal.toReal_mul]
  · intro a
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Literal real-valued one-sided Poisson masses, including zero at
negative integer counts. -/
theorem integerPoissonLaw_toReal (t : NNReal) (x : ℤ) :
    (integerPoissonLaw t x).toReal =
      match x with
      | Int.ofNat k => Real.exp (-(t : ℝ)) * (t : ℝ) ^ k / (k.factorial : ℝ)
      | Int.negSucc _ => 0 := by
  rw [integerPoissonLaw, PMF.map_apply]
  cases x with
  | ofNat k =>
    have h (j : ℕ) : (Int.ofNat k = (j : ℤ)) ↔ j = k := by
      change ((k : ℤ) = (j : ℤ)) ↔ j = k
      omega
    simp_rw [h]
    rw [tsum_ite_eq]
    exact ProbabilityTheory.poissonMeasure_real_singleton t k
  | negSucc k =>
    have h (j : ℕ) : Int.negSucc k ≠ (j : ℤ) := by omega
    simp [h]


end C153.PreparedRing
