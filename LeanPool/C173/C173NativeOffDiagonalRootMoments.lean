/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173PosteriorPowerScale
public import LeanPool.C173.C173NativeOffDiagonalRoot
import Mathlib.Tactic.Positivity

/-! # Common weighted posterior moments for true off-diagonal root coefficients -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace C173.Call47
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A common posterior power scale for a graded index family. Several
distinct off-diagonal words may have the same degree. The output scale
is shared across all eligible indices. -/
theorem posterior_weighted_moment_scale_family {J : Type*} (degree : J → ℕ)
    (R W : X → ℝ) (P : J → X → ℝ) (C : J → ℝ)
    (hRm : Measurable R) (hWm : Measurable W) (hW : ∀ x, 1 ≤ W x)
    (hR₀ : ∀ x, 0 ≤ R x) (hR : Integrable R μ) (hr : 0 < ∫ x, R x ∂μ)
    {k : ℕ} (hk : 0 < k) (hkI : Integrable (fun x ↦ R x * (W x) ^ k) μ)
    (hC : ∀ j, 0 ≤ C j) (hP : ∀ j, degree j ≤ k → Measurable (P j))
    (hGrowth : ∀ j, degree j ≤ k → ∀ x, |P j x| ≤ C j * (W x) ^ (degree j)) :
    let r := ∫ x, R x ∂μ
    ∃ M ≥ 1, r * M ^ k = (∫ x, R x * (W x) ^ k ∂μ) ∧
      ∀ j, degree j ≤ k → |(∫ x, R x * P j x ∂μ)/r| ≤ C j * M ^ (degree j) := by
  let r := ∫ x, R x ∂μ
  let w (x : X) := ENNReal.ofReal (R x/r)
  let νp := μ.withDensity w
  have hm : Measurable w := ENNReal.measurable_ofReal.comp (hRm.div_const r)
  have hfin : ∀ᵐ x ∂μ, w x < ∞ := Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  have hwr (x : X) : (w x).toReal = R x/r := ENNReal.toReal_ofReal (div_nonneg (hR₀ x) hr.le)
  let : IsProbabilityMeasure νp := ⟨by
    change μ.withDensity w univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (R x/r) ∂μ) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (hR.div_const r)
      (Eventually.of_forall (fun x ↦ div_nonneg (hR₀ x) hr.le))]
    rw [integral_div]
    change ENNReal.ofReal (r/r) = 1
    rw [div_self hr.ne', ENNReal.ofReal_one]⟩
  have hIp (f : X → ℝ) (h : Integrable (fun x ↦ R x * f x) μ) : Integrable f νp := by
    apply (integrable_withDensity_iff_integrable_smul' hm hfin).mpr
    simpa only [hwr, smul_eq_mul, div_mul_eq_mul_div] using h.div_const r
  have hμp (f : X → ℝ) : (∫ x, f x ∂νp) = (∫ x, R x * f x ∂μ)/r := by
    rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
    simp only [hwr, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  let M := (∫ x, (W x) ^ k ∂νp) ^ ((k : ℝ)⁻¹)
  obtain ⟨hM, hMk, hJ⟩ := integrals_power_le_common_scale hWm hW hk (hIp _ hkI)
  refine ⟨M, hM, ?_, fun j hj ↦ ?_⟩
  · change r * M ^ k = _
    rw [show M ^ k = ∫ x, (W x) ^ k ∂νp from hMk, hμp, mul_div_cancel₀ _ hr.ne']
  · rw [← hμp]
    obtain ⟨hi, hb⟩ := hJ (degree j) hj
    have hAB : Integrable (fun x ↦ C j * (W x) ^ (degree j)) νp := hi.const_mul (C j)
    have hpI : Integrable (P j) νp :=
      hAB.mono' (hP j hj).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hGrowth j hj x)
    have hh : (∫ x, |P j x| ∂νp) ≤ ∫ x, C j * (W x) ^ (degree j) ∂νp :=
      integral_mono hpI.abs hAB (hGrowth j hj)
    exact abs_integral_le_integral_abs.trans (hh.trans (by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (hC j)))


namespace NativeMixedScorePoly

/-- The weighted degree which assigns weight (j) to a normalized
conditional density jet of order (j). Constants and the two unused
action-only atoms have degree zero. -/
def posteriorDegree : NativeMixedScorePoly → ℕ
  | .coeff _ => 0
  | .slope _ => 0
  | .cross _ _ => 0
  | .ratio w => w.length
  | .neg p => p.posteriorDegree
  | .add p q => max p.posteriorDegree q.posteriorDegree
  | .mul p q => p.posteriorDegree + q.posteriorDegree

/-- The ratio derivation adds at most one to posterior weight. -/
theorem posteriorDegree_diff_le (v : NativeGraphParams) (p : NativeMixedScorePoly) :
    (p.diff v).posteriorDegree ≤ p.posteriorDegree + 1 := by
  induction p with
  | coeff _ | slope _ | cross _ _ | ratio _ => simp [diff, posteriorDegree]
  | neg _ hp => exact hp
  | add p q hp hq =>
    change max _ _ ≤ max p.posteriorDegree q.posteriorDegree + 1
    exact max_le (hp.trans (Nat.add_le_add_right (le_max_left p.posteriorDegree
      q.posteriorDegree) _))
      (hq.trans (Nat.add_le_add_right (le_max_right p.posteriorDegree q.posteriorDegree) _))
  | mul p q hp hq =>
    change max ((p.diff v).posteriorDegree + q.posteriorDegree)
      (p.posteriorDegree + (q.diff v).posteriorDegree) ≤ p.posteriorDegree + q.posteriorDegree + 1
    exact max_le (by omega) (by omega)

/-- Every universal observed root score of order (n) has total
posterior degree at most (n). -/
theorem posteriorDegree_observedScore_le (w : List NativeGraphParams) :
    (observedScore w).posteriorDegree ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons v w hw =>
    change max ((observedScore w).diff v).posteriorDegree
      (1 + (observedScore w).posteriorDegree) ≤ w.length + 1
    exact max_le ((posteriorDegree_diff_le v _).trans (Nat.add_le_add_right hw _)) (by omega)

/-- If the normalized order-(j) fibre moment is at most (C_j M^j),
then every weighted expression of degree (d) is at most (A M^d).
Only the finitely many orders (jle d) are needed. -/
theorem eval_abs_le_posterior_weight (p : NativeMixedScorePoly) (C : List NativeGraphParams → ℝ)
    (hC : ∀ j, 0 ≤ C j) :
    ∃ A ≥ 0, ∀ (M : ℝ), 1 ≤ M → ∀ (Z : List NativeGraphParams → ℝ),
      (∀ j, j.length ≤ p.posteriorDegree → |Z j| ≤ C j * M ^ j.length) →
      |p.eval (fun _ ↦ 0) (fun _ _ ↦ 0) Z| ≤ A * M ^ p.posteriorDegree := by
  induction p with
  | coeff c =>
    exact ⟨|c|, abs_nonneg _, fun _ _ _ _ ↦ by simp only [eval, posteriorDegree, pow_zero,
      mul_one, le_refl]⟩
  | slope _ | cross _ _ =>
    exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [eval]⟩
  | ratio j => exact ⟨C j, hC j, fun _ _ _ h ↦ h j le_rfl⟩
  | neg p hp =>
    obtain ⟨A, hA, h⟩ := hp
    exact ⟨A, hA, fun M hM Z hZ ↦ by simpa only [eval, posteriorDegree, abs_neg] using h M hM Z hZ⟩
  | add p q hp hq =>
    obtain ⟨A, hA, hp⟩ := hp
    obtain ⟨B, hB, hq⟩ := hq
    refine ⟨A + B, add_nonneg hA hB, fun M hM Z hZ ↦ ?_⟩
    rw [eval, posteriorDegree, add_mul]
    have hp' := (hp M hM Z (fun j hj ↦ hZ j (hj.trans (le_max_left p.posteriorDegree
      q.posteriorDegree)))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_left p.posteriorDegree
        q.posteriorDegree)) hA)
    have hq' := (hq M hM Z (fun j hj ↦ hZ j (hj.trans (le_max_right p.posteriorDegree
      q.posteriorDegree)))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_right p.posteriorDegree
        q.posteriorDegree)) hB)
    exact (abs_add_le _ _).trans (add_le_add hp' hq')
  | mul p q hp hq =>
    obtain ⟨A, hA, hp⟩ := hp
    obtain ⟨B, hB, hq⟩ := hq
    refine ⟨A * B, mul_nonneg hA hB, fun M hM Z hZ ↦ ?_⟩
    rw [eval, abs_mul, posteriorDegree, pow_add]
    have hM₀ : 0 ≤ M := le_trans zero_le_one hM
    have hp' := hp M hM Z (fun j hj ↦ hZ j (hj.trans (Nat.le_add_right _ _)))
    have hq' := hq M hM Z (fun j hj ↦ hZ j (hj.trans (Nat.le_add_left _ _)))
    calc
      _ ≤ (A * M ^ p.posteriorDegree) * (B * M ^ q.posteriorDegree) :=
        mul_le_mul hp' hq' (abs_nonneg _) (mul_nonneg hA (pow_nonneg hM₀ _))
      _ = _ := by ring

end NativeMixedScorePoly

/-- The order-(n>0) observed root jet has a squared bound in terms of
the one unnormalized positive moment (R W^{2n}) of the original fibre.
The constant is chosen before the fibre measure and all its input data
and depends only on the finite growth constants and the order. -/
theorem sq_offDiagonalRootScore_le_weighted_fibre_moment (w : List NativeGraphParams)
    (hn : 0 < w.length) (C : List NativeGraphParams → ℝ)
    (hC : ∀ j, 0 ≤ C j) :
    ∃ B ≥ 0, ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
      (R W : X → ℝ) (P : List NativeGraphParams → X → ℝ)
      (_ : Measurable R) (_ : Measurable W) (_ : ∀ x, 1 ≤ W x)
      (_ : ∀ x, 0 ≤ R x) (_ : Integrable R μ) (_ : 0 < ∫ x, R x ∂μ)
      (_ : Integrable (fun x ↦ R x * (W x) ^ (2 * w.length)) μ)
      (_ : ∀ j, j.length ≤ 2 * w.length → Measurable (P j))
      (_ : ∀ j, j.length ≤ 2 * w.length → ∀ x, |P j x| ≤ C j * (W x) ^ j.length),
      let r := ∫ x, R x ∂μ
      let Z (j : List NativeGraphParams) := (∫ x, R x * P j x ∂μ)/r
      (√r * (NativeMixedScorePoly.observedScore w).eval (fun _ ↦ 0) (fun _ _ ↦ 0) Z) ^ 2 ≤ B
        * (∫ x, R x * (W x) ^ (2 * w.length) ∂μ) := by
  obtain ⟨A, hA, hpoly⟩ := (NativeMixedScorePoly.observedScore w).eval_abs_le_posterior_weight C hC
  refine ⟨A ^ 2, sq_nonneg _, ?_⟩
  intro X _ μ R W P hRm hWm hW hR₀ hRi hr hWi hP hGrowth
  let r := ∫ x, R x ∂μ
  let Z (j : List NativeGraphParams) := (∫ x, R x * P j x ∂μ)/r
  obtain ⟨M, hM, hMw, hZj⟩ := posterior_weighted_moment_scale_family List.length R W P C hRm
    hWm hW hR₀ hRi hr
    (show 0 < 2 * w.length by positivity) hWi hC hP hGrowth
  have hdeg := NativeMixedScorePoly.posteriorDegree_observedScore_le w
  have h := hpoly M hM Z (fun j hj ↦ hZj j (by omega))
  have hpow : |(NativeMixedScorePoly.observedScore w).eval (fun _ ↦ 0) (fun _ _ ↦ 0) Z| ≤ A
    * M ^ w.length :=
    h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hdeg) hA)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hpow 2
  rw [sq_abs, mul_pow] at hs
  change (√r * (NativeMixedScorePoly.observedScore w).eval (fun _ ↦ 0) (fun _ _ ↦ 0) Z) ^ 2 ≤ _
  rw [mul_pow, Real.sq_sqrt hr.le]
  calc
    _ ≤ r * (A ^ 2 * (M ^ w.length) ^ 2) := mul_le_mul_of_nonneg_left hs hr.le
    _ = A ^ 2 * (r * M ^ (2 * w.length)) := by rw [Nat.mul_comm 2 w.length, pow_mul]; ring
    _ = _ := by rw [hMw]


end C173.Call47
