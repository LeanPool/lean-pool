/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.MixedSignAux

/-! # Mixed sign -/

@[expose] public section

/-!
# Identification of the limiting sign kernel

Z, `eq:mixed-sign-identification`, `eq:same-level-sign-identification`.
Equality events are retained until the jump-coordinate atomlessness applies.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PathLaws.StationaryOCY.BF

private theorem half_sign_decomposition {n : ℕ} (k : Fin (n + 1)) (x y : ℝ)
    (z : JumpTimes (n - k.val) × JumpTimes n) :
    pairingIntegrand (fun r => (1 / 2 : ℝ) * Real.sign r) k x y z =
      (1 / 2 : ℝ) * MixedSign.switchingIntegrand k x y z +
        (1 / 2 : ℝ) * Real.sign (x + jump z.2 (Fin.last n)) := by
  unfold pairingIntegrand MixedSign.switchingIntegrand fourSign
  simp only [sub_sub, ← mul_sub, ← mul_add, ← Finset.mul_sum]

private theorem sign_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) :
    Integrable (fun ω => (1 / 2 : ℝ) * Real.sign (f ω)) μ :=
  Integrable.of_bound (measurable_const.mul (measurable_real_sign.comp hf)).aestronglyMeasurable
    (1 / 2) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_of_le_one_right (by norm_num) (abs_real_sign_le_one _))

private theorem integral_half_sign {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (a : ℝ) (hne : ∀ᵐ ω ∂μ, f ω ≠ a) :
    Integrable (fun ω => (1 / 2 : ℝ) * Real.sign (f ω - a)) μ ∧
    (∫ ω, (1 / 2 : ℝ) * Real.sign (f ω - a) ∂μ) =
      (μ {ω | a < f ω}).toReal - 1 / 2 := by
  classical
  refine ⟨sign_integrable μ (fun ω => f ω - a) (hf.sub measurable_const), ?_⟩
  let s := {ω | a < f ω}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf
  -- The pointwise identity is used only off the equality event (ZH-E8).
  have he : (fun ω => (1 / 2 : ℝ) * Real.sign (f ω - a)) =ᵐ[μ]
      (fun ω => s.indicator (fun _ => (1 : ℝ)) ω - 1 / 2) := by
    filter_upwards [hne] with ω hω
    by_cases h : a < f ω
    · rw [Real.sign_of_pos (sub_pos.mpr h), mul_one,
        Set.indicator_of_mem (show ω ∈ s from h)]
      norm_num
    · have hlt : f ω < a := lt_of_le_of_ne (le_of_not_gt h) hω
      rw [Real.sign_of_neg (sub_neg.mpr hlt),
        Set.indicator_of_notMem (show ω ∉ s from h)]
      norm_num
  rw [integral_congr_ae he,
    integral_sub ((integrable_const (1 : ℝ)).indicator hs) (integrable_const (1 / 2 : ℝ)),
    integral_indicator_const _ hs, integral_const]
  simp only [smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  rfl

private theorem ae_jump_ne {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (j : Fin (n + 1)) (hj : j ≠ 0) (a : ℝ) :
    ∀ᵐ γ ∂Q M x 0, jump γ j ≠ a := by
  have hv : j.val ≠ 0 := by
    intro h
    exact hj (Fin.ext h)
  have ht := ae_Q_coordinate_ne M x 0
    ⟨j.val - 1, by simp only [Fin.val_zero, Nat.sub_zero]; omega⟩ a
  change ∀ᵐ γ : JumpTimes n ∂(Q M x 0 : Measure (JumpTimes n)), jump γ j ≠ a
  change ∀ᵐ γ : JumpTimes n ∂(Q M x 0 : Measure (JumpTimes n)),
    γ ⟨j.val - 1, by omega⟩ ≠ a at ht
  filter_upwards [ht] with γ hγ
  simpa only [jump, hv, ↓reduceDIte] using hγ

private theorem half_sign_kernel {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (k : Fin (n + 1)) (x y : ℝ) :
    Integrable (fun γ => (1 / 2 : ℝ) * Real.sign (y - x - jump γ k)) (Q M x 0) ∧
    Integrable (fun γ => (1 / 2 : ℝ) * Real.sign (x + jump γ (Fin.last n))) (Q M x 0) ∧
    K0 M k x y =
      (∫ γ, (1 / 2 : ℝ) * Real.sign (y - x - jump γ k) ∂Q M x 0) +
      (∫ γ, (1 / 2 : ℝ) * Real.sign (x + jump γ (Fin.last n)) ∂Q M x 0) := by
  let μ : Measure (JumpTimes (n - k.val)) := Q M y k
  let ν : Measure (JumpTimes n) := Q M x 0
  have : IsProbabilityMeasure μ := (Q_probability M y k).2
  have : IsProbabilityMeasure ν := (Q_probability M x 0).2
  have hi := MixedSign.switching_integrable k x y μ ν
  have ha := sign_integrable ν (fun γ => x + jump γ (Fin.last n))
    (measurable_const.add (measurable_jump _))
  refine ⟨sign_integrable ν (fun γ => y - x - jump γ k)
    (measurable_const.sub (measurable_jump _)), ha, ?_⟩
  have ha' : Integrable (fun z : JumpTimes (n - k.val) × JumpTimes n =>
      (1 / 2 : ℝ) * Real.sign (x + jump z.2 (Fin.last n)))
      (μ.prod ν) := ha.comp_snd μ
  change (∫ z, pairingIntegrand (fun r => (1 / 2 : ℝ) * Real.sign r) k x y z ∂μ.prod ν) =
    (∫ γ : JumpTimes n, (1 / 2 : ℝ) * Real.sign (y - x - jump γ k) ∂ν) +
    (∫ γ : JumpTimes n, (1 / 2 : ℝ) * Real.sign (x + jump γ (Fin.last n)) ∂ν)
  simp_rw [half_sign_decomposition]
  rw [integral_add (hi.const_mul _) ha', integral_const_mul,
    show (∫ z, MixedSign.switchingIntegrand k x y z ∂μ.prod ν) =
      ∫ γ : JumpTimes n, Real.sign (y - x - jump γ k) ∂ν from
        (MixedSign.integral_switching β n M A hA hb k x y).2.2,
    ← integral_const_mul]
  have hsnd := integral_fun_snd (μ := μ) (ν := ν)
    (fun γ : JumpTimes n => (1 / 2 : ℝ) * Real.sign (x + jump γ (Fin.last n)))
  simp only [probReal_univ, one_smul] at hsnd
  exact congrArg (fun r =>
    (∫ γ : JumpTimes n, (1 / 2 : ℝ) * Real.sign (y - x - jump γ k) ∂ν) + r) hsnd

private theorem sign_pairing_eq {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (k : Fin (n.val + 1)) (x y : ℝ) :
    K0 M k x y = κ M k x y := by
  let q : Measure (JumpTimes n.val) := Q M x 0
  have : IsProbabilityMeasure q := (Q_probability M x 0).2
  -- Prefix conditioning and same-level replica exchange identify both sign averages.
  have hkernel : K0 M k x y =
      (∫ γ : JumpTimes n.val, (1 / 2 : ℝ) * Real.sign (y - x - jump γ k) ∂q) +
      (∫ γ : JumpTimes n.val, (1 / 2 : ℝ) * Real.sign (x + jump γ (Fin.last n.val)) ∂q) :=
    (half_sign_kernel M A hA hb k x y).2.2
  -- The terminal coordinate has no atom; the ambient level count is positive.
  have hlast : (Fin.last n.val : Fin (n.val + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    have hn := n.pos
    simp only [Fin.val_last, Fin.val_zero] at hv
    omega
  have ha := integral_half_sign q (fun γ => jump γ (Fin.last n.val))
    (measurable_jump _) (-x) (ae_jump_ne M x _ hlast (-x))
  have hanchor : (∫ γ : JumpTimes n.val,
      (1 / 2 : ℝ) * Real.sign (x + jump γ (Fin.last n.val)) ∂q) =
      (q {γ | -x < jump γ (Fin.last n.val)}).toReal - 1 / 2 := by
    simpa only [sub_neg_eq_add, add_comm x] using ha.2
  rw [hkernel, hanchor]
  change (∫ γ : JumpTimes n.val, (1 / 2 : ℝ) * Real.sign (y - x - jump γ k) ∂q) +
      ((q {γ | -x < jump γ (Fin.last n.val)}).toReal - 1 / 2) =
    (q {γ | -x < jump γ (Fin.last n.val)}).toReal -
      (q {γ | y - x < jump γ k}).toReal -
      if y = x ∧ k = 0 then 1 / 2 else 0
  by_cases hk : k = 0
  · subst k
    -- A level-zero jump is deterministic; retain its exact half-weight on the diagonal.
    simp only [jump_zero, sub_zero, integral_const, probReal_univ, one_smul]
    by_cases hy : y = x
    · subst y
      simp only [sub_self, Real.sign_zero, mul_zero, lt_self_iff_false, ofPred_false,
        measure_empty, ENNReal.toReal_zero, and_self, ↓reduceIte, sub_zero, zero_add]
    · rcases lt_or_gt_of_ne hy with hyx | hxy
      · have hneg : y - x < 0 := sub_neg.mpr hyx
        simp only [Real.sign_of_neg hneg, hneg, ofPred_true, measure_univ,
          ENNReal.toReal_one, hy, false_and, ↓reduceIte, sub_zero]
        ring
      · have hpos : 0 < y - x := sub_pos.mpr hxy
        simp only [Real.sign_of_pos hpos, not_lt.mpr hpos.le, ofPred_false,
          measure_empty, ENNReal.toReal_zero, hy, false_and, ↓reduceIte, sub_zero]
        ring
  · -- Every positive entrance coordinate is atomless, even for a terminal upper path.
    have he := integral_half_sign q (fun γ => jump γ k)
      (measurable_jump _) (y - x) (ae_jump_ne M x k hk (y - x))
    have hsign : (∫ γ : JumpTimes n.val,
        (1 / 2 : ℝ) * Real.sign (y - x - jump γ k) ∂q) =
        1 / 2 - (q {γ | y - x < jump γ k}).toReal := by
      have hp (γ : JumpTimes n.val) :
          (1 / 2 : ℝ) * Real.sign (y - x - jump γ k) =
            -((1 / 2 : ℝ) * Real.sign (jump γ k - (y - x))) := by
        rw [← neg_sub (jump γ k), Real.sign_neg]
        ring
      simp_rw [hp]
      rw [integral_neg, he.2]
      ring
    rw [hsign, ite_eq_right (fun h => hk h.2)]
    ring

/-- The limiting covariance kernel is the strict-tail entrance coefficient,
including the half-weight at a coincident level-zero mark;
Z, `eq:mixed-sign-identification`, `eq:same-level-sign-identification`.
The terminal upper path is included as the zero-dimensional quenched tail. -/
theorem sign_pairing_identity {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val)
    (k : Fin (n.val + 1)) (x y : ℝ) :
    Integrable
      (pairingIntegrand (fun r => (1 / 2 : ℝ) * Real.sign r) k x y)
      ((Q M.val y k).prod (Q M.val x 0)) ∧
    K0 M.val k x y = κ M.val k x y := by
  refine ⟨(kernel_spec M.val primitive0 k x y).1, ?_⟩
  exact sign_pairing_eq M.val
    (polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
    ENNReal.toReal_nonneg (polynomial_bound M) k x y

end PathLaws.StationaryOCY.BF
