/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Integration
import LeanPool.FPPFluctuations.Cells.Amp.Moment
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The chain estimate for pressure

Hölder across colors preserves the product of the one-step moments. Summing
this product in jump coordinates then yields a power of a single sum.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

namespace FPPFluctuations.Arr

private theorem lintegral_pressure_colored {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k b : ℕ} (hb : 0 < b) (color : Fin k → Fin b)
    (f : Fin k → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (hind : ∀ c : Fin b, iIndepFun (fun i : {i // color i = c} => f i.val) P) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, f i ω)) ∂P) ≤
      ∏ i, (∫⁻ ω, ENNReal.ofReal (Real.exp ((b : ℝ) * f i ω)) ∂P) ^ ((b : ℝ)⁻¹) := by
  classical
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let G (i : Fin k) (ω : Ω) := ENNReal.ofReal (Real.exp ((b : ℝ) * f i ω))
  let H (c : Fin b) (ω : Ω) := ∏ i : {i // color i = c}, G i.val ω
  have hG (i) : Measurable (G i) := ((hf i).const_mul _).exp.ennreal_ofReal
  have hH (c) : Measurable (H c) :=
    Finset.measurable_fun_prod _ fun i _ => hG i.val
  have hweight : (∑ _c : Fin b, (b : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hb'.ne']
  have hsplit (ω : Ω) :
      ENNReal.ofReal (Real.exp (∑ i, f i ω)) = ∏ c : Fin b, H c ω ^ ((b : ℝ)⁻¹) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp only [H, ← ENNReal.prod_rpow_of_nonneg (inv_nonneg.mpr hb'.le)]
    rw [Fintype.prod_fiberwise color (fun i => G i ω ^ ((b : ℝ)⁻¹))]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [G]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hb'.le),
      ← Real.exp_mul, mul_assoc ((b : ℝ)), mul_comm (f i ω), ← mul_assoc, mul_inv_cancel₀ hb'.ne',
      one_mul]
  have hfactor (c : Fin b) :
      (∫⁻ ω, H c ω ∂P) = ∏ i : {i // color i = c}, ∫⁻ ω, G i.val ω ∂P := by
    apply lintegral_prod_eq_prod_lintegral_of_indepFun
    · exact (hind c).comp (fun _ x => ENNReal.ofReal (Real.exp ((b : ℝ) * x)))
        (fun _ => (measurable_id.const_mul _).exp.ennreal_ofReal)
    · exact fun i => hG i.val
  simp_rw [hsplit]
  refine (ENNReal.lintegral_prod_norm_pow_le univ (fun c _ => (hH c).aemeasurable)
    hweight (fun _ _ => inv_nonneg.mpr hb'.le)).trans_eq ?_
  simp only [hfactor, ← ENNReal.prod_rpow_of_nonneg (inv_nonneg.mpr hb'.le)]
  exact Fintype.prod_fiberwise color (fun i => (∫⁻ ω, G i ω ∂P) ^ ((b : ℝ)⁻¹))

private def pressureJumpPath {k : ℕ} (d : Fin k → ℤ) (i : Fin (k + 1)) : ℤ :=
  ∑ j ∈ Finset.range i.val, if h : j < k then d ⟨j, h⟩ else 0

private theorem pressure_jumpPath_step {k : ℕ} (d : Fin k → ℤ) (i : Fin k) :
    pressureJumpPath d i.succ - pressureJumpPath d i.castSucc = d i := by
  simp [pressureJumpPath, Finset.sum_range_succ, i.isLt]

private theorem pressure_jumpPath_recover {k : ℕ} (js : Fin (k + 1) → ℤ) (h0 : js 0 = 0)
    (i : Fin (k + 1)) :
    pressureJumpPath (fun j => js j.succ - js j.castSucc) i = js i := by
  induction i using Fin.induction with
  | zero => simpa [pressureJumpPath] using h0.symm
  | succ i ih =>
    have h := pressure_jumpPath_step (fun j => js j.succ - js j.castSucc) i
    rw [ih] at h
    linarith only [h]

/-- Chain bound with any finite coloring and almost-sure domination by a chain. -/
theorem lintegral_pressure_chain_colored {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
 {k b : ℕ} (hb : 0 < b) (color : Fin k → Fin b)
    (Y : Fin k → ℤ → ℤ → Ω → ℝ) (hY : ∀ i j j', Measurable (Y i j j'))
    (hind : ∀ (c : Fin b) (js : Fin (k + 1) → ℤ),
      iIndepFun (fun i : {i // color i = c} => Y i.val (js i.val.castSucc) (js i.val.succ)) P)
    (a θ : ℝ) (hθ : 0 ≤ θ) (g : ℤ → ℝ≥0∞)
    (hg : ∀ i j j', ∫⁻ ω, ENNReal.ofReal (Real.exp (b * θ * (a - Y i j j' ω))) ∂P ≤ g (j' - j))
    (T : Ω → ℝ)
    (hT : ∀ᵐ ω ∂P, ∃ js : Fin (k + 1) → ℤ, js 0 = 0 ∧
      ∑ i : Fin k, Y i (js i.castSucc) (js i.succ) ω ≤ T ω) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (k * a - T ω))) ∂P ≤
      (∑' d : ℤ, g d ^ ((b : ℝ)⁻¹)) ^ k := by
  classical
  let f (d : Fin k → ℤ) (i : Fin k) (ω : Ω) :=
    θ * (a - Y i (pressureJumpPath d i.castSucc) (pressureJumpPath d i.succ) ω)
  let Z (d : Fin k → ℤ) (ω : Ω) := ENNReal.ofReal (Real.exp (∑ i, f d i ω))
  have hf d i : Measurable (f d i) := ((hY i _ _).const_sub a).const_mul θ
  have hZ d : Measurable (Z d) :=
    (Finset.measurable_fun_sum _ fun i _ => hf d i).exp.ennreal_ofReal
  have hm d : (∫⁻ ω, Z d ω ∂P) ≤ ∏ i, g (d i) ^ ((b : ℝ)⁻¹) := by
    refine (lintegral_pressure_colored hb color (f d) (hf d) (fun c => ?_)).trans ?_
    · exact (hind c (pressureJumpPath d)).comp (fun _ x => θ * (a - x))
        (fun _ => (measurable_id.const_sub a).const_mul θ)
    · apply Finset.prod_le_prod
      intro i _
      apply ENNReal.rpow_le_rpow _ (by positivity)
      simpa only [f, ← mul_assoc, pressure_jumpPath_step] using
        hg i (pressureJumpPath d i.castSucc) (pressureJumpPath d i.succ)
  calc
    _ ≤ ∫⁻ ω, ∑' d, Z d ω ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hT] with ω ⟨js, h0, hj⟩
      let d : Fin k → ℤ := fun i => js i.succ - js i.castSucc
      refine le_trans ?_ (le_tsum (fun i => Z i ω) d)
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simp only [f, d, pressure_jumpPath_recover js h0, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hj _) hθ
    _ = ∑' d, ∫⁻ ω, Z d ω ∂P := lintegral_tsum fun d => (hZ d).aemeasurable
    _ ≤ _ := (tsum_le_tsum hm).trans_eq (Cells.amp_tsum_jump_prod k (fun d =>
      g d ^ ((b : ℝ)⁻¹)))

/-- The chain bound for steps independent within residue classes. -/
theorem lintegral_exp_chain_le_tsum {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
 (k b : ℕ) (hb : 0 < b) (F : Fin k → MeasurableSpace Ω)
    (hF : ∀ i, F i ≤ mΩ)
    (hind : ∀ c : ℕ, iIndep (fun i : {i : Fin k // (i : ℕ) % b = c} => F i) P)
    (Y : Fin k → ℤ → ℤ → Ω → ℝ) (hY : ∀ i j j', Measurable[F i] (Y i j j'))
    (a θ : ℝ) (hθ : 0 ≤ θ) (g : ℤ → ℝ≥0∞)
    (hg : ∀ i j j', ∫⁻ ω, ENNReal.ofReal (Real.exp (b * θ * (a - Y i j j' ω))) ∂P ≤ g (j' - j))
    (T : Ω → ℝ)
    (hT : ∀ ω, ∃ js : Fin (k + 1) → ℤ, js 0 = 0 ∧
      ∑ i : Fin k, Y i (js i.castSucc) (js i.succ) ω ≤ T ω) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (k * a - T ω))) ∂P ≤
      (∑' d : ℤ, g d ^ ((b : ℝ)⁻¹)) ^ k := by
  let color (i : Fin k) : Fin b := ⟨i.val % b, Nat.mod_lt _ hb⟩
  refine lintegral_pressure_chain_colored P hb color Y
    (fun i j j' => (hY i j j').mono (hF i) le_rfl) (fun c js => ?_)
    a θ hθ g hg T (Eventually.of_forall hT)
  rw [iIndepFun_iff_iIndep]
  let e (i : {i // color i = c}) : {i : Fin k // (i : ℕ) % b = c.val} :=
    ⟨i.val, congrArg Fin.val i.property⟩
  refine iIndep_of_iIndep_of_le ((hind c.val).precomp (g := e) (fun _ _ he => Subtype.ext
    (congrArg (fun q : {i : Fin k // (i : ℕ) % b = c.val} => q.val) he))) ?_
  exact fun i => (hY i.val _ _).comap_le

end FPPFluctuations.Arr
