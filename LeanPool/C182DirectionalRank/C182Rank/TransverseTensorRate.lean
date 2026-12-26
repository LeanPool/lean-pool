/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseTensorSpace

/-! Quantitative choice of actual transverse tensor space with linear
bandwidth, polynomial dimension, and exponential leakage in that bandwidth. -/

@[expose] public section
noncomputable section
namespace C182Rank
open Set MeasureTheory FourierTransform
open scoped FourierTransform ENNReal
theorem tensor_band_norm {B : ℝ} (hB : 0 ≤ B) {d : ℕ} (x : TensorSpace d)
    (hx : ∀ i, x i ∈ Icc (-B) B) : ‖x‖ ≤ Real.sqrt d * B := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i : Fin d, B^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (abs_le.mpr (hx i)) 2)
    _ = _ := by simp

theorem actual_transverse_tensor_at_bandwidth {a B : ℝ} (ha : 0 < a) (hB : 20 * a ≤ B) (d : ℕ) :
    ∃ M : ℕ, (B/(10*a))^(d+1) ≤ ((M:ℝ)+1)^(d+1) ∧ 5*a*((M:ℝ)+1) ≤ B ∧
      Module.finrank ℂ (tensorOrthonormalSpan ha M (M+1) (d+1)) = (M+1)^(d+1) ∧
      ∀ (v : TensorL2 (d+1)), v ∈ tensorOrthonormalSpan ha M (M+1) (d+1) →
      ((∫ x in transverseCubeTail a (d+1), ‖v x‖^2) ≤
        ((d+1:ℕ):ℝ) * ((16*a*transverseMass a)*Real.exp (-(Real.log 2/(20*a))*B)) * ‖v‖^2) ∧
      ∃ f : TensorSpace (d+1) → ℂ, Integrable f ∧ MemLp f 2 ∧
        (∀ x, (∃ i, x i ∉ Icc (-B) B) → f x = 0) ∧
        ((v : TensorSpace (d+1) → ℂ) =ᵐ[volume] (𝓕⁻ f : TensorSpace (d+1) → ℂ)) := by
  obtain ⟨M,hm,hfit,_⟩ := transverse_span_at_bandwidth ha hB
  have hBn : 0 ≤ B := by linarith
  refine ⟨M, pow_le_pow_left₀ (by positivity) hm _,hfit,tensor_span_finrank ha M (M+1) (d+1),?_⟩
  intro v hv
  refine ⟨(tensor_span_leakage_L2 ha M d hfit v hv).trans ?_,
      tensor_span_exact_inverse ha M (d+1) hfit v hv⟩
  -- Independent bound for the integer chosen in the construction. If desired,
  -- use the same floor construction to expose the lower bound on M itself.
  have hmass : 0 ≤ transverseMass a := integral_nonneg fun _ => sq_nonneg _
  have hM : B/(20*a) ≤ (M:ℝ) := by
    have hlo : B/(10*a) = 2*(B/(20*a)) := by field_simp; ring
    have hh : 1 ≤ B/(20*a) := (le_div_iff₀ (by positivity)).mpr (by simpa using hB)
    rw [hlo] at hm
    linarith
  have hpow : (1/2:ℝ)^M ≤ Real.exp (-(Real.log 2/(20*a))*B) := by
    have he : (1/2:ℝ) = Real.exp (- Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [he,← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      _ ≤ -(B/(20*a))* Real.log 2 := by nlinarith [mul_le_mul_of_nonneg_right hM hl]
      _ = _ := by ring
  gcongr

end C182Rank
