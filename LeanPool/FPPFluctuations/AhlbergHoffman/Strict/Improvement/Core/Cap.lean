/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The bounded function of the costs of a list of crossings

Source: Part V, Section 8.4 (`links:cap-section`).

For `Q = q + 1`, `T > 0` and an integer `J ≥ 1`, `M_h = 2^h T` for `0 ≤ h < J`, the paper puts
`w_M(x) = min(x⁺, M) - min(x⁻, Q M)` and `w(x) = J⁻¹ ∑_{h < J} w_{M_h}(x)`. Each summand clips to
`[-Q M_h, M_h]`; hence `w` is bounded, nondecreasing and 1-Lipschitz, and `min(x⁺, T) ≤ w(x) + x⁻`.

The definitions are generic: they carry no road, phase or world. The bounds proved below take the
hypotheses the
paper has (`Q ≥ 1`, `T ≥ 0`, `J ≥ 1`) where they are needed.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- The one-cutoff clipped cost `w_M(x) = min(x⁺, M) - min(x⁻, Q M)` (Part V, Section 8.4), with `x⁺
= max x 0`
and `x⁻ = max (-x) 0`. -/
def capClip (Q M x : ℝ) : ℝ := min (max x 0) M - min (max (-x) 0) (Q * M)

/-- The bounded function `w(x) = J⁻¹ ∑_{h < J} w_{M_h}(x)` with the cutoffs `M_h = 2^h T`
(Part V, Section 8.4); `Q` bounds the number of links in a piece plus one. -/
noncomputable def capWeight (Q T : ℝ) (J : ℕ) (x : ℝ) : ℝ :=
  (J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, capClip Q (2 ^ h * T) x

/-- For a nonnegative cutoff and `Q ≥ 0`, `w_M` is the clamp of `x` to `[-Q M, M]`. -/
theorem capClip_eq_clamp {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) (x : ℝ) :
    capClip Q M x = max (-(Q * M)) (min x M) := by
  have hQM : 0 ≤ Q * M := mul_nonneg hQ hM
  unfold capClip
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- `w_M` is nondecreasing. -/
theorem capClip_mono {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) : Monotone (capClip Q M) := by
  intro x y hxy
  rw [capClip_eq_clamp hQ hM, capClip_eq_clamp hQ hM]
  exact max_le_max le_rfl (min_le_min hxy le_rfl)

/-- `w_M` is 1-Lipschitz. -/
theorem abs_capClip_sub_le {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) (x y : ℝ) :
    |capClip Q M x - capClip Q M y| ≤ |x - y| := by
  have hQM : 0 ≤ Q * M := mul_nonneg hQ hM
  have h1 : x - y ≤ |x - y| := le_abs_self _
  have h2 : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
  rw [capClip_eq_clamp hQ hM, capClip_eq_clamp hQ hM, abs_sub_le_iff]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- `w_M` takes values in `[-Q M, M]`. -/
theorem capClip_mem_Icc {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) (x : ℝ) :
    -(Q * M) ≤ capClip Q M x ∧ capClip Q M x ≤ M := by
  have hQM : 0 ≤ Q * M := mul_nonneg hQ hM
  rw [capClip_eq_clamp hQ hM]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- `w_M` is the identity on `[-Q M, M]`. -/
theorem capClip_eq_self {Q M x : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) (h₁ : -(Q * M) ≤ x) (h₂ : x ≤ M) :
    capClip Q M x = x := by
  rw [capClip_eq_clamp hQ hM, min_eq_left h₂, max_eq_right h₁]

/-- The paper's comparison `min(x⁺, M) ≤ w_M(x) + x⁻`, for a cutoff `M ≥ 0` (Part V, Section 8.4).
-/
theorem min_max_le_capClip_add {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) (x : ℝ) :
    min (max x 0) M ≤ capClip Q M x + max (-x) 0 := by
  have hQM : 0 ≤ Q * M := mul_nonneg hQ hM
  unfold capClip
  have : min (max (-x) 0) (Q * M) ≤ max (-x) 0 := min_le_left _ _
  linarith

/-- `w` is nondecreasing (Part V, Section 8.4). -/
theorem capWeight_mono {Q T : ℝ} (J : ℕ) (hQ : 0 ≤ Q) (hT : 0 ≤ T) :
    Monotone (capWeight Q T J) := by
  intro x y hxy
  unfold capWeight
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => capClip_mono hQ ?_ hxy)
    (inv_nonneg.2 (Nat.cast_nonneg J))
  positivity

/-- `w` is 1-Lipschitz (Part V, Section 8.4). -/
theorem abs_capWeight_sub_le {Q T : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (x y : ℝ) :
    |capWeight Q T J x - capWeight Q T J y| ≤ |x - y| := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold capWeight
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hJ'.le), ← Finset.sum_sub_distrib]
  calc (J : ℝ)⁻¹ * |∑ h ∈ Finset.range J, (capClip Q (2 ^ h * T) x - capClip Q (2 ^ h * T) y)|
      ≤ (J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, |x - y| :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun h _ => abs_capClip_sub_le hQ (by positivity) x y))
          (inv_nonneg.2 hJ'.le)
    _ = |x - y| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hJ'.ne', one_mul]

/-- `w` is bounded: `|w(x)| ≤ Q 2^(J-1) T` for `Q ≥ 1` (the bound `B_0` of Part V, Section 8.4). -/
theorem abs_capWeight_le {Q T : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hQ : 1 ≤ Q) (hT : 0 ≤ T) (x : ℝ) :
    |capWeight Q T J x| ≤ Q * 2 ^ (J - 1) * T := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hQ0 : 0 ≤ Q := by linarith
  have hterm : ∀ h ∈ Finset.range J, |capClip Q (2 ^ h * T) x| ≤ Q * 2 ^ (J - 1) * T := by
    intro h hh
    have hh' : h ≤ J - 1 := by have := Finset.mem_range.1 hh; omega
    have hpow : (2 : ℝ) ^ h ≤ 2 ^ (J - 1) := pow_le_pow_right₀ (by norm_num) hh'
    have hM : 0 ≤ 2 ^ h * T := by positivity
    obtain ⟨h₁, h₂⟩ := capClip_mem_Icc hQ0 hM x
    have h3 : 2 ^ h * T ≤ 2 ^ (J - 1) * T := mul_le_mul_of_nonneg_right hpow hT
    have h4 : Q * (2 ^ h * T) ≤ Q * (2 ^ (J - 1) * T) := mul_le_mul_of_nonneg_left h3 hQ0
    have h5 : 2 ^ (J - 1) * T ≤ Q * (2 ^ (J - 1) * T) := by
      nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (J - 1)) hT]
    rw [abs_le]
    constructor <;> nlinarith
  unfold capWeight
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hJ'.le)]
  calc (J : ℝ)⁻¹ * |∑ h ∈ Finset.range J, capClip Q (2 ^ h * T) x|
      ≤ (J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, (Q * 2 ^ (J - 1) * T) :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
          (inv_nonneg.2 hJ'.le)
    _ = Q * 2 ^ (J - 1) * T := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hJ'.ne', one_mul]

/-- `w` is the identity on `[-T, T]` when `Q ≥ 1` and `J ≥ 1` (Part V, Section 8.4, "Here `w` is the
identity").
-/
theorem capWeight_eq_self {Q T : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hQ : 1 ≤ Q) {x : ℝ} (hx : |x| ≤ T) :
    capWeight Q T J x = x := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hT : 0 ≤ T := (abs_nonneg x).trans hx
  have hQ0 : 0 ≤ Q := by linarith
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
  have hterm : ∀ h ∈ Finset.range J, capClip Q (2 ^ h * T) x = x := by
    intro h _
    have hpow : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have h1 : T ≤ 2 ^ h * T := by nlinarith
    have h2 : T ≤ Q * (2 ^ h * T) := by nlinarith
    exact capClip_eq_self hQ0 (by positivity) (by linarith) (by linarith)
  unfold capWeight
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hJ'.ne', one_mul]

/-- The paper's comparison `min(x⁺, T) ≤ w(x) + x⁻` (Part V, Section 8.4; every cutoff is at least
`T`).
-/
theorem min_max_le_capWeight_add {Q T : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (x : ℝ) :
    min (max x 0) T ≤ capWeight Q T J x + max (-x) 0 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hterm : ∀ h ∈ Finset.range J,
      min (max x 0) T ≤ capClip Q (2 ^ h * T) x + max (-x) 0 := by
    intro h _
    have hpow : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have h1 : T ≤ 2 ^ h * T := by nlinarith
    exact (min_le_min le_rfl h1).trans (min_max_le_capClip_add hQ (by positivity) x)
  unfold capWeight
  have hsum : (J : ℝ) * min (max x 0) T ≤
      ∑ h ∈ Finset.range J, (capClip Q (2 ^ h * T) x + max (-x) 0) := by
    calc (J : ℝ) * min (max x 0) T = ∑ h ∈ Finset.range J, min (max x 0) T := by
          simp
      _ ≤ _ := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hJ'.le)
  rw [← mul_assoc, inv_mul_cancel₀ hJ'.ne', one_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hJ'.ne', one_mul] at this
  exact this

end AhlbergHoffman.Strict.Improvement
