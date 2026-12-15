/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.ThreeLines

/-!
# Interpolating the edge bounds

If, uniformly over phase vectors, the bilinear form at exponent `1` is at most `A₀` and the one
at exponent `1/2` is at most `A₁ √M`, then at exponent `1 - u` (`0 ≤ u ≤ 1/2`) it is at most
`A₀^{1-2u} A₁^{2u} M^u`. This is Hadamard's three-lines theorem for the function `tlF` of
`ThreeLines.lean`: on the edges `Re z = 0` and `Re z = 1/2` the imaginary part of `z` only
changes the phases.
-/

@[expose] public section


namespace SharpSingularity

open Finset Complex

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- The phase of `tlW π ζ z a`. -/
noncomputable def tlPh (π : Γ → ℝ) (ζ : Γ → ℂ) (z : ℂ) (a : Γ) : ℂ :=
  if 0 < π a then ζ a * Complex.exp ((Real.log (π a) : ℂ) * (-(z.im : ℂ) * I)) else 1

omit [DecidableEq Γ] [Fintype Γ] in
theorem norm_tlPh (π : Γ → ℝ) (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) (z : ℂ) (a : Γ) :
    ‖tlPh π ζ z a‖ = 1 := by
  classical
  unfold tlPh
  split_ifs
  · rw [norm_mul, hζ, one_mul, Complex.norm_exp]
    simp
  · simp

omit [DecidableEq Γ] [Fintype Γ] in
theorem tlW_eq_rpow_mul (π : Γ → ℝ) (hπ0 : ∀ a, 0 ≤ π a) (ζ : Γ → ℂ) {z : ℂ}
    (hz : z.re < 1) (a : Γ) :
    tlW π ζ z a = (((π a) ^ (1 - z.re) : ℝ) : ℂ) * tlPh π ζ z a := by
  classical
  unfold tlW tlPh
  split_ifs with h
  · rw [Real.rpow_def_of_pos h, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    ring
  · rw [le_antisymm (not_lt.mp h) (hπ0 a), Real.zero_rpow (by linarith)]
    simp

omit [DecidableEq Γ] in
theorem tlF_eq_phase (W : Γ → Γ → ℂ) (π : Γ → ℝ) (hπ0 : ∀ a, 0 ≤ π a) (ζ : Γ → ℂ) (M : ℝ)
    {z : ℂ} (hz : z.re < 1) :
    tlF W π ζ M z = Complex.exp (-((Real.log M : ℂ) * z)) *
      ∑ a, ∑ b, W a b * ((((π a) ^ (1 - z.re) * (π b) ^ (1 - z.re) : ℝ)) : ℂ) *
        tlPh π ζ z a * tlPh π ζ z b := by
  classical
  unfold tlF
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [tlW_eq_rpow_mul π hπ0 ζ hz, tlW_eq_rpow_mul π hπ0 ζ hz]
  push_cast
  ring

theorem norm_bilinear_rpow_le_interp {Γ : Type*} [Fintype Γ] (W : Γ → Γ → ℂ)
    (hW1 : ∀ a b, ‖W a b‖ ≤ 1) (π : Γ → ℝ) (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    (A0 A1 : ℝ) (_hA0 : 0 < A0) (_hA1 : 0 < A1)
    (h0 : ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a, ∑ b, W a b * ((π a * π b : ℝ) : ℂ) * ζ a * ζ b‖ ≤ A0)
    (h1 : ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a, ∑ b, W a b * ((Real.sqrt (π a) * Real.sqrt (π b) : ℝ) : ℂ) * ζ a * ζ b‖ ≤
        A1 * Real.sqrt (Fintype.card Γ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖ ≤
      A0 ^ (1 - 2 * u) * A1 ^ (2 * u) * (Fintype.card Γ : ℝ) ^ u := by
  classical
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast card_pos_of_sum hπ1
  have hph := norm_tlPh π ζ hζ
  have edge0 : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖tlF W π ζ (Fintype.card Γ) z‖ ≤ A0 := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    rw [tlF_eq_phase W π hπ0 ζ _ (by rw [hz]; norm_num), norm_mul, norm_exp_neg_log_mul, hz,
      mul_zero, neg_zero, Real.exp_zero, one_mul]
    simp only [sub_zero, Real.rpow_one]
    exact h0 _ (hph z)
  have edge1 : ∀ z ∈ Complex.re ⁻¹' {(1 / 2 : ℝ)}, ‖tlF W π ζ (Fintype.card Γ) z‖ ≤ A1 := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    rw [tlF_eq_phase W π hπ0 ζ _ (by rw [hz]; norm_num), norm_mul, norm_exp_neg_log_mul, hz]
    have hs : ∀ a, (π a) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt (π a) := by
      intro a; rw [Real.sqrt_eq_rpow]; norm_num
    simp only [hs]
    have he : Real.exp (-(Real.log (Fintype.card Γ) * (1 / 2))) * Real.sqrt (Fintype.card Γ) = 1
      := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM, ← Real.exp_add]
      simp
    calc Real.exp (-(Real.log (Fintype.card Γ) * (1 / 2))) *
          ‖∑ a, ∑ b, W a b * ((Real.sqrt (π a) * Real.sqrt (π b) : ℝ) : ℂ) *
            tlPh π ζ z a * tlPh π ζ z b‖
        ≤ Real.exp (-(Real.log (Fintype.card Γ) * (1 / 2))) *
            (A1 * Real.sqrt (Fintype.card Γ)) :=
          mul_le_mul_of_nonneg_left (h1 _ (hph z)) (Real.exp_pos _).le
      _ = A1 := by rw [mul_left_comm, he, mul_one]
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := tlF W π ζ (Fintype.card Γ)) (z := (u : ℂ)) (a := A0) (b := A1) (l := 0) (u := 1 / 2)
    (by norm_num) ⟨by simpa using hu0, by simpa using hu1⟩
    (differentiable_tlF W π ζ _).diffContOnCl (tlF_bdd hW1 hζ hπ0 hπ1) edge0 edge1
  have hexp : ((u : ℂ).re - 0) / (1 / 2 - 0) = 2 * u := by simp; ring
  rw [hexp, tlF_real hπ0 hM (by linarith), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hM _)] at h3
  have hpos : 0 < (Fintype.card Γ : ℝ) ^ u := Real.rpow_pos_of_pos hM u
  have hinv : (Fintype.card Γ : ℝ) ^ (-u) * (Fintype.card Γ : ℝ) ^ u = 1 := by
    rw [← Real.rpow_add hM]; simp
  calc ‖∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖
      = ((Fintype.card Γ : ℝ) ^ (-u) *
          ‖∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖) *
          (Fintype.card Γ : ℝ) ^ u := by
        rw [mul_comm ((Fintype.card Γ : ℝ) ^ (-u)), mul_assoc, hinv, mul_one]
    _ ≤ (A0 ^ (1 - 2 * u) * A1 ^ (2 * u)) * (Fintype.card Γ : ℝ) ^ u :=
        mul_le_mul_of_nonneg_right h3 hpos.le

end SharpSingularity
