/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# The bound `Λ_u ≤ 1` for `0 ≤ u ≤ 1/2`

Let `W` be a matrix on a finite set `Γ` with entries of modulus at most one and orthogonal
rows, `∑_b W(a,b) conj W(a',b) = M 1[a = a']`, `M = |Γ|`. For a probability vector `π`,
phases `ζ` and `0 ≤ u ≤ 1/2`,

  `|∑_{a,b} W(a,b) (π_a π_b)^{1-u} ζ_a ζ_b| ≤ M^u`.

The case `u = 0` is the triangle inequality, `u = 1/2` is the operator bound `√M`, and the
general case follows from Hadamard's three-lines theorem applied to
`F(z) = M^{-z} ∑_{a,b} W(a,b) w_a(z) w_b(z)`, `w_a(z) = ζ_a π_a^{1-z}`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Complex

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- The weight `w_a(z) = ζ_a π_a^{1-z}` (zero off the support). -/
noncomputable def tlW (π : Γ → ℝ) (ζ : Γ → ℂ) (z : ℂ) (a : Γ) : ℂ :=
  if 0 < π a then ζ a * Complex.exp ((Real.log (π a) : ℂ) * (1 - z)) else 0

/-- `F(z) = M^{-z} ∑_{a,b} W(a,b) w_a(z) w_b(z)`. -/
noncomputable def tlF (W : Γ → Γ → ℂ) (π : Γ → ℝ) (ζ : Γ → ℂ) (M : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((Real.log M : ℂ) * z)) * ∑ a, ∑ b, W a b * tlW π ζ z a * tlW π ζ z b

omit [DecidableEq Γ] [Fintype Γ] in
theorem differentiable_tlW (π : Γ → ℝ) (ζ : Γ → ℂ) (a : Γ) :
    Differentiable ℂ fun z => tlW π ζ z a := by
  unfold tlW
  split_ifs
  · fun_prop
  · fun_prop

omit [DecidableEq Γ] in
theorem differentiable_tlF (W : Γ → Γ → ℂ) (π : Γ → ℝ) (ζ : Γ → ℂ) (M : ℝ) :
    Differentiable ℂ (tlF W π ζ M) := by
  unfold tlF
  refine Differentiable.mul (by fun_prop) ?_
  refine Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun b _ => ?_
  exact ((differentiable_const _).mul (differentiable_tlW π ζ a)).mul (differentiable_tlW π ζ b)

omit [DecidableEq Γ] [Fintype Γ] in
theorem norm_tlW (π : Γ → ℝ) (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) (z : ℂ) (a : Γ) :
    ‖tlW π ζ z a‖ = if 0 < π a then Real.exp (Real.log (π a) * (1 - z.re)) else 0 := by
  unfold tlW
  split_ifs
  · rw [norm_mul, hζ, one_mul, Complex.norm_exp]
    congr 1
    simp
  · simp

theorem norm_exp_neg_log_mul (M : ℝ) (z : ℂ) :
    ‖Complex.exp (-((Real.log M : ℂ) * z))‖ = Real.exp (-(Real.log M * z.re)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

/-- The operator bound: `|∑_{a,b} W(a,b) w_a w_b| ≤ √M ∑_a |w_a|²` for orthogonal rows. -/
theorem norm_quadratic_le (W : Γ → Γ → ℂ)
    (hWorth : ∀ a a', ∑ b, W a b * star (W a' b) = if a = a' then (Fintype.card Γ : ℂ) else 0)
    (w : Γ → ℂ) :
    ‖∑ a, ∑ b, W a b * w a * w b‖ ≤ Real.sqrt (Fintype.card Γ) * ∑ a, ‖w a‖ ^ 2 := by
  set M : ℝ := (Fintype.card Γ : ℝ) with hMdef
  -- column sums `z_b = ∑_a W(a,b) w_a`
  set zc : Γ → ℂ := fun b => ∑ a, W a b * w a
  have hrw : ∑ a, ∑ b, W a b * w a * w b = ∑ b, w b * zc b := by
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp only [zc, mul_sum]
    refine sum_congr rfl fun a _ => by ring
  have hz2 : ∑ b, ‖zc b‖ ^ 2 = M * ∑ a, ‖w a‖ ^ 2 := by
    have h1 : ∀ b, ((‖zc b‖ ^ 2 : ℝ) : ℂ) = ∑ a, ∑ a', w a * star (w a') *
        (W a b * star (W a' b)) := by
      intro b
      simp only [Complex.star_def]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      simp only [zc, map_sum, map_mul, sum_mul, mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by ring
    have h2 : (((∑ b, ‖zc b‖ ^ 2 : ℝ)) : ℂ) = ((M * ∑ a, ‖w a‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp_rw [← Complex.ofReal_pow]
      rw [show (∑ b, ((‖zc b‖ ^ 2 : ℝ) : ℂ)) = ∑ b, ∑ a, ∑ a', w a * star (w a') *
          (W a b * star (W a' b)) from sum_congr rfl fun b _ => h1 b]
      rw [sum_comm]
      simp_rw [sum_comm (s := (univ : Finset Γ)) (t := (univ : Finset Γ))
        (f := fun b a' => w _ * star (w a') * (W _ b * star (W a' b)))]
      simp_rw [← mul_sum, hWorth]
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [Complex.star_def]
      rw [Complex.mul_conj', hMdef]
      push_cast
      ring
    exact_mod_cast h2
  rw [hrw]
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hcs : (∑ b, ‖w b‖ * ‖zc b‖) ^ 2 ≤ (∑ b, ‖w b‖ ^ 2) * ∑ b, ‖zc b‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hz2] at hcs
  have hS0 : 0 ≤ ∑ b, ‖w b‖ ^ 2 := sum_nonneg fun b _ => by positivity
  have hT0 : 0 ≤ ∑ b, ‖w b‖ * ‖zc b‖ := sum_nonneg fun b _ => by positivity
  calc ‖∑ b, w b * zc b‖ ≤ ∑ b, ‖w b‖ * ‖zc b‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp
    _ ≤ Real.sqrt M * ∑ a, ‖w a‖ ^ 2 := by
        rw [← Real.sqrt_sq hT0, ← Real.sqrt_sq hS0, ← Real.sqrt_mul hM0]
        refine Real.sqrt_le_sqrt ?_
        nlinarith

variable {W : Γ → Γ → ℂ} {π : Γ → ℝ} {ζ : Γ → ℂ}

omit [DecidableEq Γ] in
theorem pi_le_one (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) (a : Γ) : π a ≤ 1 := by
  rw [← hπ1]
  exact single_le_sum (fun b _ => hπ0 b) (mem_univ a)

omit [DecidableEq Γ] in
theorem card_pos_of_sum (hπ1 : ∑ a, π a = 1) : 0 < Fintype.card Γ := by
  rcases isEmpty_or_nonempty Γ with h | h
  · simp at hπ1
  · exact Fintype.card_pos

omit [DecidableEq Γ] [Fintype Γ] in
/-- `|w_a(z)| ≤ π_a^{1 - Re z}`-type bounds: equality with `π_a` when `Re z = 0`. -/
theorem norm_tlW_re0 (hζ : ∀ a, ‖ζ a‖ = 1) (hπ0 : ∀ a, 0 ≤ π a) {z : ℂ} (hz : z.re = 0)
    (a : Γ) : ‖tlW π ζ z a‖ = π a := by
  rw [norm_tlW π ζ hζ, hz]
  split_ifs with h
  · simp [Real.exp_log h]
  · exact (le_antisymm (not_lt.mp h) (hπ0 a)).symm

omit [DecidableEq Γ] [Fintype Γ] in
theorem norm_tlW_sq_half (hζ : ∀ a, ‖ζ a‖ = 1) (hπ0 : ∀ a, 0 ≤ π a) {z : ℂ}
    (hz : z.re = 1 / 2) (a : Γ) : ‖tlW π ζ z a‖ ^ 2 = π a := by
  rw [norm_tlW π ζ hζ, hz]
  split_ifs with h
  · rw [← Real.exp_natCast_mul]
    push_cast
    rw [show (2 : ℝ) * (Real.log (π a) * (1 - 1 / 2)) = Real.log (π a) by ring, Real.exp_log h]
  · rw [le_antisymm (not_lt.mp h) (hπ0 a)]; simp

omit [DecidableEq Γ] in
theorem norm_tlW_le_one (hζ : ∀ a, ‖ζ a‖ = 1) (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    {z : ℂ} (hz : z.re ≤ 1) (a : Γ) : ‖tlW π ζ z a‖ ≤ 1 := by
  rw [norm_tlW π ζ hζ]
  split_ifs with h
  · rw [Real.exp_le_one_iff]
    have : Real.log (π a) ≤ 0 := Real.log_nonpos (hπ0 a) (pi_le_one hπ0 hπ1 a)
    nlinarith
  · exact zero_le_one

omit [DecidableEq Γ] in
theorem tlF_edge0 (hW1 : ∀ a b, ‖W a b‖ ≤ 1) (hζ : ∀ a, ‖ζ a‖ = 1) (hπ0 : ∀ a, 0 ≤ π a)
    (hπ1 : ∑ a, π a = 1) (M : ℝ) {z : ℂ} (hz : z.re = 0) : ‖tlF W π ζ M z‖ ≤ 1 := by
  unfold tlF
  rw [norm_mul, norm_exp_neg_log_mul, hz, mul_zero, neg_zero, Real.exp_zero, one_mul]
  calc ‖∑ a, ∑ b, W a b * tlW π ζ z a * tlW π ζ z b‖
      ≤ ∑ a, ∑ b, ‖W a b * tlW π ζ z a * tlW π ζ z b‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ∑ a, ∑ b, π a * π b := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        rw [norm_mul, norm_mul, norm_tlW_re0 hζ hπ0 hz, norm_tlW_re0 hζ hπ0 hz]
        have := hW1 a b
        have := mul_nonneg (hπ0 a) (hπ0 b)
        nlinarith
    _ = 1 := by rw [← sum_mul_sum, hπ1, one_mul]

theorem tlF_edge_half (hWorth : ∀ a a', ∑ b, W a b * star (W a' b) =
      if a = a' then (Fintype.card Γ : ℂ) else 0)
    (hζ : ∀ a, ‖ζ a‖ = 1) (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) {z : ℂ}
    (hz : z.re = 1 / 2) : ‖tlF W π ζ (Fintype.card Γ) z‖ ≤ 1 := by
  unfold tlF
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast card_pos_of_sum hπ1
  rw [norm_mul, norm_exp_neg_log_mul, hz]
  have hq := norm_quadratic_le W hWorth (fun a => tlW π ζ z a)
  simp only [norm_tlW_sq_half hζ hπ0 hz, hπ1, mul_one] at hq
  have he : Real.exp (-(Real.log (Fintype.card Γ) * (1 / 2))) * Real.sqrt (Fintype.card Γ) = 1 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM, ← Real.exp_add]
    simp
  calc Real.exp (-(Real.log (Fintype.card Γ) * (1 / 2))) *
        ‖∑ a, ∑ b, W a b * tlW π ζ z a * tlW π ζ z b‖
      ≤ Real.exp (-(Real.log (Fintype.card Γ) * (1 / 2))) * Real.sqrt (Fintype.card Γ) :=
        mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    _ = 1 := he

omit [DecidableEq Γ] in
theorem tlF_bdd (hW1 : ∀ a b, ‖W a b‖ ≤ 1) (hζ : ∀ a, ‖ζ a‖ = 1) (hπ0 : ∀ a, 0 ≤ π a)
    (hπ1 : ∑ a, π a = 1) :
    BddAbove ((norm ∘ tlF W π ζ (Fintype.card Γ)) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 (1 / 2)) := by
  refine ⟨(Fintype.card Γ : ℝ) ^ 2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz0, hz1⟩ := hz
  have hM : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast card_pos_of_sum hπ1
  simp only [Function.comp, tlF]
  rw [norm_mul, norm_exp_neg_log_mul]
  have he : Real.exp (-(Real.log (Fintype.card Γ) * z.re)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Real.log_nonneg hM
    nlinarith
  have hs : ‖∑ a, ∑ b, W a b * tlW π ζ z a * tlW π ζ z b‖ ≤ (Fintype.card Γ : ℝ) ^ 2 := by
    calc ‖∑ a, ∑ b, W a b * tlW π ζ z a * tlW π ζ z b‖
        ≤ ∑ a, ∑ b, ‖W a b * tlW π ζ z a * tlW π ζ z b‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ a : Γ, ∑ b : Γ, (1 : ℝ) := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          rw [norm_mul, norm_mul]
          have h1 := hW1 a b
          have h2 := norm_tlW_le_one hζ hπ0 hπ1 (z := z) (by linarith) a
          have h3 := norm_tlW_le_one hζ hπ0 hπ1 (z := z) (by linarith) b
          have := norm_nonneg (W a b)
          have := norm_nonneg (tlW π ζ z a)
          have := norm_nonneg (tlW π ζ z b)
          calc ‖W a b‖ * ‖tlW π ζ z a‖ * ‖tlW π ζ z b‖ ≤ 1 * 1 * 1 := by gcongr
            _ = 1 := by ring
      _ = (Fintype.card Γ : ℝ) ^ 2 := by simp [sq]
  calc Real.exp (-(Real.log (Fintype.card Γ) * z.re)) *
        ‖∑ a, ∑ b, W a b * tlW π ζ z a * tlW π ζ z b‖ ≤ 1 * (Fintype.card Γ : ℝ) ^ 2 :=
        mul_le_mul he hs (norm_nonneg _) zero_le_one
    _ = (Fintype.card Γ : ℝ) ^ 2 := one_mul _

omit [DecidableEq Γ] in
/-- The value at a real point: `F(u) = M^{-u} ∑ W(a,b) (π_aπ_b)^{1-u} ζ_a ζ_b`. -/
theorem tlF_real (hπ0 : ∀ a, 0 ≤ π a) (hM : 0 < (Fintype.card Γ : ℝ)) {u : ℝ} (hu : u < 1) :
    tlF W π ζ (Fintype.card Γ) u = (((Fintype.card Γ : ℝ) ^ (-u) : ℝ) : ℂ) *
      ∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b := by
  unfold tlF
  have hw : ∀ a, tlW π ζ (u : ℂ) a = ζ a * (((π a) ^ (1 - u) : ℝ) : ℂ) := by
    intro a
    unfold tlW
    split_ifs with h
    · rw [Real.rpow_def_of_pos h, Complex.ofReal_exp]
      push_cast
      rfl
    · rw [le_antisymm (not_lt.mp h) (hπ0 a), Real.zero_rpow (by linarith)]
      simp
  congr 1
  · rw [Real.rpow_def_of_pos hM, Complex.ofReal_exp]
    push_cast
    ring_nf
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hw, hw, Real.mul_rpow (hπ0 a) (hπ0 b)]
    push_cast
    ring

theorem norm_bilinear_rpow_le {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (W : Γ → Γ → ℂ)
    (hW1 : ∀ a b, ‖W a b‖ ≤ 1)
    (hWorth : ∀ a a', ∑ b, W a b * star (W a' b) = if a = a' then (Fintype.card Γ : ℂ) else 0)
    (π : Γ → ℝ) (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 2) (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖ ≤
      (Fintype.card Γ : ℝ) ^ u := by
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast card_pos_of_sum hπ1
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := tlF W π ζ (Fintype.card Γ)) (z := (u : ℂ)) (a := 1) (b := 1) (l := 0) (u := 1 / 2)
    (by norm_num) ⟨by simpa using hu0, by simpa using hu1⟩
    (differentiable_tlF W π ζ _).diffContOnCl (tlF_bdd hW1 hζ hπ0 hπ1)
    (fun z hz => tlF_edge0 hW1 hζ hπ0 hπ1 _ hz) (fun z hz => tlF_edge_half hWorth hζ hπ0 hπ1 hz)
  rw [Real.one_rpow, Real.one_rpow, mul_one, tlF_real hπ0 hM (by linarith), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hM _)] at h3
  have hpos : 0 < (Fintype.card Γ : ℝ) ^ u := Real.rpow_pos_of_pos hM u
  have hinv : (Fintype.card Γ : ℝ) ^ (-u) * (Fintype.card Γ : ℝ) ^ u = 1 := by
    rw [← Real.rpow_add hM]; simp
  calc ‖∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖
      = ((Fintype.card Γ : ℝ) ^ (-u) *
          ‖∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖) *
          (Fintype.card Γ : ℝ) ^ u := by
        rw [mul_comm ((Fintype.card Γ : ℝ) ^ (-u)), mul_assoc, hinv, mul_one]
    _ ≤ 1 * (Fintype.card Γ : ℝ) ^ u := mul_le_mul_of_nonneg_right h3 hpos.le
    _ = (Fintype.card Γ : ℝ) ^ u := one_mul _

end SharpSingularity
