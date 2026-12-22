/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Slope
public import LeanPool.LiYau.OU.Weak
public import LeanPool.LiYau.OU.Doubling

/-! # The Ornstein–Uhlenbeck counterexample following Theorem C -/

@[expose] public section

open MeasureTheory Real
namespace LiYau.OU
noncomputable section

theorem wbe (R : ℝ) : dir.HasWBE dom kernel R 1 := by
  intro t ht _ f m B b _
  have H : MemLp f 2 γ := MemLp.of_bound m.aestronglyMeasurable B
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact b y)
  filter_upwards [slope_rep ht H] with x hx
  change √(dir.localGamma dom (P t f) x) ≤ 1 / √t * B
  rw [hx]
  have b₀ := (abs_nonneg _).trans (b 0)
  apply (weak_BE ht m.aestronglyMeasurable b₀ (ae_of_all _ b) x).trans
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_left b₀ (by positivity) (sqrt_le_sqrt (by linarith))

theorem qbe (R : ℝ) : dir.HasQBE dom kernel R 1 := by
  rintro t ht _ f ⟨u,e⟩
  have H : MemLp f 2 γ := (Lp.memLp (D.j u)).ae_eq e
  have L : (fun y => √(dir.localGamma dom f y)) =ᵐ[γ] fun y => |grad u y| := by
    filter_upwards [dir.localGamma_global dom e,energy_density u] with y hy hz
    rw [hy,hz,sqrt_sq_eq_abs]
  filter_upwards [slope_rep ht H] with x hx
  have T : (∫⁻ y, ENNReal.ofReal (kernel t x y) * ENNReal.ofReal (√(dir.localGamma dom f y)) ∂γ) =
      ENNReal.ofReal (P t (fun y => |grad u y|) x) := by
    unfold P
    rw [ofReal_integral_eq_lintegral_ofReal
      (row_int ht x ((Lp.memLp (grad u)).integrable (by norm_num)).abs)
      (ae_of_all _ fun y => mul_nonneg (mehler.pos _ ht x y).le (abs_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards [L] with y hy
    change √(dir.localGamma dom f y) = |grad u y| at hy
    rw [hy,ENNReal.ofReal_mul (mehler.pos _ ht x y).le]
  rw [ENNReal.ofReal_one,one_mul,T]
  apply ENNReal.ofReal_le_ofReal
  change √(dir.localGamma dom (P t f) x) ≤ _
  rw [hx,← P_congr t e]
  have N : 0 ≤ P t (fun y => |grad u y|) x :=
    integral_nonneg (fun y => mul_nonneg (mehler.pos _ ht x y).le (abs_nonneg _))
  exact (quasi_BE (sobolev u) ht x).trans (mul_le_of_le_one_left N (a_lt ht).le)

theorem qbe2 (R : ℝ) : dir.HasQBE2 dom kernel R 1 :=
  mehler.qbe_to_quadratic dir dom intrinsic zero_le_one (qbe R)

/-- Conditions (iii), (v), (vi) hold at every scale. Uniform local doubling
and the kernel Li–Yau estimate both fail on the same Gaussian line. -/
theorem counterexample :
    dir.Kernel kernel ∧ dir.Intrinsic dom ∧
    (∀ t > 0, ∀ x, (∫ y, kernel t x y ∂γ) = 1) ∧
    (∀ R : ℝ, dir.HasWBE dom kernel R 1 ∧ dir.HasQBE dom kernel R 1 ∧
      dir.HasQBE2 dom kernel R 1) ∧
    (∀ R > 0, ∀ C : ℝ, ¬FormData.IsDirichlet.VolumeBound γ R C) ∧
    ∀ A Λ δ : ℝ, 0 ≤ δ → ¬dir.HasLY dom kernel A Λ δ :=
  ⟨mehler,intrinsic,fun _ h => mass h,fun R => ⟨wbe R,qbe R,qbe2 R⟩,
    fun _ h => no_doubling h,fails⟩
end
end LiYau.OU
