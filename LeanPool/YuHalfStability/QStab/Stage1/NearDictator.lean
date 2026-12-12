/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage1.FourierFacts
public import LeanPool.YuHalfStability.QStab.Analysis.DFun

/-!
# The near-dictator regime ((M) Proposition 7.8; blueprint A7)

For balanced monotone Boolean `f` with `a = max_i f̂({i}) ∈ [9/10, 1)` and `0 < ρ ≤ 1/4`:
with `μ = E u²`, Lemma 7.3(i),(iv) give `μ ≤ ρ² ≤ 1/16` and `1 - W ≥ α ξ(α)`, `ξ(α) = 2 - α - √3
√α`;
Lemma 7.7 (`omega_quadratic_minorant` with `κ(1/16) ≤ 27/100`) gives `E D(u) ≥ ω(μ) - κ Var(u²)`;
`omega_sub_ge` and Lemma 7.3(iii) give
`E D(u) - D(ρ) ≥ ρ² α [15 ξ(1/10)/(64√2) - (27/1600)(4 + 9/5 + 1/2)] > 0.117 ρ² α > 0`.
-/

@[expose] public section

namespace QStab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
## Proof plan (rational form of the bracket)

With `α = 1 - a ∈ (0, 1/10]`, `W = W₁(f)`, `u = T_ρ f`, `μ = E u²`, `V = Var(u²)`:
* `√(3 α³) ≤ (548/1000) α` (as `3α ≤ 3/10 ≤ (548/1000)²`), so Lemma 7.3(i) gives
  `1 - W ≥ 1 - a² - √(3α³) ≥ α (2 - α - 548/1000) ≥ (1352/1000) α` (this is `α ξ(α) ≥ α ξ(1/10)`,
  rounded down);
* Lemma 7.3(iv): `ρ² - μ ≥ ρ² (1 - ρ²)(1 - W) ≥ ρ² (15/16)(1352/1000) α > 0`, so `0 ≤ μ ≤ ρ² ≤
1/16`;
* `omega_quadratic_minorant` at `t = u²`, in expectation (`E[u² - μ] = 0`): `E ω(u²) ≥ ω(μ) -
(27/100) V`;
* `omega_sub_ge` and `√2 < 1415/1000`: `ω(μ) - ω(ρ²) ≥ (ρ² - μ)/(4√2) ≥ (ρ² - μ)/(566/100)`;
* Lemma 7.3(iii): `V ≤ ρ⁴ α (4 + 18α + 8ρ²) ≤ (63/160) ρ² α` (as `ρ² (4 + 9/5 + 1/2) ≤ 63/160`);
* hence `E D(u) - D(ρ) = E ω(u²) - ω(ρ²) ≥ ρ² α [(15/16)(1352/1000)/(566/100) - (27/100)(63/160)]`
  `> 0.1176 ρ² α > 0`, using `D(x) = ω(x²)`.
-/

/-- (M) Proposition 7.8: `E D(T_ρ f) > D(ρ)` in the near-dictator regime. -/
theorem near_dictator {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) (hmono : Monotone f)
    {i0 : ι} (hmax : ∀ j, fc f {j} ≤ fc f {i0}) (ha0 : 9 / 10 ≤ fc f {i0}) (ha1 : fc f {i0} < 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    Spec.D ρ < E (fun x => Spec.D (T ρ f x)) := by
  -- Notation: `a = f̂({i0})`, `α = 1 - a`, `W = W₁(f)`, `u = T_ρ f`, `μ = E u²`, `V = Var(u²)`.
  set a := fc f {i0} with ha_def
  set W := W1 f with hW_def
  set μ := E (fun x => T ρ f x ^ 2) with hμ_def
  set V := Var (fun x => T ρ f x ^ 2) with hV_def
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_pos hρ0]; linarith
  have hρ2 : ρ ^ 2 ≤ 1 / 16 := by nlinarith
  have hρ2pos : 0 < ρ ^ 2 := by positivity
  have hα : 0 < 1 - a := by linarith
  have hbd : IsBounded f := by
    intro x
    rcases hB x with h | h <;> rw [h] <;> norm_num
  have hu : ∀ x, 0 ≤ T ρ f x ^ 2 ∧ T ρ f x ^ 2 ≤ 1 := by
    intro x
    refine ⟨sq_nonneg _, ?_⟩
    have h1 := abs_T_le_one hρabs hbd x
    have h2 := abs_nonneg (T ρ f x)
    rw [← sq_abs]
    nlinarith
  -- (M) Lemma 7.3 (iv): `μ ≤ ρ² W + ρ⁴ (1 - W)`.
  have hiv : μ ≤ ρ ^ 2 * W + ρ ^ 4 * (1 - W) := fourierFacts_iv hB hbal hρabs
  -- (M) Lemma 7.3 (i): `W ≤ a² + √(3 α³)`.
  have hi : W ≤ a ^ 2 + Real.sqrt (3 * (1 - a) ^ 3) := (fourierFacts_i hB hbal hmono hmax).2
  -- `√(3 α³) ≤ (548/1000) α`, since `3 α ≤ 3/10 ≤ (548/1000)²`.
  have hsqrt : Real.sqrt (3 * (1 - a) ^ 3) ≤ 548 / 1000 * (1 - a) := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (1 - a)) (by linarith : (0 : ℝ) ≤ 300304 / 1000000 - 3 * (1 -
      a))]
  -- `1 - W ≥ α ξ(α) ≥ (1352/1000) α`.
  have hgap : 1352 / 1000 * (1 - a) ≤ 1 - W := by
    nlinarith [mul_nonneg hα.le (by linarith : (0 : ℝ) ≤ a - 9 / 10)]
  -- (M) Lemma 7.3 (iii): `Var(u²) ≤ ρ⁴ α (4 + 18 α + 8 ρ²)`.
  have hiii : V ≤ ρ ^ 4 * (1 - a) * (4 + 18 * (1 - a) + 8 * ρ ^ 2) :=
    fourierFacts_iii hB hbal hmono hmax hρ0.le (by nlinarith)
  -- Bounds on `μ`: `0 ≤ μ`, `ρ² - μ ≥ ρ² (1 - ρ²)(1 - W) ≥ ρ² (15/16)(1352/1000) α > 0`, `μ ≤
  -- 1/16`.
  have hμ0 : 0 ≤ μ := by
    have := E_mono (f := fun _ => (0 : ℝ)) (g := fun x => T ρ f x ^ 2) (fun x => (hu x).1)
    rwa [E_const] at this
  have hρμ : ρ ^ 2 * (1 - ρ ^ 2) * (1 - W) ≤ ρ ^ 2 - μ := by linarith
  have hA : ρ ^ 2 * (15 / 16) * (1352 / 1000 * (1 - a)) ≤ ρ ^ 2 * (1 - ρ ^ 2) * (1 - W) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hρ2pos.le) hgap (by positivity)
    nlinarith
  have hP : 0 < ρ ^ 2 * (1 - a) := by positivity
  have hμρ : μ ≤ ρ ^ 2 := by linarith
  have hμ16 : μ ≤ 1 / 16 := le_trans hμρ hρ2
  -- `E D(u) = E ω(u²) ≥ ω(μ) - (27/100) Var(u²)` ((M) Lemma 7.7 with `t = u²`, in expectation).
  have hexp : omega μ - 27 / 100 * V ≤ E (fun x => omega (T ρ f x ^ 2)) := by
    have hpt : ∀ x, omega μ + omegaDeriv μ * (T ρ f x ^ 2 - μ) - 27 / 100 * (T ρ f x ^ 2 - μ) ^ 2 ≤
        omega (T ρ f x ^ 2) := fun x => omega_quadratic_minorant hμ0 hμ16 (hu x).1 (hu x).2
    have hE := E_mono hpt
    have hfun : (fun x => omega μ + omegaDeriv μ * (T ρ f x ^ 2 - μ) - 27 / 100 * (T ρ f x ^ 2 - μ)
      ^ 2) =
        fun x => (fun _ => omega μ - omegaDeriv μ * μ - 27 / 100 * μ ^ 2) x +
          ((fun x => (omegaDeriv μ + 27 / 50 * μ) * T ρ f x ^ 2) x +
            (fun x => (-27 / 100) * (T ρ f x ^ 2) ^ 2) x) := by
      funext x
      ring
    rw [hfun, E_add, E_add, E_const, E_smul, E_smul] at hE
    have hV : V = E (fun x => (T ρ f x ^ 2) ^ 2) - μ ^ 2 := rfl
    rw [hV]
    linarith
  -- `ω(μ) - ω(ρ²) ≥ (ρ² - μ)/(4√2) ≥ (ρ² - μ)/(566/100)` (`omega_sub_ge`, `√2 < 1415/1000`).
  have hslope : (ρ ^ 2 - μ) / (4 * Real.sqrt 2) ≤ omega μ - omega (ρ ^ 2) :=
    omega_sub_ge hμ0 hμρ (by linarith)
  have hsq2 : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq2pos : 0 < Real.sqrt 2 := by positivity
  have hG : ρ ^ 2 - μ ≤ (omega μ - omega (ρ ^ 2)) * (4 * Real.sqrt 2) :=
    (div_le_iff₀ (by positivity)).mp hslope
  have hGnn : 0 ≤ omega μ - omega (ρ ^ 2) :=
    le_trans (div_nonneg (by linarith) (by positivity)) hslope
  have hG' : ρ ^ 2 - μ ≤ (omega μ - omega (ρ ^ 2)) * (566 / 100) :=
    le_trans hG (mul_le_mul_of_nonneg_left (by linarith) hGnn)
  -- `Var(u²) ≤ (63/160) ρ² α`, since `ρ² (4 + 18α + 8ρ²) ≤ (1/16)(4 + 9/5 + 1/2) = 63/160`.
  have hq : ρ ^ 2 * (4 + 18 * (1 - a) + 8 * ρ ^ 2) ≤ 63 / 160 := by
    nlinarith [mul_nonneg hρ2pos.le hα.le]
  have hVb : V ≤ ρ ^ 2 * (1 - a) * (63 / 160) := by
    calc V ≤ ρ ^ 4 * (1 - a) * (4 + 18 * (1 - a) + 8 * ρ ^ 2) := hiii
      _ = ρ ^ 2 * (1 - a) * (ρ ^ 2 * (4 + 18 * (1 - a) + 8 * ρ ^ 2)) := by ring
      _ ≤ ρ ^ 2 * (1 - a) * (63 / 160) := mul_le_mul_of_nonneg_left hq hP.le
  -- Conclusion: `E D(u) - D(ρ) ≥ ρ² α [(15/16)(1352/1000)/(566/100) - (27/100)(63/160)] > 0`.
  have hEq : E (fun x => Spec.D (T ρ f x)) = E (fun x => omega (T ρ f x ^ 2)) :=
    congrArg E (funext fun x => D_eq_omega_sq _)
  rw [D_eq_omega_sq ρ, hEq]
  linarith

end QStab
