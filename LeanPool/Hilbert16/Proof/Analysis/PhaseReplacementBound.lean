/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Phase Replacement Bound -/

@[expose] public section

namespace Hilbert16

/-- Quantitative version of the normalized phase replacement in source §3.1,
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, line 303.

Proof: put q(t,u)=(exp(t*u)-1)/t, E(t,u)=exp(-2*a*q(t,u)), and E₀(u)=exp(-2*a*u).
For 0<t≤min(1/U,1/(2*a*U²)) and 0≤u≤U, the quadratic exponential remainder gives
|q(t,u)-u|≤t*U². The chain rule gives ∂u q=exp(t*u), and the linear remainder gives
|∂u q-1|≤2*t*U. Both E and E₀ lie in (0,1]. Factoring E-E₀ as
E₀*(exp(-2*a*(q-u))-1) gives |E-E₀|≤c₀*t with c₀=4*a*U².
The derivative formula ∂u E=-2*a*exp(t*u)*E and the identity
exp(t*u)*E-E₀=(exp(t*u)-1)*E+(E-E₀) give
|∂u E-∂u E₀|≤c₁*t, where c₁=4*a*U+8*a²*U².
On the compact interval [0,U], continuity bounds |B| and |B'| by nonnegative M₀,M₁.
The A terms cancel in both the value and derivative differences. Multiplication by
exp(k) and B, and the product rule, bound the errors by exp(k)*M₀*c₀*t and
exp(k)*(M₀*c₁+M₁*c₀)*t. Take C=1+exp(k)*(M₀*(c₀+c₁)+M₁*c₀)>0.
The estimate permits arbitrary signs and zeros of A and B and any real k; U>0 and a>0
ensure a strictly positive threshold. No assertion is made at the totalized quotient t=0.
DAG node: `C01_PhaseReplacementBound`. -/
theorem phaseReplacement_bound (a k U : ℝ) (ha : 0 < a) (hU : 0 < U)
    (A B : ℝ → ℝ) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) :
    let f : ℝ → ℝ := fun u ↦ A u - Real.exp k * Real.exp (-2 * a * u) * B u
    let F : ℝ → ℝ → ℝ := fun t u ↦
      A u - Real.exp (k - 2 * a * (Real.exp (t * u) - 1) / t) * B u
    ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ u ∈ Set.Icc 0 U,
        |F t u - f u| ≤ C * t ∧ |deriv (F t) u - deriv f u| ≤ C * t := by
  let E : ℝ → ℝ → ℝ := fun t u ↦ Real.exp (-2 * a * ((Real.exp (t * u) - 1) / t))
  let E₀ : ℝ → ℝ := fun u ↦ Real.exp (-2 * a * u)
  let c₀ := 4 * a * U ^ 2
  let c₁ := 4 * a * U + 8 * a ^ 2 * U ^ 2
  let tbar := min (1 / U) (1 / (2 * a * U ^ 2))
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have htbar : 0 < tbar := lt_min (one_div_pos.mpr hU) (one_div_pos.mpr (by positivity))
  have hdE (t u : ℝ) (ht : t ≠ 0) :
      HasDerivAt (E t) (-2 * a * Real.exp (t * u) * E t u) u := by
    have hd := (((((hasDerivAt_id u).const_mul t).exp).sub_const 1).div_const t).const_mul (-2 * a)
    convert hd.exp using 1 <;> dsimp [E]
    field_simp
  have hdE₀ (u : ℝ) : HasDerivAt E₀ (-2 * a * E₀ u) u := by
    convert ((hasDerivAt_id u).const_mul (-2 * a)).exp using 1
    · rfl
    · dsimp [E₀]
      ring
  have hscalar (t : ℝ) (ht : 0 < t) (htb : t ≤ tbar) (u : ℝ) (hu : u ∈ Set.Icc 0 U) :
      |E t u - E₀ u| ≤ c₀ * t ∧
      |deriv (E t) u - deriv E₀ u| ≤ c₁ * t := by
    have htU : t * U ≤ 1 := (le_div_iff₀ hU).mp (htb.trans (min_le_left _ _))
    have ht2 : t * (2 * a * U ^ 2) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * a * U ^ 2)).mp (htb.trans (min_le_right _ _))
    have htu : |t * u| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg ht.le hu.1)]
      exact (mul_le_mul_of_nonneg_left hu.2 ht.le).trans htU
    let q := (Real.exp (t * u) - 1) / t
    have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (mul_nonneg ht.le hu.1))) ht.le
    have hq : |q - u| ≤ t * U ^ 2 := by
      have hid : q - u = (Real.exp (t * u) - 1 - t * u) / t := by
        dsimp [q]
        field_simp
      rw [hid, abs_div, abs_of_pos ht]
      apply (div_le_iff₀ ht).mpr
      calc
        _ ≤ (t * u) ^ 2 := Real.abs_exp_sub_one_sub_id_le htu
        _ ≤ t * U ^ 2 * t := by
          have hu2 : u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
          nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu2)]
    have hq' : |Real.exp (t * u) - 1| ≤ 2 * t * U := by
      calc
        _ ≤ 2 * |t * u| := Real.abs_exp_sub_one_le htu
        _ ≤ _ := by rw [abs_of_nonneg (mul_nonneg ht.le hu.1)]; nlinarith [hu.2]
    have hEpos : 0 < E t u := Real.exp_pos _
    have hE₀pos : 0 < E₀ u := Real.exp_pos _
    have hEle : E t u ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith : -2 * a ≤ 0) hq0)
    have hE₀le : E₀ u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    let d := -2 * a * (q - u)
    have hdabs : |d| ≤ 2 * a * (t * U ^ 2) := by
      dsimp only [d]
      rw [abs_mul, abs_of_nonpos (by nlinarith : -2 * a ≤ 0)]
      convert mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * a) using 1
      ring
    have hd1 : |d| ≤ 1 := hdabs.trans (by nlinarith [ht2])
    have hdiff : E t u - E₀ u = E₀ u * (Real.exp d - 1) := by
      have hfactor : E t u = E₀ u * Real.exp d := by
        rw [← Real.exp_add]
        dsimp only [E, E₀]
        apply congrArg Real.exp
        dsimp only [d, q]
        ring
      rw [hfactor]
      ring
    have hv : |E t u - E₀ u| ≤ c₀ * t := by
      calc
        _ = E₀ u * |Real.exp d - 1| := by rw [hdiff, abs_mul, abs_of_pos hE₀pos]
        _ ≤ 1 * (2 * |d|) := mul_le_mul hE₀le (Real.abs_exp_sub_one_le hd1)
          (abs_nonneg _) (by norm_num)
        _ ≤ c₀ * t := by dsimp [c₀]; nlinarith [hdabs]
    refine ⟨hv, ?_⟩
    rw [(hdE t u ht.ne').deriv, (hdE₀ u).deriv]
    have hdecomp : -2 * a * Real.exp (t * u) * E t u - -2 * a * E₀ u =
        (-2 * a) * ((Real.exp (t * u) - 1) * E t u + (E t u - E₀ u)) := by ring
    rw [hdecomp, abs_mul, abs_of_nonpos (by nlinarith : -2 * a ≤ 0)]
    calc
      _ ≤ -(-2 * a) * (|(Real.exp (t * u) - 1) * E t u| + |E t u - E₀ u|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by nlinarith)
      _ ≤ -(-2 * a) * (2 * t * U + c₀ * t) := by
        apply mul_le_mul_of_nonneg_left _ (by nlinarith)
        apply add_le_add _ hv
        rw [abs_mul, abs_of_pos hEpos]
        exact (mul_le_mul hq' hEle hEpos.le (by positivity)).trans_eq (mul_one _)
      _ = c₁ * t := by dsimp [c₀, c₁]; ring
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hB.continuous.continuousOn
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hB.continuous_deriv_one.continuousOn
  let M₀ := max 0 K₀
  let M₁ := max 0 K₁
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hM₁ : 0 ≤ M₁ := le_max_left _ _
  have hB₀ (u : ℝ) (hu : u ∈ Set.Icc 0 U) : |B u| ≤ M₀ :=
    (hK₀ u hu).trans (le_max_right _ _)
  have hB₁ (u : ℝ) (hu : u ∈ Set.Icc 0 U) : |deriv B u| ≤ M₁ :=
    (hK₁ u hu).trans (le_max_right _ _)
  let C := 1 + Real.exp k * (M₀ * (c₀ + c₁) + M₁ * c₀)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, tbar, htbar, ?_⟩
  intro t ht htb u hu
  have hsc := hscalar t ht htb u hu
  have hA' := (hA.differentiable one_ne_zero u).hasDerivAt
  have hB' := (hB.differentiable one_ne_zero u).hasDerivAt
  have hf' := hA'.sub (((hdE₀ u).const_mul (Real.exp k)).mul hB')
  have hF' := hA'.sub (((hdE t u ht.ne').const_mul (Real.exp k)).mul hB')
  change HasDerivAt (fun v ↦ A v - Real.exp k * E t v * B v) _ u at hF'
  change HasDerivAt (fun v ↦ A v - Real.exp k * E₀ v * B v) _ u at hf'
  have hFeq : (fun u ↦ A u - Real.exp (k - 2 * a * (Real.exp (t * u) - 1) / t) * B u) =
      (fun u ↦ A u - Real.exp k * E t u * B u) := by
    funext v
    have heq : k - 2 * a * (Real.exp (t * v) - 1) / t =
        k + -2 * a * ((Real.exp (t * v) - 1) / t) := by ring
    rw [heq, Real.exp_add]
  dsimp only
  rw [hFeq]
  have hFeqv := congrFun hFeq u
  rw [hFeqv]
  change |(A u - Real.exp k * E t u * B u) - (A u - Real.exp k * E₀ u * B u)| ≤ C * t ∧ _
  constructor
  · have hid : (A u - Real.exp k * E t u * B u) - (A u - Real.exp k * E₀ u * B u) =
        -Real.exp k * (E t u - E₀ u) * B u := by ring
    rw [hid, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos k)]
    calc
      _ ≤ (Real.exp k * (c₀ * t)) * M₀ := mul_le_mul
        (mul_le_mul_of_nonneg_left hsc.1 (Real.exp_pos k).le) (hB₀ u hu)
        (abs_nonneg _) (by positivity)
      _ ≤ C * t := by
        have hnon : 0 ≤ Real.exp k * (M₀ * c₁ + M₁ * c₀) := by positivity
        dsimp [C]
        nlinarith [mul_nonneg ht.le hnon]
  · rw [hF'.deriv, hf'.deriv]
    have hid :
        (deriv A u - (Real.exp k * (-2 * a * Real.exp (t * u) * E t u) * B u +
          Real.exp k * E t u * deriv B u)) -
        (deriv A u - (Real.exp k * (-2 * a * E₀ u) * B u +
          Real.exp k * E₀ u * deriv B u)) =
        -Real.exp k * ((deriv (E t) u - deriv E₀ u) * B u +
          (E t u - E₀ u) * deriv B u) := by
      rw [(hdE t u ht.ne').deriv, (hdE₀ u).deriv]
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos (Real.exp_pos k)]
    calc
      _ ≤ Real.exp k * (|(deriv (E t) u - deriv E₀ u) * B u| +
          |(E t u - E₀ u) * deriv B u|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos k).le
      _ ≤ Real.exp k * ((c₁ * t) * M₀ + (c₀ * t) * M₁) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos k).le
        apply add_le_add
        · rw [abs_mul]
          exact mul_le_mul hsc.2 (hB₀ u hu) (abs_nonneg _) (by positivity)
        · rw [abs_mul]
          exact mul_le_mul hsc.1 (hB₁ u hu) (abs_nonneg _) (by positivity)
      _ ≤ C * t := by
        have hnon : 0 ≤ Real.exp k * (M₀ * c₀) := by positivity
        dsimp [C]
        nlinarith [mul_nonneg ht.le hnon]

end Hilbert16
