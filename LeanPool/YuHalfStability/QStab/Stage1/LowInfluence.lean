/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Fourier.Hypercontractive

/-!
# The low-influence cap ((M) Lemma 7.5; blueprint A4)

`H` is the degree-5 polynomial with `N_H H(y) = Σ_i η_i y^i`, `N_H = 4042912500`,
`η = (1260006516, 3660186285, -1008169920, 191446315, -17928800, 637696)`; the identity (7.3)
`N_H (H(r²) - r) = (r - 3/4)² (r - 2)² (r - 3)² Π(r)` with
`Π(r) = 637696 r⁴ + 7333504 r³ + 32887600 r² + 69981024 r + 62222544` gives `|z| ≤ H(z²)`.
With `Z = Σ_j b_j x_j`, `b_j = F̂({j}) / √W₁(F)`, `t = σ₄ ≤ β`, the moment formulas give
`N_H E H(Z²) ≤ K_β(t)`, hence `√W₁(F) = E[F Z] ≤ E|Z| ≤ E H(Z²) ≤ K_β(t)/N_H`.

The contract is stated in the form used by the bulk domain `Dbulk` (an existential over `t ∈ [0, β]`
instead of
the maximum `K^*(β)`), together with the monotonicity of `K_β(t)` in `β` used by the box exclusion.
-/

@[expose] public section

namespace QStab

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Helpers -/

/-- Explicit form of `K_β(t)` (the values of `e₀, …, e₆`). -/
private lemma Kpoly_eq (β t : ℝ) :
    Kpoly β t = 3487476486 + (-214438410) * t + 1507452800 * t ^ 2 +
      β * t * (1459014320 + (-4285317120) * t) + ((-2928765440) + 5060755456 * β) * t ^ 3 := by
  simp [Kpoly, ecoef]

private lemma NH_eq : (NH : ℝ) = 4042912500 := by simp [NH]

/-- `N_H |z| ≤ N_H H(z²) = Σ_i η_i z^{2i}`, from the Hermite identity (7.3) at `r = |z|`
(`Π` has positive coefficients, so the right-hand side of (7.3) is nonnegative for `r ≥ 0`). -/
private lemma hermite_bound (z : ℝ) :
    4042912500 * |z| ≤ 1260006516 + 3660186285 * z ^ 2 + (-1008169920) * z ^ 4 +
      191446315 * z ^ 6 + (-17928800) * z ^ 8 + 637696 * z ^ 10 := by
  -- (7.3)
  have key : (1260006516 : ℝ) + 3660186285 * |z| ^ 2 + (-1008169920) * |z| ^ 4 +
      191446315 * |z| ^ 6 + (-17928800) * |z| ^ 8 + 637696 * |z| ^ 10 - 4042912500 * |z| =
      (|z| - 3 / 4) ^ 2 * (|z| - 2) ^ 2 * (|z| - 3) ^ 2 *
        (637696 * |z| ^ 4 + 7333504 * |z| ^ 3 + 32887600 * |z| ^ 2 + 69981024 * |z| + 62222544) :=
          by
    ring
  have hpos : 0 ≤ (|z| - 3 / 4) ^ 2 * (|z| - 2) ^ 2 * (|z| - 3) ^ 2 *
      (637696 * |z| ^ 4 + 7333504 * |z| ^ 3 + 32887600 * |z| ^ 2 + 69981024 * |z| + 62222544) := by
    positivity
  have h : 4042912500 * |z| ≤ 1260006516 + 3660186285 * |z| ^ 2 + (-1008169920) * |z| ^ 4 +
      191446315 * |z| ^ 6 + (-17928800) * |z| ^ 8 + 637696 * |z| ^ 10 := by
    linarith
  rwa [Even.pow_abs (⟨1, rfl⟩ : Even 2), Even.pow_abs (⟨2, rfl⟩ : Even 4),
    Even.pow_abs (⟨3, rfl⟩ : Even 6), Even.pow_abs (⟨4, rfl⟩ : Even 8),
    Even.pow_abs (⟨5, rfl⟩ : Even 10)] at h

/-- Linearity of `E` over finite sums. -/
private lemma E_finsum {κ : Type*} (S : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    E (fun x => ∑ k ∈ S, g k x) = ∑ k ∈ S, E (g k) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

/-! ## The cap -/

/-- (M) Lemma 7.5: if `F : {-1,1}^ι → [-1,1]` has `W₁(F) > 0` and `F̂({j})² ≤ β W₁(F)` for all `j`,
with
`β ≤ 1/3`, then `√W₁(F) ≤ K_β(t)/N_H` for some `t ∈ [0, β]`. -/
theorem lowInfluence_cap {F : (ι → Bool) → ℝ} (hF : IsBounded F) (hW : 0 < W1 F) {β : ℝ}
    (hβ : ∀ j, fc F {j} ^ 2 ≤ β * W1 F) (hβ3 : β ≤ 1 / 3) :
    ∃ t ∈ Set.Icc (0 : ℝ) β, Real.sqrt (W1 F) ≤ Kpoly β t / NH := by
  /- Plan ((M) proof of Lemma 7.5). `b_j = F̂({j})/√W`, `Z = radSum b`, `σ_p = pow_sum b p`, so `σ₂
  = 1` and
  `b_j² ≤ β`; hence `t := σ₄ ≤ β`, `σ₆ ≤ βt`, `σ₁₀ ≤ βσ₈`, and `σ₈ ≥ t³` (Cauchy-Schwarz twice:
  `t² ≤ σ₂σ₆`, `σ₆² ≤ σ₄σ₈`). Then `√W = E[F Z] ≤ E|Z|` and `N_H E|Z| ≤ Σ η_i E Z^{2i}` (Hermite
  bound), and the
  moment formulas give `Σ η_i E Z^{2i} = e₀ + e₁t + e₂t² + σ₆(e₃ + e₄t) + e₅σ₈ + e₆σ₁₀ ≤ K_β(t)`
  since
  `e₃ + e₄t > 0`, `e₆ > 0`, `e₅ + e₆β < 0`. -/
  set W := W1 F with hWdef
  set s := Real.sqrt W with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hW
  have hss : s * s = W := Real.mul_self_sqrt hW.le
  set b : ι → ℝ := fun j => fc F {j} / s with hbdef
  have hb2 : ∀ j, b j ^ 2 = fc F {j} ^ 2 / W := fun j => by
    rw [hbdef, div_pow, sq s, hss]
  -- the power sums
  have hσ2 : powSum b 2 = 1 := by
    unfold powSum
    simp_rw [hb2]
    rw [← Finset.sum_div]
    change W / W = 1
    exact div_self hW.ne'
  have hbβ : ∀ j, b j ^ 2 ≤ β := fun j => by
    rw [hb2, div_le_iff₀ hW]
    exact hβ j
  have hstep : ∀ p : ℕ, Even p → powSum b (p + 2) ≤ β * powSum b p := by
    intro p hp
    unfold powSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 0 ≤ b j ^ p := hp.pow_nonneg _
    calc b j ^ (p + 2) = b j ^ 2 * b j ^ p := by ring
      _ ≤ β * b j ^ p := mul_le_mul_of_nonneg_right (hbβ j) h1
  set t := powSum b 4 with htdef
  set σ6 := powSum b 6 with hσ6def
  set σ8 := powSum b 8 with hσ8def
  set σ10 := powSum b 10 with hσ10def
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => Even.pow_nonneg ⟨2, rfl⟩ _
  have hσ8nn : 0 ≤ σ8 := Finset.sum_nonneg fun j _ => Even.pow_nonneg ⟨4, rfl⟩ _
  have htβ : t ≤ β := by
    have := hstep 2 ⟨1, rfl⟩
    rw [hσ2, mul_one] at this
    exact this
  have hσ6 : σ6 ≤ β * t := hstep 4 ⟨2, rfl⟩
  have hσ10 : σ10 ≤ β * σ8 := hstep 8 ⟨4, rfl⟩
  -- `σ₈ ≥ t³` by Cauchy-Schwarz twice
  have hcs1 : t ^ 2 ≤ σ6 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => b j ^ 3)
    have e1 : ∑ i, b i * b i ^ 3 = t := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (b i ^ 3) ^ 2 = σ6 := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2] at h
    change t ^ 2 ≤ powSum b 2 * σ6 at h
    rw [hσ2, one_mul] at h
    exact h
  have hcs2 : σ6 ^ 2 ≤ t * σ8 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => b j ^ 2) (fun j => b j ^ 4)
    have e1 : ∑ i, b i ^ 2 * b i ^ 4 = σ6 := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (b i ^ 2) ^ 2 = t := Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, (b i ^ 4) ^ 2 = σ8 := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3] at h
    exact h
  have hσ8 : t ^ 3 ≤ σ8 := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]
      simpa using hσ8nn
    · have h4 : t * t ^ 3 ≤ t * σ8 := by
        have : (t ^ 2) ^ 2 ≤ σ6 ^ 2 := pow_le_pow_left₀ (sq_nonneg t) hcs1 2
        nlinarith
      exact le_of_mul_le_mul_left h4 h
  -- `√W = W/√W = E[F Z]`
  have hEFZ : E (fun x => F x * radSum b x) = W / s := by
    have hfun : (fun x => F x * radSum b x) = fun x => ∑ j, b j * (F x * chi {j} x) := by
      funext x
      simp only [radSum, chi, Finset.prod_singleton, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, E_finsum]
    simp only [E_smul]
    change ∑ j, b j * fc F {j} = W / s
    rw [hWdef, W1, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hbdef]; ring
  have hWs : W / s = s := by
    rw [div_eq_iff hs0.ne', hss]
  -- `E[F Z] ≤ E|Z|` since `|F| ≤ 1`
  have hFZ : ∀ x, F x * radSum b x ≤ |radSum b x| := fun x => by
    calc F x * radSum b x ≤ |F x * radSum b x| := le_abs_self _
      _ = |F x| * |radSum b x| := abs_mul _ _
      _ ≤ 1 * |radSum b x| := by gcongr; exact hF x
      _ = |radSum b x| := one_mul _
  have h1 : s ≤ E (fun x => |radSum b x|) := by
    rw [← hWs, ← hEFZ]
    exact E_mono hFZ
  -- `N_H E|Z| ≤ N_H E H(Z²)`
  have h2 : 4042912500 * E (fun x => |radSum b x|) ≤
      E (fun x => 1260006516 + 3660186285 * radSum b x ^ 2 + (-1008169920) * radSum b x ^ 4 +
        191446315 * radSum b x ^ 6 + (-17928800) * radSum b x ^ 8 + 637696 * radSum b x ^ 10) := by
    rw [← E_smul]
    exact E_mono fun x => hermite_bound _
  -- the moment formulas, with `σ₂ = 1`
  rw [E_add, E_add, E_add, E_add, E_add, E_const, E_smul, E_smul, E_smul, E_smul, E_smul,
    E_radSum_pow_two, E_radSum_pow_four, E_radSum_pow_six, E_radSum_pow_eight, E_radSum_pow_ten,
    hσ2] at h2
  refine ⟨t, ⟨ht0, htβ⟩, ?_⟩
  rw [NH_eq, le_div_iff₀ (by norm_num), Kpoly_eq]
  -- `K_β(t) - N_H E H(Z²) = (βt - σ₆)(e₃ + e₄t) + e₆(βσ₈ - σ₁₀) - (e₅ + e₆β)(σ₈ - t³) ≥ 0`
  have f1 : 0 ≤ (β * t - σ6) * (1459014320 + (-4285317120) * t) :=
    mul_nonneg (sub_nonneg.2 hσ6) (by linarith)
  have f2 : 0 ≤ 5060755456 * (β * σ8 - σ10) :=
    mul_nonneg (by norm_num) (sub_nonneg.2 hσ10)
  have f3 : 0 ≤ (-((-2928765440) + 5060755456 * β)) * (σ8 - t ^ 3) :=
    mul_nonneg (by linarith) (sub_nonneg.2 hσ8)
  nlinarith [f1, f2, f3, h1, h2]

/-- `K_β(t)` is nondecreasing in `β` for `t ≥ 0` (`∂_β K_β(t) = t(e₃ + e₄t + e₆t²)`, which is `0` at
`t = 0` and
`> 0` for `t > 0` since `e₄² < 4e₃e₆`). -/
theorem Kpoly_mono_beta {β β' t : ℝ} (ht : 0 ≤ t) (hββ' : β ≤ β') : Kpoly β t ≤ Kpoly β' t := by
  -- `K_{β'}(t) - K_β(t) = (β' - β) t (e₃ + e₄t + e₆t²)` and `4e₆(e₃ + e₄t + e₆t²) = (2e₆t + e₄)² +
  -- (4e₃e₆ - e₄²)`
  have hq : 0 ≤ (1459014320 : ℝ) + (-4285317120) * t + 5060755456 * t ^ 2 := by
    nlinarith [sq_nonneg (2 * 5060755456 * t - 4285317120)]
  have h2 : 0 ≤ (β' - β) * t * (1459014320 + (-4285317120) * t + 5060755456 * t ^ 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hββ') ht) hq
  rw [Kpoly_eq, Kpoly_eq]
  nlinarith [h2]

end QStab
