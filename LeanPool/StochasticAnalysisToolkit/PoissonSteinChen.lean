/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RareSubtreePatterns.ChenStein.SteinSolution
public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# The Barbour–Eagleson bound for the Stein–Chen equation

For `r > 0` and `A ⊆ ℕ`, the Stein–Chen equation
`r g(j + 1) - j g(j) = 1_A(j) - Po(r)(A)` (L. H. Y. Chen, *Poisson approximation for dependent
trials*, Ann. Probab. 3 (1975), 534–545, doi:10.1214/aop/1176996359) has the explicit solution
`g(j + 1) = (Po(r)(A ∩ [0, j]) - Po(r)(A) Po(r)([0, j])) / (r Po(r){j})`. The pool already has it:
`PoissonDeclumping.ChenStein.steinSolution`, with the equation (`steinSolution_equation`) and the
bound `|g| ≤ 1`, which gives increments at most `2`. This file proves the sharper bound
`(1 - e^{-r}) / r ≤ min 1 (1 / r)` on the increments, uniform in `A` (A. D. Barbour and
G. K. Eagleson, *Poisson approximation for some statistics based on exchangeable trials*, Adv.
Appl. Probab. 15 (1983), 585–600, doi:10.2307/1426620; see also A. D. Barbour, L. Holst and
S. Janson, *Poisson Approximation*, Oxford University Press, 1992). The factor `1 / r` for large
`r` is what keeps Poisson approximation bounds useful when the mean grows.

## Main results

* `abs_steinSolution_succ_sub_le`: `|g_A(j + 2) - g_A(j + 1)| ≤ (1 - e^{-r}) / r`;
* `abs_steinSolution_sub_le`: `|g_A(a) - g_A(b)| ≤ min 1 (1 / r) * |a - b|` for `a, b ≥ 1`.

## Proof of the increment bound

Write `p_k = Po(r){k}`, `F_j = Po(r)([0, j])`, `T_j = 1 - F_j` and, for `j = m + 1`, split `A`
into `A ∩ [0, m]`, `A ∩ {m + 1}` and `A ∩ (m + 1, ∞)`, of masses `x ≤ F_m`, `e ≤ p_{m+1}` and
`y ≤ T_{m+1}`. The increment `g(m + 2) - g(m + 1)` is `α x + β e + γ y` with `β ≥ 0` and
`α, γ ≤ 0`: `α ≤ 0` says that `T_j / p_j` decreases and `γ ≤ 0` that `F_j / p_j` increases, both
since `p_{k+1} / p_k = r / (k + 1)` decreases. Hence the increment lies between
`α F_m + γ T_{m+1} = -β p_{m+1}` (the value for `A = ℕ`, where `g = 0`) and `β p_{m+1}`, and
`r β p_{m+1} = T_{m+1} + (r / (m + 1)) F_m ≤ T_{m+1} + (F_{m+1} - p_0) = 1 - e^{-r}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Nat
open PoissonDeclumping.ChenStein (steinSolution poissonMeasure_real_Iic_succ)

namespace ProbabilityTheory

section Weights

variable (r : ℝ≥0)

private lemma poissonMeasure_real_singleton_succ (k : ℕ) :
    Po(r).real {k + 1} = Po(r).real {k} * r / (k + 1) := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma poissonMeasure_real_Iic (j : ℕ) :
    Po(r).real (Iic j) = ∑ k ∈ Finset.range (j + 1), Po(r).real {k} := by
  rw [sum_measureReal_singleton]
  congr 1
  ext k
  simp

private lemma hasSum_poissonMeasure_real_singleton : HasSum (fun k ↦ Po(r).real {k}) 1 := by
  simpa [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

private lemma poissonMeasure_real_compl_Iic (j : ℕ) :
    Po(r).real (Iic j)ᶜ = ∑' i, Po(r).real {i + (j + 1)} := by
  have hs := (hasSum_poissonMeasure_real_singleton r).summable
  have h := hs.sum_add_tsum_nat_add (j + 1)
  rw [(hasSum_poissonMeasure_real_singleton r).tsum_eq, ← poissonMeasure_real_Iic] at h
  rw [measureReal_compl measurableSet_Iic, probReal_univ]
  linarith

/-- `F_j / p_j` increases: `p_{m+1} F_m ≤ p_m F_{m+1}`. -/
private lemma poissonMeasure_real_singleton_succ_mul_Iic_le (m : ℕ) :
    Po(r).real {m + 1} * Po(r).real (Iic m) ≤ Po(r).real {m} * Po(r).real (Iic (m + 1)) := by
  rw [poissonMeasure_real_Iic, poissonMeasure_real_Iic, Finset.sum_range_succ' _ (m + 1),
    Finset.mul_sum, mul_add, Finset.mul_sum]
  have h0 : 0 ≤ Po(r).real {m} * Po(r).real {0} := by positivity
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun k hk ↦ ?_) h0
  have hk : (k : ℝ) + 1 ≤ m + 1 := by
    have := Finset.mem_range.1 hk
    exact_mod_cast (by omega : k + 1 ≤ m + 1)
  rw [poissonMeasure_real_singleton_succ, poissonMeasure_real_singleton_succ]
  have hr : (0 : ℝ) ≤ r := r.2
  have hpk : 0 ≤ Po(r).real {k} := measureReal_nonneg
  have hpm : 0 ≤ Po(r).real {m} := measureReal_nonneg
  have : (r : ℝ) / (m + 1) ≤ r / (k + 1) :=
    div_le_div_of_nonneg_left hr (by positivity) hk
  calc Po(r).real {m} * r / (m + 1) * Po(r).real {k}
      = Po(r).real {m} * Po(r).real {k} * (r / (m + 1)) := by ring
    _ ≤ Po(r).real {m} * Po(r).real {k} * (r / (k + 1)) := by gcongr
    _ = Po(r).real {m} * (Po(r).real {k} * r / (k + 1)) := by ring

/-- `T_j / p_j` decreases: `p_m T_{m+1} ≤ p_{m+1} T_m`. -/
private lemma poissonMeasure_real_singleton_mul_compl_Iic_succ_le (m : ℕ) :
    Po(r).real {m} * Po(r).real (Iic (m + 1))ᶜ ≤ Po(r).real {m + 1} * Po(r).real (Iic m)ᶜ := by
  rw [poissonMeasure_real_compl_Iic, poissonMeasure_real_compl_Iic]
  have hs := (hasSum_poissonMeasure_real_singleton r).summable
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i ↦ ?_)
    (((summable_nat_add_iff (m + 1 + 1)).2 hs).mul_left _)
    (((summable_nat_add_iff (m + 1)).2 hs).mul_left _)
  have hr : (0 : ℝ) ≤ r := r.2
  have hpi : 0 ≤ Po(r).real {i + (m + 1)} := measureReal_nonneg
  have hpm : 0 ≤ Po(r).real {m} := measureReal_nonneg
  have hle : (r : ℝ) / ((i + (m + 1) : ℕ) + 1) ≤ r / (m + 1) :=
    div_le_div_of_nonneg_left hr (by positivity)
      (by push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  rw [show i + (m + 1 + 1) = i + (m + 1) + 1 by ring, poissonMeasure_real_singleton_succ,
    poissonMeasure_real_singleton_succ r m]
  calc Po(r).real {m} * (Po(r).real {i + (m + 1)} * r / ((i + (m + 1) : ℕ) + 1))
      = Po(r).real {m} * Po(r).real {i + (m + 1)} * (r / ((i + (m + 1) : ℕ) + 1)) := by ring
    _ ≤ Po(r).real {m} * Po(r).real {i + (m + 1)} * (r / (m + 1)) := by gcongr
    _ = Po(r).real {m} * r / (m + 1) * Po(r).real {i + (m + 1)} := by ring

/-- `(r / (m + 1)) F_m ≤ F_{m+1} - p_0`. -/
private lemma div_mul_poissonMeasure_real_Iic_le (m : ℕ) :
    r / (m + 1) * Po(r).real (Iic m) ≤ Po(r).real (Iic (m + 1)) - Po(r).real {0} := by
  rw [poissonMeasure_real_Iic, poissonMeasure_real_Iic, Finset.sum_range_succ' _ (m + 1),
    Finset.mul_sum, add_sub_cancel_right]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk : (k : ℝ) + 1 ≤ m + 1 := by
    have := Finset.mem_range.1 hk
    exact_mod_cast (by omega : k + 1 ≤ m + 1)
  rw [poissonMeasure_real_singleton_succ]
  have hr : (0 : ℝ) ≤ r := r.2
  have hpk : 0 ≤ Po(r).real {k} := measureReal_nonneg
  have : (r : ℝ) / (m + 1) ≤ r / (k + 1) :=
    div_le_div_of_nonneg_left hr (by positivity) hk
  calc (r : ℝ) / (m + 1) * Po(r).real {k} ≤ r / (k + 1) * Po(r).real {k} := by gcongr
    _ = Po(r).real {k} * r / (k + 1) := by ring

end Weights

variable {r : ℝ≥0} (A : Set ℕ)

/-- **Barbour–Eagleson bound** on the increments of the Stein–Chen solution:
`|g_A(j + 2) - g_A(j + 1)| ≤ (1 - e^{-r}) / r`, uniformly in `A`. -/
theorem abs_steinSolution_succ_sub_le (hr : 0 < r) (m : ℕ) :
    |steinSolution r A (m + 2) - steinSolution r A (m + 1)| ≤ (1 - exp (-r)) / r := by
  have hr' : (0 : ℝ) < r := hr
  set p := Po(r).real {m} with hp_def
  set p' := Po(r).real {m + 1} with hp'_def
  set F := Po(r).real (Iic m) with hF_def
  set F' := Po(r).real (Iic (m + 1)) with hF'_def
  set x := Po(r).real (A ∩ Iic m)
  set e := Po(r).real (A ∩ {m + 1})
  set y := Po(r).real (A \ Iic (m + 1))
  have hp : 0 < p := poissonMeasure_real_singleton_pos m hr
  have hp' : 0 < p' := poissonMeasure_real_singleton_pos (m + 1) hr
  have hFF : F' = F + p' := poissonMeasure_real_Iic_succ r m
  have hT' : Po(r).real (Iic (m + 1))ᶜ = 1 - F' := by
    rw [measureReal_compl measurableSet_Iic, probReal_univ]
  have hT : Po(r).real (Iic m)ᶜ = 1 - F := by
    rw [measureReal_compl measurableSet_Iic, probReal_univ]
  -- decomposition of `A`
  have ha : Po(r).real (A ∩ Iic (m + 1)) = x + e := by
    rw [← measureReal_inter_add_sdiff (s := A ∩ Iic (m + 1)) (measurableSet_Iic (a := m))]
    congr 2
    · ext k
      simp only [mem_inter_iff, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, h2⟩
    · ext k
      simp only [mem_sdiff, mem_inter_iff, mem_Iic, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨⟨h1, le_rfl⟩, by omega⟩
  have hA : Po(r).real A = x + e + y := by
    rw [← ha, measureReal_inter_add_sdiff (s := A) measurableSet_Iic]
  -- bounds on the pieces
  have hx0 : 0 ≤ x := measureReal_nonneg
  have hxF : x ≤ F := measureReal_mono inter_subset_right
  have he0 : 0 ≤ e := measureReal_nonneg
  have hep : e ≤ p' := measureReal_mono inter_subset_right
  have hy0 : 0 ≤ y := measureReal_nonneg
  have hyT : y ≤ 1 - F' := by
    rw [← hT']
    exact measureReal_mono (fun k hk ↦ hk.2)
  have hF0 : 0 ≤ F := measureReal_nonneg
  have hT'0 : 0 ≤ 1 - F' := by rw [← hT']; exact measureReal_nonneg
  -- the three coefficients
  set α := (1 - F') / (r * p') - (1 - F) / (r * p) with hα_def
  set β := (1 - F') / (r * p') + F / (r * p) with hβ_def
  set γ := -F' / (r * p') + F / (r * p) with hγ_def
  have hdecomp : steinSolution r A (m + 2) - steinSolution r A (m + 1) =
      α * x + β * e + γ * y := by
    simp only [steinSolution]
    rw [ha, hA, hα_def, hβ_def, hγ_def]
    ring
  have hα : α ≤ 0 := by
    have h := poissonMeasure_real_singleton_mul_compl_Iic_succ_le r m
    rw [hT, hT'] at h
    rw [hα_def, sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hγ : γ ≤ 0 := by
    have h := poissonMeasure_real_singleton_succ_mul_Iic_le r m
    rw [hγ_def, neg_div, neg_add_nonpos_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hβ : 0 ≤ β := by positivity
  have hsum : α * F + β * p' + γ * (1 - F') = 0 := by
    rw [hα_def, hβ_def, hγ_def, hFF]
    field_simp
    ring
  have hβp : β * p' ≤ (1 - exp (-r)) / r := by
    have h := div_mul_poissonMeasure_real_Iic_le r m
    rw [← TauCeti.Probability.poissonMeasure_real_singleton_zero r]
    have hp'eq : p' = p * r / (m + 1) := poissonMeasure_real_singleton_succ r m
    have : β * p' = ((1 - F') + r / (m + 1) * F) / r := by
      rw [hβ_def, hp'eq]
      field_simp
    rw [this]
    gcongr
    linarith
  rw [hdecomp, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonpos_left hxF hα, mul_le_mul_of_nonpos_left hyT hγ]
  · nlinarith [mul_le_mul_of_nonneg_left hep hβ, mul_nonpos_of_nonpos_of_nonneg hα hx0,
      mul_nonpos_of_nonpos_of_nonneg hγ hy0]

/-- `(1 - e^{-r}) / r ≤ min 1 (1 / r)` for `r > 0`. -/
lemma one_sub_exp_neg_div_le_min (hr : 0 < r) : (1 - exp (-r)) / r ≤ min 1 (1 / (r : ℝ)) := by
  have hr' : (0 : ℝ) < r := hr
  refine le_min ?_ ?_
  · rw [div_le_one hr']
    linarith [add_one_le_exp (-(r : ℝ))]
  · gcongr
    linarith [exp_pos (-(r : ℝ))]

/-- The increments bound in the form `min 1 (1 / r)`. -/
theorem abs_steinSolution_succ_sub_le_min (hr : 0 < r) (m : ℕ) :
    |steinSolution r A (m + 2) - steinSolution r A (m + 1)| ≤ min 1 (1 / (r : ℝ)) :=
  (abs_steinSolution_succ_sub_le A hr m).trans (one_sub_exp_neg_div_le_min hr)

/-- Lipschitz form of the increment bound on `{1, 2, …}`. -/
theorem abs_steinSolution_sub_le (hr : 0 < r) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |steinSolution r A a - steinSolution r A b| ≤
      min 1 (1 / (r : ℝ)) * |(a : ℝ) - b| := by
  set g := steinSolution r A
  set ε := min 1 (1 / (r : ℝ))
  -- the case `b ≤ a`, by induction on `a - b`
  have key : ∀ d b : ℕ, 1 ≤ b → |g (b + d) - g b| ≤ ε * d := by
    intro d
    induction d with
    | zero => intro b _; simp
    | succ d ih =>
      intro b hb
      obtain ⟨c, hc⟩ : ∃ c, b + d = c + 1 := ⟨b + d - 1, by omega⟩
      have h1 : |g (b + (d + 1)) - g (b + d)| ≤ ε := by
        rw [show b + (d + 1) = c + 2 by omega, hc]
        exact abs_steinSolution_succ_sub_le_min A hr c
      calc |g (b + (d + 1)) - g b|
          ≤ |g (b + (d + 1)) - g (b + d)| + |g (b + d) - g b| := abs_sub_le _ _ _
        _ ≤ ε + ε * d := add_le_add h1 (ih b hb)
        _ = ε * ((d + 1 : ℕ) : ℝ) := by push_cast; ring
  rcases le_total b a with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hd : |((b + d : ℕ) : ℝ) - b| = d := by
      rw [show ((b + d : ℕ) : ℝ) - b = d by push_cast; ring]
      exact abs_of_nonneg d.cast_nonneg
    rw [hd]
    exact key d b hb
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hd : |(a : ℝ) - ((a + d : ℕ) : ℝ)| = d := by
      rw [show (a : ℝ) - ((a + d : ℕ) : ℝ) = -d by push_cast; ring, abs_neg]
      exact abs_of_nonneg d.cast_nonneg
    rw [hd, abs_sub_comm]
    exact key d a ha

end ProbabilityTheory
