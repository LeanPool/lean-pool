/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval

/-!
# Helpers for `firstSum_mean`: the abstract mean computation

Source: Part V, Section 9.4.

On a probability space let `Y_i` be bounded measurable functions with the same mean `E Y_0`, let `τ
∈ {c, c + a₁}` and
`τ' ∈ {c + b, c + b + a₁}` be measurable integer cut indices with `0 ≤ a₁ ≤ b`, and let `T` be a
measure preserving map
with `τ' = τ ∘ T + b` and `Y_{i + b} = Y_i ∘ T` almost surely. Then
`E ∑_{i ∈ [τ, τ')} Y_i = b E Y_0` (`integral_firstSum_eq`): the sum over `[c, c + b)` has mean `b E
Y_0`, the prefix
sum over `[c, τ)` is removed and the prefix sum over `[c + b, τ')` is added, and the two prefix sums
have the same
mean because the second one is the first one composed with `T`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.FirstSumMeanAux

/-- Sums over consecutive integer intervals add up. -/
theorem sum_Ico_consecutive_int (f : ℤ → ℝ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ i ∈ Finset.Ico a b, f i + ∑ i ∈ Finset.Ico b c, f i = ∑ i ∈ Finset.Ico a c, f i :=
  Finset.Ico_union_Ico_eq_Ico hab hbc ▸ Eq.symm (Finset.sum_union
    (Finset.Ico_disjoint_Ico_consecutive a b c))

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- A measure preserving self map does not change the integral of an almost everywhere measurable
function.
-/
theorem integral_comp_eq {T : Ω → Ω} (hT : MeasurePreserving T ν ν) {φ : Ω → ℝ}
    (hφ : AEStronglyMeasurable φ ν) : ∫ x, φ (T x) ∂ν = ∫ x, φ x ∂ν := by
  have h := integral_map hT.measurable.aemeasurable (f := φ) (by rw [hT.map_eq]; exact hφ)
  rw [hT.map_eq] at h
  exact h.symm

/-- A bounded measurable function is integrable on a finite measure space. -/
theorem integrable_of_bound [IsFiniteMeasure ν] {φ : Ω → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) : Integrable φ ν :=
  Integrable.of_bound hφ.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

/-- A prefix sum `∑_{i ∈ [c, σ)} Y_i` up to a measurable index `σ ∈ {c, c + a}` of bounded
measurable terms is
measurable and bounded by `a B`. -/
theorem prefixSum_measurable_bound {Y : ℤ → Ω → ℝ} {B : ℝ} (hY : ∀ i, Measurable (Y i))
    (hB : ∀ i x, |Y i x| ≤ B) {c a : ℤ} {σ : Ω → ℤ} (hσ : Measurable σ)
    (hσc : ∀ x, σ x = c ∨ σ x = c + a) :
    Measurable (fun x => ∑ i ∈ Finset.Ico c (σ x), Y i x) ∧
      ∀ x, |∑ i ∈ Finset.Ico c (σ x), Y i x| ≤ (a.toNat : ℝ) * B := by
  classical
  have hfun : (fun x => ∑ i ∈ Finset.Ico c (σ x), Y i x) =
      fun x => if σ x = c then 0 else ∑ i ∈ Finset.Ico c (c + a), Y i x := by
    funext x
    by_cases h : σ x = c
    · simp [h]
    · have h' : σ x = c + a := (hσc x).resolve_left h
      simp only [h, ↓reduceIte]
      rw [h']
  refine ⟨?_, fun x => ?_⟩
  · rw [hfun]
    exact Measurable.ite (hσ (measurableSet_singleton c)) measurable_const
      (Finset.measurable_sum _ fun i _ => hY i)
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 x)
    by_cases h : σ x = c
    · simp only [h, Finset.Ico_self, Finset.sum_empty, abs_zero]
      positivity
    · have h' : σ x = c + a := (hσc x).resolve_left h
      rw [h']
      calc |∑ i ∈ Finset.Ico c (c + a), Y i x| ≤ ∑ i ∈ Finset.Ico c (c + a), |Y i x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Finset.Ico c (c + a)).card • B := Finset.sum_le_card_nsmul _ _ _ fun i _ => hB i x
        _ = (a.toNat : ℝ) * B := by
            rw [Int.card_Ico, add_sub_cancel_left, nsmul_eq_mul]

/-- The mean of the sum of `Y_i` over `[τ, τ')` (the abstract form of `firstSum_mean`). -/
theorem integral_firstSum_eq [IsProbabilityMeasure ν] {Y : ℤ → Ω → ℝ} {B : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hB : ∀ i x, |Y i x| ≤ B)
    (hmean : ∀ i, ∫ x, Y i x ∂ν = ∫ x, Y 0 x ∂ν)
    {c b a₁ : ℤ} (ha₁ : 0 ≤ a₁) (hab : a₁ ≤ b)
    {τ τ' : Ω → ℤ} (hτ : Measurable τ) (hτ' : Measurable τ')
    (hτc : ∀ x, τ x = c ∨ τ x = c + a₁) (hτc' : ∀ x, τ' x = c + b ∨ τ' x = c + b + a₁)
    {T : Ω → Ω} (hT : MeasurePreserving T ν ν)
    (hrel : ∀ᵐ x ∂ν, τ' x = τ (T x) + b ∧ ∀ i, Y (i + b) x = Y i (T x)) :
    ∫ x, ∑ i ∈ Finset.Ico (τ x) (τ' x), Y i x ∂ν = (b : ℝ) * ∫ x, Y 0 x ∂ν := by
  have hb : 0 ≤ b := ha₁.trans hab
  obtain ⟨hS₁m, hS₁b⟩ := prefixSum_measurable_bound hY hB hτ hτc
  obtain ⟨hS₂m, hS₂b⟩ := prefixSum_measurable_bound hY hB hτ' hτc'
  have hint : ∀ i, Integrable (Y i) ν := fun i => integrable_of_bound (hY i) (hB i)
  have hS₁i := integrable_of_bound (ν := ν) hS₁m hS₁b
  have hS₂i := integrable_of_bound (ν := ν) hS₂m hS₂b
  have hS₀i : Integrable (fun x => ∑ i ∈ Finset.Ico c (c + b), Y i x) ν :=
    integrable_finsetSum _ fun i _ => hint i
  have hdecomp : ∀ x, ∑ i ∈ Finset.Ico (τ x) (τ' x), Y i x =
      (∑ i ∈ Finset.Ico c (c + b), Y i x - ∑ i ∈ Finset.Ico c (τ x), Y i x) +
        ∑ i ∈ Finset.Ico (c + b) (τ' x), Y i x := by
    intro x
    have h1 : c ≤ τ x := by rcases hτc x with h | h <;> omega
    have h2 : τ x ≤ c + b := by rcases hτc x with h | h <;> omega
    have h3 : c + b ≤ τ' x := by rcases hτc' x with h | h <;> omega
    have e1 : ∑ i ∈ Finset.Ico c (τ x), Y i x + ∑ i ∈ Finset.Ico (τ x) (c + b), Y i x =
        ∑ i ∈ Finset.Ico c (c + b), Y i x := sum_Ico_consecutive_int (fun i => Y i x) h1 h2
    have e2 : ∑ i ∈ Finset.Ico (τ x) (c + b), Y i x + ∑ i ∈ Finset.Ico (c + b) (τ' x), Y i x =
        ∑ i ∈ Finset.Ico (τ x) (τ' x), Y i x := sum_Ico_consecutive_int (fun i => Y i x) h2 h3
    linarith
  have hrel2 : ∀ᵐ x ∂ν, ∑ i ∈ Finset.Ico (c + b) (τ' x), Y i x =
      (fun y => ∑ i ∈ Finset.Ico c (τ y), Y i y) (T x) := by
    filter_upwards [hrel] with x hx
    obtain ⟨h1, h2⟩ := hx
    calc ∑ i ∈ Finset.Ico (c + b) (τ' x), Y i x
        = ∑ i ∈ Finset.Ico (c + b) (τ (T x) + b), Y i x := by rw [h1]
      _ = ∑ i ∈ Finset.Ico c (τ (T x)), Y (i + b) x :=
          (Finset.sum_Ico_add' (fun i => Y i x) c (τ (T x)) b).symm
      _ = ∑ i ∈ Finset.Ico c (τ (T x)), Y i (T x) := Finset.sum_congr rfl fun i _ => h2 i
  have hint2 : ∫ x, ∑ i ∈ Finset.Ico (c + b) (τ' x), Y i x ∂ν =
      ∫ x, ∑ i ∈ Finset.Ico c (τ x), Y i x ∂ν := by
    rw [integral_congr_ae hrel2]
    exact integral_comp_eq hT hS₁m.aestronglyMeasurable
  have h0 : ∫ x, ∑ i ∈ Finset.Ico c (c + b), Y i x ∂ν = (b : ℝ) * ∫ x, Y 0 x ∂ν := by
    rw [integral_finsetSum _ fun i _ => hint i, Finset.sum_congr rfl fun i _ => hmean i,
      Finset.sum_const, Int.card_Ico, add_sub_cancel_left, nsmul_eq_mul]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg hb
  calc ∫ x, ∑ i ∈ Finset.Ico (τ x) (τ' x), Y i x ∂ν
      = ∫ x, ((∑ i ∈ Finset.Ico c (c + b), Y i x - ∑ i ∈ Finset.Ico c (τ x), Y i x) +
          ∑ i ∈ Finset.Ico (c + b) (τ' x), Y i x) ∂ν := integral_congr_ae
          (Filter.Eventually.of_forall hdecomp)
    _ = (∫ x, ∑ i ∈ Finset.Ico c (c + b), Y i x ∂ν - ∫ x, ∑ i ∈ Finset.Ico c (τ x), Y i x ∂ν) +
          ∫ x, ∑ i ∈ Finset.Ico (c + b) (τ' x), Y i x ∂ν := by
        have h01 : Integrable (fun x => ∑ i ∈ Finset.Ico c (c + b), Y i x -
            ∑ i ∈ Finset.Ico c (τ x), Y i x) ν := hS₀i.sub hS₁i
        rw [integral_add h01 hS₂i, integral_sub hS₀i hS₁i]
    _ = (b : ℝ) * ∫ x, Y 0 x ∂ν := by rw [hint2, h0]; ring

end AhlbergHoffman.Strict.Improvement.FirstSumMeanAux
