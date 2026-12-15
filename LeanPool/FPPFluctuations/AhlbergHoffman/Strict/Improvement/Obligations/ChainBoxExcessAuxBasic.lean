/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Elementary helpers for `chainBoxExcess_lower`

Three facts used in the assembly of the chain comparison.

* Integrals of list sums of integrable functions are the list sums of the integrals.
* A function `x ↦ F (Γ x) x`, where `Γ` takes finitely many values with measurable fibres, is the
finite sum over the
  values `l` of the fibre indicators of `F l`; hence it is integrable when every `F l` is, and its
  integral is the
  sum of the integrals over the fibres.
* The lists of integer points with no repetition in a finite set form a finite set.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.ChainBoxExcessAux

/-! ### List sums of integrable functions -/

section ListSum

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A list sum of integrable functions is integrable. -/
theorem integrable_list_sum_map (f : ι → Ω → ℝ) :
    ∀ l : List ι, (∀ i ∈ l, Integrable (f i) μ) →
      Integrable (fun x => (l.map fun i => f i x).sum) μ
  | [], _ => by simp
  | i :: l, h => by
    have h1 := h i (by simp)
    have h2 := integrable_list_sum_map f l (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons]
    exact h1.add h2

/-- The integral of a list sum of integrable functions is the list sum of the integrals. -/
theorem integral_list_sum_map (f : ι → Ω → ℝ) :
    ∀ l : List ι, (∀ i ∈ l, Integrable (f i) μ) →
      ∫ x, (l.map fun i => f i x).sum ∂μ = (l.map fun i => ∫ x, f i x ∂μ).sum
  | [], _ => by simp
  | i :: l, h => by
    have h1 := h i (by simp)
    have h2 := integrable_list_sum_map (μ := μ) f l (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add h1 h2, integral_list_sum_map f l (fun j hj => h j (by simp [hj]))]

end ListSum

/-! ### Functions of finitely valued selections -/

section Fibres

variable {Ω α : Type*}

/-- Pointwise, `F (Γ x) x` is the sum over the finitely many values `l` of `Γ` of the fibre
indicators of `F l`.
-/
theorem fibre_sum_eq (Γ : Ω → α) (Ls : Finset α) (hΓ : ∀ x, Γ x ∈ Ls) (F : α → Ω → ℝ) (x : Ω) :
    F (Γ x) x = ∑ l ∈ Ls, {y | Γ y = l}.indicator (F l) x := by
  simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (Γ x)]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · intro h
    exact absurd (hΓ x) h

/-- `x ↦ F (Γ x) x` is integrable when each `F l` is and the fibres of `Γ` are measurable. -/
theorem fibre_integrable [MeasurableSpace Ω] {μ : Measure Ω} (Γ : Ω → α) (Ls : Finset α) (hΓ : ∀ x,
  Γ x ∈ Ls)
    (hm : ∀ l, MeasurableSet {y | Γ y = l}) (F : α → Ω → ℝ) (hF : ∀ l ∈ Ls, Integrable (F l) μ) :
    Integrable (fun x => F (Γ x) x) μ := by
  have : (fun x => F (Γ x) x) = fun x => ∑ l ∈ Ls, {y | Γ y = l}.indicator (F l) x :=
    funext (fibre_sum_eq Γ Ls hΓ F)
  rw [this]
  exact integrable_finsetSum _ fun l hl => (hF l hl).indicator (hm l)

/-- The integral of `x ↦ F (Γ x) x` is the sum over the values `l` of the integrals over the fibres.
-/
theorem fibre_integral [MeasurableSpace Ω] {μ : Measure Ω} (Γ : Ω → α) (Ls : Finset α) (hΓ : ∀ x,
  Γ x ∈ Ls)
    (hm : ∀ l, MeasurableSet {y | Γ y = l}) (F : α → Ω → ℝ) (hF : ∀ l ∈ Ls, Integrable (F l) μ) :
    ∫ x, F (Γ x) x ∂μ = ∑ l ∈ Ls, ∫ x, {y | Γ y = l}.indicator (F l) x ∂μ := by
  have : (fun x => F (Γ x) x) = fun x => ∑ l ∈ Ls, {y | Γ y = l}.indicator (F l) x :=
    funext (fibre_sum_eq Γ Ls hΓ F)
  rw [this]
  exact integral_finsetSum _ fun l hl => (hF l hl).indicator (hm l)

end Fibres

/-! ### The fibre bound from a conditional-mean bound -/

/-- If `∫ 1_A H = ∫ 1_A K` and `K ≤ Bd` almost surely with `Bd ≥ 0`, then `∫ 1_A H ≤ Bd * μ A`. No
integrability
of `K` is needed: if `1_A K` is not integrable its integral is `0`. -/
theorem integral_indicator_le_of_condMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) (H K : Ω → ℝ) {Bd : ℝ} (hBd : 0 ≤
    Bd)
    (htow : ∫ x, A.indicator H x ∂μ = ∫ x, A.indicator (1 : Ω → ℝ) x * K x ∂μ)
    (hK : ∀ᵐ x ∂μ, K x ≤ Bd) : ∫ x, A.indicator H x ∂μ ≤ Bd * μ.real A := by
  rw [htow]
  by_cases hint : Integrable (fun x => A.indicator (1 : Ω → ℝ) x * K x) μ
  · have hG : Integrable (fun x => A.indicator (1 : Ω → ℝ) x * Bd) μ :=
      ((integrable_const (1 : ℝ)).indicator hA).mul_const Bd
    calc ∫ x, A.indicator (1 : Ω → ℝ) x * K x ∂μ ≤ ∫ x, A.indicator (1 : Ω → ℝ) x * Bd ∂μ := by
          refine integral_mono_ae hint hG ?_
          filter_upwards [hK] with x hx
          by_cases hxA : x ∈ A
          · simpa [Set.indicator_of_mem hxA] using hx
          · simp [Set.indicator_of_notMem hxA]
      _ = Bd * μ.real A := by
          rw [integral_mul_const, integral_indicator_one hA]
          ring
  · rw [integral_undef hint]
    exact mul_nonneg hBd measureReal_nonneg

/-! ### Lists of points of a finite set -/

/-- The lists without repetition of points of a finite set of integer points form a finite set. -/
theorem finite_nodup_lists (B : Finset (ℤ × ℤ)) :
    {l : List (ℤ × ℤ) | l.Nodup ∧ ∀ z ∈ l, z ∈ B}.Finite := by
  classical
  refine ((List.finite_length_le B B.card).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hnd, hB⟩
  refine ⟨l.attachWith (· ∈ B) hB, ?_, List.attachWith_map_subtype_val hB⟩
  have hcard : l.toFinset.card ≤ B.card :=
    Finset.card_le_card fun z hz => hB z (List.mem_toFinset.1 hz)
  rw [List.toFinset_card_of_nodup hnd] at hcard
  simpa using hcard

end AhlbergHoffman.Strict.Improvement.ChainBoxExcessAux
