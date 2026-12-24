/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Padding
public import LeanPool.SlotTrees.Fractional
public import LeanPool.SlotTrees.Interpolate
public import LeanPool.SlotTrees.Distinct

/-!
# Finite theorem

The common denominator and integer numerators are part of the witness.
The integer optimum is the minimum over ordinary packings; repeating a
physical label or overproducing cannot improve this minimum (erase extra
copies). The two LP minima are separate assertions.
-/

@[expose] public section

namespace SlotTree
open Bins ThreeLists Finset
noncomputable section

open scoped Classical in
/-- An instance on exactly n items, with distinct rational sizes in
(1/4,1/2), integer optimum b and *both* configuration LP optima n/3. -/
def Realizes (n b : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (C : ℕ) (w : I → ℕ),
    Fintype.card I = n ∧ 0 < C ∧ TwoThree C w ∧ Function.Injective w ∧
    IsLeast {d | Packs C w d} b ∧
    ∀ M : Model, IsLeast (Costs M C w) ((n : ℝ) / 3)

open scoped Classical in
/-- Keep the actual common denominator as part of the assertion. -/
def RealizesAt (n b C : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℕ),
    Fintype.card I = n ∧ 0 < C ∧ TwoThree C w ∧ Function.Injective w ∧
    IsLeast {d | Packs C w d} b ∧
    ∀ M : Model, IsLeast (Costs M C w) ((n : ℝ) / 3)

open scoped Classical in
theorem RealizesAt.forget {n b C : ℕ} (h : RealizesAt n b C) : Realizes n b := by
  obtain ⟨I, hI, w, hw⟩ := h
  exact ⟨I, hI, C, w, hw⟩

open scoped Classical in
/-- The common denominator for the distinct-size instance at the prescribed size. -/
def denominator (n k : ℕ) := 4 * (n + 1) * (144 * 2 ^ (6 * k + 3))

open scoped Classical in
theorem isLeast_of_prev {I : Type} [Fintype I] {C b : ℕ} {w : I → ℕ}
    (yes : Packs C w (b + 1)) (no : ¬ Packs C w b) :
    IsLeast {d | Packs C w d} (b + 1) := by
  refine ⟨yes, ?_⟩
  rintro d ⟨f, h⟩
  by_contra! hle
  have hd : d ≤ b := by omega
  apply no
  let e : Fin d → Fin b := Fin.castLE hd
  refine ⟨e ∘ f, ?_⟩
  intro u
  by_cases hu : u.val < d
  · let i : Fin d := ⟨u.val, hu⟩
    apply le_trans _ (h i)
    apply sum_le_sum
    intro x _
    have eq : e (f x) = u ↔ f x = i := by
      simp only [Fin.ext_iff, e, i, Fin.val_castLE]
    simp only [Function.comp_apply]
    split_ifs <;> omega
  · have ne (x) : e (f x) ≠ u := by
      intro hx
      have hh : (f x).val = u.val := congrArg Fin.val hx
      omega
    simp [ne]

open scoped Classical in
/-- Every integer optimum in an explicit interval is attained. -/
theorem finite_at {k t j q r b : ℕ} (ht : 0 < t) (hq : 0 < q)
    (height : j + q = j * t) (size : slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) ≤ k * t)
    (hr : 3 ≤ r) (lb : 3 * k + r ≤ (b + 1) * 3) (ub : 8 * b < 8 * k + q) :
    RealizesAt (3 * k + r) (b + 1) (denominator (3 * k + r) k) := by
  let G := 2 ^ (6 * k + 3)
  obtain ⟨P, hG, plan, D⟩ := prescribed_bounded ht hq height size
  change Strong P G at hG
  have card : Fintype.card (Items k r) = 3 * k + r := by simp [Items]; omega
  have full := fractional hG ht plan hr
  have range := size_range (r := r) hG
  have pos := hG.1
  obtain ⟨v, hv, small, yes, no⟩ := interpolate (b := b) (L := 36 * G + 1) range
    (by omega) (fun i => by have := (range i).1; omega) (by omega)
    (by omega) (fun h => ub.not_ge (integral_lower hG D h))
  obtain ⟨C, w, scale, hw, hf, hs, hy, hn⟩ := distinct_scaled hv (full.mono small) yes no
  rw [card] at scale
  rw [show denominator (3 * k + r) k = C from scale.symm]
  have hc := (hw (.inr (⟨0, by omega⟩ : Fin r))).2
  exact ⟨Items k r, inferInstance, w, card, by omega, hw, hf, isLeast_of_prev hy hn,
    fun M => by rw [← card]; exact hs.optimal hw M⟩

open scoped Classical in
theorem finite {k t j q r b : ℕ} (ht : 0 < t) (hq : 0 < q)
    (height : j + q = j * t) (size : slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) ≤ k * t)
    (hr : 3 ≤ r) (lb : 3 * k + r ≤ (b + 1) * 3) (ub : 8 * b < 8 * k + q) :
    Realizes (3 * k + r) (b + 1) :=
  (finite_at ht hq height size hr lb ub).forget

end
end SlotTree
