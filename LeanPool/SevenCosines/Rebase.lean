/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Unit
public import LeanPool.SevenCosines.Lift

/-! # Changing the cyclotomic field and the axes -/

@[expose] public section

namespace Sept.Binary
noncomputable section
variable {E ι : Type} [Field E] [CharP E 2]
variable {I : Finset ι} {x : ι → E} {r s k l p q : E} {f g : ι → Bool}

theorem rebase (r k p : E) (i : Bool)
    (h1 : k + bit i + r =
      1) (h2 : p + bit i * (k ^ 2 + k) + (k + bit i) ^ 2 * r ^ 2 + (k + bit i) * r = 0) :
    ∀ j : Bool, ∃ d : Bool, k + bit j = r + bit d ∧
        p + bit j * (k ^ 2 + k) = r ^ 4 + r ^ 2 + bit d * (r ^ 2 + r) := by
  intro j
  refine ⟨if i then j else !j, ?_⟩
  cases i <;> cases j <;> simp [bit] at * <;> grind only

theorem rebase' (r k p : E) (i : Bool)
    (h1 : k + bit i + r =
      0) (h2 : p + bit i * (k ^ 2 + k) + (k + bit i) ^ 2 * r ^ 2 + (k + bit i) * r = 0) :
    ∀ j : Bool, ∃ d : Bool, k + bit j = r + bit d ∧
        p + bit j * (k ^ 2 + k) = r ^ 4 + r ^ 2 + bit d * (r ^ 2 + r) := by
  intro j
  refine ⟨if i then !j else j, ?_⟩
  cases i <;> cases j <;> simp [bit] at * <;> grind only

omit [CharP E 2] in
theorem Groups.rebaseL (h : Groups I x r s k l p q f g)
    (H : ∀ j : Bool, ∃ d : Bool, k + bit j = r + bit d ∧
        p + bit j * (k ^ 2 + k) = r ^ 4 + r ^ 2 + bit d * (r ^ 2 + r)) :
    ∃ f', Groups I x r s r l (r ^ 4 + r ^ 2) q f' g := by
  choose z hz ht using H
  refine ⟨z ∘ f, fun i hi ↦ ?_⟩
  have h0 := h i hi
  rw [hz, ht] at h0
  exact h0

omit [CharP E 2] in
theorem Groups.rebaseR (h : Groups I x r s k l p q f g)
    (H : ∀ j : Bool, ∃ d : Bool, l + bit j = s + bit d ∧
        q + bit j * (l ^ 2 + l) = s ^ 4 + s ^ 2 + bit d * (s ^ 2 + s)) :
    ∃ g', Groups I x r s k s p (s ^ 4 + s ^ 2) f g' := by
  choose z hz ht using H
  refine ⟨z ∘ g, fun i hi ↦ ?_⟩
  have h0 := h i hi
  rw [hz, ht] at h0
  exact h0

end
end Sept.Binary

namespace Sept
noncomputable section
open Finset Binary
variable {K E ι : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}
variable {x y : ι → K} {u v : ι → E} {a b : K} {A B k l p q : E}
variable [Fintype ι]

omit [Fintype ι] in
theorem UnitData.zeroL (h : UnitData f σ m x y a b u v false false A B k l p q)
    (h0 : ∃ i, y i = 0) :
    ∀ j : Bool, ∃ d : Bool, k + bit j = (B * A⁻¹) ^ 2 + bit d ∧
      p + bit j * (k ^ 2 + k) =
        ((B * A⁻¹) ^ 2) ^ 4 + ((B * A⁻¹) ^ 2) ^ 2 + bit d * (((B * A⁻¹) ^ 2) ^ 2 + (B *
          A⁻¹) ^ 2) := by
  obtain ⟨i, hi⟩ := h0
  have he : (b * a⁻¹) * x i = -1 := by
    have hh := h.exact_eq i; rw [hi, mul_zero] at hh
    linear_combination -hh
  have hne : x i ≠ 0 := by intro hh; simp [hh] at he
  have hr : (B * A⁻¹) * u i = 1 := by
    have hh := h.red_eq i
    have hv := (h.right i).red
    rw [hi] at hv
    rw [hv.unique (atTwo.zero f)] at hh
    grind only
  obtain ⟨j, hj⟩ := h.fw.trace (((h.left i).axis hne).jetT h.sq)
  rw [he, hr] at hj
  have hJ := (Jet.one f σ).neg
  have hh1 := (Jet.first hj).unique hJ.first
  have hh2 := (Jet.second hj).unique hJ.second
  apply rebase _ _ _ j
  · simpa [bit] using hh1
  · simpa [bit, D] using hh2

omit [Fintype ι] in
theorem UnitData.zeroR (h : UnitData f σ m x y a b u v false false A B k l p q)
    (h0 : ∃ i, x i = 0) :
    ∀ j : Bool, ∃ d : Bool, l + bit j = A⁻¹ ^ 2 + bit d ∧
      q + bit j * (l ^ 2 + l) =
        (A⁻¹ ^ 2) ^ 4 + (A⁻¹ ^ 2) ^ 2 + bit d * ((A⁻¹ ^ 2) ^ 2 + A⁻¹ ^ 2) := by
  obtain ⟨i, hi⟩ := h0
  have he := h.exact_eq i
  rw [hi, mul_zero, add_zero] at he
  have hne : y i ≠ 0 := by intro hh; simp [hh] at he
  have hv := (h.left i).red
  rw [hi] at hv
  have hr := h.red_eq i
  rw [hv.unique (atTwo.zero f), mul_zero, add_zero] at hr
  obtain ⟨j, hj⟩ := h.fz.trace (((h.right i).axis hne).jetT h.sq)
  rw [he, hr] at hj
  have hJ := Jet.one f σ
  have hh1 := (Jet.first hj).unique hJ.first
  have hh2 := (Jet.second hj).unique hJ.second
  apply rebase' _ _ _ j
  · simpa [bit] using hh1
  · simpa [bit, D] using hh2

/-- The algebraic intercept criterion before passing to absolute real intercepts. -/
def OrderedGold (a b : K) := (a ^ 2 = 1 ∧ Golden (-a / b)) ∨ ((-a / b) ^ 2 = 1 ∧ Golden a)

omit [CharZero K] in
theorem lift_scaled {t : E} (hm : Odd m) (ht : t ≠ 0) (hx : Axis f m false a t⁻¹)
    (h4 : (t ^ 2) ^ 4 + t ^ 2 = 0) :
    (t ^ 2 = 1 → a ^ 2 = 1) ∧ (t ^ 2 ≠ 1 → Golden a) := by
  have he : t ^ 4 = t := by
    have hh : (t ^ 4 - t) ^ 2 = 0 := by linear_combination (norm := (clear * -; grind only)) h4
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  obtain ⟨hl, hr⟩ := hx.lift hm (inv_ne_zero ht) (by rw [inv_pow, he])
  constructor
  · intro h
    apply hl
    have ht1 : t = 1 := by grind only
    rw [ht1, inv_one]
  · intro h
    apply hr
    intro ht1
    have hh : t = 1 := by simpa using ht1
    simp [hh] at h

end
end Sept
