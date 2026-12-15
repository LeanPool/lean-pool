/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Arc extension (Tao, arXiv:2611.20947, proof of Theorem 1.1)

Arcs on `ℝ / ℤ`: start `a v`, length `ℓ v`; `x` is on arc `v` when `fract (x - a v) ≤ ℓ v`.
A colouring `f` has disjoint arcs inside each colour class (`hdisj`).

Tao extends each arc `X_v` to the half-open arc `T_v` from its start to the next start of its
colour class (the whole circle for a singleton class). We never build `T_v` as a set: a point `x`
lies on `T_w` exactly when `w` is the strict minimiser of `fract (x - a z)` over its colour class
(`InT`), i.e. the start of `w` is the last start of its class before `x`. Then
`Q v = {w | InT w (a v)}`, and we prove:
* `inT_of_onArc`: `X_w ⊆ T_w`;
* `inT_edge`: two half-open arcs through a common point: one contains the start of the other;
* `exists_inT` and `inT_unique`: each colour class has exactly one `T_w` through each point.
-/

@[expose] public section

open Int

namespace CircularArcChoosability

/-- The forward-distance identity on the circle. -/
theorem fract_sub_eq {x a b : ℝ} (h : fract (x - b) ≤ fract (x - a)) :
    fract (b - a) = fract (x - a) - fract (x - b) := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith [fract_lt_one (x - a), fract_nonneg (x - b)],
    ⌊x - a⌋ - ⌊x - b⌋, ?_⟩
  simp only [Int.fract, Int.cast_sub]
  ring

/-- Adding forward distances that stay below one lap. -/
theorem fract_add_eq {x a b : ℝ} (h : fract (b - a) + fract (x - b) < 1) :
    fract (x - a) = fract (b - a) + fract (x - b) := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith [fract_nonneg (b - a), fract_nonneg (x - b)], h,
    ⌊b - a⌋ + ⌊x - b⌋, ?_⟩
  simp only [Int.fract, Int.cast_add]
  ring

variable {V α : Type*} (a : V → ℝ) (f : V → α)

/-- `x` lies on the extended arc `T_w`: the start of `w` is strictly the last start of its colour
class before `x` (going forward around the circle). -/
def InT (w : V) (x : ℝ) : Prop :=
  ∀ z, f z = f w → z ≠ w → fract (x - a w) < fract (x - a z)

variable {a f}

/-- Two extended arcs through a common point: one contains the start of the other. -/
theorem inT_edge {u w : V} {x : ℝ} (hu : InT a f u x) (hw : InT a f w x) :
    InT a f u (a w) ∨ InT a f w (a u) := by
  -- the general case, with `w`'s start closer before `x`
  have key : ∀ u w : V, InT a f u x → fract (x - a w) ≤ fract (x - a u) → InT a f u (a w) := by
    intro u w hu hle z hz hzu
    rw [fract_sub_eq hle]
    by_contra hlt
    push Not at hlt
    have hsum : fract (a w - a z) + fract (x - a w) < 1 := by
      linarith [fract_lt_one (x - a u)]
    have := fract_add_eq hsum
    linarith [hu z hz hzu]
  rcases le_total (fract (x - a w)) (fract (x - a u)) with h | h
  · exact Or.inl (key u w hu h)
  · exact Or.inr (key w u hw h)

variable (ℓ : V → ℝ) (hℓ : ∀ v, 0 ≤ ℓ v)
  (hdisj : ∀ u v, u ≠ v → f u = f v → ∀ x, ¬ (fract (x - a u) ≤ ℓ u ∧ fract (x - a v) ≤ ℓ v))
include hℓ hdisj

/-- `X_w ⊆ T_w`. -/
theorem inT_of_onArc {w : V} {x : ℝ} (hx : fract (x - a w) ≤ ℓ w) : InT a f w x := by
  intro z hz hzw
  by_contra hlt
  push Not at hlt
  have h1 := fract_sub_eq hlt
  refine hdisj z w hzw hz (a z) ⟨by simpa using hℓ z, ?_⟩
  rw [h1]; linarith [fract_nonneg (x - a z)]

/-- Starts inside a colour class are distinct on the circle. -/
theorem fract_ne_of_same_class {z w : V} (hz : f z = f w) (hzw : z ≠ w) (x : ℝ) :
    fract (x - a z) ≠ fract (x - a w) := by
  intro h
  have h1 := fract_sub_eq h.le
  refine hdisj z w hzw hz (a z) ⟨by simpa using hℓ z, ?_⟩
  rw [h1, h, sub_self]; exact hℓ w

/-- Each nonempty colour class has a vertex whose extended arc passes through `x`. -/
theorem exists_inT [Finite V] (x : ℝ) (w₀ : V) : ∃ w, f w = f w₀ ∧ InT a f w x := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun z => f z = f w₀)
    (fun z => fract (x - a z)) ⟨w₀, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hmin
  refine ⟨w, hw, fun z hz hzw => lt_of_le_of_ne (hmin z (hz.trans hw)) ?_⟩
  exact (fract_ne_of_same_class ℓ hℓ hdisj hz hzw x).symm

omit hℓ hdisj in
/-- At most one vertex of each colour class has its extended arc through `x`. -/
theorem inT_unique {w w' : V} {x : ℝ} (h : InT a f w x) (h' : InT a f w' x) (hf : f w = f w') :
    w = w' := by
  by_contra hne
  have := h w' hf.symm (Ne.symm hne)
  have := h' w hf hne
  linarith

end CircularArcChoosability
