/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Offers.OffBook

/-! # Adverts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance

/-- The object of adverts of the playhouse, the flyers of `P.toScenery`. -/
@[internal] def Playhouse.Adverts (z : Playhouse) : Obj :=
  ℙᵖ(Flyer P.toScenery)

/-- The type of elements of the object of adverts of `z`. -/
abbrev Advert (z : Playhouse) := z.Adverts.El

namespace Advert
variable {z : Playhouse} (f : Advert z)

/-- The advert component `f.x`, a map from pods to reals. -/
@[internal] def x : z.Pod ⟶ᵢ ★(ℝ) := ℙᵖ(f.x)
/-- The advert component `f.y`, a real number. -/
@[internal] def y : ℝˢ := ℙᵖ(f.y)
/-- The advert component `f.s`, a slot. -/
@[internal] def s : Slot := ℙᵖ(f.s)
/-- The advert component `f.A`, a map from pods to columns. -/
@[internal] def A : z.Pod ⟶ᵢ z.Col := ℙᵖ(f.A)

/-- The advert built from the slot `s`, widths `x`, real `y` and columns `A`. -/
@[internal] def mk (s : Slot) (x : z.Pod ⟶ᵢ ★(ℝ)) (y : ℝˢ) (A : z.Pod ⟶ᵢ z.Col) :
    Advert z :=
  ℙᵖ(⟨x,y,s,A⟩)

section
variable (s : Slot) (x : z.Pod ⟶ᵢ ★(ℝ)) (y : ℝˢ) (A : z.Pod ⟶ᵢ z.Col)
@[simp] theorem x_mk : (mk s x y A).x = x := by pstd; rfl
@[simp] theorem y_mk : (mk s x y A).y = y := by pstd; rfl
@[simp] theorem s_mk : (mk s x y A).s = s := by pstd; rfl
@[simp] theorem A_mk : (mk s x y A).A = A := by pstd; rfl
end

/-- The condition that all widths, `f.y`, the slot parameters and the column prices are bounded by
`z.master`, with `f.x j` and `f.y` nonnegative. -/
@[internal,trop_unfold] def Fit :=
  (∀ j, 0 ≤ f.x j ∧ f.x j ≤ z.master) ∧
    0 ≤ f.y ∧ f.y ≤ z.master ∧
    f.s.t ≤ z.master ∧ f.s.b ≤ z.master ∧ f.s.a⁻¹ ≤ z.master ∧
    ∀ j, z.high.priceB (f.A j) ≤ z.master

/-- The sum `∑ j, f.x j` of the widths of the advert. -/
@[internal] def total : ℝˢ := ℙᵖ(∑ j, f.x j)

/-- The quantity `f.total + f.y - f.s.mu`. -/
@[internal,trop_unfold] def earn := f.total + f.y - f.s.mu

namespace Fit
variable {f} (h : f.Fit)
include h

theorem range (j) : 0 ≤ f.x j ∧ f.x j ≤ z.master := h.1 j

theorem span :
    0 ≤ f.y ∧ f.y ≤ z.master ∧
      f.s.t ≤ z.master ∧ f.s.b ≤ z.master ∧ f.s.a⁻¹ ≤ z.master :=
  ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

theorem price (j) : z.high.priceB (f.A j) ≤ z.master := h.2.2.2.2.2.2 j

theorem total : 0 ≤ f.total ∧ f.total ≤ hcard z.Pod * z.master := by
  pstd with h
  exact ⟨Finset.sum_nonneg fun j _ => (h.1 j).1,
    (Finset.sum_le_sum (fun j _ => (h.1 j).2)).trans_eq (by simp)⟩

theorem earnings :
    View.mid.level.Mod f.total ∧ View.mid.level.Mod f.earn := by
  trop only [h.total,z.facts.1,z.pods,h.span]

end Fit

end Advert

end OAI.NumberTheory.EllipticRank.Casting
