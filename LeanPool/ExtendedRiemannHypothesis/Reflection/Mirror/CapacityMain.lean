/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.CapacitySpec
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddPoint
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.WidthLaw
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityExchange
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityContraction

/-! # The controlled-vector capacity bound -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

lemma bound (widthLaw : WidthLaw) (hull : PriceHull) {K : Type} [Field K]
    {S : Finset Plane} (hS : Controls S)
    {p : Price K Plane} (hd : p.d = dist)
    (q : Price K (Option Plane)) (hq : q.pull some = p)
    (hw : wid q (insert none (S.image some)) ≤ wid p S) :
    1 ≤ q.d none (some tip) := by
  classical
  obtain ⟨X, _, _, _, r, g, hrd, hg⟩ := hull.hull q
  have isom : Isometry (g ∘ some) := by
    refine Isometry.of_dist_eq (fun x y => ?_)
    dsimp only [Function.comp_apply]
    rw [← hrd, ← Price.d_pull, hg, ← Price.d_pull, hq, hd]
  rw [← hg, Price.d_pull, hrd]
  apply separation hrd widthLaw hS isom
  rw [← Finset.image_image, ← Finset.image_insert, widthLaw.image, widthLaw.image, hg]
  exact hw.trans (by rw [widthLaw.image, hq])

/-- Lower bound of ERH `t:capacity`. -/
theorem controlledVectors (widthLaw : WidthLaw) (hull : PriceHull)
    (add : AddPoint) : ControlledVectors := by
  intro K _ hn S hS p hd ε hε N
  by_contra contra
  obtain ⟨q, hq, hw, ht⟩ := add hn hS p hd (1 - ε)
    (fun x y hx _ a b res => not_lt.mp fun gap => contra (of_inconsistent hx res gap N))
  exact (sub_lt_self (1 : ℝ) hε).not_ge ((bound widthLaw hull hS hd q hq hw).trans ht)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
