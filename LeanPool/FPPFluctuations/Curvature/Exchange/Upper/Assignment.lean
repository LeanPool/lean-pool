/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic

/-! The two coordinate readings used on the outside and inside of an assignment. -/

public section

namespace FPPCurvature

open CurvatureVariance

/-- A coordinate outside the swap and refill stays in the indicated original sample. -/
theorem upper_assignment_outside {C H : Set RCoord} {a : Vertex 1}
    (hHC : H ⊆ C) (e f : Bool) (z ζ : PairSample) (c : RCoord)
    (hc : (e, c) ∉ pairRegion C a) :
    assignment C a e f (completion H a z ζ) c = sampleOf e z c := by
  have hh : (e, c) ∉ pairRegion H a := by
    rintro (⟨he, h⟩ | ⟨he, h⟩)
    · exact hc (Or.inl ⟨he, hHC h⟩)
    · exact hc (Or.inr ⟨he, hHC h⟩)
  change (if e = f then completion H a z ζ else regionSwap C a (completion H a z ζ)) (e, c) =
    z (e, c)
  split
  · exact refill_apply_of_notMem _ _ hh
  · rw [regionSwap_apply_of_notMem _ hc]
    exact refill_apply_of_notMem _ _ hh

/-- Read an aligned coordinate in the swap box but outside the hole. -/
theorem upper_assignment_inside {C H : Set RCoord} (a : Vertex 1)
    (e f : Bool) (z ζ : PairSample) (c : RCoord) (hC : c ∈ C) (hH : c ∉ H) :
    assignment C a e f (completion H a z ζ) (if e then coordShift a c else c) =
      sampleOf f z (if f then coordShift a c else c) := by
  classical
  have hf : (false, c) ∉ pairRegion H a := by simpa [pairRegion] using hH
  have ht : (true, coordShift a c) ∉ pairRegion H a := by simpa [pairRegion] using hH
  have hfc := refill_apply_of_notMem z ζ hf
  have htc := refill_apply_of_notMem z ζ ht
  change completion H a z ζ (false, c) = z (false, c) at hfc
  change completion H a z ζ (true, coordShift a c) = z (true, coordShift a c) at htc
  cases e <;> cases f
  · exact hfc
  · change completion H a z ζ (regionSwapFun C a (false, c)) = z (true, coordShift a c)
    simpa [regionSwapFun, hC] using htc
  · change completion H a z ζ (regionSwapFun C a (true, coordShift a c)) = z (false, c)
    simpa [regionSwapFun, hC] using hfc
  · exact htc

private theorem upper_coordShift_add (a b : Vertex 1) (c : RCoord) :
    coordShift b (coordShift a c) = coordShift (a + b) c := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change Sym2.map (fun x : Vertex 1 => x + b) (Sym2.map (fun x : Vertex 1 => x + a) c.2.val) =
      Sym2.map (fun x : Vertex 1 => x + (a + b)) c.2.val
    rw [Sym2.map_map]
    congr 1
    funext x
    exact add_assoc x a b

private theorem upper_coordShift_zero (c : RCoord) : coordShift 0 c = c := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change Sym2.map (fun x : Vertex 1 => x + 0) c.2.val = c.2.val
    simp only [add_zero, Sym2.map_id', id]

/-- Pulling a coordinate of the assignment back from sample `e` to sample `f` reads the latter's
original value whenever the coordinate is swapped and has not been refilled. -/
theorem upper_assignment_inside_translate {C H : Set RCoord} (a : Vertex 1)
    (e f : Bool) (z ζ : PairSample) (c : RCoord)
    (hC : (f, c) ∈ pairRegion C a) (hH : (f, c) ∉ pairRegion H a) :
    assignment C a e f (completion H a z ζ)
      (coordShift ((if e then a else 0) - (if f then a else 0)) c) = sampleOf f z c := by
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : RCoord, (if f then coordShift a c₀ else c₀) = c := by
    cases f with
    | false => exact ⟨c, rfl⟩
    | true => exact (coordShift a).surjective c
  have hc : c₀ ∈ C := by cases f <;> simpa [pairRegion] using hC
  have hh : c₀ ∉ H := by cases f <;> simpa [pairRegion] using hH
  have h := upper_assignment_inside a e f z ζ c₀ hc hh
  cases e <;> cases f
  · simpa only [Bool.false_eq_true, ite_false, sub_zero, upper_coordShift_zero] using h
  · simpa only [Bool.false_eq_true, ite_false, ite_true, zero_sub, upper_coordShift_add,
      add_neg_cancel, upper_coordShift_zero] using h
  · simpa only [Bool.false_eq_true, ite_false, ite_true, sub_zero] using h
  · simpa only [ite_true, sub_self, upper_coordShift_zero] using h

end FPPCurvature
