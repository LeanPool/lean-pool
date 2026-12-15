/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxRouteWalk

/-! # Cost identities for the selected column walk -/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.ColumnWalkExcessAux

open AccountingAux.RouteProof

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem segment_excess (h : Plane →L[ℝ] ℝ) (ω : Config) (p : ParametrizedWalk)
    {a b : ℤ} {w : AnyWalk} (hw : occSegment p a b = some w) :
    AnyWalk.excess h n ω w = signedExcess h n ω p (a : ℝ) (b : ℝ) := by
  unfold occSegment at hw
  split_ifs at hw with hab
  cases hw
  rw [signedExcess_of_le h n ω p (by exact_mod_cast hab)]
  exact walkExcess_roadWalk h n ω p hab

theorem append_excess (h : Plane →L[ℝ] ℝ) (ω : Config) {u v w : AnyWalk}
    (hw : u.append? v = some w) :
    AnyWalk.excess h n ω w = AnyWalk.excess h n ω u + AnyWalk.excess h n ω v := by
  unfold AnyWalk.append? at hw
  split_ifs at hw with he
  cases hw
  exact (walkExcess_append h n ω _ _).trans (by rw [walkExcess_copy]; rfl)

theorem long_excess (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ)
    (x : World π.U BlockLabel) (gj wj gj' wj' : ℤ) (w : AnyWalk)
    (hj : primaryNode π L φ j x = some (gj, wj))
    (hj' : primaryNode π L φ (j + 1) x = some (gj', wj'))
    (hw : longPortionWalk π L φ j x = some w) :
    longPrice π L φ j x = ((AnyWalk.excess f.h n (completionWorld π L .primary x).1 w +
      gaugeAt π (wall g n φ j) (completionWorld π L .primary x) (wj : ℝ) -
      gaugeAt π (wall g n φ (j + 1)) (completionWorld π L .primary x) (wj' : ℝ) : ℝ) : EReal) := by
  simp only [longPortionWalk, hj, hj'] at hw
  have hab : gj ≤ gj' := by
    by_contra hn
    rw [occSegment_eq_none_of_lt _ (lt_of_not_ge hn)] at hw
    contradiction
  rw [longPrice, hj, hj']
  rw [segment_excess f.h _ _ hw, signedExcess_of_le f.h n _ _ (by exact_mod_cast hab)]

theorem row_excess (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool)
    (x : World π.U BlockLabel) (gj wj gj' wj' : ℤ) (w : AnyWalk)
    (hj : primaryNode π L φ j x = some (gj, wj))
    (hj' : primaryNode π L φ (j + 1) x = some (gj', wj'))
    (ht : ∃ t : CrossingTriple π φ j (completionWorld π L .primary x),
      crossingMinimizer π φ j (primaryRow j upper) (completionWorld π L .primary x) = some t ∧
      link π φ j (primaryRow j upper) (completionWorld π L .primary x) =
        (linkCost π φ j (primaryRow j upper) (completionWorld π L .primary x) t.1 t.2.1 t.2.2 :
          EReal))
    (hw : rowWalk π L φ j upper x = some w) :
    rowPrice π L φ j upper x = ((AnyWalk.excess f.h n (completionWorld π L .primary x).1 w +
      gaugeAt π (wall g n φ j) (completionWorld π L .primary x) (wj : ℝ) -
      gaugeAt π (wall g n φ (j + 1)) (completionWorld π L .primary x) (wj' : ℝ) : ℝ) : EReal) := by
  obtain ⟨t, ht, hcost⟩ := ht
  simp only [rowWalk, hj, hj', ht] at hw
  obtain ⟨s₁, hs₁, hw⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨s₃, hs₃, hw⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨s, hs, hw⟩ := Option.bind_eq_some_iff.mp hw
  have he := append_excess (n := n) f.h (completionWorld π L .primary x).1 hw
  rw [append_excess f.h _ hs, segment_excess f.h _ _ hs₁, segment_excess f.h _ _ hs₃] at he
  simp only [rowPrice, hj, hj', hcost]
  rw [← EReal.coe_add, ← EReal.coe_add]
  apply congrArg (fun r : ℝ => (r : EReal))
  rw [he]
  dsimp only [linkCost, correctedCost, AnyWalk.excess]
  have h₁ := signedExcess_add f.h n (completionWorld π L .primary x).1
    (copyWalk π (wall g n φ j) (completionWorld π L .primary x))
    (wj : ℝ) (wallCenter π φ j (primaryRow j upper) (completionWorld π L .primary x)) (t.1 : ℝ)
  have h₃ := signedExcess_add f.h n (completionWorld π L .primary x).1
    (copyWalk π (wall g n φ (j + 1)) (completionWorld π L .primary x))
    (t.2.1 : ℝ) (wallCenter π φ (j + 1) (primaryRow j upper) (completionWorld π L .primary x)) (wj'
      : ℝ)
  dsimp only [wall] at h₁ h₃ ⊢
  linarith only [h₁, h₃]

end AhlbergHoffman.Strict.Improvement.ColumnWalkExcessAux
