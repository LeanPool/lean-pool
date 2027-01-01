/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Extrema
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RAvg

/-! # Bounds for averages of legal functions -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

open Growth
variable {g : Scale} {I : Obj} [HFinite I] [Nonempty I] [Testable I]

theorem ravg_trap (f : I → g.R) (l : Legal f := by legal) :
    ∃ i j, f i ≤ ravg f ∧ ravg f ≤ f j := by
  obtain ⟨i,m⟩ := l.exists_min
  obtain ⟨j,n⟩ := l.exists_max
  exact ⟨i,j,
    (ravg_const (I:=I) _).symm.trans_le (ravg_mono (by legal) l m),
    (ravg_mono (h:=fun _ => f j) l (by legal) n).trans_eq (ravg_const _)⟩

theorem ravg_tiny {f : I → g.R} {a : Scale} (h : ∀ i, a.Tiny (f i).val)
    (_ag : a ≤ g := by trop) (l : Legal f := by legal) : a.Tiny (ravg f).val := by
  obtain ⟨i,j,_,_⟩ := ravg_trap f l
  rtrop [h i, h j]

theorem ravg_near {f : I → g.R} {a : Scale} {x : ℝˢ}
    (h : ∀ i, (f i).val =ₐ[a.v] x)
    (_ag : a ≤ g := by trop) (l : Legal f := by legal) : (ravg f).val =ₐ[a.v] x := by
  obtain ⟨i,j,_,_⟩ := ravg_trap f l
  rtrop [h i, h j]

end OAI.NumberTheory.RankCircuits.NSA
