/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Scene
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adding ballast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Scene

/-- The Euclidean space `ℝ^k` of extra weight coordinates. -/
abbrev WeightSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A product-compatible map after adding ballast dimensions. -/
structure Ballast (S T : Scene) (k : ℕ) where
  /-- The map combining a site of `S` and weights in `WeightSpace k` into a site of `T`. -/
  y : S.Y → WeightSpace k → T.Y
  isApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : S.Apt E) : T.IsApt (fun v : WithLp 2 (E × WeightSpace k) => y (a.y v.fst) v.snd)

namespace Ballast

variable {S T : Scene} {k : ℕ} (b : Ballast S T k)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An apartment of the ballasted scene `T` on `E × ℝ^k` with the `L²` product norm, built from `a`.
-/
def apt (a : S.Apt E) : T.Apt (WithLp 2 (E × WeightSpace k)) := ⟨_, b.isApt a⟩

theorem apt_y (a : S.Apt E) (v) : (b.apt a).y v = b.y (a.y v.fst) v.snd := rfl

@[simp] theorem y_zero : b.y 0 0 = 0 := by
  let a : S.Apt ℝ := Classical.ofNonempty
  simpa [apt_y] using (b.apt a).y_zero

theorem y_smul {c : ℝ} (hc : 0 ≤ c) (x z) : b.y (c • x) (c • z) = c • b.y x z := by
  obtain ⟨a,v,rfl⟩ := exists_y x
  rw [← a.y_smul hc]
  exact (b.apt a).y_smul hc (WithLp.toLp 2 (v,z))

end OAI.NumberTheory.RankCircuits.Scene.Ballast
