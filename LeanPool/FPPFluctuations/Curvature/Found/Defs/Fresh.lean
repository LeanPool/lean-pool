/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Algebra.Order.Round
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond

/-! Fresh uniform randomness and changes of bounded conditional density. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

variable {ι : Type*}
variable (ν : ι → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)]

/-- Fresh randomness: a sequence of independent uniform variables on `[0,1]`. -/
abbrev Fresh : Type := ℕ → unitInterval

/-- The law of the fresh randomness. -/
noncomputable def freshLaw : Measure Fresh := Measure.infinitePi fun _ : ℕ => volume

instance : IsProbabilityMeasure freshLaw := by
  unfold freshLaw
  infer_instance

/-- The even subsequence of the fresh randomness. -/
def freshEven (u : Fresh) : Fresh := fun n => u (2 * n)

/-- The odd subsequence of the fresh randomness. -/
def freshOdd (u : Fresh) : Fresh := fun n => u (2 * n + 1)

/-- The tail of the fresh randomness after its first coordinate. -/
def freshTail (u : Fresh) : Fresh := fun n => u (n + 1)

/-- A uniform index in `Fin k` read off one uniform variable. -/
noncomputable def freshIndex (k : ℕ) [NeZero k] (s : unitInterval) : Fin k :=
  ⟨min ⌊(s : ℝ) * k⌋₊ (k - 1), by have := NeZero.pos k; omega⟩

/-- A change of the coordinates in `S`, driven by fresh randomness, whose output has density at
most `C` with respect to the product law given the coordinates outside `S` (pl:3854, pl:4489,
pl:4675: "changes of bounded density"). -/
structure LocalChange (S : Set ι) (C : ℝ≥0∞) where
  /-- The changed configuration. -/
  toFun : (ι → ℝ≥0) × Fresh → (ι → ℝ≥0)
  measurable_toFun : Measurable toFun
  apply_of_notMem : ∀ q i, i ∉ S → toFun q i = q.1 i
  cond_map_le : ∀ x : ι → ℝ≥0,
    ((Measure.infinitePi ν).prod freshLaw).map (fun q => toFun (refill S x q.1, q.2)) ≤
      C • (Measure.infinitePi ν).map (refill S x)

namespace LocalChange

variable {ι : Type*} {ν : ι → Measure ℝ≥0} [∀ i, IsProbabilityMeasure (ν i)]
variable {S S₁ S₂ : Set ι} {C C₁ C₂ : ℝ≥0∞}

/-- A change lowers weights. -/
def IsDecreasing (T : LocalChange ν S C) : Prop := ∀ q i, T.toFun q i ≤ q.1 i

/-- The output on `S` reads the input only outside `S'`. -/
def ReadsOutside (T : LocalChange ν S C) (S' : Set ι) : Prop :=
  ∀ q q' : (ι → ℝ≥0) × Fresh, q.2 = q'.2 → (∀ i ∉ S', q.1 i = q'.1 i) →
    ∀ i ∈ S, T.toFun q i = T.toFun q' i

end LocalChange

end FPPCurvature
