/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Lanes

/-! # Columns and letters over number fields -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Usher

open NumberField

variable {K L J : Type} [Field K] [NumberField K]

open scoped Classical in
/-- The type of functions `J → Gal(K/ℚ) → Matrix L L K`. -/
abbrev Cols (K L J : Type) [Field K] [NumberField K] :=
  J → Gal(K/ℚ) → Matrix L L K

open scoped Classical in
/-- The type of letters `(J → L → 𝓞 K) × (L → 𝓞 K)`. -/
abbrev Letter (K L J : Type) [Field K] :=
  (J → L → 𝓞 K) × (L → 𝓞 K)

variable (A : Cols K L J) (d : 𝓞 K)

open scoped Classical in
/-- A common denominator. -/
def Coherent : Prop :=
  d ≠ 0 ∧ ∀ j σ, Integral ((d : K) • A j σ)

variable [Fintype J] [Fintype L] (σ : Gal(K/ℚ))

open scoped Classical in
/-- Act by the sum of cleared columns. -/
def columns : (J → L → 𝓞 K) →+ (L → 𝓞 K) where
  toFun x := ∑ j, Track.act ((d : K) • A j σ) (x j)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

open scoped Classical in
/-- Vertical residual after clearing. -/
def form : Letter K L J →+ (L → 𝓞 K) where
  toFun xy := d • xy.2 - columns A d σ xy.1
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]; abel

variable {A d}

open scoped Classical in
theorem form_value (ok : Coherent A d) (p : Letter K L J) (i : L) :
    (form A d σ p i : K) =
      d * ((p.2 i : K) - ∑ j, (A j σ).mulVec (fun a => p.1 j a) i) := by
  rw [mul_sub,Finset.mul_sum]
  have h (j) := congrFun (Track.coe_act (ok.2 j σ) (p.1 j)) i
  simp [Matrix.smul_mulVec] at h
  simp [form,columns,h]
  rfl

end Usher
end OAI.NumberTheory.EllipticRank.Casting
