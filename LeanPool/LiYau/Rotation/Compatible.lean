/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Automorphism

/-! # Changing the bracket off the ideal and Cartan directions -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

variable {L R M : E →L[ℝ] E →L[ℝ] E}

/-- The auxiliary bracket agrees with the actual adjoint action on the part used by the words. -/
def Compatible (L M R : E →L[ℝ] E →L[ℝ] E) (U W : Submodule ℝ E) : Prop :=
  (∃ T, U ≤ T ∧ Modification M R T W) ∧
  (∀ v ∈ U, M v = L v) ∧ ∀ v ∈ W, ∀ w ∈ W, M v w = L v w

namespace Compatible
variable (h : Compatible L M R U W)
section
omit [FiniteDimensional ℝ E]

theorem plain (m : Modification L R U W) : Compatible L L R U W :=
  ⟨⟨U,le_rfl,m⟩,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

include h
theorem bounded : ∃ B : ℝ, 0 < B ∧ ∀ v, ‖exp (R v)‖ ≤ B := by
  obtain ⟨_,_,m⟩ := h.1
  exact m.bounded

theorem fixed (v : E) (w : E) (j : w ∈ U) : R v w = 0 := by
  obtain ⟨_,i,m⟩ := h.1
  exact m.fixed v w (i j)

theorem range (v w : E) : shadow M R v w ∈ W := by
  obtain ⟨_,_,m⟩ := h.1
  exact m.range v w

end
include h
theorem fix (a : E) {v : E} (j : v ∈ U) : exp (R a) v = v := by
  obtain ⟨_,i,m⟩ := h.1
  exact m.fix _ (i j)

theorem cartan_exp (a : E) {v : E} (i : v ∈ U) (t : ℝ) (w : E) :
    exp (t • L v) (exp (R a) w) = exp (R (a+t • v)) (exp (t • shadow M R v) w) := by
  obtain ⟨_,k,m⟩ := h.1
  rw [← h.2.1 v i,m.cartan_exp a (k i)]

theorem ideal_exp (a : E) {v w : E} (i : v ∈ W) (j : w ∈ W) (t : ℝ) :
    exp (t • L (exp (R a) v)) (exp (R a) w) = exp (R a) (exp (t • shadow M R v) w) := by
  obtain ⟨_,_,m⟩ := h.1
  apply exp_on (fun w _ => m.range v w : Preserves (shadow M R v) W) _ j
  intro u k
  rw [← h.2.2 _ (m.stable a _ i) _ (m.stable a _ k),
    (m.deriv a).automorphism,m.ideal v k,m.kills _ i,sub_zero]

end Compatible

end Rotation
end
end LiYau
