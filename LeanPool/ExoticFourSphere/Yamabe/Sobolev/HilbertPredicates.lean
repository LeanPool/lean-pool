/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.HilbertSections

/-! Totalization trick: the fallback predicate agrees with a given one if the latter
defines a Hilbert space, and is the zero space otherwise. -/

namespace ExoticFourSphere

public noncomputable section
namespace Yamabe.Sobolev

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- The fallback rk given by `if HasHilbertTopology p then p else (· = 0)`. -/
def fallbackRK (p : (X → E) → Prop) : (X → E) → Prop :=
  if HasHilbertTopology p then p else (· = 0)

lemma fallbackRK_iff {p : (X → E) → Prop} (h : HasHilbertTopology p) {f : X → E} :
    fallbackRK p f ↔ p f := by
  unfold fallbackRK
  rw [ite_eq_left h]

instance (p : (X → E) → Prop) : HasHilbertTopology (fallbackRK p) := by
  unfold fallbackRK
  split
  · assumption
  · refine .of_range ℝ (fun _ => 0) ?_
    exact fun f => ⟨by rintro rfl; exact ⟨0, fun _ => rfl⟩, fun ⟨_, h⟩ => funext fun x =>
      (h x).symm⟩

end Yamabe.Sobolev

end

end ExoticFourSphere
