/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.Orientation
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Orientation.Basic
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.Regularity

/-! The orientation is good. -/

namespace ExoticFourSphere

public section
noncomputable section


namespace Yamabe.Manifolds

open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d p : ℕ}
variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G (Rn d)]

namespace Solder

variable [FiniteDimensional ℝ E] [RegularModel X 1] [OrthogonalAction.Oriented G (Rn d)]
  {θ : Solder X (Rn d)} {P : Bundle X G}
  {n : ℕ∞} {s : Set X} {x : X}

lemma RegularWithin.orient_one (hθ : θ.RegularWithin 1 n s x) : θ.orient.RegularWithin s x :=
  Orientation.regularWithin_ofCLM _ (hθ.of_le zero_le).1 hθ.isInvertible.bijective

lemma RegularWithin.orient (hθ : P.SmoothSolderWithin n θ s x) : θ.orient.RegularWithin s x := by
  have h := hθ.rotate_frame_inv.orient_one
  rw [orient_rotate] at h
  exact h

lemma RegularOn.orient_one (hθ : θ.RegularOn 1 n s) : θ.orient.RegularOn s :=
  fun _ hx => (hθ _ hx).orient_one

lemma RegularOn.orient (hθ : P.SmoothSolderOn n θ s) : θ.orient.RegularOn s :=
  fun _ hx => (hθ _ hx).orient

lemma Regular.orient_one (hθ : θ.Regular 1 n) : θ.orient.Regular :=
  fun _ _ => (hθ _).orient_one

lemma Regular.orient (hθ : P.SmoothSolder n θ) : θ.orient.Regular :=
  fun _ _ => (hθ _).orient

end Solder
end Yamabe.Manifolds

end

end

end ExoticFourSphere
