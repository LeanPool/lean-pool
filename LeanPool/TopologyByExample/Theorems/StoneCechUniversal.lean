/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.StoneCechConstruction

/-!
# Uniqueness of the Stone–Čech compactification

A compact Hausdorff space with a dense continuous map from `X` is its
Stone–Čech compactification as soon as the Stone–Čech unit extends back to it.
The usual universal extension property supplies this particular extension.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology
namespace TopologyByExample.StoneCechConstruction

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
  [CompactSpace K] [T2Space K]

/-- The continuous extensions in both directions are inverse if they agree on the dense image. -/
theorem extension_inverse {i : X → K} (hi : Continuous i) (hd : DenseRange i)
    {r : K → StoneCech X} (hr : Continuous r) (hri : r ∘ i = stoneCechUnit) :
    Function.LeftInverse r (stoneCechExtend hi) ∧
      Function.RightInverse r (stoneCechExtend hi) := by
  have hleft : r ∘ stoneCechExtend hi = id := by
    apply stoneCech_hom_ext (hr.comp (continuous_stoneCechExtend hi)) continuous_id
    ext x
    simpa only [Function.comp_apply, stoneCechExtend_stoneCechUnit, id_eq] using congrFun hri x
  have hright : stoneCechExtend hi ∘ r = id := by
    apply hd.equalizer ((continuous_stoneCechExtend hi).comp hr) continuous_id
    ext x
    simp only [Function.comp_apply, id_eq]
    rw [show r (i x) = stoneCechUnit x from congrFun hri x,
      stoneCechExtend_stoneCechUnit]
  exact ⟨congrFun hleft, congrFun hright⟩

/-- A compact Hausdorff extension with the universal property is uniquely homeomorphic to βX. -/
def homeomorphOfExtension {i : X → K} (hi : Continuous i) (hd : DenseRange i)
    {r : K → StoneCech X} (hr : Continuous r) (hri : r ∘ i = stoneCechUnit) :
    StoneCech X ≃ₜ K where
  toFun := stoneCechExtend hi
  invFun := r
  left_inv := (extension_inverse hi hd hr hri).1
  right_inv := (extension_inverse hi hd hr hri).2
  continuous_toFun := continuous_stoneCechExtend hi
  continuous_invFun := hr

/-- The comparison homeomorphism preserves the specified inclusion of the original space. -/
@[simp] theorem homeomorphOfExtension_unit {i : X → K} (hi : Continuous i) (hd : DenseRange i)
    {r : K → StoneCech X} (hr : Continuous r) (hri : r ∘ i = stoneCechUnit) (x : X) :
    homeomorphOfExtension hi hd hr hri (stoneCechUnit x) = i x :=
  stoneCechExtend_stoneCechUnit hi x

/-- At most one continuous comparison from βX to a compact Hausdorff extension preserves X. -/
theorem comparison_unique {i : X → K} (hi : Continuous i) {g : StoneCech X → K}
    (hg : Continuous g) (he : g ∘ stoneCechUnit = i) : g = stoneCechExtend hi :=
  stoneCech_hom_ext hg (continuous_stoneCechExtend hi)
    (he.trans (stoneCechExtend_extends hi).symm)

/-- The homeomorphism between compactifications preserving the original space is unique. -/
theorem existsUnique_homeomorph {i : X → K} (hi : Continuous i) (hd : DenseRange i)
    (he : ∃ r : K → StoneCech X, Continuous r ∧ r ∘ i = stoneCechUnit) :
    ∃! h : StoneCech X ≃ₜ K, h ∘ stoneCechUnit = i := by
  obtain ⟨r, hr, hri⟩ := he
  refine ⟨homeomorphOfExtension hi hd hr hri, stoneCechExtend_extends hi, ?_⟩
  intro h hh
  apply Homeomorph.ext
  intro p
  exact congrFun (comparison_unique hi h.continuous hh) p

end TopologyByExample.StoneCechConstruction
