/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniformCone
public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactProducts
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Countable metacompactness of the uniform cone

Positive-height closed slabs are products with compact intervals. Together
with the apex, countably many such slabs cover the cone, so the countable
closed-cover theorem transfers countable metacompactness from the base.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology
namespace TopologyByExample.UniformCone

variable {X : Type*} [TopologicalSpace X]

/-- Embed a closed positive-height cylinder in the cone. -/
def slabMap (δ : ℝ) (hδ : 0 < δ) (p : X × Icc δ 1) : UniformCone X :=
  of (p.1, ⟨p.2.val, hδ.trans_le p.2.property.1, p.2.property.2⟩)

/-- A slab has the product topology. -/
theorem isEmbedding_slabMap (δ : ℝ) (hδ : 0 < δ) :
    IsEmbedding (slabMap (X := X) δ hδ) := by
  have hsub : Icc δ 1 ⊆ Ioc (0 : ℝ) 1 := fun _ ht ↦ ⟨hδ.trans_le ht.1, ht.2⟩
  exact isOpenEmbedding_of.isEmbedding.comp
    ((IsEmbedding.id).prodMap (IsEmbedding.inclusion hsub))

omit [TopologicalSpace X] in
/-- The slab's image is the closed superlevel set of height. -/
theorem range_slabMap (δ : ℝ) (hδ : 0 < δ) :
    range (slabMap (X := X) δ hδ) = {z | δ ≤ height z} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact p.2.property.1
  · intro hz
    cases z with
    | none => exact False.elim (hδ.not_ge hz)
    | some p =>
      refine ⟨(p.1, ⟨p.2.val, hz, p.2.property.2⟩), ?_⟩
      rfl

/-- Every positive-height closed slab is closed. -/
theorem isClosed_range_slabMap (δ : ℝ) (hδ : 0 < δ) :
    IsClosed (range (slabMap (X := X) δ hδ)) := by
  rw [range_slabMap]
  exact isClosed_le continuous_const continuous_height

/-- The apex is closed regardless of the base's separation axioms. -/
theorem isClosed_singleton_apex : IsClosed ({apex} : Set (UniformCone X)) := by
  have he : ({apex} : Set (UniformCone X)) = height ⁻¹' {0} := by
    ext z
    cases z with
    | none =>
      change (none : UniformCone X) = apex ↔ (0 : ℝ) = 0
      simp [apex]
    | some p =>
      change (some p : UniformCone X) = apex ↔ p.2.val = 0
      simp [apex, ne_of_gt p.2.property.1]
  rw [he]
  exact isClosed_singleton.preimage continuous_height

/-- A countably metacompact base gives a countably metacompact uniform cone. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace X] :
    CountablyMetacompactSpace (UniformCone X) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n) : 0 < δ n := by dsimp [δ]; positivity
  let C : ℕ → Set (UniformCone X)
    | 0 => {apex}
    | n + 1 => range (slabMap (X := X) (δ n) (hδ n))
  apply countablyMetacompactSpace_of_countable_closed_cover C
  · intro n
    cases n with
    | zero => exact isClosed_singleton_apex
    | succ n => exact isClosed_range_slabMap (δ n) (hδ n)
  · apply eq_univ_of_forall
    intro z
    cases z with
    | none => exact mem_iUnion.mpr ⟨0, rfl⟩
    | some p =>
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt p.2.property.1
      apply mem_iUnion.mpr
      refine ⟨n + 1, ?_⟩
      change of p ∈ range (slabMap (X := X) (δ n) (hδ n))
      rw [range_slabMap]
      exact hn.le
  · intro n
    cases n with
    | zero =>
      change CountablyMetacompactSpace ({apex} : Set (UniformCone X))
      infer_instance
    | succ n =>
      let : CountablyMetacompactSpace (X × Icc (δ n) 1) :=
        countablyMetacompactSpace_prod_compact
      exact (TopologyByExample.Homeomorph.countablyMetacompactSpace_iff
        (isEmbedding_slabMap (X := X) (δ n) (hδ n)).toHomeomorph).mp
        inferInstance

end TopologyByExample.UniformCone
