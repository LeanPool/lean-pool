/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The reciprocal-coordinate model of complete Erdős space

We take the closed subspace of real ℓ² whose coordinates are zero or reciprocals of
positive integers. `ErdosClosure` identifies it with the closure of the strictly
positive reciprocal-coordinate subspace.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

namespace CompleteErdos

/-- The allowed coordinates, including their limit zero. -/
def coordinates : Set ℝ := insert 0 (range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))

/-- The coordinate alphabet is compact. -/
theorem isCompact_coordinates : IsCompact coordinates :=
  tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range

/-- The coordinate alphabet is countable. -/
theorem countable_coordinates : coordinates.Countable :=
  (countable_range _).insert _

/-- The ambient real Hilbert sequence space. -/
abbrev Ambient : Type := lp (fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞)

/-- The reciprocal-coordinate subset of the Hilbert sequence space. -/
def carrier : Set Ambient := {x | ∀ n, x n ∈ coordinates}

/-- Coordinate restrictions define a closed subset in the norm topology. -/
theorem isClosed_carrier : IsClosed carrier := by
  have hcoordinates : carrier = ⋂ n : ℕ, (fun x : Ambient ↦ x n) ⁻¹' coordinates := by
    ext x
    simp only [carrier, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hcoordinates]
  exact isClosed_iInter fun n ↦ isCompact_coordinates.isClosed.preimage
    ((continuous_apply n).comp
      (lp.uniformContinuous_coe (E := fun _ : ℕ ↦ ℝ) (p := 2)).continuous)

end CompleteErdos

/-- The reciprocal-coordinate model of complete Erdős space. -/
def CompleteErdos := CompleteErdos.carrier

namespace CompleteErdos

noncomputable instance : MetricSpace CompleteErdos :=
  inferInstanceAs (MetricSpace carrier)

instance : CompleteSpace CompleteErdos :=
  isClosed_carrier.completeSpace_coe

/-- Zero belongs to the reciprocal-coordinate model. -/
def origin : CompleteErdos := ⟨0, fun _ ↦ Or.inl rfl⟩

instance : Nonempty CompleteErdos := ⟨origin⟩

/-- Evaluation on complete Erdős space is continuous for every coordinate. -/
theorem continuous_coordinate (n : ℕ) :
    Continuous (fun x : CompleteErdos ↦ (x.val : Ambient) n) :=
  ((continuous_apply n).comp
      (lp.uniformContinuous_coe (E := fun _ : ℕ ↦ ℝ) (p := 2)).continuous).comp
    continuous_subtypeVal

/-- Distinct points can be separated by their coordinates. -/
instance : TotallyDisconnectedSpace CompleteErdos := by
  rw [totallyDisconnectedSpace_iff]
  intro s _ hs x hx y hy
  apply Subtype.ext
  apply lp.ext
  funext n
  exact countable_coordinates.isTotallyDisconnected _
    (by rintro _ ⟨z, _, rfl⟩; exact z.property n)
    (hs.image _ (continuous_coordinate n).continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- Points supported in the first `n` coordinates. -/
def finiteStage (n : ℕ) : Set CompleteErdos := {x | ∀ i, n ≤ i → x.val i = 0}

/-- Each finite-coordinate stage is countable. -/
theorem countable_finiteStage (n : ℕ) : (finiteStage n).Countable := by
  have : Countable coordinates := countable_coordinates.to_subtype
  let f : finiteStage n → (Fin n → coordinates) :=
    fun x i ↦ ⟨x.val.val i, x.val.property i⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply lp.ext
    funext i
    by_cases hi : i < n
    · exact congrArg Subtype.val (congrFun h ⟨i, hi⟩)
    · exact (x.property i (Nat.le_of_not_gt hi)).trans
        (y.property i (Nat.le_of_not_gt hi)).symm
  have : Countable (finiteStage n) := hf.countable
  exact to_countable _

/-- The truncation of a point to its first `n` coordinates. -/
def truncate (x : CompleteErdos) (n : ℕ) : CompleteErdos :=
  ⟨∑ i ∈ Finset.range n, lp.single 2 i (x.val i), by
    intro j
    simp only [FunLike.coe_sum, lp.coeFn_single, Finset.sum_apply,
      Finset.sum_pi_single, Finset.mem_range]
    split_ifs
    · exact x.property j
    · exact Or.inl rfl⟩

/-- Truncations have the prescribed finite support. -/
theorem truncate_mem_finiteStage (x : CompleteErdos) (n : ℕ) :
    truncate x n ∈ finiteStage n := by
  intro i hi
  change (∑ j ∈ Finset.range n, lp.single 2 j (x.val j) : Ambient) i = 0
  simp only [FunLike.coe_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single,
    Finset.mem_range, Nat.not_lt.mpr hi, ite_false]

/-- Finite truncations converge in the norm topology. -/
theorem tendsto_truncate (x : CompleteErdos) :
    Tendsto (truncate x) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  exact (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x.val).tendsto_sum_nat

/-- The union of the finite-coordinate stages is dense. -/
theorem dense_finiteStages : Dense (⋃ n, finiteStage n) := by
  intro x
  exact mem_closure_of_tendsto (tendsto_truncate x) (.of_forall fun n ↦
    mem_iUnion.mpr ⟨n, truncate_mem_finiteStage x n⟩)

instance : SeparableSpace CompleteErdos :=
  ⟨⟨_, countable_iUnion countable_finiteStage, dense_finiteStages⟩⟩

end CompleteErdos

end TopologyByExample
