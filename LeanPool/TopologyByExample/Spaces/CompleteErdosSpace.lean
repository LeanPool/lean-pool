/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ErdosProperties

/-!
# A complete Erdős-type space

The allowed coordinates are zero and the nonnegative powers of one half.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace
open scoped lp
namespace TopologyByExample

/-- The convergent sequence of positive dyadic values, together with its limit. -/
def dyadicValues : Set ℝ := insert 0 (range fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)

/-- The permitted coordinate values form a closed subset of the real line. -/
theorem isClosed_dyadicValues : IsClosed dyadicValues :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).isCompact_insert_range.isClosed

/-- Square-summable sequences with zero or positive dyadic coordinates. -/
def CompleteErdosSpace := {x : ℓ²(ℕ, ℝ) // ∀ n, x n ∈ dyadicValues}

namespace CompleteErdosSpace
instance : MetricSpace CompleteErdosSpace := inferInstanceAs (MetricSpace (Subtype _))

/-- The defining coordinate conditions are closed in Hilbert space. -/
theorem isClosed_carrier : IsClosed {x : ℓ²(ℕ, ℝ) | ∀ n, x n ∈ dyadicValues} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun n ↦ isClosed_dyadicValues.preimage
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous

instance : CompleteSpace CompleteErdosSpace := by
  have : IsClosed {x : ℓ²(ℕ, ℝ) | ∀ n, x n ∈ dyadicValues} := isClosed_carrier
  exact this.isComplete.completeSpace_coe

instance : Zero CompleteErdosSpace := ⟨⟨0, fun _ ↦ by simp [dyadicValues]⟩⟩

/-- Inclusion into the rational-coordinate Erdős space. -/
def inclusion (x : CompleteErdosSpace) : ErdosSpace := ⟨x.val, fun n ↦ by
  rcases x.property n with h | ⟨m, hm⟩
  · exact ⟨0, by simpa using h⟩
  · exact ⟨(1 / 2 : ℚ) ^ m, by simpa using hm.symm⟩⟩

/-- Inclusion preserves the Hilbert metric. -/
theorem isometry_inclusion : Isometry inclusion := fun _ _ ↦ rfl

instance : SecondCountableTopology CompleteErdosSpace :=
  isometry_inclusion.isEmbedding.isInducing.secondCountableTopology

@[simp] theorem inclusion_zero : inclusion 0 = 0 := rfl

instance : TotallySeparatedSpace CompleteErdosSpace := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y hxy
  obtain ⟨U, hU, hx, hy⟩ := exists_isClopen_of_totally_separated
    (isometry_inclusion.injective.ne hxy)
  exact ⟨inclusion ⁻¹' U, hU.preimage isometry_inclusion.continuous, hx, hy⟩

/-- Append a dyadic value in a coordinate that is currently zero. -/
def append (x : CompleteErdosSpace) (n m : ℕ) (hx : x.val n = 0) : CompleteErdosSpace :=
  ⟨x.val + lp.single 2 n ((1 / 2 : ℝ) ^ m), fun k ↦ by
    by_cases hk : k = n
    · subst k
      simp only [FunLike.coe_add, Pi.add_apply, lp.single_apply, Pi.single_eq_same, hx, zero_add]
      exact Or.inr ⟨m, rfl⟩
    · simpa [lp.single_apply, hk] using x.property k⟩

@[simp] theorem inclusion_append (x : CompleteErdosSpace) (n m : ℕ) (hx : x.val n = 0) :
    inclusion (append x n m hx) = inclusion x + ErdosSpace.single n ((1 / 2 : ℚ) ^ m) := by
  apply Subtype.ext
  simp [inclusion, append, ErdosSpace.single]

/-- Dyadic appends tend to the original point. -/
theorem tendsto_append (x : CompleteErdosSpace) (n : ℕ) (hx : x.val n = 0) :
    Tendsto (fun m ↦ append x n m hx) atTop (𝓝 x) := by
  apply isometry_inclusion.isEmbedding.tendsto_nhds_iff.mpr
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℚ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [Function.comp_def, inclusion_append, ErdosSpace.single_zero, add_zero] using
    (ErdosSpace.continuous_line (inclusion x) n).continuousAt.tendsto.comp hpow

/-- An open neighbourhood contains a dyadic append in any currently zero coordinate. -/
theorem exists_dyadic_append {U : Set CompleteErdosSpace} (hU : IsOpen U)
    {x : CompleteErdosSpace} (hxU : x ∈ U) (n : ℕ) (hx : x.val n = 0) :
    ∃ m : ℕ, append x n m hx ∈ U :=
  ((tendsto_append x n hx).eventually (hU.mem_nhds hxU)).exists

/-- Binary sequences give points with geometrically decreasing coordinates. -/
def binaryPoint (b : ℕ → Bool) : CompleteErdosSpace :=
  ⟨ErdosSpace.inclusion (ErdosSpace.binaryPoint b), fun n ↦ by
    rw [ErdosSpace.binaryPoint_apply]
    cases h : b n
    · exact Or.inl rfl
    · exact Or.inr ⟨n, rfl⟩⟩

@[simp] theorem inclusion_binaryPoint (b : ℕ → Bool) :
    inclusion (binaryPoint b) = ErdosSpace.binaryPoint b := rfl

/-- Distinct binary sequences determine distinct points. -/
theorem binaryPoint_injective : Function.Injective binaryPoint := by
  intro b c h
  apply ErdosSpace.binaryPoint_injective
  simpa only [inclusion_binaryPoint] using congrArg inclusion h

/-- The complete Erdős-type space has cardinality continuum. -/
theorem cardinalityContinuum : CardinalityContinuum CompleteErdosSpace := by
  apply le_antisymm cardinal_mk_le_continuum_of_secondCountable_t0
  have h := Cardinal.mk_le_of_injective binaryPoint_injective
  simpa only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
    Cardinal.lift_ofNat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0] using h

end CompleteErdosSpace
end TopologyByExample
