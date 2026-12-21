/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceMarginal

/-! # Brownian slice independence -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

private theorem prefix_row_mem (p : ℕ+) (ℓ : ℤ) (i : Fin (p.val - 1 + 1)) :
    ℓ - (i.val : ℤ) ∈ Finset.Icc (ℓ - (p.val : ℤ) + 1) ℓ := by
  -- The prefix index ranges from zero through p - 1.
  simp only [Finset.mem_Icc]
  have hp := p.pos
  have hi := i.isLt
  omega

private theorem suffix_row_mem (q : ℕ+) (j : ℤ) (i : Fin (q.val - 1 + 1)) :
    j + ((q.val - 1 - i.val : ℕ) : ℤ) ∈ Finset.Icc j (j + (q.val : ℤ) - 1) := by
  -- Reversing the suffix index keeps it between zero and q - 1.
  simp only [Finset.mem_Icc]
  have hq := q.pos
  have hi := i.isLt
  omega

private theorem rows_disjoint (p q : ℕ+) (ℓ j : ℤ)
    (hsep : j + (q.val : ℤ) ≤ ℓ - (p.val : ℤ) + 1) :
    Disjoint (Finset.Icc (ℓ - (p.val : ℤ) + 1) ℓ)
      (Finset.Icc j (j + (q.val : ℤ) - 1)) := by
  -- Separation puts the largest suffix row strictly below the smallest prefix row.
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_Icc] at hx hy
  omega

private theorem independent_restriction_maps {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Ω)
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, AEMeasurable (B i) μ)
    (hind : iIndepFun B μ) (S T : Finset ℤ) (hdis : Disjoint S T)
    (F : (S → C(ℝ, ℝ)) → X) (G : (T → C(ℝ, ℝ)) → Y)
    (hF : Measurable F) (hG : Measurable G) :
    AEMeasurable (fun ω => F (fun i => B i ω)) μ ∧
    AEMeasurable (fun ω => G (fun i => B i ω)) μ ∧
    IndepFun (fun ω => F (fun i => B i ω)) (fun ω => G (fun i => B i ω)) μ := by
  -- Finite restriction allows a single almost everywhere measurable vector.
  have hS : AEMeasurable (fun ω (i : S) => B i ω) μ :=
    AEMeasurable.of_eval fun i => hB i
  have hT : AEMeasurable (fun ω (i : T) => B i ω) μ :=
    AEMeasurable.of_eval fun i => hB i
  -- Disjoint restricted vectors remain independent under measurable readouts.
  exact ⟨hF.comp_aemeasurable hS, hG.comp_aemeasurable hT,
    (iIndepFun.indepFun_finset₀ S T hdis hind hB).comp hF hG⟩

private theorem slice_restrictions {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, AEMeasurable (B i) μ) (hind : iIndepFun B μ)
    (p q : ℕ+) (ℓ j : ℤ) (A C : ℝ)
    (hsep : j + (q.val : ℤ) ≤ ℓ - (p.val : ℤ) + 1) :
    AEMeasurable (fun ω t => prefixSliceValue B p ℓ A t ω) μ ∧
    AEMeasurable (fun ω t => suffixSliceValue B q j C t ω) μ ∧
    IndepFun (fun ω t => prefixSliceValue B p ℓ A t ω)
      (fun ω t => suffixSliceValue B q j C t ω) μ := by
  classical
  let S := Finset.Icc (ℓ - (p.val : ℤ) + 1) ℓ
  let T := Finset.Icc j (j + (q.val : ℤ) - 1)
  -- Prefix rows descend from ℓ; suffix rows descend from j + q - 1.
  let ip : Fin (p.val - 1 + 1) → S := fun i =>
    ⟨ℓ - (i.val : ℤ), prefix_row_mem p ℓ i⟩
  let iq : Fin (q.val - 1 + 1) → T := fun i =>
    ⟨j + ((q.val - 1 - i.val : ℕ) : ℤ), suffix_row_mem q j i⟩
  -- The two closed row intervals are separated even when their endpoints are adjacent.
  have hdis : Disjoint S T := rows_disjoint p q ℓ j hsep
  let F : (S → C(ℝ, ℝ)) → (ℝ≥0 → ℝ) := fun b t =>
    lastPassage (fun i => b (ip i))
      ⟨(A, A + t), le_add_of_nonneg_right t.coe_nonneg⟩
  let G : (T → C(ℝ, ℝ)) → (ℝ≥0 → ℝ) := fun b t =>
    lastPassage (fun i => b (iq i))
      ⟨(C - t, C), sub_le_self C t.coe_nonneg⟩
  -- Each duration coordinate is a measurable last-passage readout of a finite row vector.
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro t
    exact (measurable_lastPassage_profiles _).comp
      (Measurable.of_eval fun i => measurable_pi_apply (ip i))
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro t
    exact (measurable_lastPassage_profiles _).comp
      (Measurable.of_eval fun i => measurable_pi_apply (iq i))
  -- Finite restrictions are almost everywhere measurable, and disjoint restrictions are
  -- independent.
  exact independent_restriction_maps μ B hB hind S T hdis F G hF hG

/-- Disjoint physical row blocks give almost everywhere measurable independent duration
curves, by `iIndepFun.indepFun_finset₀` and `measurable_lastPassage_profiles`;
see `runs/DL-PUBLIC-SLICE-447/spec.md`, Brownian process identifications. -/
theorem slice_independence_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, AEMeasurable (B i) μ) (hind : iIndepFun B μ)
    (p q : ℕ+) (ℓ j : ℤ) (A C : ℝ)
    (hsep : j + (q.val : ℤ) ≤ ℓ - (p.val : ℤ) + 1) :
    AEMeasurable (fun ω t => prefixSliceValue B p ℓ A t ω) μ ∧
    AEMeasurable (fun ω t => suffixSliceValue B q j C t ω) μ ∧
    IndepFun (fun ω t => prefixSliceValue B p ℓ A t ω)
      (fun ω t => suffixSliceValue B q j C t ω) μ :=
  slice_restrictions μ B hB hind p q ℓ j A C hsep

/-- Measurable rows yield measurable independent physical duration curves, using
`measurable_lastPassage_profiles` and `slice_independence_ae`; see
`runs/DL-PUBLIC-SLICE-447/spec.md`, Brownian process identifications. -/
theorem slice_independence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, Measurable (B i)) (hind : iIndepFun B μ)
    (p q : ℕ+) (ℓ j : ℤ) (A C : ℝ)
    (hsep : j + (q.val : ℤ) ≤ ℓ - (p.val : ℤ) + 1) :
    Measurable (fun ω t => prefixSliceValue B p ℓ A t ω) ∧
    Measurable (fun ω t => suffixSliceValue B q j C t ω) ∧
    IndepFun (fun ω t => prefixSliceValue B p ℓ A t ω)
      (fun ω t => suffixSliceValue B q j C t ω) μ := by
  -- Coordinatewise measurability gives measurability into the full product space.
  have hp : Measurable (fun ω t => prefixSliceValue B p ℓ A t ω) := by
    apply Measurable.of_eval
    intro t
    exact (measurable_lastPassage_profiles _).comp
      (Measurable.of_eval fun i => hB _)
  have hq : Measurable (fun ω t => suffixSliceValue B q j C t ω) := by
    apply Measurable.of_eval
    intro t
    exact (measurable_lastPassage_profiles _).comp
      (Measurable.of_eval fun i => hB _)
  exact ⟨hp, hq, (slice_independence_ae μ B (fun i => (hB i).aemeasurable)
    hind p q ℓ j A C hsep).2.2⟩

/-- Two-sided Brownian rows yield almost everywhere measurable independent physical
curves, by `IsTwoSidedBrownianReal.aemeasurable_and_zero_provider` and
`slice_independence_ae`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_independence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (p q : ℕ+) (ℓ j : ℤ) (A C : ℝ)
    (hsep : j + (q.val : ℤ) ≤ ℓ - (p.val : ℤ) + 1) :
    AEMeasurable (fun ω t => prefixSliceValue B p ℓ A t ω) μ ∧
    AEMeasurable (fun ω t => suffixSliceValue B q j C t ω) μ ∧
    IndepFun (fun ω t => prefixSliceValue B p ℓ A t ω)
      (fun ω t => suffixSliceValue B q j C t ω) μ := by
  -- Brownian path laws supply the almost everywhere measurable row maps.
  exact slice_independence_ae μ B (fun i => (hB i).aemeasurable_and_zero_provider.1)
    hind p q ℓ j A C hsep

/-- The joint law of the two disjoint physical curves factors into their marginal laws,
by `slice_independence_ae` and `IndepFun.map_prod_eq_prod_map_map`; see
`runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem slice_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, AEMeasurable (B i) μ) (hind : iIndepFun B μ)
    (p q : ℕ+) (ℓ j : ℤ) (A C : ℝ)
    (hsep : j + (q.val : ℤ) ≤ ℓ - (p.val : ℤ) + 1) :
    Measure.map (fun ω => ((fun t => prefixSliceValue B p ℓ A t ω),
      (fun t => suffixSliceValue B q j C t ω))) μ =
      (Measure.map (fun ω t => prefixSliceValue B p ℓ A t ω) μ).prod
        (Measure.map (fun ω t => suffixSliceValue B q j C t ω) μ) := by
  -- Independence and almost everywhere measurability identify the pair law with the product.
  obtain ⟨hp, hq, hi⟩ := slice_independence_ae μ B hB hind p q ℓ j A C hsep
  exact hi.map_prod_eq_prod_map_map hp hq

end PathLaws.DL
end
