/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridCompactCover
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridFieldLaw

/-! # Brownian temporal grid sequence -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The uniform guards of `brownian_floor_compact_mesh_guards` hold from one
starting index onward, with one extra unit of spatial room. -/
theorem brownian_floor_sequence_guards (a b c d R : ℝ)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ R + 1 ≤ B ∧ ∃ n₀ : ℕ, ∀ k : ℕ,
      let n : ℝ := (n₀ + k : ℕ)
      1 ≤ n ∧
      (∀ i : Fin ((⌊n * b⌋ - ⌊n * a⌋).toNat + 2),
        -B ≤ (⌊n * a⌋ : ℝ) / n + (i.val : ℝ) / n ∧
        (⌊n * a⌋ : ℝ) / n + (i.val : ℝ) / n ≤ B) ∧
      (∀ j : Fin ((⌊n * d⌋ - ⌊n * c⌋).toNat + 2),
        -B ≤ (⌊n * c⌋ : ℝ) / n + (j.val : ℝ) / n ∧
        (⌊n * c⌋ : ℝ) / n + (j.val : ℝ) / n ≤ B) ∧
      (∀ i : Fin ((⌊n * b⌋ - ⌊n * a⌋).toNat + 2),
        ∀ j : Fin ((⌊n * d⌋ - ⌊n * c⌋).toNat + 2),
          1 / B ≤ ((⌊n * c⌋ : ℝ) / n + (j.val : ℝ) / n) -
            ((⌊n * a⌋ : ℝ) / n + (i.val : ℝ) / n) ∧
          ((⌊n * c⌋ : ℝ) / n + (j.val : ℝ) / n) -
            ((⌊n * a⌋ : ℝ) / n + (i.val : ℝ) / n) ≤ 2 * B) ∧
      2 * n ^ (-(1 : ℝ) / 3) * (2 * B + 1) ≤ 1 / (2 * B) := by
  -- Choose the common radius and extract the eventual threshold.
  obtain ⟨B, hB, hRB, hguard⟩ :=
    brownian_floor_compact_mesh_guards a b c d (R + 1) hab hbc hcd (by linarith)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hguard
  refine ⟨B, hB, hRB, n₀, ?_⟩
  -- Every index of the sequence lies past that threshold.
  intro k
  exact hn₀ (n₀ + k) (Nat.le_add_right _ _)

/-- The fixed physical rectangle, in the coordinate order x, y, t, s of
the Brownian temporal grid field. -/
def brownianPhysicalRectangle (R a b c d : ℝ) : Set (Fin 4 → ℝ) :=
  Set.Icc ![-R, -R, a, c] ![R, R, b, d]

/-- The literal `brownianPhysicalRectangle` constructor is compact by
`isCompact_Icc`. -/
theorem isCompact_brownianPhysicalRectangle (R a b c d : ℝ) :
    IsCompact (brownianPhysicalRectangle R a b c d) := by
  -- This is an order interval in the finite product of real lines.
  exact isCompact_Icc

/-- The literal `brownianPhysicalRectangle` constructor is nonempty under its
endpoint assumptions. -/
theorem brownianPhysicalRectangle_nonempty (R a b c d : ℝ)
    (hR : 0 ≤ R) (hab : a ≤ b) (hcd : c ≤ d) :
    (brownianPhysicalRectangle R a b c d).Nonempty := by
  -- The point with zero spatial coordinates and the left time endpoints lies inside.
  refine ⟨![0, 0, a, c], ?_⟩
  change (∀ i : Fin 4, ![-R, -R, a, c] i ≤ ![0, 0, a, c] i) ∧
    (∀ i : Fin 4, ![0, 0, a, c] i ≤ ![R, R, b, d] i)
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith


section Sequence

variable (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b)
  (hbc : b < c) (hcd : c ≤ d)

/-- A common radius chosen from `brownian_floor_sequence_guards`. -/
noncomputable def brownianSequenceRadius : ℝ :=
  Classical.choose (brownian_floor_sequence_guards a b c d R hab hbc hcd hR)

/-- A deterministic first index chosen from `brownian_floor_sequence_guards`. -/
noncomputable def brownianSequenceStart : ℕ :=
  Classical.choose (Classical.choose_spec
    (brownian_floor_sequence_guards a b c d R hab hbc hcd hR)).2.2

/-- The common radius has the prescribed spatial room, by
`brownian_floor_sequence_guards`. -/
theorem brownianSequenceRadius_spec :
    0 < brownianSequenceRadius R a b c d hR hab hbc hcd ∧
      R + 1 ≤ brownianSequenceRadius R a b c d hR hab hbc hcd := by
  -- Retain the two radius bounds of the chosen witness.
  exact ⟨(Classical.choose_spec (brownian_floor_sequence_guards a b c d R hab hbc hcd hR)).1,
    (Classical.choose_spec (brownian_floor_sequence_guards a b c d R hab hbc hcd hR)).2.1⟩

local notation "B" => brownianSequenceRadius R a b c d hR hab hbc hcd
local notation "n₀" => brownianSequenceStart R a b c d hR hab hbc hcd

/-- The mesh size at sequence index `k`. -/
noncomputable def brownianSequenceIndex (k : ℕ) : ℝ := (n₀ + k : ℕ)

local notation "n[" k "]" => brownianSequenceIndex R a b c d hR hab hbc hcd k

/-- The first interval has the literal floor mesh of `brownian_floor_interval_mesh`. -/
noncomputable def brownianSequenceLeftCount (k : ℕ) : ℕ :=
  (⌊n[k] * b⌋ - ⌊n[k] * a⌋).toNat

/-- The second interval has the literal floor mesh of `brownian_floor_interval_mesh`. -/
noncomputable def brownianSequenceRightCount (k : ℕ) : ℕ :=
  (⌊n[k] * d⌋ - ⌊n[k] * c⌋).toNat

local notation "N[" k "]" => brownianSequenceLeftCount R a b c d hR hab hbc hcd k
local notation "M[" k "]" => brownianSequenceRightCount R a b c d hR hab hbc hcd k

/-- All floor-mesh guards hold for the selected index, by
`brownian_floor_sequence_guards`. -/
theorem brownianSequence_guards (k : ℕ) :
    1 ≤ n[k] ∧
    (∀ i : Fin (N[k] + 2),
      -B ≤ (⌊n[k] * a⌋ : ℝ) / n[k] + (i.val : ℝ) / n[k] ∧
      (⌊n[k] * a⌋ : ℝ) / n[k] + (i.val : ℝ) / n[k] ≤ B) ∧
    (∀ j : Fin (M[k] + 2),
      -B ≤ (⌊n[k] * c⌋ : ℝ) / n[k] + (j.val : ℝ) / n[k] ∧
      (⌊n[k] * c⌋ : ℝ) / n[k] + (j.val : ℝ) / n[k] ≤ B) ∧
    (∀ i : Fin (N[k] + 2), ∀ j : Fin (M[k] + 2),
      1 / B ≤ ((⌊n[k] * c⌋ : ℝ) / n[k] + (j.val : ℝ) / n[k]) -
        ((⌊n[k] * a⌋ : ℝ) / n[k] + (i.val : ℝ) / n[k]) ∧
      ((⌊n[k] * c⌋ : ℝ) / n[k] + (j.val : ℝ) / n[k]) -
        ((⌊n[k] * a⌋ : ℝ) / n[k] + (i.val : ℝ) / n[k]) ≤ 2 * B) ∧
    2 * n[k] ^ (-(1 : ℝ) / 3) * (2 * B + 1) ≤ 1 / (2 * B) := by
  -- The chosen threshold carries exactly the uniform guard statement.
  exact (Classical.choose_spec (Classical.choose_spec
    (brownian_floor_sequence_guards a b c d R hab hbc hcd hR)).2.2) k


/-- The physical rectangle embeds into the literal floor mesh, using the
containment in `brownian_floor_interval_mesh`. -/
noncomputable def brownianSequenceInclusion (k : ℕ) :
    C(brownianPhysicalRectangle R a b c d,
      (BrownianGridBox B × TemporalGridPhysicalInterval N[k]
        ((⌊n[k] * a⌋ : ℝ) / n[k]) (1 / n[k])) ×
        TemporalGridPhysicalInterval M[k] ((⌊n[k] * c⌋ : ℝ) / n[k]) (1 / n[k])) := by
  have hn : 0 < n[k] := by have := (brownianSequence_guards R a b c d hR hab hbc hcd k).1; linarith
  have hRB : R ≤ B := by have := (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).2; linarith
  have hp (p : brownianPhysicalRectangle R a b c d) :
      p.val 0 ∈ Set.Icc (-B) B ∧ p.val 1 ∈ Set.Icc (-B) B ∧
      p.val 2 ∈ Set.Icc a b ∧ p.val 3 ∈ Set.Icc c d := by
    have h := p.property
    change (∀ i : Fin 4, ![-R, -R, a, c] i ≤ p.val i) ∧
      (∀ i : Fin 4, p.val i ≤ ![R, R, b, d] i) at h
    have h0 : ![-R, -R, a, c] 0 ≤ p.val 0 ∧ p.val 0 ≤ ![R, R, b, d] 0 := ⟨h.1 0, h.2 0⟩
    have h1 : ![-R, -R, a, c] 1 ≤ p.val 1 ∧ p.val 1 ≤ ![R, R, b, d] 1 := ⟨h.1 1, h.2 1⟩
    have h2 : ![-R, -R, a, c] 2 ≤ p.val 2 ∧ p.val 2 ≤ ![R, R, b, d] 2 := ⟨h.1 2, h.2 2⟩
    have h3 : ![-R, -R, a, c] 3 ≤ p.val 3 ∧ p.val 3 ≤ ![R, R, b, d] 3 := ⟨h.1 3, h.2 3⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h0 h1 h2 h3
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
      ⟨by linarith [h1.1], by linarith [h1.2]⟩, h2, h3⟩
  -- Apply the two floor interval containments coordinatewise.
  refine ⟨fun p => (((⟨p.val 0, (hp p).1⟩, ⟨p.val 1, (hp p).2.1⟩),
    ⟨p.val 2, (brownian_floor_interval_mesh a b n[k] hab hn).1 (hp p).2.2.1⟩),
    ⟨p.val 3, (brownian_floor_interval_mesh c d n[k] hcd hn).1 (hp p).2.2.2⟩), ?_⟩
  exact (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _ |>.prodMk
    (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _) |>.prodMk
    (((continuous_apply 2).comp continuous_subtype_val).subtype_mk _)).prodMk
    (((continuous_apply 3).comp continuous_subtype_val).subtype_mk _)

/-- The sequence consists of the actual `brownianTemporalGridContinuousMap`
restricted to the fixed physical rectangle. -/
noncomputable def brownianSequenceField {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ) (ω : Ω) : C(brownianPhysicalRectangle R a b c d, ℝ) :=
  let hg := brownianSequence_guards R a b c d hR hab hbc hcd k
  let hn : 0 < n[k] := by linarith [hg.1]
  (brownianTemporalGridContinuousMap W B n[k]
    ((⌊n[k] * a⌋ : ℝ) / n[k]) ((⌊n[k] * c⌋ : ℝ) / n[k])
    (-⌊n[k] * a⌋) (-⌊n[k] * c⌋) N[k] M[k]
    (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 hg.1 hg.2.2.2.2
    (fun i j => (hg.2.2.2.1 i j).1) (fun i j => (hg.2.2.2.1 i j).2)
    (brownian_floor_interval_mesh a b n[k] hab hn).2.2
    (brownian_floor_interval_mesh c d n[k] hcd hn).2.2 ω).comp
      (brownianSequenceInclusion R a b c d hR hab hbc hcd k)

/-- Restricting the completed measurable field gives a measurable field, by
`measurable_brownianTemporalGridContinuousMap`. -/
theorem measurable_brownianSequenceField {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (k : ℕ) :
    @Measurable (NullMeasurableSpace Ω μ) _ _ _
      (brownianSequenceField R a b c d hR hab hbc hcd W k) := by
  -- Precomposition by the physical inclusion is continuous on function spaces.
  apply (ContinuousMap.continuous_precomp
    (brownianSequenceInclusion R a b c d hR hab hbc hcd k)).measurable.comp
  exact measurable_brownianTemporalGridContinuousMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ hW

/-- The restricted field is a.e. measurable for the original measure, by
`measurable_brownianSequenceField`. -/
theorem aemeasurable_brownianSequenceField {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (k : ℕ) :
    AEMeasurable (brownianSequenceField R a b c d hR hab hbc hcd W k) μ := by
  -- A map measurable on the completion is a.e. measurable on the original space.
  have : CompactSpace (brownianPhysicalRectangle R a b c d) :=
    isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle R a b c d)
  have h : NullMeasurable (brownianSequenceField R a b c d hR hab hbc hcd W k) μ :=
    measurable_brownianSequenceField R a b c d hR hab hbc hcd μ W hW k
  exact h.aemeasurable

/-- The restricted field law is the actual pushforward of the
Brownian sample, using `measurable_brownianSequenceField`. -/
noncomputable def brownianSequenceLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (k : ℕ) :
    ProbabilityMeasure C(brownianPhysicalRectangle R a b c d, ℝ) := by
  -- A.e. measurability transports the probability instance to the pushforward.
  let ν := μ.map (brownianSequenceField R a b c d hR hab hbc hcd W k)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_brownianSequenceField R a b c d hR hab hbc hcd μ W hW k)).2 inferInstance
  exact ⟨ν, hν⟩

/-- The law is the pushforward along `brownianSequenceField`, by definition. -/
theorem brownianSequenceLaw_toMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (k : ℕ) :
    (brownianSequenceLaw R a b c d hR hab hbc hcd μ W hW k).toMeasure =
      μ.map (brownianSequenceField R a b c d hR hab hbc hcd W k) := by
  -- The probability measure wraps the pushforward established above.
  rfl

/-- The selected real index is the natural number `n₀ + k`, by
`brownianSequenceIndex`. -/
theorem brownianSequenceIndex_eq (k : ℕ) :
    n[k] = ((n₀ + k : ℕ) : ℝ) := by
  -- Unfold the sequence index.
  rfl

/-- The selected floor mesh covers both time intervals and retains the
literal integer labels, by `brownian_floor_interval_mesh`. -/
theorem brownianSequence_mesh (k : ℕ) :
    Set.Icc a b ⊆ TemporalGridPhysicalInterval N[k]
      ((⌊n[k] * a⌋ : ℝ) / n[k]) (1 / n[k]) ∧
    Set.Icc c d ⊆ TemporalGridPhysicalInterval M[k]
      ((⌊n[k] * c⌋ : ℝ) / n[k]) (1 / n[k]) ∧
    (∀ i : Fin (N[k] + 2), (((-⌊n[k] * a⌋ - (i.val : ℤ)) : ℤ) : ℝ) =
      -n[k] * ((⌊n[k] * a⌋ : ℝ) / n[k] + (i.val : ℝ) / n[k])) ∧
    (∀ j : Fin (M[k] + 2), (((-⌊n[k] * c⌋ - (j.val : ℤ)) : ℤ) : ℝ) =
      -n[k] * ((⌊n[k] * c⌋ : ℝ) / n[k] + (j.val : ℝ) / n[k])) := by
  -- The floor interval theorem supplies both containment and label identities.
  have hn : 0 < n[k] := by have := (brownianSequence_guards R a b c d hR hab hbc hcd k).1; linarith
  exact ⟨(brownian_floor_interval_mesh a b n[k] hab hn).1,
    (brownian_floor_interval_mesh c d n[k] hcd hn).1,
    (brownian_floor_interval_mesh a b n[k] hab hn).2.2,
    (brownian_floor_interval_mesh c d n[k] hcd hn).2.2⟩

/-- The inclusion preserves the four physical coordinates, by
`brownianSequenceInclusion`. -/
theorem brownianSequenceInclusion_coordinates (k : ℕ)
    (p : brownianPhysicalRectangle R a b c d) :
    ((brownianSequenceInclusion R a b c d hR hab hbc hcd k p).1.1.1 : ℝ) = p.val 0 ∧
    ((brownianSequenceInclusion R a b c d hR hab hbc hcd k p).1.1.2 : ℝ) = p.val 1 ∧
    ((brownianSequenceInclusion R a b c d hR hab hbc hcd k p).1.2 : ℝ) = p.val 2 ∧
    ((brownianSequenceInclusion R a b c d hR hab hbc hcd k p).2 : ℝ) = p.val 3 := by
  -- The inclusion uses the original coordinates without modification.
  exact ⟨rfl, rfl, rfl, rfl⟩

end Sequence
end PathLaws.DL
