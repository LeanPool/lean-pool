/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CountableBoxJointTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior
public import Mathlib.Topology.Order

/-! # Airy sheet joint weak limit -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace PathLaws.DL

open PathLaws.BrownianBridgeGibbs

/-- Indices of the physical ranked jump readouts in DOV before L:sheet-lem. -/
abbrev SheetJumpIndex := ℕ × ({x : ℚ // 0 < x} × ℚ)

/-- Indices of the meeting indicators in DOV before L:sheet-lem, restricted to
positive `m` and the domain where the left starting point is positive. -/
abbrev SheetMeetingIndex := {p : ℚ × ℚ × ℚ × ℕ //
  0 < p.1 ∧ p.2.1 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
    (p.2.2.2 : ℚ)⁻¹ < p.1}

/-- The joint observable space in the product-law step before DOV L:sheet-lem. -/
abbrev SheetJointSpace := C(ℝ × ℝ, ℝ) × LineEnsemble ×
  (SheetJumpIndex → ℝ) × (SheetMeetingIndex → Bool)


local instance : BorelSpace (LineEnsemble × (SheetJumpIndex → ℝ) ×
    (SheetMeetingIndex → Bool)) := inferInstance

instance : BorelSpace SheetJointSpace := inferInstance

local instance : PolishSpace (SheetMeetingIndex → Bool) := by
  let : TopologicalSpace.SeparableSpace (SheetMeetingIndex → Bool) := inferInstance
  let : TopologicalSpace.IsCompletelyMetrizableSpace (SheetMeetingIndex → Bool) := inferInstance
  infer_instance

local instance : PolishSpace (LineEnsemble × (SheetJumpIndex → ℝ) ×
    (SheetMeetingIndex → Bool)) := by
  let : TopologicalSpace.SeparableSpace (LineEnsemble × (SheetJumpIndex → ℝ) × (SheetMeetingIndex
    → Bool)) := inferInstance
  let : TopologicalSpace.IsCompletelyMetrizableSpace (LineEnsemble × (SheetJumpIndex → ℝ) ×
    (SheetMeetingIndex → Bool)) := inferInstance
  infer_instance

local instance : PolishSpace SheetJointSpace := by
  let : TopologicalSpace.IsCompletelyMetrizableSpace C(ℝ × ℝ, ℝ) := inferInstance
  let : TopologicalSpace.IsCompletelyMetrizableSpace (LineEnsemble × (SheetJumpIndex → ℝ) ×
    (SheetMeetingIndex → Bool)) := inferInstance
  let : TopologicalSpace.SeparableSpace SheetJointSpace := inferInstance
  let : TopologicalSpace.IsCompletelyMetrizableSpace SheetJointSpace := inferInstance
  infer_instance

private theorem tight_pair {A B : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [TopologicalSpace B] [MeasurableSpace B]
    (P : ℕ → ProbabilityMeasure (A × B))
    (hA : IsTightMeasureSet (range (fun n => ((P n).map Prod.fst).toMeasure)))
    (hB : IsTightMeasureSet (range (fun n => ((P n).map Prod.snd).toMeasure))) :
    IsTightMeasureSet (range (fun n => (P n).toMeasure)) := by
  -- Combine the two marginal tightness bounds on the same measures.
  apply IsTightMeasureSet.prodMk
  · simpa only [← Set.range_comp, Function.comp_def, Measure.fst,
      ProbabilityMeasure.toMeasure_map] using hA
  · simpa only [← Set.range_comp, Function.comp_def, Measure.snd,
      ProbabilityMeasure.toMeasure_map] using hB


/-- Push forward a common environment to the four readouts in the product-law
step before DOV L:sheet-lem. The jump coordinates are the physical ranked jump
positions, and the Boolean coordinates record non-disjointness of the two paths. -/
noncomputable def sheetJointLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (S : Ω → C(ℝ × ℝ, ℝ)) (A : Ω → LineEnsemble)
    (Z : Ω → SheetJumpIndex → ℝ) (I : Ω → SheetMeetingIndex → Bool) :
    ProbabilityMeasure SheetJointSpace :=
  P.map (fun ω => (S ω, A ω, Z ω, I ω))

/-- The four coordinate laws of `sheetJointLaw` are the laws of the original
readouts, by `Measure.map_map`, as required in the product-law step before DOV L:sheet-lem. -/
theorem sheetJointLaw_projections {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (S : Ω → C(ℝ × ℝ, ℝ)) (A : Ω → LineEnsemble)
    (Z : Ω → SheetJumpIndex → ℝ) (I : Ω → SheetMeetingIndex → Bool)
    (hS : Measurable S) (hA : Measurable A) (hZ : Measurable Z) (hI : Measurable I) :
    (sheetJointLaw P S A Z I).map Prod.fst = P.map S ∧
    (sheetJointLaw P S A Z I).map (fun w => w.2.1) = P.map A ∧
    (sheetJointLaw P S A Z I).map (fun w => w.2.2.1) = P.map Z ∧
    (sheetJointLaw P S A Z I).map (fun w => w.2.2.2) = P.map I := by
  -- The tuple is measurable, and each projection undoes its corresponding pairing.
  have h : Measurable (fun ω => (S ω, A ω, Z ω, I ω)) :=
    hS.prodMk (hA.prodMk (hZ.prodMk hI))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ProbabilityMeasure.toMeasure_injective
  all_goals simp only [sheetJointLaw, ProbabilityMeasure.toMeasure_map]
  · rw [Measure.map_map measurable_fst h]
    rfl
  · rw [Measure.map_map (show Measurable (fun w : SheetJointSpace => w.2.1) from measurable_fst.comp
    measurable_snd) h]
    rfl
  · rw [Measure.map_map (show Measurable (fun w : SheetJointSpace => w.2.2.1) from
    measurable_fst.comp (measurable_snd.comp measurable_snd)) h]
    rfl
  · rw [Measure.map_map (show Measurable (fun w : SheetJointSpace => w.2.2.2) from
    measurable_snd.comp (measurable_snd.comp measurable_snd)) h]
    rfl


private theorem tight_of_weak_limit {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (P : ℕ → ProbabilityMeasure E)
    (Q : ProbabilityMeasure E) (h : Tendsto P atTop (𝓝 Q)) :
    IsTightMeasureSet (range (fun n => (P n).toMeasure)) := by
  -- A convergent sequence has compact closure, so Prokhorov gives tightness.
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  have hc : IsCompact (closure (range P)) :=
    h.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert Q _) h.isCompact_insert_range.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hc
  apply ht.subset
  rintro _ ⟨n, rfl⟩
  exact ⟨P n, ⟨n, rfl⟩, rfl⟩


private theorem map_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : ProbabilityMeasure A) (f : A → B) (g : B → C)
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) := by
  -- Composition of measurable readouts composes their pushforwards.
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hg hf

/-- DOV's product-law step before L:sheet-lem: measurable sheet, ensemble,
physical ranked jumps, and meeting indicators on common environments admit a
joint weakly convergent subsequence with the prescribed first two marginals.
`Z` reads the physical position of rank `k` at rational `(x,y)`; `I` records
non-disjointness of the paths started at `x - m⁻¹` and `x + m⁻¹`, with
endpoints `y` and `z`. The proof uses
`PathLaws.isTightMeasureSet_countable_pi_of_marginals` and
`IsTightMeasureSet.prodMk`. -/
theorem sheetJointLaw_exists_subseq {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → ProbabilityMeasure Ω)
    (S : ℕ → Ω → C(ℝ × ℝ, ℝ)) (A : ℕ → Ω → LineEnsemble)
    (Z : ℕ → Ω → SheetJumpIndex → ℝ) (I : ℕ → Ω → SheetMeetingIndex → Bool)
    (hS : ∀ n, Measurable (S n)) (hA : ∀ n, Measurable (A n))
    (hZ : ∀ n, Measurable (Z n)) (hI : ∀ n, Measurable (I n))
    (μ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (ν : ProbabilityMeasure LineEnsemble)
    (hμ : Tendsto (fun n => (P n).map (S n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => (P n).map (A n)) atTop (𝓝 ν))
    (hZtight : ∀ j, IsTightMeasureSet (range (fun n =>
      ((P n).map (fun ω => Z n ω j)).toMeasure))) :
    ∃ Q : ProbabilityMeasure SheetJointSpace, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun n => sheetJointLaw (P (φ n)) (S (φ n)) (A (φ n))
        (Z (φ n)) (I (φ n))) atTop (𝓝 Q) ∧
      Q.map Prod.fst = μ ∧ Q.map (fun w => w.2.1) = ν := by
  -- Form all readouts on the same environment, preserving their dependence.
  let R n := sheetJointLaw (P n) (S n) (A n) (Z n) (I n)
  have hproj n := sheetJointLaw_projections (P n) (S n) (A n) (Z n) (I n)
    (hS n) (hA n) (hZ n) (hI n)
  have htS : IsTightMeasureSet (range (fun n => ((R n).map Prod.fst).toMeasure)) := by
    apply tight_of_weak_limit _ μ
    simpa only [R, (hproj _).1] using hμ
  have htA : IsTightMeasureSet (range (fun n => ((R n).map (fun w => w.2.1)).toMeasure)) := by
    apply tight_of_weak_limit _ ν
    simpa only [R, (hproj _).2.1] using hν
  -- Countably many tight ranked jumps give tightness of their full product.
  have htZ : IsTightMeasureSet (range (fun n => ((R n).map (fun w => w.2.2.1)).toMeasure)) := by
    have h := PathLaws.isTightMeasureSet_countable_pi_of_marginals
      (fun _ : SheetJumpIndex => ℝ) (range (fun n => (P n).map (Z n))) (by
        intro j
        have heq : (fun T : ProbabilityMeasure (SheetJumpIndex → ℝ) =>
            (T.map (fun z => z j)).toMeasure) '' range (fun n => (P n).map (Z n)) =
            range (fun n => ((P n).map (fun ω => Z n ω j)).toMeasure) := by
          ext M
          constructor
          · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
            exact ⟨n, congrArg ProbabilityMeasure.toMeasure
              (map_comp (P n) (Z n) (fun z => z j) (hZ n) (measurable_pi_apply j)).symm⟩
          · rintro ⟨n, rfl⟩
            refine ⟨(P n).map (Z n), ⟨n, rfl⟩, ?_⟩
            exact congrArg ProbabilityMeasure.toMeasure
              (map_comp (P n) (Z n) (fun z => z j) (hZ n) (measurable_pi_apply j))
        rw [heq]
        exact hZtight j)
    apply h.subset
    rintro _ ⟨n, rfl⟩
    exact ⟨(P n).map (Z n), ⟨n, rfl⟩, congrArg ProbabilityMeasure.toMeasure (hproj n).2.2.1.symm⟩
  -- The Boolean product is compact, so no tightness assumption is needed there.
  let T n := (R n).map (fun w => w.2.2)
  have hTfst n : (T n).map Prod.fst = (R n).map (fun w => w.2.2.1) := by
    simpa only [T, Function.comp_def] using
      map_comp (R n) (fun w => w.2.2) Prod.fst
        (measurable_snd.comp measurable_snd) measurable_fst
  have htT : IsTightMeasureSet (range (fun n => (T n).toMeasure)) := by
    apply tight_pair T
    · simpa only [hTfst] using htZ
    · exact IsTightMeasureSet.of_compactSpace
  -- Combine the ensemble with the jump and indicator block, then add the sheet.
  let U n := (R n).map Prod.snd
  have hUfst n : (U n).map Prod.fst = (R n).map (fun w => w.2.1) := by
    simpa only [U, Function.comp_def] using
      map_comp (R n) Prod.snd Prod.fst measurable_snd measurable_fst
  have hUsnd n : (U n).map Prod.snd = T n := by
    simpa only [U, T, Function.comp_def] using
      map_comp (R n) Prod.snd Prod.snd measurable_snd measurable_snd
  have htU : IsTightMeasureSet (range (fun n => (U n).toMeasure)) := by
    apply tight_pair U
    · simpa only [hUfst] using htA
    · simpa only [hUsnd] using htT
  have htR : IsTightMeasureSet (range (fun n => (R n).toMeasure)) :=
    tight_pair R htS htU
  have hc : IsCompact (closure (range R)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply htR.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  let : TopologicalSpace.PseudoMetrizableSpace SheetJointSpace := inferInstance
  let : TopologicalSpace.SeparableSpace SheetJointSpace := inferInstance
  let : BorelSpace SheetJointSpace := inferInstance
  let : TopologicalSpace.MetrizableSpace (ProbabilityMeasure SheetJointSpace) := inferInstance
  obtain ⟨Q, _, φ, hφ, hQ⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  -- Continuous projection of the common subsequence identifies both limit laws.
  have hs := (ProbabilityMeasure.continuous_map (continuous_fst :
    Continuous (Prod.fst : SheetJointSpace → C(ℝ × ℝ, ℝ)))).continuousAt.tendsto.comp hQ
  have ha := (ProbabilityMeasure.continuous_map (show Continuous
    (fun w : SheetJointSpace => w.2.1) from continuous_fst.comp
      continuous_snd)).continuousAt.tendsto.comp hQ
  refine ⟨Q, φ, hφ, hQ, ?_, ?_⟩
  · apply tendsto_nhds_unique hs
    simpa only [Function.comp_def, R, (hproj _).1] using hμ.comp hφ.tendsto_atTop
  · apply tendsto_nhds_unique ha
    simpa only [Function.comp_def, R, (hproj _).2.1] using hν.comp hφ.tendsto_atTop

end PathLaws.DL
