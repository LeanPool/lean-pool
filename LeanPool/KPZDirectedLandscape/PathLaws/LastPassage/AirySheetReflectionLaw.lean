/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetStationarity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianExtremalDisjointProbability
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicStartTail

/-! # Airy sheet reflection law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace PathLaws.DL

/-- Reflection of both coordinates in DOV L:airy-facts. -/
def airySheetReflection (f : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  f.comp ⟨fun p : ℝ × ℝ => (-p.2, -p.1), by fun_prop⟩

private theorem lastPassage_degenerate {n : ℕ} (f : RowProfiles n) (a : ℝ) :
    lastPassage f ⟨(a, a), le_rfl⟩ = 0 := by
  -- Every simplex point and both endpoints equal the common time.
  obtain ⟨γ, hγ, _⟩ := lastPassage_attained_ordinary f ⟨(a, a), le_rfl⟩
  rw [← hγ]
  have he (j : Fin (n + 2)) : Simplex.withEndpoints n a a γ.val j = a := by
    refine Fin.cases rfl (fun i => ?_) j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]
      exact le_antisymm (γ.property.1.2 i) (γ.property.1.1 i)
  simp only [pathLength, he, sub_self, Finset.sum_const_zero]

/-- DOV L:airy-facts: reflecting the whole preliminary field reverses and
reanchors its finite rows, including at collapsed intervals. -/
theorem preliminaryAirySheet_reflection {n : ℕ} (f : RowProfiles n) :
    airySheetReflection (preliminaryAirySheet f) =
      preliminaryAirySheet (fun i => reversedIncrementPath 1 (f i.rev)) := by
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let g : RowProfiles n := fun i => reversedIncrementPath 1 (f i.rev)
  -- Reanchoring adds a rowwise constant to signed reversal.
  have hg (i : Fin (n + 1)) (t : ℝ) : g i t = R_z 1 f i t + f i.rev 1 := by
    simp only [g, reversedIncrementPath_apply, R_z_apply]
    ring
  -- Cancel those constants and reflect the passage interval.
  have hp (xy : TimeInterval) : lastPassage g (reverseTimeInterval 1 xy) =
      lastPassage f xy := by
    rw [lastPassage_add_row_constants (R_z 1 f) g _ (fun i => f i.rev 1) hg,
      lastPassage_reverse]
  -- The physical clock exchanges its endpoints under spatial reflection.
  have hs (x : ℝ) : airySheetPhysicalStart N (-x) = 1 - rescaledMelonTime N x := by
    dsimp [airySheetPhysicalStart, rescaledMelonTime]; ring
  have ht (x : ℝ) : rescaledMelonTime N (-x) = 1 - airySheetPhysicalStart N x := by
    dsimp [airySheetPhysicalStart, rescaledMelonTime]; ring
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  -- Ordered intervals reverse; unordered intervals collapse to zero passage.
  by_cases h : airySheetPhysicalStart N x ≤ rescaledMelonTime N y
  · have hr : airySheetPhysicalStart N (-y) ≤ rescaledMelonTime N (-x) := by
      rw [hs, ht]; linarith
    change preliminaryAirySheet f (-y, -x) = preliminaryAirySheet g (x,y)
    rw [preliminaryAirySheet_apply f (-y) (-x) hr, preliminaryAirySheet_apply g x y h]
    have hi : (⟨(airySheetPhysicalStart N x, rescaledMelonTime N y), h⟩ : TimeInterval) =
        reverseTimeInterval 1 ⟨(airySheetPhysicalStart N (-y), rescaledMelonTime N (-x)), hr⟩ := by
      apply Subtype.ext
      simp only [reverseTimeInterval, hs, ht, sub_sub_cancel]
    rw [hi, hp]
    congr 1; ring
  · have hr : ¬ airySheetPhysicalStart N (-y) ≤ rescaledMelonTime N (-x) := by
      rw [hs, ht]; linarith
    change rescaledMelonScale N * (lastPassage f (preliminarySheetInterval N (-y,-x)) - _ - _) =
      rescaledMelonScale N * (lastPassage g (preliminarySheetInterval N (x,y)) - _ - _)
    have hi : preliminarySheetInterval N (x,y) = ⟨(airySheetPhysicalStart N x,
      airySheetPhysicalStart N x), le_rfl⟩ := by
      apply Subtype.ext
      simp only [preliminarySheetInterval, max_eq_left (le_of_not_ge h)]
    have hir : preliminarySheetInterval N (-y,-x) = ⟨(airySheetPhysicalStart N (-y),
      airySheetPhysicalStart N (-y)), le_rfl⟩ := by
      apply Subtype.ext
      simp only [preliminarySheetInterval, max_eq_left (le_of_not_ge hr)]
    rw [hi, hir, lastPassage_degenerate, lastPassage_degenerate]
    change rescaledMelonScale N * (0 - 2 * Real.sqrt (N : ℝ) - 2 * (-x - -y) * rescaledMelonScale N)
      = rescaledMelonScale N * (0 - 2 * Real.sqrt (N : ℝ) - 2 * (y - x) * rescaledMelonScale N)
    congr 1; ring


/-- Reflection is continuous in the compact-open topology, as used in DOV
L:airy-facts. -/
theorem continuous_airySheetReflection : Continuous airySheetReflection := by
  exact ContinuousMap.continuous_precomp ⟨fun p : ℝ × ℝ => (-p.2, -p.1), by fun_prop⟩

/-- The literal finite Brownian preliminary sheet has the reflected whole-field
law, by `finite_brownian_reversed_rows_law` and DOV L:airy-facts. -/
theorem preliminaryAirySheet_reflection_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ) (hind : iIndepFun B μ)
    (n : ℕ) :
    (μ.map (fun ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))).map
      airySheetReflection =
    μ.map (fun ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)) := by
  let C : Fin (n + 1) → Ω → C(ℝ, ℝ) := fun i => B (-(i.val : ℤ))
  let F : Ω → RowProfiles n := fun ω i => C i ω
  let G : Ω → RowProfiles n := fun ω i => reversedIncrementPath 1 (C i.rev ω)
  -- Restrict the independent integer-indexed rows to a finite injective block.
  have hinj : Function.Injective (fun i : Fin (n + 1) => -(i.val : ℤ)) := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast (neg_injective hij)
  have hF : AEMeasurable F μ := AEMeasurable.of_eval fun i =>
    (hB _).aemeasurable_and_zero_provider.1
  have hG : AEMeasurable G μ := AEMeasurable.of_eval fun i =>
    (continuous_reversedIncrementPath 1).measurable.comp_aemeasurable
      ((hB _).aemeasurable_and_zero_provider.1)
  -- Transfer the finite reversed-row law through the measurable field map.
  have hl : μ.map G = μ.map F :=
    finite_brownian_reversed_rows_law μ C (fun i => hB _) (hind.precomp hinj) 1
  change (μ.map (preliminaryAirySheet ∘ F)).map airySheetReflection =
    μ.map (preliminaryAirySheet ∘ F)
  rw [AEMeasurable.map_map_of_aemeasurable continuous_airySheetReflection.measurable.aemeasurable
    (continuous_preliminaryAirySheet.measurable.comp_aemeasurable hF)]
  have he : airySheetReflection ∘ preliminaryAirySheet ∘ F = preliminaryAirySheet ∘ G := by
    funext ω
    exact preliminaryAirySheet_reflection (F ω)
  rw [he, ← AEMeasurable.map_map_of_aemeasurable
    continuous_preliminaryAirySheet.measurable.aemeasurable hG,
    hl, AEMeasurable.map_map_of_aemeasurable continuous_preliminaryAirySheet.measurable.aemeasurable
      hF]

/-- Any joint weak limit of the literal preliminary fields inherits whole-field
reflection, by `preliminaryAirySheet_reflection_law` and DOV L:airy-facts. -/
theorem preliminaryAirySheet_reflection_limit
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ)
    (hind : iIndepFun B μ) (V : Ω' → C(ℝ × ℝ, ℝ))
    (φ : ℕ → ℕ) (_hφ : StrictMono φ)
    (hlim : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (φ n + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => μ) ν) :
    ν.map V = (ν.map V).map airySheetReflection := by
  -- Continuous mapping and uniqueness transfer the finite equality to the limit.
  have hs := (ProbabilityMeasure.continuous_map
    continuous_airySheetReflection).continuousAt.tendsto.comp hlim.tendsto
  let Q (n : ℕ) : ProbabilityMeasure C(ℝ × ℝ, ℝ) := ⟨μ.map (fun ω => preliminaryAirySheet (fun i :
    Fin (φ n + 1) => B (-(i.val : ℤ)) ω)), inferInstance⟩
  have he (n : ℕ) : (Q n).map airySheetReflection = Q n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (μ.map (fun ω => preliminaryAirySheet (fun i : Fin (φ n + 1) => B (-(i.val : ℤ)) ω))).map
      airySheetReflection = _
    exact preliminaryAirySheet_reflection_law μ B hB hind (φ n)
  let P : ProbabilityMeasure C(ℝ × ℝ, ℝ) := ⟨ν.map V, inferInstance⟩
  have hs' : Tendsto Q atTop (𝓝 (P.map airySheetReflection)) := by
    change Tendsto (fun n => (Q n).map airySheetReflection) atTop (𝓝 (P.map airySheetReflection)) at
      hs
    simpa only [he] using hs
  have hu := tendsto_nhds_unique hlim.tendsto hs'
  exact congrArg ProbabilityMeasure.toMeasure hu

end PathLaws.DL
end
