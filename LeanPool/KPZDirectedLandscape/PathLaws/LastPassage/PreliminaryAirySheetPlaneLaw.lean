/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetStationarity
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.AirySquareExhaustionTightness

/-! # Preliminary airy sheet plane law -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace PathLaws.DL

/-- DOV L:Sn-tight and Definition 8.1(i): the preliminary sheet laws are tight
on the plane, have a weakly convergent subsequence, and every weak limit is
invariant under diagonal shifts. -/
theorem preliminary_sheet_plane_tightness_and_stationary_limits
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (hind : iIndepFun B μ) :
    ∃ Q : ℕ → ProbabilityMeasure C(ℝ × ℝ, ℝ),
      (∀ n : ℕ, (Q n : Measure C(ℝ × ℝ, ℝ)) =
        μ.map (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω))) ∧
      IsTightMeasureSet (range fun n => (Q n).toMeasure) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ProbabilityMeasure C(ℝ × ℝ, ℝ),
        Tendsto (fun n => Q (φ n)) atTop (𝓝 P)) ∧
      ∀ (φ : ℕ → ℕ) (P : ProbabilityMeasure C(ℝ × ℝ, ℝ)),
        Tendsto (fun n => Q (φ n)) atTop (𝓝 P) →
        ∀ c : ℝ, P.toMeasure.map (airySheet_diagonalShift c) = P.toMeasure := by
  let Q (n : ℕ) : ProbabilityMeasure C(ℝ × ℝ, ℝ) :=
    ⟨μ.map (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)),
      isProbabilityMeasure_map_preliminaryAirySheet_brownian μ _ (fun i => hB _)⟩
  have hQ (n : ℕ) : (Q n).toMeasure = μ.map (fun ω =>
      preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)) := rfl
  -- Each square restriction has the previously established compact-square law.
  have ht : IsTightMeasureSet (range fun n => (Q n).toMeasure) := by
    have hp := isTightMeasureSet_plane_of_square_restrictions (range Q) (by
      intro m
      let W := {u : (Set.univ : Set ℝ) // |(u : ℝ)| ≤ (m + 1 : ℕ)}
      let e : C(W × W, ℝ × ℝ) := ⟨fun u => (u.1.val.val, u.2.val.val),
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))⟩
      have hs := preliminary_sheet_square_laws_tight μ B hB hind (m + 1 : ℕ)
        (by positivity)
      convert hs using 1
      ext ν
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      apply exists_congr; intro n
      rw [ProbabilityMeasure.toMeasure_map, hQ n,
        AEMeasurable.map_map_of_aemeasurable
          (ContinuousMap.continuous_precomp e).measurable.aemeasurable
          (aemeasurable_preliminary_sheet_brownian μ B hB n)]
      rfl)
    simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using hp
  -- Prokhorov compactness selects one weakly convergent subsequence.
  have hc : IsCompact (closure (range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht
  obtain ⟨P, _, φ, hφ, hlim⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨Q, hQ, ht, ⟨φ, hφ, P, hlim⟩, ?_⟩
  -- Diagonal stationarity passes to every weak limit of these same laws.
  intro ψ P hlim c
  exact preliminaryAirySheet_limit_diagonal_stationary μ B hB hind Q hQ P ψ hlim c

end PathLaws.DL
