/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualTopRowMoment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetUniquenessFromCouplings

/-! # Airy sheet law uniqueness -/

@[expose] public section

open Filter MeasureTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

/-- DOV `D:airy-sheet`: diagonal stationarity and one coupling to the prescribed
line law, with the zero row and all rational passage differences identified. -/
def IsAirySheetLaw (P : ProbabilityMeasure LineEnsemble)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) : Prop :=
  (∀ t : ℝ, σ.toMeasure.map (airySheetDiagonalShift t) = σ.toMeasure) ∧
  ∃ π : ProbabilityMeasure (LineEnsemble × C(ℝ × ℝ, ℝ)),
    π.map Prod.fst = P ∧ π.map Prod.snd = σ ∧
    ∀ᵐ w ∂π.toMeasure,
      (∀ y : ℝ, w.2 (0,y) = w.1 0 y) ∧
      ∀ p : {x : ℚ // 0 < x} × ℚ × ℚ,
        ∀ᶠ j : ℕ in atTop,
          airySheetOffsetDifference p.1 p.2.1 p.2.2
            (by exact_mod_cast p.1.property) j w.1 =
            w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1)

private def workingRank (p : {x : ℚ // 0 < x} × ℚ × ℚ)
    (w : LineEnsemble × C(ℝ × ℝ, ℝ)) (n : ℕ) : Prop :=
  ∀ j ≥ n, airySheetOffsetDifference p.1 p.2.1 p.2.2
    (by exact_mod_cast p.1.property) j w.1 =
      w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1)

private theorem measurableSet_workingRank (p : {x : ℚ // 0 < x} × ℚ × ℚ) (n : ℕ) :
    MeasurableSet {w | workingRank p w n} := by
  unfold workingRank
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_eq_fun ((measurable_airySheetOffsetDifference _ _ _ _ _).comp measurable_fst)
    (((ContinuousMap.measurable_eval _).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval _).comp measurable_snd))

/-- DOV `D:airy-sheet` (ii): eventual equality admits a measurable integer
cutoff on the same coupling space. The least working rank is used wherever
one exists, and zero otherwise. The rank tests use
`measurable_airySheetOffsetDifference`. -/
theorem airySheet_exists_measurable_cutoff
    (π : ProbabilityMeasure (LineEnsemble × C(ℝ × ℝ, ℝ)))
    (p : {x : ℚ // 0 < x} × ℚ × ℚ)
    (h : ∀ᵐ w ∂π.toMeasure, ∀ᶠ j : ℕ in atTop,
      airySheetOffsetDifference p.1 p.2.1 p.2.2
        (by exact_mod_cast p.1.property) j w.1 =
          w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1)) :
    ∃ N : LineEnsemble × C(ℝ × ℝ, ℝ) → ℕ, Measurable N ∧
      ∀ᵐ w ∂π.toMeasure, ∀ j ≥ N w,
        airySheetOffsetDifference p.1 p.2.1 p.2.2
          (by exact_mod_cast p.1.property) j w.1 =
            w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1) := by
  classical
  let good (w : LineEnsemble × C(ℝ × ℝ, ℝ)) := ∃ n, workingRank p w n
  have hgood : MeasurableSet {w | good w} := by
    simpa only [good, Set.ofPred_exists] using
      MeasurableSet.iUnion (fun n => measurableSet_workingRank p n)
  let test (w : LineEnsemble × C(ℝ × ℝ, ℝ)) (n : ℕ) :=
    workingRank p w n ∨ (n = 0 ∧ ¬ good w)
  have hex (w) : ∃ n, test w n := by
    by_cases hw : good w
    · obtain ⟨n, hn⟩ := hw
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨rfl, hw⟩⟩
  refine ⟨fun w => Nat.find (hex w), ?_, ?_⟩
  · apply measurable_find hex
    intro n
    by_cases hn : n = 0
    · have hm := (measurableSet_workingRank p n).union hgood.compl
      simpa only [test, hn, true_and, Set.ofPred_or, Set.compl_ofPred] using hm
    · simpa only [test, hn, false_and, or_false] using measurableSet_workingRank p n
  · filter_upwards [h] with w hw
    have hwgood : good w := Filter.eventually_atTop.1 hw
    have hfind := Nat.find_spec (hex w)
    rcases hfind with hfind | ⟨_, hbad⟩
    · exact hfind
    · exact (hbad hwgood).elim

/-- DOV `P:uniq-sheet`: two sheet laws coupled to the same actual padded
melon limit have the same law, by `airySheet_law_eq_of_couplings`. -/
theorem airySheetLaw_unique
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (σ τ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw P σ) (hτ : IsAirySheetLaw P τ) : σ = τ := by
  obtain ⟨hs, μ, hμl, hμs, hμ⟩ := hσ
  obtain ⟨ht, ν, hνl, hνs, hν⟩ := hτ
  have hμl' : (μ.toMeasure.map Prod.fst) = P.toMeasure := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hμl
  have hνl' : (ν.toMeasure.map Prod.fst) = P.toMeasure := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hνl
  have hμs' : (μ.toMeasure.map Prod.snd) = σ.toMeasure := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hμs
  have hνs' : (ν.toMeasure.map Prod.snd) = τ.toMeasure := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hνs
  -- The actual top-row law supplies stationarity, both ergodic shifts, and its moment.
  obtain ⟨hstat, hfwd, hbwd⟩ := airy_actualTopRow_stationary_ergodic Q hpad P hQ
  have hmoment := airy_actualTopRow_time_zero_abs_integrable Q hpad P hQ
  -- Apply the common-line coupling theorem to the two prescribed marginals.
  have heq := airySheet_law_eq_of_couplings μ ν (hμl'.trans hνl'.symm)
    (hμ.mono fun _ h => h.1) (hν.mono fun _ h => h.1)
    (fun p => hμ.mono fun _ h => h.2 p) (fun p => hν.mono fun _ h => h.2 p)
    (fun s => by rw [hμs']; exact hs s) (fun s => by rw [hνs']; exact ht s)
    (P.map airySheetActualTopRow)
    (by rw [hμl']; rfl) hstat hfwd hbwd hmoment
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [hμs', hνs', Measure.coe_toProbabilityMeasure] using
    congrArg ProbabilityMeasure.toMeasure heq

end PathLaws.DL
