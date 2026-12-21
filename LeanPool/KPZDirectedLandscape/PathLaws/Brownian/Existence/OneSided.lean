/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.ContinuousPathLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.BrownianIncrementMoment
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.Uniqueness

/-!
# Continuous one-sided Brownian law

The one-sided foundation for `lem:BBest` uses the Gaussian projective family
and continuous realization on the closed half-line.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- There is exactly one continuous one-sided Brownian coordinate law, the
foundational input for the bridge representation in `lem:BBest`. -/
theorem existsUnique_isBrownianReal_eval :
    ∃! W : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) := by
  -- Fourth moments give the continuous-law criterion with ν = 4 and q = 2.
  obtain ⟨C, hC, hmoment⟩ := brownian_projectiveFamily_fourth_moment_le
  have hinc : ∀ R : ℝ, 0 < R → ∃ A ν q : ℝ, 0 ≤ A ∧ 0 < ν ∧ 1 < q ∧
      ∀ u v : ↥(Ici (0 : ℝ)), |(u : ℝ)| ≤ R → |(v : ℝ)| ≤ R →
        (∫⁻ (z : ({u, v} : Finset ↥(Ici (0 : ℝ))) → ℝ),
          ENNReal.ofReal (dist (z ⟨u, by simp⟩) (z ⟨v, by simp⟩) ^ ν)
          ∂(BrownianReal.projectiveFamily ({u, v} : Finset ↥(Ici (0 : ℝ))))) ≤
          ENNReal.ofReal (A * dist u v ^ q) := by
    intro R _
    refine ⟨C, 4, 2, hC.le, by norm_num, by norm_num, ?_⟩
    intro u v _ _
    let u' : ℝ≥0 := u
    let v' : ℝ≥0 := v
    have hm (d : DecidableEq ℝ≥0) :
        letI : DecidableEq ℝ≥0 := d
        (∫⁻ w, ENNReal.ofReal (|w ⟨u', by simp⟩ - w ⟨v', by simp⟩| ^ (4 : ℕ))
          ∂(BrownianReal.projectiveFamily ({u', v'} : Finset ℝ≥0))) ≤
          ENNReal.ofReal (C * dist u' v' ^ (2 : ℕ)) := by
      have hd : d = (fun a b : ℝ≥0 => LinearOrder.toDecidableEq a b) :=
        Subsingleton.elim _ _
      subst d
      exact hmoment u' v'
    have hm' := hm (fun a b : ℝ≥0 => Subtype.instDecidableEq a b)
    rw [NNReal.dist_eq] at hm'
    with_unfolding_all
      convert hm' using 1 <;>
        simp only [u', v', Subtype.dist_eq, Real.dist_eq, Real.rpow_ofNat] <;> congr!
  -- The nonnegative reals are the closed half-line, with the same induced topology.
  have hprob : ∀ F : Finset ↥(Ici (0 : ℝ)),
      IsProbabilityMeasure (BrownianReal.projectiveFamily F) :=
    fun F => inferInstanceAs (IsProbabilityMeasure
      (BrownianReal.projectiveFamily (show Finset ℝ≥0 from F)))
  obtain ⟨W, hW, _⟩ := @PathLaws.existsUnique_continuousPathLaw
    (Ici 0) isClosed_Ici ℝ _ _ _ _ _ BrownianReal.projectiveFamily hprob
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily hinc
  let W' : ProbabilityMeasure C(ℝ≥0, ℝ) := by
    with_unfolding_all exact W
  -- Continuous paths and the prescribed Gaussian finite laws give Mathlib Brownian motion.
  have hBM : IsBrownianReal (fun u w => w u) (W' : Measure C(ℝ≥0, ℝ)) := by
    refine ⟨⟨fun F => ?_⟩, Filter.Eventually.of_forall (fun w => w.continuous)⟩
    refine { aemeasurable := ?_, map_eq := ?_ }
    · exact (show Measurable (fun w : C(ℝ≥0, ℝ) => fun u : F => w u) from
        Measurable.of_eval (fun u : F => ContinuousMap.measurable_eval (u : ℝ≥0))).aemeasurable
    · with_unfolding_all exact hW F
  -- Reuse uniqueness of the Brownian coordinate law on continuous paths.
  refine ⟨W', hBM, ?_⟩
  intro V hV
  exact PathLaws.Provider.brownian_coordinate_law_eq V W' hV hBM

end PathLaws
