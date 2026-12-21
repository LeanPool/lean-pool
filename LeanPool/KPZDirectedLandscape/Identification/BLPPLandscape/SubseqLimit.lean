/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFiniteDistributions
import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CountableBoxJointTightness

/-! # Every subsequence of rescaled Brownian LPP has a further convergent subsequence

DOV §11 (proof of Theorem 11.1): the interpolated fields `J_n` are tight on compact sets
(Lemma 11.2 with Proposition 2.6 and Kolmogorov–Chentsov). The DOV package proves this
tightness on a countable cover of `R⁴↑` by compact rectangles (`brownianSequenceLaw_tight`)
and extracts *one* subsequence with a glued global limit (`brownian_global_interpolant_subseq`).
Here we run the same extraction inside an arbitrary given subsequence, which is what the
identification of the full limit needs. -/

public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.DL
open scoped Topology

namespace KPZIdentification.BLPPLandscape

local notation "I" => StrictTimeRectangleIndex
local notation "K" => strictTimeRectangle
local notation "KP" i => brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local notation "start[" i "]" => brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
  (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i)

local instance (i : I) : CompactSpace (K i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

local instance (i : I) :
    CompactSpace (brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- Inside any subsequence, the joint rectangle laws have a weakly convergent further
subsequence (Prokhorov, from the package's rectangle tightness). -/
theorem brownianJointLaw_subseq_of_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ) (ψ : ℕ → ℕ) :
    ∃ Q : ProbabilityMeasure
        (∀ i : I, C(brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i), ℝ)),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW (ψ (φ n)))
        atTop (𝓝 Q) := by
  classical
  refine exists_subseq_tendsto_of_countable_marginals
    (fun i : I => C(brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i), ℝ))
    (fun n => brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW (ψ n)) ?_
  intro i
  have ht := brownianSequenceLaw_tight (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
    (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) μ W hW hind
  have hz : IsTightMeasureSet ({Measure.dirac (0 : C(KP i, ℝ))} : Set (Measure C(KP i, ℝ))) :=
    isTightMeasureSet_singleton
  apply (ht.union hz).subset
  rintro ν ⟨n, rfl⟩
  by_cases hn : start[i] ≤ ψ n
  · left
    exact ⟨_, ⟨ψ n - start[i], rfl⟩,
      (brownianJointLaw_marginal_eq R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW (ψ n) i hn).symm⟩
  · right
    change ((brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW (ψ n)).map
      (fun f => f i)).toMeasure ∈ _
    rw [brownianJointLaw_marginal]
    simp only [brownianJointField, ite_eq_right hn, Measure.map_const, measure_univ,
      one_smul, mem_singleton_iff]

/-- Inside any strictly increasing subsequence, a further subsequence of the joint
rectangle laws converges to a limit that glues to a global law on `C(R⁴↑, ℝ)`. -/
theorem brownian_global_interpolant_subseq_of_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ) (ψ : ℕ → ℕ)
    (hψ : StrictMono ψ) :
    ∃ Q : ProbabilityMeasure (∀ i : I, C(K i, ℝ)), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun n => brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW (ψ (φ n)))
        atTop (𝓝 Q) ∧
      ∃ P : ProbabilityMeasure C(X, ℝ), (P.map physicalRestrictions).toMeasure = Q.toMeasure := by
  obtain ⟨Q, φ, hφ, hlim⟩ := brownianJointLaw_subseq_of_subseq μ W hW hind ψ
  refine ⟨Q, φ, hφ, hlim, ?_⟩
  apply exists_globalLaw_of_compatible Q
  exact brownianJointLaw_limit_compatible_measure R₀ a₀ b₀ c₀ d₀
    hR₀ hab₀ hbc₀ hcd₀ μ W hW hind Q (ψ ∘ φ) (hψ.comp hφ) hlim

/-- If the joint rectangle laws converge along a strictly increasing subsequence to the
restrictions of a global law `P`, then the finite-dimensional distributions of the padded
readouts converge to those of `P` along it. -/
theorem brownian_fdd_of_global_interpolant_limit {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (Q₀ : ProbabilityMeasure (∀ i : I, C(K i, ℝ))) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW (φ n))
      atTop (𝓝 Q₀))
    (P : ProbabilityMeasure C(X, ℝ)) (hP : (P.map physicalRestrictions).toMeasure = Q₀.toMeasure) :
    ∀ (m : ℕ) (z : Fin m → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) P.toMeasure := by
  -- Finite restrictions of the joint limit are finite evaluations of the global law.
  have hfin : ∀ (m : ℕ) (z : Fin m → X),
      Tendsto (fun n => (brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀
        μ W hW (φ n)).map (finiteRestrictionEvaluation z)) atTop
        (𝓝 (P.map (fun g => fun j => g (z j)))) := by
    intro m z
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      (continuous_finiteRestrictionEvaluation z)
    have heq : Q₀.map (finiteRestrictionEvaluation z) =
        P.map (fun g => fun j => g (z j)) := by
      apply Subtype.ext
      change Q₀.toMeasure.map (finiteRestrictionEvaluation z) =
        P.toMeasure.map (fun g => fun j => g (z j))
      rw [← hP]
      change (P.toMeasure.map physicalRestrictions).map (finiteRestrictionEvaluation z) = _
      rw [Measure.map_map (continuous_finiteRestrictionEvaluation z).measurable
        measurable_physicalRestrictions]
      congr 1
    change Tendsto (fun n => (brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀
      μ W hW (φ n)).map (finiteRestrictionEvaluation z)) atTop
      (𝓝 (Q₀.map (finiteRestrictionEvaluation z))) at ht
    rw [heq] at ht
    exact ht
  exact brownian_continuum_finite_distributions_of_interpolant_limit μ W hW hind P
    φ hφ hfin

/-- **Subsequential limits, DOV §11.** Inside any strictly increasing subsequence `ψ` there
is a further strictly increasing subsequence `φ` and a global law `Q` on `C(R⁴↑, ℝ)` such
that all finite-dimensional distributions of the (padded) Brownian readouts along `ψ ∘ φ`
converge to those of `Q`. -/
theorem brownian_continuum_finite_distributions_subseq_of_subseq {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ) (ψ : ℕ → ℕ)
    (hψ : StrictMono ψ) :
    ∃ Q : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (m : ℕ) (z : Fin m → X),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) =>
            brownianFiniteContinuumEvaluation W z (ψ (φ n)) ω)
          atTop (fun g : C(X, ℝ) => fun j => g (z j))
          (fun _ => μ.completion) Q.toMeasure := by
  obtain ⟨Q₀, φ, hφ, hlim, P, hP⟩ :=
    brownian_global_interpolant_subseq_of_subseq μ W hW hind ψ hψ
  exact ⟨P, φ, hφ, brownian_fdd_of_global_interpolant_limit μ W hW hind Q₀ (ψ ∘ φ)
    (hψ.comp hφ) hlim P hP⟩

end KPZIdentification.BLPPLandscape

end
