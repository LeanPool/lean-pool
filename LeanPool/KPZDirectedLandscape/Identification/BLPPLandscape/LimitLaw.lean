/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFiniteDistributions
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLimitSlabIndependence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawInterface
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.SlabMarginal
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitMetricComposition

/-! # Every subsequential limit of rescaled Brownian LPP is the directed landscape

DOV, proof of Theorem 11.1: a subsequential limit `J` has rescaled Airy-sheet slabs
(`blpp_limit_slab_law`), independent increments on disjoint time intervals (the prelimit
slabs use disjoint sets of Brownian rows; touching intervals by continuity), and the metric
composition law (from the LPP composition law and the Lemma 9.3 seam tails). The last two
are proved in the DOV package for any finite-dimensional limit along a strictly increasing
subsequence; here we assemble the three clauses of `IsContinuumLandscapeLaw`. -/

public section

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.DL PathLaws.DL.Draft
open scoped Topology

namespace KPZIdentification.BLPPLandscape

local notation "XD" => {z : Fin 4 → ℝ // z 2 < z 3}

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- Finite-dimensional convergence of the flattened readouts gives convergence of the
readouts grouped into finitely many blocks. -/
theorem blpp_block_limit_of_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (Q : ProbabilityMeasure C(XD, ℝ)) (φ : ℕ → ℕ)
    (hlim : ∀ (m : ℕ) (z : Fin m → XD),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(XD, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) Q.toMeasure) :
    ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → XD),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
        atTop (fun g : C(XD, ℝ) => fun i j => g (z i j))
        (fun _ => μ.completion) Q.toMeasure := by
  intro ι _ N z
  have h := (hlim _ (slabEvaluationPoints N z)).continuous_comp
    (continuous_slabEvaluationRearrange N)
  apply h.congr
  · intro n
    filter_upwards with ω
    rfl
  · filter_upwards with g
    exact slabEvaluationPoints_rearrange N z g

/-- **Second clause of DOV Definition 10.1 for subsequential limits**: slabs over time
intervals with disjoint interiors are independent. -/
theorem blpp_limit_slab_independent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (Q : ProbabilityMeasure C(XD, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → XD),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(XD, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) Q.toMeasure)
    (k : ℕ) (t s : Fin k → ℝ) (hts : ∀ i, t i < s i)
    (hsep : ∀ i j, i ≠ j → s i ≤ t j ∨ s j ≤ t i) :
    iIndepFun (fun i g => continuumLandscapeSlab (t i) (s i) (hts i) g) Q.toMeasure := by
  have hstrict := brownian_limit_strict_slab_finite_law_of_block_limit μ W hW hind Q φ hφ
    (blpp_block_limit_of_limit μ W Q φ hlim)
  have hfinite : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → XD)
      (a b : ι → ℝ),
      (∀ i j, a i ≤ (z i j).val 2) → (∀ i j, (z i j).val 3 ≤ b i) →
      (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
      Q.toMeasure.map (fun g i j => g (z i j)) =
        Measure.infinitePi (fun i => Q.toMeasure.map (fun g j => g (z i j))) :=
    fun ι _ N z a b hat hsb hsep =>
      slab_finite_law_including_empty_blocks Q (fun κ _ => hstrict κ) N z a b hat hsb hsep
  let c : ∀ _ : Fin k, ℝ × ℝ → XD := fun i p => continuumMetricPoint p.1 p.2 (t i) (s i) (hts i)
  have hc : ∀ i, Continuous (c i) := by
    intro i
    unfold c continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
    · exact continuous_const
  have hproc := slab_evaluation_process_independent Q hfinite (fun _ : Fin k => ℝ × ℝ) c t s
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) hsep
  exact slab_continuous_fields_independent Q (fun _ : Fin k => ℝ × ℝ)
    (fun i => ⟨c i, hc i⟩) hproc

/-- **Third clause of DOV Definition 10.1 for subsequential limits**: the metric
composition law holds almost surely, with an attained maximizer. -/
theorem blpp_limit_metric_composition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (Q : ProbabilityMeasure C(XD, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → XD),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(XD, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) Q.toMeasure) :
    ∀ᵐ g ∂Q.toMeasure, ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (∀ z : ℝ, g (continuumMetricPoint x z t r htr) +
        g (continuumMetricPoint z y r s hrs) ≤
        g (continuumMetricPoint x y t s (htr.trans hrs))) ∧
      ∃ z : ℝ, g (continuumMetricPoint x z t r htr) +
        g (continuumMetricPoint z y r s hrs) =
        g (continuumMetricPoint x y t s (htr.trans hrs)) := by
  filter_upwards [brownian_limit_metric_composition μ W hW hind Q φ hφ hlim] with g hg
  intro x y t r s htr hrs
  obtain ⟨z, hmax, heq⟩ := hg x y t r s htr hrs
  exact ⟨fun w => (hmax w).trans_eq heq.symm, z, heq.symm⟩

/-- **DOV Theorem 11.1, limit identification.** Every finite-dimensional limit `Q` of the
padded Brownian readouts along a strictly increasing subsequence satisfies the three clauses
of DOV Definition 10.1 with any Airy sheet law `σ`. -/
theorem blpp_limit_isContinuumLandscapeLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ)
    (Q : ProbabilityMeasure C(XD, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → XD),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(XD, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) Q.toMeasure) :
    IsContinuumLandscapeLaw σ Q :=
  ⟨blpp_limit_slab_law μ W hW hind σ hσ Q φ hφ hlim,
    blpp_limit_slab_independent μ W hW hind Q φ hφ hlim,
    blpp_limit_metric_composition μ W hW hind Q φ hφ hlim⟩

/-- Every such subsequential limit is the directed landscape law. -/
theorem blpp_limit_eq_directedLandscape {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    (Q : ProbabilityMeasure C(XD, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → XD),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(XD, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) Q.toMeasure) :
    Q = P := by
  obtain ⟨σ, hσ, hPσ⟩ := hP
  exact continuumLandscapeLawInterface_unique σ Q P
    (blpp_limit_isContinuumLandscapeLaw μ W hW hind σ hσ Q φ hφ hlim) hPσ

end KPZIdentification.BLPPLandscape

end
