/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Proof.PositiveWord.PrefixTubes
public import LeanPool.Hilbert16.Proof.Geometry.SourceLabeling
public import LeanPool.Hilbert16.Proof.Geometry.CompatibleHostPassages
public import LeanPool.Hilbert16.Proof.PositiveWord.IdentityPadding
public import LeanPool.Hilbert16.Analysis.ScaledComposition
public import LeanPool.Hilbert16.Analysis.BoundaryScaleFactors
public import LeanPool.Hilbert16.Analysis.ScaledGapTargets
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.UniformLegalTube
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles
public import LeanPool.Hilbert16.Proof.Geometry.Perturbations
public import LeanPool.Hilbert16.Proof.Geometry.FullRank
public import LeanPool.Hilbert16.Proof.Geometry.SectionGapRegularity
public import LeanPool.Hilbert16.Proof.Geometry.FirstReturnTube
public import LeanPool.Hilbert16.Proof.Geometry.FirstReturnWitnesses
public import LeanPool.Hilbert16.Analysis.ParameterGapInverse
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Proof.ScalarCalibration
public import LeanPool.Hilbert16.Analysis.FiniteC1Composition
public import LeanPool.Hilbert16.Proof.Geometry.GapDerivativeEquiv
public import LeanPool.Hilbert16.Analysis.NormalizedMultiplierLimits
public import LeanPool.Hilbert16.Analysis.RescaledPassageC1
public import LeanPool.Hilbert16.Proof.Geometry.NormalizedPassagePrefixes

/-!
# Simultaneous realization of a word by one source host

Section 7 of [Liu, Qin and Sun](https://arxiv.org/abs/2611.37789)
describes the normalization and passage from local transitions to a first return.
Upstream proof-plan node `G11_SimultaneousReturn`.

Corners and gaps use the existing zero-based `Edge s`. Boundary coordinates use the
natural numbers `0,…,S`: corner `k` takes boundary `k` to boundary `k+1`, so its gap
is scaled by the latter boundary scale. Both boundary zero and boundary S are the
same last-edge section. All ODE, gap and passage predicates are the existing ones.

`simultaneousReturn` constructs the geometry and dynamics in the witness specification
from the input word.
-/

@[expose] public section

noncomputable section

namespace Hilbert16
namespace SimultaneousReturn

open Set Filter HostSourceFamily HostCyclicPassage
open scoped Topology

/-- Identity padding in traversal order, source §2.4, line 255.
The caller supplies `W.length ≤ S`; the empty word is allowed. -/
def paddedWord (s : ℕ) (W : PositiveWord) : PositiveWord :=
  W ++ List.replicate (ChebyshevGeometry.size s - W.length)
    ⟨0, 1, 1, zero_lt_one, zero_lt_one⟩

/-- The zero-based padded segment, source §2.4. The identity default only totalizes
the function beyond the padded word; all geometric uses have index less than S. -/
def segment (s : ℕ) (W : PositiveWord) (k : ℕ) : PowerSegment :=
  (paddedWord s W).getD k ⟨0, 1, 1, zero_lt_one, zero_lt_one⟩

/-- The nominal exponent at boundary k, source §2.4: the product of the first k
nominal ratios. In particular this does not include the varying last-ratio parameter. -/
def gamma (s : ℕ) (W : PositiveWord) (k : ℕ) : ℝ :=
  PositiveWord.exponentProduct ((paddedWord s W).take k)

/-- The physical boundary scale from source §2.4, with parameter-dependent positive
factors rho. Only positive sigma and boundaries `0,…,S` have geometric meaning. -/
def scale (s : ℕ) (W : PositiveWord) (rho : ℝ → ℕ → ℝ) (tau : ℝ → ℝ)
    (σ : ℝ) (k : ℕ) : ℝ :=
  rho (tau σ) k * Real.rpow σ (gamma s W k)

variable {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
  {D : HostSectionGaps.Data d T} {N : Neighborhoods D}

/-- The actual corner/edge passage in the scaled input and output coordinates,
source §2.4. The splitting translation is part of `R.passage`, not added separately. -/
def normalizedSegment (W : PositiveWord) (R : TransitionMaps D N)
    (rho : ℝ → ℕ → ℝ) (tau : ℝ → ℝ) (q : ℝ → Edge s → ℝ)
    (σ : ℝ) (k : Edge s) (x : ℝ) : ℝ :=
  R.passage k (q σ, tau σ) (scale s W rho tau σ k.val * x) /
    scale s W rho tau σ (k.val + 1)

/-- An actual prefix read in its boundary chart, source §2.4. The physical input
is sigma*x. Thus closure of the last scale makes the final map a coordinate conjugacy.
This reuses `prefixValue` and does not introduce another composition convention. -/
def normalizedPrefix (W : PositiveWord) (R : TransitionMaps D N)
    (rho : ℝ → ℕ → ℝ) (tau : ℝ → ℝ) (q : ℝ → Edge s → ℝ)
    (σ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  prefixValue R (q σ, tau σ) (σ * x) k / scale s W rho tau σ k

/-- All witnesses for the simultaneous source realization, §2.4, lines 269–280.

This is a specification, with no chosen data or existence axiom. `source` contains the
actual Chebyshev geometry and explicit polynomial construction. `gaps` contains actual
separatrix hits; `transitions` contains trajectories of that same polynomial field.
The compact section tubes may differ, including the first and last. Uniform C¹ limits
are stated separately for values and ordinary spatial derivatives, and the open-domain
clauses make those derivatives meaningful even when `lower = upper`.

`gammaMin` is exactly the minimum over boundaries 1 through S: it is both a lower
bound and attained. The small-q estimate has no tau term. The functions q and tau
are not required to be differentiable in sigma. The calibration used to construct
them is the continuous-only approximate calibration, as detailed in the theorem proof.

The final return has explicit trajectory and time witnesses on one fixed open input
neighborhood for all sufficiently small sigma. Avoidance in `IsFirstReturn` refers to
the entire physical section. No invariant-input-interval or bounded-flight-time clause
is included. Embeddedness and transversality are already properties of `gaps.localData`.
-/
structure Realization (s : ℕ) (W : PositiveWord) (lower upper : ℝ) where
  /-- Source geometry and polynomial formulas; chosen, not assumed by the theorem. -/
  source : HostSourceFamily.Data s
  ratio_eq : ∀ k : Edge s, source.ratio k = (segment s W k.val).nu
  /-- Positive concentration strength for the source vector field. -/
  T : ℝ
  T_pos : 0 < T
  /-- Section and gap data for the chosen source. -/
  gaps : HostSectionGaps.Data source T
  /-- Separated neighborhoods that support the transitions. -/
  neighborhoods : Neighborhoods gaps
  /-- Cyclic transitions and their actual trajectory witnesses. -/
  transitions : TransitionMaps gaps neighborhoods
  degree_bound : ∀ (q : Edge s → ℝ) (τ : ℝ) (i : Fin 2),
    (HostSourceFamily.polynomialField source T q τ i).totalDegree ≤ 20 * s
  /-- One scale threshold and one ratio neighborhood, both chosen before sigma. -/
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  epsilon_lt_one : epsilon < 1
  /-- Radius of the common interval for ratio perturbations. -/
  delta : ℝ
  delta_pos : 0 < delta
  /-- Ratio perturbation of the final corner as a function of scale. -/
  tau : ℝ → ℝ
  /-- Other source parameters as functions of scale. -/
  q : ℝ → Edge s → ℝ
  tau_tendsto : Tendsto tau (𝓝[>] (0 : ℝ)) (𝓝 0)
  q_tendsto : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0)
  tau_mem : ∀ σ ∈ Ioo 0 epsilon, tau σ ∈ Ioo (-delta) delta
  parameters_mem : ∀ σ ∈ Ioo 0 epsilon, (q σ, tau σ) ∈ gaps.parameters
  ratio_positive : ∀ σ ∈ Ioo 0 epsilon, ∀ k : Edge s,
    0 < HostSourceFamily.perturbedRatio source (tau σ) k
  /-- Section factors are continuous and positive on one ratio neighborhood. -/
  rho : ℝ → ℕ → ℝ
  rho_continuous : ∀ k ≤ ChebyshevGeometry.size s,
    ContinuousOn (fun τ ↦ rho τ k) (Ioo (-delta) delta)
  rho_positive : ∀ τ ∈ Ioo (-delta) delta, ∀ k ≤ ChebyshevGeometry.size s, 0 < rho τ k
  rho_initial : ∀ τ ∈ Ioo (-delta) delta, rho τ 0 = 1
  rho_final : ∀ τ ∈ Ioo (-delta) delta, rho τ (ChebyshevGeometry.size s) = 1
  gamma_initial : gamma s W 0 = 1
  gamma_step : ∀ k : Edge s,
    gamma s W (k.val + 1) = (segment s W k.val).nu * gamma s W k.val
  gamma_final : gamma s W (ChebyshevGeometry.size s) = 1
  gamma_positive : ∀ k ≤ ChebyshevGeometry.size s, 0 < gamma s W k
  /-- Minimum nominal exponent among noninitial boundaries. -/
  gammaMin : ℝ
  gammaMin_pos : 0 < gammaMin
  gammaMin_le : ∀ k : Edge s, gammaMin ≤ gamma s W (k.val + 1)
  gammaMin_attained : ∃ k : Edge s, gammaMin = gamma s W (k.val + 1)
  q_bound : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) q (fun σ ↦ Real.rpow σ gammaMin)
  /-- Every physical gap is solved exactly, including the final translation. -/
  gap_equations : ∀ σ ∈ Ioo 0 epsilon, ∀ k : Edge s,
    HostSectionGaps.gap gaps (q σ, tau σ) k =
      scale s W rho tau σ (k.val + 1) * (segment s W k.val).a
  scale_initial : ∀ σ ∈ Ioo 0 epsilon, scale s W rho tau σ 0 = σ
  scale_final : ∀ σ ∈ Ioo 0 epsilon,
    scale s W rho tau σ (ChebyshevGeometry.size s) = σ
  /-- Fixed positive compact section tubes with strict exact-prefix margins. -/
  tubeLower : ℕ → ℝ
  /-- Upper endpoint of each compact normalized section tube. -/
  tubeUpper : ℕ → ℝ
  tube_positive : ∀ k ≤ ChebyshevGeometry.size s, 0 < tubeLower k
  tube_nonempty_interior : ∀ k ≤ ChebyshevGeometry.size s, tubeLower k < tubeUpper k
  exact_margin : ∀ k ≤ ChebyshevGeometry.size s,
    MapsTo ((paddedWord s W).prefixEval k) (Icc lower upper)
      (Ioo (tubeLower k) (tubeUpper k))
  /-- Each normalized segment is a C¹ actual passage on a neighborhood of its tube. -/
  segment_regular : ∀ σ ∈ Ioo 0 epsilon, ∀ k : Edge s, ∃ V : Set ℝ,
    IsOpen V ∧ Icc (tubeLower k.val) (tubeUpper k.val) ⊆ V ∧
    ContDiffOn ℝ 1 (normalizedSegment W transitions rho tau q σ k) V ∧
    ∀ x ∈ V, ((q σ, tau σ), scale s W rho tau σ k.val * x) ∈ transitions.domain k
  segment_values : ∀ k : Edge s,
    TendstoUniformlyOn (fun σ ↦ normalizedSegment W transitions rho tau q σ k)
      (segment s W k.val).eval (𝓝[>] (0 : ℝ))
      (Icc (tubeLower k.val) (tubeUpper k.val))
  segment_derivatives : ∀ k : Edge s,
    TendstoUniformlyOn (fun σ ↦ deriv (normalizedSegment W transitions rho tau q σ k))
      (deriv (segment s W k.val).eval) (𝓝[>] (0 : ℝ))
      (Icc (tubeLower k.val) (tubeUpper k.val))
  /-- One fixed open input neighborhood works for all prefixes and all small sigma. -/
  inputDomain : Set ℝ
  inputDomain_open : IsOpen inputDomain
  inputDomain_contains : Icc lower upper ⊆ inputDomain
  prefix_regular : ∀ σ ∈ Ioo 0 epsilon, ∀ k ≤ ChebyshevGeometry.size s,
    ContDiffOn ℝ 1 (normalizedPrefix W transitions rho tau q σ k) inputDomain
  prefix_margin : ∀ σ ∈ Ioo 0 epsilon, ∀ k ≤ ChebyshevGeometry.size s,
    MapsTo (normalizedPrefix W transitions rho tau q σ k) inputDomain
      (Ioo (tubeLower k) (tubeUpper k))
  prefix_admissible : ∀ σ ∈ Ioo 0 epsilon, ∀ x ∈ inputDomain,
    IsAdmissible transitions (q σ, tau σ) (σ * x)
  prefix_values : ∀ k ≤ ChebyshevGeometry.size s,
    TendstoUniformlyOn (fun σ ↦ normalizedPrefix W transitions rho tau q σ k)
      ((paddedWord s W).prefixEval k) (𝓝[>] (0 : ℝ)) (Icc lower upper)
  prefix_derivatives : ∀ k ≤ ChebyshevGeometry.size s,
    TendstoUniformlyOn (fun σ ↦ deriv (normalizedPrefix W transitions rho tau q σ k))
      (deriv ((paddedWord s W).prefixEval k)) (𝓝[>] (0 : ℝ)) (Icc lower upper)
  /-- Times and paths of genuine first returns of the same frozen source field. -/
  returnTime : ℝ → ℝ → ℝ
  /-- First-return trajectory indexed by scale and normalized input. -/
  returnPath : ℝ → ℝ → ℝ → Hilbert16Target.Plane
  returnTime_regular : ∀ σ ∈ Ioo 0 epsilon, ContDiffOn ℝ 1 (returnTime σ) inputDomain
  returnTime_eq : ∀ σ ∈ Ioo 0 epsilon, ∀ x ∈ inputDomain,
    returnTime σ x = ∑ k : Edge s, transitions.flight k (q σ, tau σ)
      (prefixValue transitions (q σ, tau σ) (σ * x) k.val)
  first_return : ∀ σ ∈ Ioo 0 epsilon, ∀ x ∈ inputDomain,
    IsFirstReturn gaps (q σ, tau σ) (last s) (σ * x)
      (oneTurn transitions (q σ, tau σ) (σ * x)) (returnTime σ x) (returnPath σ x)
  return_conjugacy : ∀ σ ∈ Ioo 0 epsilon, ∀ x ∈ inputDomain,
    oneTurn transitions (q σ, tau σ) (σ * x) =
      σ * normalizedPrefix W transitions rho tau q σ (ChebyshevGeometry.size s) x
  return_values : TendstoUniformlyOn
    (fun σ ↦ normalizedPrefix W transitions rho tau q σ (ChebyshevGeometry.size s))
    W.eval (𝓝[>] (0 : ℝ)) (Icc lower upper)
  return_derivatives : TendstoUniformlyOn
    (fun σ ↦ deriv (normalizedPrefix W transitions rho tau q σ (ChebyshevGeometry.size s)))
    (deriv W.eval) (𝓝[>] (0 : ℝ)) (Icc lower upper)

end SimultaneousReturn

private theorem gammaStep {s : ℕ} (W : PositiveWord)
    (hlengthPad : (SimultaneousReturn.paddedWord s W).length = ChebyshevGeometry.size s)
    (k : HostSourceFamily.Edge s) :
    SimultaneousReturn.gamma s W (k.val + 1) =
      (SimultaneousReturn.segment s W k.val).nu * SimultaneousReturn.gamma s W k.val := by
  apply PositiveWord.exponentProduct_take_succ
  simpa only [hlengthPad] using k.isLt

private theorem minimumGamma {s : ℕ} (W : PositiveWord) : ∃ gammaMin : ℝ, 0 < gammaMin ∧
    (∀ k : HostSourceFamily.Edge s,
      gammaMin ≤ SimultaneousReturn.gamma s W (k.val + 1)) ∧
    ∃ k : HostSourceFamily.Edge s,
      gammaMin = SimultaneousReturn.gamma s W (k.val + 1) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image
    (Finset.univ : Finset (HostSourceFamily.Edge s))
    (fun k ↦ SimultaneousReturn.gamma s W (k.val + 1))
    ⟨HostSourceFamily.last s, Finset.mem_univ _⟩
  exact ⟨_, PositiveWord.exponentProduct_pos _, fun j ↦ hk j (Finset.mem_univ _), k, rfl⟩

private theorem exactPrefixFold {s : ℕ} (W : PositiveWord)
    (hlengthPad : (SimultaneousReturn.paddedWord s W).length = ChebyshevGeometry.size s)
    (k : ℕ) (hk : k ≤ ChebyshevGeometry.size s) (x : ℝ) :
    (SimultaneousReturn.paddedWord s W).prefixEval k x =
      (List.range k).foldl (fun y j ↦ (SimultaneousReturn.segment s W j).eval y) x :=
  PositiveWord.prefixEval_eq_range_fold _ _ _ (hlengthPad.symm ▸ hk) x

private theorem scaleEndpoints {s : ℕ} (W : PositiveWord)
    (hgammaFinal : SimultaneousReturn.gamma s W (ChebyshevGeometry.size s) = 1)
    (rho : ℝ → ℕ → ℝ) (tau : ℝ → ℝ) (σ : ℝ)
    (hfirst : rho (tau σ) 0 = 1)
    (hlast : rho (tau σ) (ChebyshevGeometry.size s) = 1) :
    SimultaneousReturn.scale s W rho tau σ 0 = σ ∧
    SimultaneousReturn.scale s W rho tau σ (ChebyshevGeometry.size s) = σ := by
  have hgammaInitial : SimultaneousReturn.gamma s W 0 = 1 := rfl
  simp only [SimultaneousReturn.scale, hgammaInitial, hgammaFinal,
    hfirst, hlast, Real.rpow_eq_pow, Real.rpow_one, one_mul, and_self]

private theorem returnConjugacy {s : ℕ} (W : PositiveWord)
    {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : HostCyclicPassage.Neighborhoods D}
    (R : HostCyclicPassage.TransitionMaps D N)
    (rho : ℝ → ℕ → ℝ) (tau : ℝ → ℝ) (q : ℝ → HostSourceFamily.Edge s → ℝ)
    (σ : ℝ) (hσ : σ ≠ 0)
    (hlast : SimultaneousReturn.scale s W rho tau σ (ChebyshevGeometry.size s) = σ)
    (x : ℝ) :
    HostCyclicPassage.oneTurn R (q σ, tau σ) (σ * x) =
      σ * SimultaneousReturn.normalizedPrefix W R rho tau q σ
        (ChebyshevGeometry.size s) x := by
  simp only [SimultaneousReturn.normalizedPrefix, hlast, mul_div_cancel₀ _ hσ,
    HostCyclicPassage.oneTurn]

private theorem solveScaledGaps {s : ℕ} (W : PositiveWord)
    {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T)
    (hopen : IsOpen D.parameters) (hzero : (0, 0) ∈ D.parameters)
    (hregular : ContDiffOn ℝ 1 (HostSectionGaps.gap D) D.parameters)
    (hslice : ∀ τ : ℝ, (0, τ) ∈ D.parameters → HostSectionGaps.gap D (0, τ) = 0)
    (hderiv : HasFDerivAt (fun q ↦ HostSectionGaps.gap D (q, 0))
      (HostSectionGaps.qDerivative D) 0)
    (hdet : (HostSectionGaps.jacobian D).det ≠ 0)
    (rho : ℝ → ℕ → ℝ) (tau : ℝ → ℝ)
    (hrho : ∀ k ≤ ChebyshevGeometry.size s, ContinuousAt (fun τ ↦ rho τ k) 0)
    (htau : Filter.Tendsto tau (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) :
    ∃ (q : ℝ → HostSourceFamily.Edge s → ℝ) (ε gammaMin : ℝ),
      0 < ε ∧ ε < 1 ∧ 0 < gammaMin ∧
      (∀ k : HostSourceFamily.Edge s,
        gammaMin ≤ SimultaneousReturn.gamma s W (k.val + 1)) ∧
      (∃ k : HostSourceFamily.Edge s,
        gammaMin = SimultaneousReturn.gamma s W (k.val + 1)) ∧
      Filter.Tendsto q (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) q (fun σ ↦ Real.rpow σ gammaMin) ∧
      ∀ σ ∈ Set.Ioo 0 ε, (q σ, tau σ) ∈ D.parameters ∧
        ∀ k : HostSourceFamily.Edge s, HostSectionGaps.gap D (q σ, tau σ) k =
          SimultaneousReturn.scale s W rho tau σ (k.val + 1) *
            (SimultaneousReturn.segment s W k.val).a := by
  obtain ⟨A, _, hA⟩ := HostSectionGaps.gapDerivativeEquiv D hderiv hdet
  have hslicemem : ∀ᶠ τ in nhds (0 : ℝ),
      ((0 : HostSourceFamily.Edge s → ℝ), τ) ∈ D.parameters :=
    (tendsto_const_nhds.prodMk_nhds Filter.tendsto_id).eventually (hopen.mem_nhds hzero)
  have hsliceEvent : ∀ᶠ τ in nhds (0 : ℝ), HostSectionGaps.gap D (0, τ) = 0 :=
    hslicemem.mono fun τ hτ ↦ hslice τ hτ
  obtain ⟨m, hm, hml, hma⟩ := minimumGamma W
  obtain ⟨q, ε, hε, hεone, hq, hrate, heq⟩ := scaled_gap_inverse
    (HostSectionGaps.gap D) D.parameters hopen hzero hregular hsliceEvent A hA
    (fun τ (k : HostSourceFamily.Edge s) ↦ rho τ (k.val + 1)) tau
    (fun k ↦ SimultaneousReturn.gamma s W (k.val + 1))
    (fun k ↦ (SimultaneousReturn.segment s W k.val).a) m
    (fun k ↦ hrho _ (Nat.succ_le_of_lt k.isLt)) htau hm hml
  exact ⟨q, ε, m, hε, hεone, hm, hml, hma, hq, hrate, heq⟩

private theorem perturbedRatioLimit {s : ℕ} (W : PositiveWord)
    (d : HostSourceFamily.Data s)
    (hratio : ∀ k : HostSourceFamily.Edge s,
      d.ratio k = (SimultaneousReturn.segment s W k.val).nu)
    (tau : ℝ → ℝ) (htau : Filter.Tendsto tau (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (k : HostSourceFamily.Edge s) :
    Filter.Tendsto (fun σ ↦ HostSourceFamily.perturbedRatio d (tau σ) k)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (SimultaneousReturn.segment s W k.val).nu) := by
  by_cases hk : k = HostSourceFamily.last s
  · simp only [HostSourceFamily.perturbedRatio, ite_eq_left hk, hratio]
    simpa only [add_zero] using tendsto_const_nhds.add htau
  · simp only [HostSourceFamily.perturbedRatio, ite_eq_right hk, hratio, add_zero]
    exact tendsto_const_nhds

private theorem normalizedMultiplierLimits {s : ℕ} (W : PositiveWord)
    (hlengthPad : (SimultaneousReturn.paddedWord s W).length = ChebyshevGeometry.size s)
    (hgammaFinal : SimultaneousReturn.gamma s W (ChebyshevGeometry.size s) = 1)
    (d : HostSourceFamily.Data s)
    (hratio : ∀ k : HostSourceFamily.Edge s,
      d.ratio k = (SimultaneousReturn.segment s W k.val).nu)
    (κ : HostSourceFamily.Edge s → HostSourceFamily.Parameters s → ℝ)
    (rho : ℝ → ℕ → ℝ) (tau : ℝ → ℝ) (q : ℝ → HostSourceFamily.Edge s → ℝ)
    (hκ : ∀ k, ContinuousAt (κ k) (0, 0)) (hκzero : ∀ k, 0 < κ k (0, 0))
    (hrho : ∀ k ≤ ChebyshevGeometry.size s, ContinuousAt (fun t ↦ rho t k) 0)
    (hrhozero : ∀ k ≤ ChebyshevGeometry.size s, 0 < rho 0 k)
    (hlast : ∀ t, rho t (ChebyshevGeometry.size s) = 1)
    (hrec : ∀ k : HostSourceFamily.Edge s, k ≠ HostSourceFamily.last s → ∀ t,
      rho t (k.val + 1) = κ k (0, t) * rho t k.val ^
        (SimultaneousReturn.segment s W k.val).nu /
          (SimultaneousReturn.segment s W k.val).c)
    (hq : Filter.Tendsto q (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (htau : Filter.Tendsto tau (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hcal : Filter.Tendsto (fun σ ↦
      (κ (HostSourceFamily.last s) (0, tau σ) *
        rho (tau σ) (HostSourceFamily.last s).val ^
          ((SimultaneousReturn.segment s W (HostSourceFamily.last s).val).nu + tau σ) /
        (SimultaneousReturn.segment s W (HostSourceFamily.last s).val).c) *
      σ ^ (SimultaneousReturn.gamma s W (HostSourceFamily.last s).val * tau σ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1)) :
    ∀ k : HostSourceFamily.Edge s,
      Filter.Tendsto (fun σ ↦ κ k (q σ, tau σ) *
        SimultaneousReturn.scale s W rho tau σ k.val ^
          HostSourceFamily.perturbedRatio d (tau σ) k /
        SimultaneousReturn.scale s W rho tau σ (k.val + 1))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (SimultaneousReturn.segment s W k.val).c) := by
  intro k
  by_cases hk : k = HostSourceFamily.last s
  · subst k
    have hlastval : (HostSourceFamily.last s).val + 1 = ChebyshevGeometry.size s := by
      simp only [HostSourceFamily.last, ChebyshevGeometry.size]
    have hclose : SimultaneousReturn.gamma s W (HostSourceFamily.last s).val *
        (SimultaneousReturn.segment s W (HostSourceFamily.last s).val).nu = 1 := by
      rw [mul_comm, ← gammaStep W hlengthPad (HostSourceFamily.last s), hlastval, hgammaFinal]
    simpa only [HostSourceFamily.perturbedRatio, ↓reduceIte, hratio,
      SimultaneousReturn.scale, hlastval, hlast, hgammaFinal,
      Real.rpow_eq_pow, Real.rpow_one, one_mul] using
      normalized_final_multiplier_tendsto (κ (HostSourceFamily.last s)) q
        (fun t ↦ rho t (HostSourceFamily.last s).val) tau _ _ _
        (hκ _) (hκzero _) (hrho _ (Nat.le_of_lt (HostSourceFamily.last s).isLt))
        (hrhozero _ (Nat.le_of_lt (HostSourceFamily.last s).isLt))
        (SimultaneousReturn.segment s W (HostSourceFamily.last s).val).c_pos
        hclose hq htau hcal
  · simpa only [HostSourceFamily.perturbedRatio, ite_eq_right hk, hratio, add_zero,
      SimultaneousReturn.scale, Real.rpow_eq_pow, hrec k hk, gammaStep W hlengthPad k] using
      normalized_nonfinal_multiplier_tendsto (κ k) q (fun t ↦ rho t k.val) tau
        (SimultaneousReturn.segment s W k.val).c
        (SimultaneousReturn.segment s W k.val).nu (SimultaneousReturn.gamma s W k.val)
        (hκ k) (hκzero k) (hrho _ (Nat.le_of_lt k.isLt))
        (hrhozero _ (Nat.le_of_lt k.isLt))
        (SimultaneousReturn.segment s W k.val).c_pos hq htau

private theorem normalizedSegmentLimits {s : ℕ} (W : PositiveWord)
    {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : HostCyclicPassage.Neighborhoods D}
    (R : HostCyclicPassage.TransitionMaps D N)
    (P : Set (HostSourceFamily.Parameters s))
    (κ : HostSourceFamily.Edge s → HostSourceFamily.Parameters s → ℝ)
    (error : HostSourceFamily.Edge s → HostSourceFamily.Parameters s → ℝ → ℝ)
    (rho : ℝ → ℕ → ℝ) (tau : ℝ → ℝ) (q : ℝ → HostSourceFamily.Edge s → ℝ)
    (k : HostSourceFamily.Edge s) (m M C η tStar : ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (hη : 0 < η) (htStar : 0 < tStar)
    (hdom : P ×ˢ Set.Ioo 0 tStar ⊆ R.domain k)
    (hexp : ∀ p ∈ P, ContDiffOn ℝ 1 (error k p) (Set.Ioo 0 tStar) ∧
      ∀ t ∈ Set.Ioo 0 tStar,
        R.passage k p t = HostSectionGaps.gap D p k +
          κ k p * t ^ HostSourceFamily.perturbedRatio d p.2 k * (1 + error k p t) ∧
        |error k p t| + t * |deriv (error k p) t| ≤ C * t ^ η)
    (hsmall : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (q σ, tau σ) ∈ P ∧
      0 < SimultaneousReturn.scale s W rho tau σ k.val ∧
      0 < SimultaneousReturn.scale s W rho tau σ (k.val + 1) ∧
      HostSectionGaps.gap D (q σ, tau σ) k =
        SimultaneousReturn.scale s W rho tau σ (k.val + 1) *
          (SimultaneousReturn.segment s W k.val).a)
    (hscale : Filter.Tendsto (fun σ ↦ SimultaneousReturn.scale s W rho tau σ k.val)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hcoefficient : Filter.Tendsto (fun σ ↦ κ k (q σ, tau σ) *
        SimultaneousReturn.scale s W rho tau σ k.val ^
          HostSourceFamily.perturbedRatio d (tau σ) k /
        SimultaneousReturn.scale s W rho tau σ (k.val + 1))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (SimultaneousReturn.segment s W k.val).c))
    (hexponent : Filter.Tendsto (fun σ ↦ HostSourceFamily.perturbedRatio d (tau σ) k)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (SimultaneousReturn.segment s W k.val).nu)) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ V : Set ℝ,
      IsOpen V ∧ Set.Icc m M ⊆ V ∧ V ⊆ Set.Ioi 0 ∧
      ∀ σ ∈ Set.Ioo 0 ε,
        ContDiffOn ℝ 1 (SimultaneousReturn.normalizedSegment W R rho tau q σ k) V ∧
        ∀ x ∈ V, ((q σ, tau σ), SimultaneousReturn.scale s W rho tau σ k.val * x) ∈
          R.domain k) ∧
    TendstoUniformlyOn (fun σ ↦ SimultaneousReturn.normalizedSegment W R rho tau q σ k)
      (SimultaneousReturn.segment s W k.val).eval (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (Set.Icc m M) ∧
    TendstoUniformlyOn (fun σ ↦ deriv (SimultaneousReturn.normalizedSegment W R rho tau q σ k))
      (deriv (SimultaneousReturn.segment s W k.val).eval)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Set.Icc m M) := by
  have hsmall' : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < SimultaneousReturn.scale s W rho tau σ k.val ∧
      SimultaneousReturn.scale s W rho tau σ (k.val + 1) ≠ 0 ∧
      HostSectionGaps.gap D (q σ, tau σ) k =
        SimultaneousReturn.scale s W rho tau σ (k.val + 1) *
          (SimultaneousReturn.segment s W k.val).a ∧
      ContDiffOn ℝ 1 (error k (q σ, tau σ)) (Set.Ioo 0 tStar) ∧
      ∀ t ∈ Set.Ioo 0 tStar,
        R.passage k (q σ, tau σ) t = HostSectionGaps.gap D (q σ, tau σ) k +
          κ k (q σ, tau σ) * Real.rpow t (HostSourceFamily.perturbedRatio d (tau σ) k) *
            (1 + error k (q σ, tau σ) t) ∧
        |error k (q σ, tau σ) t| + t * |deriv (error k (q σ, tau σ)) t| ≤
          C * Real.rpow t η := by
    filter_upwards [hsmall] with σ hσ
    simpa only [Real.rpow_eq_pow] using
      And.intro hσ.2.1 (And.intro hσ.2.2.1.ne' (And.intro hσ.2.2.2 (hexp _ hσ.1)))
  obtain ⟨⟨ε₀, hε₀, V, hVo, hIV, hVp, _, hV⟩, hv, hd⟩ := rescaled_passage_c1
    (SimultaneousReturn.segment s W k.val).a (SimultaneousReturn.segment s W k.val).c
    C (SimultaneousReturn.segment s W k.val).nu η tStar m M
    (fun σ ↦ SimultaneousReturn.scale s W rho tau σ k.val)
    (fun σ ↦ SimultaneousReturn.scale s W rho tau σ (k.val + 1))
    (fun σ ↦ κ k (q σ, tau σ)) (fun σ ↦ HostSourceFamily.perturbedRatio d (tau σ) k)
    (fun σ ↦ HostSectionGaps.gap D (q σ, tau σ) k)
    (fun σ ↦ R.passage k (q σ, tau σ)) (fun σ ↦ error k (q σ, tau σ))
    hm hmM (SimultaneousReturn.segment s W k.val).nu_pos hη htStar hscale
    (by simpa only [Real.rpow_eq_pow] using hcoefficient) hexponent hsmall'
  obtain ⟨ε₁, hε₁, hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsmall.mono fun _ h ↦ h.1)
  refine ⟨⟨min ε₀ ε₁, lt_min hε₀ hε₁, V, hVo, hIV, hVp, ?_⟩, hv, hd⟩
  intro σ hσ
  have hσ₀ : σ ∈ Set.Ioo 0 ε₀ := ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩
  have hσ₁ : σ ∈ Set.Ioo 0 ε₁ := ⟨hσ.1, hσ.2.trans_le (min_le_right _ _)⟩
  exact ⟨(hV σ hσ₀).2, fun x hx ↦ hdom ⟨hP hσ₁, (hV σ hσ₀).1 hx⟩⟩

private theorem normalizedPrefixLimits {s : ℕ} (W : PositiveWord)
    (hlengthPad : (SimultaneousReturn.paddedWord s W).length = ChebyshevGeometry.size s)
    (lower upper : ℝ)
    {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : HostCyclicPassage.Neighborhoods D}
    (R : HostCyclicPassage.TransitionMaps D N)
    (rho : ℝ → ℕ → ℝ) (tau : ℝ → ℝ) (q : ℝ → HostSourceFamily.Edge s → ℝ)
    (tubeLower tubeUpper : ℕ → ℝ)
    (htube : ∀ k < ChebyshevGeometry.size s, 0 < tubeLower k)
    (hscales : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      SimultaneousReturn.scale s W rho tau σ 0 = σ ∧
      ∀ k ≤ ChebyshevGeometry.size s, SimultaneousReturn.scale s W rho tau σ k ≠ 0)
    (hsegments : ∀ k : HostSourceFamily.Edge s,
      (∃ ε : ℝ, 0 < ε ∧ ∃ V : Set ℝ,
        IsOpen V ∧ Set.Icc (tubeLower k.val) (tubeUpper k.val) ⊆ V ∧ V ⊆ Set.Ioi 0 ∧
        ∀ σ ∈ Set.Ioo 0 ε,
          ContDiffOn ℝ 1 (SimultaneousReturn.normalizedSegment W R rho tau q σ k) V ∧
          ∀ x ∈ V, ((q σ, tau σ), SimultaneousReturn.scale s W rho tau σ k.val * x) ∈
            R.domain k) ∧
      TendstoUniformlyOn (fun σ ↦ SimultaneousReturn.normalizedSegment W R rho tau q σ k)
        (SimultaneousReturn.segment s W k.val).eval (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (Set.Icc (tubeLower k.val) (tubeUpper k.val)) ∧
      TendstoUniformlyOn (fun σ ↦ deriv (SimultaneousReturn.normalizedSegment W R rho tau q σ k))
        (deriv (SimultaneousReturn.segment s W k.val).eval)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Set.Icc (tubeLower k.val) (tubeUpper k.val)))
    (hmargin : ∀ k ≤ ChebyshevGeometry.size s,
      Set.MapsTo ((SimultaneousReturn.paddedWord s W).prefixEval k) (Set.Icc lower upper)
        (Set.Ioo (tubeLower k) (tubeUpper k))) :
    (∀ k ≤ ChebyshevGeometry.size s,
      TendstoUniformlyOn (fun σ ↦ SimultaneousReturn.normalizedPrefix W R rho tau q σ k)
        ((SimultaneousReturn.paddedWord s W).prefixEval k)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Set.Icc lower upper) ∧
      TendstoUniformlyOn (fun σ ↦ deriv (SimultaneousReturn.normalizedPrefix W R rho tau q σ k))
        (deriv ((SimultaneousReturn.paddedWord s W).prefixEval k))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Set.Icc lower upper)) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ, IsOpen U ∧ Set.Icc lower upper ⊆ U ∧
      ∀ σ ∈ Set.Ioo 0 ε,
        (∀ k ≤ ChebyshevGeometry.size s,
          ContDiffOn ℝ 1 (SimultaneousReturn.normalizedPrefix W R rho tau q σ k) U ∧
          Set.MapsTo (SimultaneousReturn.normalizedPrefix W R rho tau q σ k) U
            (Set.Ioo (tubeLower k) (tubeUpper k))) ∧
        ∀ x ∈ U, HostCyclicPassage.IsAdmissible R (q σ, tau σ) (σ * x)) ∧
    (∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k : HostSourceFamily.Edge s,
      ∃ V : Set ℝ, IsOpen V ∧ Set.Icc (tubeLower k.val) (tubeUpper k.val) ⊆ V ∧
        ContDiffOn ℝ 1 (SimultaneousReturn.normalizedSegment W R rho tau q σ k) V ∧
        ∀ x ∈ V, ((q σ, tau σ), SimultaneousReturn.scale s W rho tau σ k.val * x) ∈
          R.domain k) := by
  have hregular (k : ℕ) (hk : k < ChebyshevGeometry.size s) :
      ∃ V : Set ℝ, IsOpen V ∧ Set.Icc (tubeLower k) (tubeUpper k) ⊆ V ∧
        ContDiffOn ℝ 1 (SimultaneousReturn.segment s W k).eval V := by
    refine ⟨Set.Ioi 0, isOpen_Ioi, fun x hx ↦ (htube k hk).trans_le hx.1, ?_⟩
    intro x hx
    exact (contDiffAt_const.add (contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne (n := 1)
        (p := (SimultaneousReturn.segment s W k).nu) (ne_of_gt hx)))).contDiffWithinAt
  have hall : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k : HostSourceFamily.Edge s,
      ∃ V : Set ℝ, IsOpen V ∧ Set.Icc (tubeLower k.val) (tubeUpper k.val) ⊆ V ∧
        ContDiffOn ℝ 1 (SimultaneousReturn.normalizedSegment W R rho tau q σ k) V ∧
        ∀ x ∈ V, ((q σ, tau σ), SimultaneousReturn.scale s W rho tau σ k.val * x) ∈
          R.domain k := by
    apply Filter.eventually_all.mpr
    intro k
    obtain ⟨ε, hε, V, hVo, hIV, _, hV⟩ := (hsegments k).1
    exact Filter.Eventually.mono (Ioo_mem_nhdsGT hε) fun σ hσ ↦ ⟨V, hVo, hIV, hV σ hσ⟩
  have hF (k : ℕ) (hk : k ≤ ChebyshevGeometry.size s) :
      (fun x ↦ (List.range k).foldl (fun y j ↦ (SimultaneousReturn.segment s W j).eval y) x) =
        (SimultaneousReturn.paddedWord s W).prefixEval k :=
    funext fun x ↦ (exactPrefixFold W hlengthPad k hk x).symm
  obtain ⟨hlimits, hdomain⟩ := HostCyclicPassage.normalizedPassagePrefixes R
    (fun σ ↦ (q σ, tau σ)) (SimultaneousReturn.scale s W rho tau) lower upper
    tubeLower tubeUpper (fun k ↦ (SimultaneousReturn.segment s W k).eval) hscales hregular
    (hall.mono fun _ h k ↦ by
      obtain ⟨V, hVo, hIV, hregular, _⟩ := h k
      exact ⟨V, hVo, hIV, hregular⟩)
    (fun k ↦ (hsegments k).2.1) (fun k ↦ (hsegments k).2.2)
    (hall.mono fun _ h k x hx ↦ by
      obtain ⟨V, _, hIV, _, hdomain⟩ := h k
      exact hdomain x (hIV hx))
    (by intro k hk; simpa only [hF k hk, interior_Icc] using hmargin k hk)
  have hQ (σ : ℝ) (k : ℕ) :
      (fun x ↦ HostCyclicPassage.prefixValue R (q σ, tau σ) (σ * x) k /
        SimultaneousReturn.scale s W rho tau σ k) =
      SimultaneousReturn.normalizedPrefix W R rho tau q σ k := rfl
  simp only [hQ] at hlimits hdomain
  refine ⟨?_, ?_, hall⟩
  · intro k hk
    simpa only [hF k hk] using hlimits k hk
  · simpa only [interior_Icc] using hdomain

private theorem zeroSliceInterval {s : ℕ} (P : Set (HostSourceFamily.Parameters s))
    (hopen : IsOpen P) (hzero : (0, 0) ∈ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, ((0 : HostSourceFamily.Edge s → ℝ), t) ∈ P := by
  have hslice : Continuous (fun t : ℝ ↦ ((0 : HostSourceFamily.Edge s → ℝ), t)) :=
    continuous_const.prodMk continuous_id
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hslice.continuousAt.preimage_mem_nhds (hopen.mem_nhds hzero))
  refine ⟨δ, hδ, fun t ht ↦ hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr ht

private theorem indexOfCorner {s : ℕ} (k : HostSourceFamily.Edge s) :
    HostCyclicPassage.cornerIndex s k.val = k :=
  Fin.ext (Nat.mod_eq_of_lt k.isLt)

private theorem lastCornerValue (s : ℕ) :
    ChebyshevGeometry.size s - 1 = (HostSourceFamily.last s).val := by
  simp only [ChebyshevGeometry.size, HostSourceFamily.last]
  omega

private theorem nonfinalBoundary {s : ℕ} (k : HostSourceFamily.Edge s)
    (hk : k ≠ HostSourceFamily.last s) : k.val + 1 < ChebyshevGeometry.size s := by
  have hlt := k.isLt
  have hne : k.val ≠ (HostSourceFamily.last s).val := fun he ↦ hk (Fin.ext he)
  rw [← lastCornerValue] at hne
  omega

private theorem fullPaddedPrefix {s : ℕ} (W : PositiveWord)
    (h : (SimultaneousReturn.paddedWord s W).length = ChebyshevGeometry.size s)
    (heval : (SimultaneousReturn.paddedWord s W).eval = W.eval) :
    (SimultaneousReturn.paddedWord s W).prefixEval (ChebyshevGeometry.size s) = W.eval := by
  change PositiveWord.eval ((SimultaneousReturn.paddedWord s W).take
    (ChebyshevGeometry.size s)) = W.eval
  rw [← h, List.take_length]
  exact heval

/-- Every legal word of exponent product one and length at most `4s²+2` is the C¹
limit of genuine first returns of one source polynomial family of degree at most `20s`.

The normalization uses forward Dulac passages and continuous approximate calibration
as described in Section 7 of Liu, Qin and Sun.

The conclusion is nonemptiness of the explicit witness specification, not an implication
assuming a host, gap inverse, return map or asymptotic expansion. All sigma values share
one fixed finite T, one source geometry, and one system of sections and local transitions.
For each sigma all initial points use one polynomial field. Translations may be negative,
ratios may be below one, the word may be empty and the input interval may be a singleton.

Natural-language proof:

1. Append identity segments to length S. The padded value, legality and exponent product
   equal the original ones, also for the empty word. Apply C09 to the constant coefficient
   family and slightly enlarge the legal input interval. All finitely many exact prefixes
   have compact positive images. Choose the tube endpoints with strict margins around
   these images, still inside the positive domain of every next segment.

2. G01 supplies the exact Chebyshev Jordan contour and its cyclic labeling. Assign the
   padded nominal ratios using G03's positive interpolation, in the corrected forward
   direction. With the full edge samplers, G05 gives the explicit HostSourceFamily field
   and its degree bound. Only the last nominal ratio varies, by tau. First choose the
   T-independent signed charts supplied by G11_SectionGapRegularity. G08 gives its threshold
   for those charts. Fix one sufficiently large finite T for the whole limit.

3. Instantiate G11_SectionGapRegularity at that T, retaining the chosen parametrizations
   and coordinates when shortening sections. It supplies their moving stable centers and
   actual gap map, jointly C¹ and zero on the whole q=0 slice. G08 applies to these same
   charts; regular coordinate changes also preserve rank. Apply G11_ParameterGapInverse:
   there is one inverse
   q=Q(d,tau), Q(0,tau)=0, with norm at most C*norm(d), uniformly for small tau.

4. On a common compact parameter neighborhood, G09 and G11_SectionGapRegularity give
   R_k(t;p)=Delta_k(p)+kappa_k(p)*t^(nu_k(tau))*(1+e_k(t;p)). The coefficients are positive
   and continuous and the common bound is |e|+t*|e'| ≤ C*t^eta, eta>0. These are actual
   transitions of the source field in the matched charts. Make the section and neighborhood
   shrinkings required by G11_FirstReturnTube here. Its unchanged hit coordinates preserve
   the gaps. On these smaller neighborhoods take the incoming regular passage, the forward
   corner exit and the outgoing regular passage. Local ODE uniqueness and transverse local
   hitting uniqueness identify these with the restrictions used for the expansion; retain
   their common maps and times. This compatibility must be established, not inferred from
   equality of the gap functions alone. The finite products gamma are
   positive, start at one and end at one; their recurrence is the stated gamma_step.

5. Set rho_0=1. For boundaries 1 through S-1, recursively set
   rho_(k+1)(tau)=kappa_k(0,tau)*rho_k(tau)^nu_k/c_k. Set rho_S=1 independently of this
   recursion. These factors are positive and continuous and hence bounded above and away
   from zero on a smaller closed tau interval. Put
   K(tau)=kappa_last(0,tau)*rho_(S-1)(tau)^(nu_last+tau)/c_last.

6. Apply the continuous-only clause of G10 with gamma_(S-1)>0. Choose
   tau(sigma)=-log(K(0))/(gamma_(S-1)*log(sigma)) for 0<sigma<epsilon<1, extending it
   arbitrarily elsewhere. Then tau tends to zero, the final ratio remains positive, and
   K(tau(sigma))*sigma^(gamma_(S-1)*tau(sigma))=K(tau(sigma))/K(0) tends to one.
   This requires no unique exact root or differentiability of K. If K(0)=1, tau is zero.

7. Define all scales by the displayed formula. Both endpoint scales equal sigma. Set the
   target gap on edge k to scale_(k+1)*a_k. The positive finite minimum gammaMin is attained.
   Bounded rho implies the target vector is O(sigma^gammaMin) and tends to zero. Substitute
   it and tau(sigma) into Q. The resulting q solves every actual gap equation exactly and
   is O(sigma^gammaMin), hence tends to zero. The zero-slice identity removes any tau term.

8. Divide each physical transition by its output scale. The translation is exactly a_k.
   For nonfinal k the leading coefficient is c_k*kappa_k(q,tau)/kappa_k(0,tau), which tends
   to c_k. For the last k multiply this by the residual factor in step 6, still tending
   to one. Positivity and continuity of kappa justify both ratios. The last exponent is
   nu_last+tau(sigma), and all others remain nominal.

9. Apply G11_RescaledPassageC1 on each fixed positive tube. It applies
   G11_RescaledSegmentC1 to the normalized weighted-error expression and identifies that
   expression with the actual normalized transition on a fixed open positive neighborhood.
   Equality there transfers spatial derivatives, also at tube endpoints and on singleton
   tubes. The physical inputs stay in the expansion interval and hence in the actual
   passage domain. The weighted bound handles ratios below one; no differentiation in
   sigma is used. Shrink epsilon for all finitely many segments.

10. Apply G11_FiniteC1Composition with the strict exact-prefix margins. Obtain convergence
    of every prefix and a fixed open input neighborhood, with every perturbed intermediate
    input in its positive compact tube. Telescope the positive boundary scales to identify
    these normalized compositions with normalizedPrefix. All physical inputs are therefore
    admissible for transitions of the same field. This also gives prefix regularity.

11. Apply G11_FirstReturnTube to the actual compatible passage chain. Choose its separated
    neighborhoods and small section bounds in the earlier common choices. All physical
    inputs eventually satisfy these bounds because their positive scales tend to zero and
    their normalized coordinates stay in fixed compacts. The glued trajectory has the
    finite positive sum of passage times and avoids the entire initial section before its
    endpoint. Local smooth hitting times give returnTime_regular on the open input domain;
    uniqueness makes these local choices agree. Retain these time and path witnesses.

12. Both ends use the same last-edge section, stable center and scale sigma. Thus the
    physical return at sigma*x equals sigma times the normalized final prefix. Identity
    padding identifies its limit with W and its derivative with deriv W. Take the minimum
    of the finitely many positive sigma thresholds and extend parameter functions outside
    it. This supplies every field of Realization. The final tube need not equal the first,
    and no self-map, periodicity or uniform flight-time bound is used.
-/
theorem simultaneousReturn (s : ℕ) (hs : 2 ≤ s) (W : PositiveWord)
    (hlength : W.length ≤ ChebyshevGeometry.size s) (lower upper : ℝ)
    (hlegal : W.LegalOnInterval lower upper) (hprod : W.exponentProduct = 1) :
    Nonempty (SimultaneousReturn.Realization s W lower upper) := by
  classical
  have padding := PositiveWord.identity_padding W (ChebyshevGeometry.size s) hlength
  have hlengthPad : (SimultaneousReturn.paddedWord s W).length =
      ChebyshevGeometry.size s := padding.1
  have hevalPad : (SimultaneousReturn.paddedWord s W).eval = W.eval := padding.2.1
  have hprodPad : (SimultaneousReturn.paddedWord s W).exponentProduct = 1 :=
    padding.2.2.1.trans hprod
  have hlegalPad : (SimultaneousReturn.paddedWord s W).LegalOnInterval lower upper :=
    ⟨hlegal.1, hlegal.2.1, (padding.2.2.2 _).mpr hlegal.2.2⟩
  have hgammaFinal : SimultaneousReturn.gamma s W (ChebyshevGeometry.size s) = 1 := by
    simpa only [SimultaneousReturn.gamma, ← hlengthPad, List.take_length] using hprodPad
  have hgammaPositive (k : ℕ) : 0 < SimultaneousReturn.gamma s W k :=
    PositiveWord.exponentProduct_pos _
  obtain ⟨labeling⟩ := HostSourceFamily.exists_labeling s hs
  let d : HostSourceFamily.Data s :=
    ⟨hs, labeling, fun k ↦ (SimultaneousReturn.segment s W k.val).nu,
      fun k ↦ (SimultaneousReturn.segment s W k.val).nu_pos⟩
  have hratio (k : HostSourceFamily.Edge s) :
      d.ratio k = (SimultaneousReturn.segment s W k.val).nu := rfl
  obtain ⟨sections, _, hpassages⟩ := compatibleHostPassages d
  obtain ⟨T, hT, hRank⟩ := fullRank d sections
  obtain ⟨D, N, R, r, εlocal, tStar, C, η, κ, error, hdata⟩ := hpassages T hT
  dsimp only at hdata
  obtain ⟨hsections, hDopen, hDzero, hr, hPD, _, hratios, hgapC, hslice,
    hgapderiv, hεlocal, htStar, htε, _, _, hη, _, hηratio, hdom, _, hκ, hexp, hlocal⟩ := hdata
  have hdet := (hRank T le_rfl D (fun k ↦ (hsections k).2)).2.2.2.1
  have hκzero (k : HostSourceFamily.Edge s) : 0 < κ k (0, 0) :=
    (hκ k).2 _ hDzero
  have hκat (k : HostSourceFamily.Edge s) : ContinuousAt (κ k) (0, 0) :=
    (hκ k).1.continuousAt (hDopen.mem_nhds hDzero)
  obtain ⟨δ, hδ, hδsub⟩ := zeroSliceInterval D.parameters hDopen hDzero
  have hzeroSlice : Continuous (fun t : ℝ ↦ ((0 : HostSourceFamily.Edge s → ℝ), t)) :=
    continuous_const.prodMk continuous_id
  have hδnh : Set.Ioo (-δ) δ ∈ nhds (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos hδ) hδ
  let κref : ℕ → ℝ → ℝ := fun k t ↦ κ (HostCyclicPassage.cornerIndex s k) (0, t)
  have hκrefC (k : ℕ) (_ : k < ChebyshevGeometry.size s) :
      ContinuousOn (κref k) (Set.Ioo (-δ) δ) :=
    (hκ _).1.comp hzeroSlice.continuousOn hδsub
  have hκrefP (k : ℕ) (_ : k < ChebyshevGeometry.size s) (t : ℝ)
      (ht : t ∈ Set.Ioo (-δ) δ) : 0 < κref k t := (hκ _).2 _ (hδsub t ht)
  let coefficients := fun k ↦ (SimultaneousReturn.segment s W k).c
  let ratios := fun k ↦ (SimultaneousReturn.segment s W k).nu
  let rho := boundaryScaleFactors (ChebyshevGeometry.size s) coefficients ratios κref
  have coefficientPositive (k : ℕ) (_ : k < ChebyshevGeometry.size s) : 0 < coefficients k :=
    (SimultaneousReturn.segment s W k).c_pos
  obtain ⟨hrhoC, hrhoP, hrho0, hrhoS, hrhoRec⟩ :=
    boundary_scale_factors _ coefficients ratios κref _ coefficientPositive hκrefC hκrefP
  have hrhoAt (k : ℕ) : ContinuousAt (fun t ↦ rho t k) 0 :=
    (hrhoC k).continuousAt hδnh
  have hrhoZero (k : ℕ) : 0 < rho 0 k := hrhoP 0 (mem_of_mem_nhds hδnh) k
  let K := fun t ↦ κref (ChebyshevGeometry.size s - 1) t *
    rho t (ChebyshevGeometry.size s - 1) ^
      ((SimultaneousReturn.segment s W (ChebyshevGeometry.size s - 1)).nu + t) /
        (SimultaneousReturn.segment s W (ChebyshevGeometry.size s - 1)).c
  let tau := fun σ ↦ -Real.log (K 0) /
    (SimultaneousReturn.gamma s W (ChebyshevGeometry.size s - 1) * Real.log σ)
  obtain ⟨_, _, htau, _, hcal, _⟩ := calibrated_boundary_factors
    (ChebyshevGeometry.size s) (by unfold ChebyshevGeometry.size; omega)
    coefficients ratios κref _ hδnh coefficientPositive
    (SimultaneousReturn.segment s W _).nu_pos hκrefC hκrefP _ (hgammaPositive _)
  change Filter.Tendsto tau _ _ at htau
  obtain ⟨q, εgap, gammaMin, hεgap, hεgap1, hminpos, hminle, hminatt,
    hq, hqbound, hgap⟩ := solveScaledGaps W D hDopen hDzero (hgapC.of_le (by simp))
      hslice hgapderiv hdet rho tau (fun k _ ↦ hrhoAt k) htau
  have hrec (k : HostSourceFamily.Edge s) (hk : k ≠ HostSourceFamily.last s) (t : ℝ) :
      rho t (k.val + 1) = κ k (0, t) * rho t k.val ^
        (SimultaneousReturn.segment s W k.val).nu /
          (SimultaneousReturn.segment s W k.val).c := by
    simpa only [κref, indexOfCorner] using hrhoRec k.val (nonfinalBoundary k hk) t
  have hcal' := hcal
  change Filter.Tendsto (fun σ ↦ K (tau σ) *
    σ ^ (SimultaneousReturn.gamma s W (ChebyshevGeometry.size s - 1) * tau σ)) _ _ at hcal'
  dsimp only [K, κref] at hcal'
  rw [lastCornerValue, indexOfCorner] at hcal'
  have hmult := normalizedMultiplierLimits W hlengthPad hgammaFinal d hratio κ rho tau q hκat hκzero
    (fun k _ ↦ hrhoAt k) (fun k _ ↦ hrhoZero k) hrhoS hrec hq htau hcal'
  have hparamLimit : Filter.Tendsto (fun σ ↦ (q σ, tau σ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : HostSourceFamily.Parameters s)) :=
    hq.prodMk_nhds htau
  have hPevent : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (q σ, tau σ) ∈ Metric.closedBall (0 : HostSourceFamily.Parameters s) r :=
    hparamLimit.eventually (Metric.closedBall_mem_nhds _ hr)
  have hbase : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      σ ∈ Set.Ioo 0 εgap ∧ tau σ ∈ Set.Ioo (-δ) δ ∧
      (q σ, tau σ) ∈ Metric.closedBall (0 : HostSourceFamily.Parameters s) r :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hεgap) ((htau.eventually hδnh).and hPevent)
  have hscalePos (σ : ℝ) (hσ : 0 < σ) (ht : tau σ ∈ Set.Ioo (-δ) δ) (k : ℕ) :
      0 < SimultaneousReturn.scale s W rho tau σ k :=
    mul_pos (hrhoP _ ht k) (Real.rpow_pos_of_pos hσ _)
  obtain ⟨tubeLower, tubeUpper, htubes⟩ :=
    PositiveWord.exists_prefix_tubes (SimultaneousReturn.paddedWord s W) lower upper hlegalPad
  have htubes' (k : ℕ) (hk : k ≤ ChebyshevGeometry.size s) := htubes k (hlengthPad.symm ▸ hk)
  have hsegments (k : HostSourceFamily.Edge s) := normalizedSegmentLimits W R
    (Metric.closedBall (0 : HostSourceFamily.Parameters s) r) κ error rho tau q k
    (tubeLower k.val) (tubeUpper k.val) C η tStar
    (htubes' k.val (Nat.le_of_lt k.isLt)).1
    (htubes' k.val (Nat.le_of_lt k.isLt)).2.1.le hη htStar
    (by
      intro z hz
      rw [hdom]
      exact ⟨hPD hz.1, hz.2.1, hz.2.2.trans htε⟩)
    (hexp k)
    (hbase.mono (fun σ hσ ↦ ⟨hσ.2.2, hscalePos σ hσ.1.1 hσ.2.1 _,
      hscalePos σ hσ.1.1 hσ.2.1 _, (hgap σ hσ.1).2 k⟩))
    (physical_scale_tendsto (fun t ↦ rho t k.val) tau _ (hrhoAt _) (hgammaPositive _) htau)
    (hmult k) (perturbedRatioLimit W d hratio tau htau k)
  have hscaleEnds (σ : ℝ) := scaleEndpoints W hgammaFinal rho tau σ (hrho0 _) (hrhoS _)
  have hscales : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      SimultaneousReturn.scale s W rho tau σ 0 = σ ∧
      ∀ k ≤ ChebyshevGeometry.size s, SimultaneousReturn.scale s W rho tau σ k ≠ 0 :=
    hbase.mono fun σ hσ ↦ ⟨(hscaleEnds σ).1,
      fun k _ ↦ (hscalePos σ hσ.1.1 hσ.2.1 k).ne'⟩
  obtain ⟨hprefixLimits, ⟨εprefix, hεprefix, U, hUopen, hIU, hprefix⟩, hsegEvent⟩ :=
    normalizedPrefixLimits W hlengthPad lower upper R rho tau q tubeLower tubeUpper
      (fun k hk ↦ (htubes' k hk.le).1)
      hscales hsegments (fun k hk ↦ (htubes' k hk).2.2)
  obtain ⟨εall, hεall, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hbase.and (hsegEvent.and (Ioo_mem_nhdsGT hεprefix)))
  let ε := min εall (1 / 2)
  have hε : 0 < ε := lt_min hεall (by norm_num)
  have hsmall (σ : ℝ) (hσ : σ ∈ Set.Ioo 0 ε) :=
    hall ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩
  have hadmissible : ∀ σ ∈ Set.Ioo 0 ε, ∀ x ∈ U,
      HostCyclicPassage.IsAdmissible R (q σ, tau σ) (σ * x) :=
    fun σ hσ ↦ (hprefix σ (hsmall σ hσ).2.2).2
  obtain ⟨returnTime, returnPath, htimeC, htimeEq, hreturn⟩ :=
    HostCyclicPassage.rescaledFirstReturnWitnesses R εlocal (fun k ↦ (hdom k).subset)
      hlocal (fun σ ↦ (q σ, tau σ)) (Set.Ioo 0 ε) U hadmissible
  refine ⟨{
    source := d
    ratio_eq := hratio
    T := T
    T_pos := hT
    gaps := D
    neighborhoods := N
    transitions := R
    degree_bound := fun q τ i ↦ (Perturbations.perturbations d).2.2.2.1 T τ q i
    epsilon := ε
    epsilon_pos := hε
    epsilon_lt_one := (min_le_right εall (1 / 2)).trans_lt (by norm_num)
    delta := δ
    delta_pos := hδ
    tau := tau
    q := q
    tau_tendsto := htau
    q_tendsto := hq
    tau_mem := fun σ hσ ↦ (hsmall σ hσ).1.2.1
    parameters_mem := fun σ hσ ↦ (hgap σ (hsmall σ hσ).1.1).1
    ratio_positive := ?_
    rho := rho
    rho_continuous := fun k _ ↦ hrhoC k
    rho_positive := fun t ht k _ ↦ hrhoP t ht k
    rho_initial := fun t _ ↦ hrho0 t
    rho_final := fun t _ ↦ hrhoS t
    gamma_initial := rfl
    gamma_step := gammaStep W hlengthPad
    gamma_final := hgammaFinal
    gamma_positive := fun k _ ↦ hgammaPositive k
    gammaMin := gammaMin
    gammaMin_pos := hminpos
    gammaMin_le := hminle
    gammaMin_attained := hminatt
    q_bound := hqbound
    gap_equations := fun σ hσ ↦ (hgap σ (hsmall σ hσ).1.1).2
    scale_initial := fun σ _ ↦ (hscaleEnds σ).1
    scale_final := fun σ _ ↦ (hscaleEnds σ).2
    tubeLower := tubeLower
    tubeUpper := tubeUpper
    tube_positive := fun k hk ↦ (htubes' k hk).1
    tube_nonempty_interior := fun k hk ↦ (htubes' k hk).2.1
    exact_margin := fun k hk ↦ (htubes' k hk).2.2
    segment_regular := fun σ hσ ↦ (hsmall σ hσ).2.1
    segment_values := fun k ↦ (hsegments k).2.1
    segment_derivatives := fun k ↦ (hsegments k).2.2
    inputDomain := U
    inputDomain_open := hUopen
    inputDomain_contains := hIU
    prefix_regular := fun σ hσ k hk ↦ ((hprefix σ (hsmall σ hσ).2.2).1 k hk).1
    prefix_margin := fun σ hσ k hk ↦ ((hprefix σ (hsmall σ hσ).2.2).1 k hk).2
    prefix_admissible := hadmissible
    prefix_values := fun k hk ↦ (hprefixLimits k hk).1
    prefix_derivatives := fun k hk ↦ (hprefixLimits k hk).2
    returnTime := returnTime
    returnPath := returnPath
    returnTime_regular := htimeC
    returnTime_eq := fun σ _ x _ ↦ htimeEq σ x
    first_return := hreturn
    return_conjugacy := fun σ hσ x _ ↦ returnConjugacy W R rho tau q σ hσ.1.ne'
      (hscaleEnds σ).2 x
    return_values := ?_
    return_derivatives := ?_
  }⟩
  · intro σ hσ k
    exact hη.trans (hηratio _ (hsmall σ hσ).1.2.2 k)
  · simpa only [fullPaddedPrefix W hlengthPad hevalPad] using
      (hprefixLimits (ChebyshevGeometry.size s) le_rfl).1
  · simpa only [fullPaddedPrefix W hlengthPad hevalPad] using
      (hprefixLimits (ChebyshevGeometry.size s) le_rfl).2

end Hilbert16
