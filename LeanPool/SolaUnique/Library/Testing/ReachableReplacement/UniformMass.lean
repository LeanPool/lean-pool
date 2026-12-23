/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Uniform mass of weak-* convergent smooth densities

On an open set `Ω ⊆ ℝⁿ` with the subtype measure, smooth compactly supported densities `g j`
whose integrals against every `ψ ∈ C₀(Ω)` converge have uniformly bounded `L¹(Ω)` masses
`PLaplace.Testing.uniformMass_of_densityWeakStar`. No sign, regularity or tightness of the
limit is used.

The functional `ψ ↦ ∫ g ψ` on `C₀(X)` defined by an integrable density `g` is
`PLaplace.Testing.RR1_densityFunctional`; for continuous compactly supported `g` its norm is
`∫ |g|` (`PLaplace.Testing.RR1_norm_densityFunctional`), tested with `g / (|g| + ε)` as `ε ↓ 0`.
Banach–Steinhaus on the complete space `C₀(Ω)` then bounds these norms uniformly.
-/

public section

section RR1Helpers

open MeasureTheory Filter Topology
open scoped ZeroAtInfty

namespace PLaplace.Testing

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- An integrable density times a function in `C₀(X)` is integrable. -/
theorem RR1_integrable_mul {ν : Measure X} {g : X → ℝ} (hg : Integrable g ν) (ψ : C₀(X, ℝ)) :
    Integrable (fun y => g y * ψ y) ν :=
  hg.mul_bdd ψ.continuous.aestronglyMeasurable
    (ae_of_all _ fun y => ψ.toBCF.norm_coe_le_norm y)

/-- The functional `ψ ↦ ∫ g ψ dν` on `C₀(X)` defined by an integrable density `g`. -/
@[expose] noncomputable def RR1_densityFunctional (ν : Measure X) (g : X → ℝ) (hg : Integrable g
    ν) :
    C₀(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ y, g y * ψ y ∂ν
      map_add' := fun ψ φ => by
        simp only [add_apply, mul_add]
        exact integral_add (RR1_integrable_mul hg ψ) (RR1_integrable_mul hg φ)
      map_smul' := fun c ψ => by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1
        ext y
        ring }
    (∫ y, |g y| ∂ν) fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ y, g y * ψ y ∂ν‖ ≤ ∫ y, |g y| * ‖ψ‖ ∂ν := by
            refine norm_integral_le_of_norm_le (hg.norm.mul_const ‖ψ‖) (ae_of_all _ fun y => ?_)
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (ψ.toBCF.norm_coe_le_norm y) (abs_nonneg _)
        _ = (∫ y, |g y| ∂ν) * ‖ψ‖ := integral_mul_const _ _

/-- The density functional evaluated at `ψ` is `∫ g ψ dν`. -/
theorem RR1_densityFunctional_apply (ν : Measure X) (g : X → ℝ) (hg : Integrable g ν)
    (ψ : C₀(X, ℝ)) : RR1_densityFunctional ν g hg ψ = ∫ y, g y * ψ y ∂ν :=
  rfl

/-- The norm of the density functional is the `L¹` mass of a continuous compactly supported
density: `‖ψ ↦ ∫ g ψ‖ = ∫ |g|`. -/
theorem RR1_norm_densityFunctional (ν : Measure X) {g : X → ℝ} (hg : Integrable g ν)
    (hc : Continuous g) (hs : HasCompactSupport g) :
    ‖RR1_densityFunctional ν g hg‖ = ∫ y, |g y| ∂ν := by
  refine le_antisymm
    (LinearMap.mkContinuous_norm_le _ (integral_nonneg fun y => abs_nonneg _) _) ?_
  -- the test functions `ψ_ε = g / (|g| + ε)`
  have hψ : ∀ ε : ℝ, 0 < ε → ∃ ψ : C₀(X, ℝ), ‖ψ‖ ≤ 1 ∧ ∀ y, ψ y = g y / (|g y| + ε) := by
    intro ε hε
    have hcont : Continuous fun y => g y / (|g y| + ε) :=
      hc.div (hc.abs.add continuous_const) fun y => by positivity
    have hsupp : HasCompactSupport fun y => g y / (|g y| + ε) :=
      hs.mono fun y hy => by
        simp only [Function.mem_support] at hy ⊢
        intro h0
        exact hy (by rw [h0, zero_div])
    refine ⟨⟨⟨fun y => g y / (|g y| + ε), hcont⟩, hsupp.is_zero_at_infty⟩, ?_, fun y => rfl⟩
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun y => ?_
    change ‖g y / (|g y| + ε)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < |g y| + ε)]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hlim : Tendsto (fun ε => ∫ y, g y * (g y / (|g y| + ε)) ∂ν) (𝓝[>] 0)
      (𝓝 (∫ y, |g y| ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => |g y|) ?_ ?_ hg.abs ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hc.mul (hc.div (hc.abs.add continuous_const) fun y =>
        (add_pos_of_nonneg_of_pos (abs_nonneg (g y)) hε).ne')).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < |g y| + ε)]
      exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by positivity)).2 (by linarith))
    · refine ae_of_all _ fun y => ?_
      by_cases hy : g y = 0
      · simp [hy]
      · have hne : |g y| + 0 ≠ 0 := by simpa using hy
        have hca : ContinuousAt (fun ε : ℝ => g y * (g y / (|g y| + ε))) 0 :=
          continuousAt_const.mul (continuousAt_const.div
            (continuousAt_const.add continuousAt_id) hne)
        have hval : g y * (g y / (|g y| + 0)) = |g y| := by
          have ha : |g y| ≠ 0 := by simpa using hne
          rw [add_zero, mul_div_assoc', ← abs_mul_abs_self, mul_self_div_self]
        have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) hca.tendsto
        rwa [hval] at h
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨ψ, hψ1, hψe⟩ := hψ ε hε
  calc ∫ y, g y * (g y / (|g y| + ε)) ∂ν = RR1_densityFunctional ν g hg ψ := by
        rw [RR1_densityFunctional_apply]
        simp only [hψe]
    _ ≤ ‖RR1_densityFunctional ν g hg ψ‖ := Real.le_norm_self _
    _ ≤ ‖RR1_densityFunctional ν g hg‖ * ‖ψ‖ := (RR1_densityFunctional ν g hg).le_opNorm ψ
    _ ≤ ‖RR1_densityFunctional ν g hg‖ * 1 := by gcongr
    _ = ‖RR1_densityFunctional ν g hg‖ := mul_one _

end PLaplace.Testing

end RR1Helpers

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty

namespace PLaplace.Testing

/-- If smooth compactly supported densities `g j dx` converge to a finite signed Radon measure `μ`
on `C₀(Ω)`, their `L¹(Ω)` masses are uniformly bounded. -/
theorem uniformMass_of_densityWeakStar {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (g : ℕ → (Fin n → ℝ) → ℝ) (hgt : ∀ j, Problem.dirichlet.IsSmoothTest Ω (g j))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hμ : μ.toJordanDecomposition.posPart.Regular ∧ μ.toJordanDecomposition.negPart.Regular)
    (hg : (∀ j, Integrable (fun y : ↥(Problem.dirichlet.carrier Ω) => g j y)
        (Measure.comap Subtype.val volume)) ∧
      ∀ ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ y, g j y * ψ y ∂(Measure.comap Subtype.val volume)) atTop
          (𝓝 (∫ᵛ y, ψ y ∂<•μ))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M := by
  -- the regularity of the Jordan parts of `μ` is not needed
  obtain ⟨-, -⟩ := hμ
  have hmeas : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  have hcont : ∀ j, Continuous fun y : ↥(Problem.dirichlet.carrier Ω) => g j y := fun j =>
    (hgt j).1.continuous.comp continuous_subtype_val
  have hsupp : ∀ j, HasCompactSupport fun y : ↥(Problem.dirichlet.carrier Ω) => g j y := by
    intro j
    obtain ⟨-, hcs, hsub⟩ := hgt j
    refine HasCompactSupport.intro (K := Subtype.val ⁻¹' tsupport (g j)) ?_ fun y hy => ?_
    · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
      change IsCompact ((Ω : Set (Fin n → ℝ)) ∩ tsupport (g j))
      rw [Set.inter_eq_right.mpr hsub]
      exact hcs
    · exact image_eq_zero_of_notMem_tsupport hy
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun j =>
      RR1_densityFunctional (Measure.comap Subtype.val volume)
        (fun y : ↥(Problem.dirichlet.carrier Ω) => g j y) (hg.1 j)) fun ψ => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (hg.2 ψ))
    exact ⟨C, fun j => hC _ ⟨j, rfl⟩⟩
  refine ⟨max C 0, le_max_right _ _, fun j => ?_⟩
  calc ∫ x in (Ω : Set (Fin n → ℝ)), |g j x|
      = ∫ y : ↥(Problem.dirichlet.carrier Ω), |g j y| ∂(Measure.comap Subtype.val volume) :=
        (integral_subtype_comap hmeas fun x => |g j x|).symm
    _ = _ := (RR1_norm_densityFunctional _ (hg.1 j) (hcont j) (hsupp j)).symm
    _ ≤ C := hC j
    _ ≤ max C 0 := le_max_left _ _

end PLaplace.Testing

end
