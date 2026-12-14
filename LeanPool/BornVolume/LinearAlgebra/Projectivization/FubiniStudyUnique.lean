/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.LinearAlgebra.Projectivization.FubiniStudy
public import LeanPool.BornVolume.LinearAlgebra.Projectivization.UnitaryTransitive
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Instances.Matrix

/-!
# Uniqueness of the invariant probability measure on complex projective space

The unitary group acts jointly continuously on `ℙ ℂ (EuclideanSpace ℂ ι)`
(`Matrix.UnitaryGroup.instContinuousSMul_projectivization`), proved through the open quotient
map `Projectivization.mk'` and the continuity of matrix-vector multiplication. Joint continuity
gives joint measurability, which the Fubini argument for uniqueness needs.

## Main results

* `instContinuousSMul_projectivization`: joint continuity of the action.
* `fsMeasure_unique`: every `U(N)`-invariant probability measure on `ℂℙ^(N-1)` is
  `fsMeasure p₀`, for every base point `p₀`. In particular `fsMeasure p₀` does not depend on
  `p₀`.
-/

@[expose] public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace Matrix.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Joint continuity of the unitary action on `ℂℙ^(N-1)`.

The action `(U, p) ↦ U • p` is jointly continuous on
`Matrix.unitaryGroup ι ℂ × ℙ ℂ (EuclideanSpace ℂ ι)`. -/
instance instContinuousSMul_projectivization :
    ContinuousSMul (Matrix.unitaryGroup ι ℂ)
      (ℙ ℂ (EuclideanSpace ℂ ι)) where
  continuous_smul := by
    -- Open-quotient structure: id × mk' is an open quotient on G × V₀.
    rw [← (IsOpenQuotientMap.id.prodMap
            Projectivization.isOpenQuotientMap_mk').continuous_comp_iff]
    -- After the rewrite, the goal is:
    --   Continuous (fun (Uv : G × {v // v ≠ 0}) =>
    --     Uv.1 • Projectivization.mk' ℂ Uv.2)
    -- which by definitional unfolding (compHom action + mapEquiv +
    -- Projectivization.map_mk) equals
    --   Continuous (fun Uv => mk' ⟨(toEuclideanLin Uv.1.val) Uv.2.1, ...⟩).
    -- Compose continuous_mk' with subtype_mk on the matrix-vector-mul
    -- composition (which is jointly continuous in (M, v)).
    refine Projectivization.continuous_mk'.comp ?_
    refine Continuous.subtype_mk ?_ _
    -- Goal: Continuous (fun (Uv : G × {v // v ≠ 0}) =>
    --   (toEuclideanLin Uv.1.val) Uv.2.1)
    -- This is the WithLp.toLp ∘ (M *ᵥ ofLp) composition.
    change Continuous (fun (Uv : Matrix.unitaryGroup ι ℂ
                          × {v : EuclideanSpace ℂ ι // v ≠ 0}) =>
        WithLp.toLp 2 ((Uv.1.val : Matrix ι ι ℂ)
            *ᵥ (Uv.2.val.ofLp : ι → ℂ)))
    refine (PiLp.continuous_toLp _ _).comp ?_
    refine Continuous.matrix_mulVec ?_ ?_
    · -- Continuous (fun Uv => Uv.1.val) — subtype_val ∘ fst
      exact continuous_subtype_val.comp continuous_fst
    · -- Continuous (fun Uv => Uv.2.val.ofLp) — ofLp ∘ subtype_val ∘ snd
      exact (PiLp.continuous_ofLp _ _).comp
              (continuous_subtype_val.comp continuous_snd)

/-! ## Right-invariance of `unitaryHaarProb`

On a compact group, every Haar probability measure is both left- and
right-invariant. Mathlib gives left-invariance directly (via
`IsHaarMeasure`); we obtain right-invariance via Haar uniqueness:
the right-translate `Measure.map (· * g) unitaryHaarProb` is again a
Haar probability measure, hence equal to `unitaryHaarProb`.
-/

/-- `unitaryHaarProb` is right-invariant under group multiplication.

Proof: `Measure.map (· * g) unitaryHaarProb` is `IsHaarMeasure` (via
`isHaarMeasure_map_mul_right`, an instance) and `IsProbabilityMeasure`
(Mathlib's instance on a pushforward, which needs no measurability).
`unitaryHaarProb` itself is both. By Haar uniqueness on compact groups
(`isHaarMeasure_eq_of_isProbabilityMeasure`), the two measures coincide. -/
instance instIsMulRightInvariantUnitaryHaarProb (ι : Type*) [Fintype ι] [DecidableEq ι] :
    MeasureTheory.Measure.IsMulRightInvariant
      (unitaryHaarProb : MeasureTheory.Measure (Matrix.unitaryGroup ι ℂ)) where
  map_mul_right_eq_self g := by
    have : MeasureTheory.IsProbabilityMeasure
        (MeasureTheory.Measure.map (· * g)
          (unitaryHaarProb : MeasureTheory.Measure
            (Matrix.unitaryGroup ι ℂ))) :=
      inferInstance
    exact MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-! ## The Haar mass of `{U | U • p ∈ B}` does not depend on `p`

The Haar-measure mass of the set of unitaries mapping a fixed point
`p` into a target Borel set `B` is independent of `p`. By transitivity
(`UnitaryTransitive.lean`), any two base points are related by some unitary `V`;
by right-invariance of Haar measure, the right-translation by `V`
preserves the measure. -/

/-- For any Borel set `B ⊆ ℙ ℂ V` and any two base points
`p₀, p`, the Haar mass of the set `{U | U • p ∈ B}` equals that of
`{U | U • p₀ ∈ B}`.

Proof: take `V_p` with `V_p • p₀ = p` (from `IsPretransitive`, which
auto-includes `[Nonempty ι]` from the section variable). Then
`{U | U • p ∈ B} = (· * V_p) ⁻¹' {U | U • p₀ ∈ B}` by `smul_smul`.
Right-invariance of Haar measure gives the measure equality. -/
lemma haar_orbit_indicator_eq
    {B : Set (ℙ ℂ (EuclideanSpace ℂ ι))} (hB : MeasurableSet B)
    (p₀ p : ℙ ℂ (EuclideanSpace ℂ ι)) :
    unitaryHaarProb {U : Matrix.unitaryGroup ι ℂ | U • p ∈ B}
      = unitaryHaarProb {U : Matrix.unitaryGroup ι ℂ | U • p₀ ∈ B} := by
  -- Get a unitary V_p with V_p • p₀ = p via transitivity.
  obtain ⟨V_p, hV_p⟩ :=
    MulAction.exists_smul_eq (Matrix.unitaryGroup ι ℂ) p₀ p
  -- Set equality: {U | U • p ∈ B} = (· * V_p) ⁻¹' {U | U • p₀ ∈ B}.
  have h_set_eq :
      {U : Matrix.unitaryGroup ι ℂ | U • p ∈ B}
        = (· * V_p) ⁻¹' {U | U • p₀ ∈ B} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← hV_p, smul_smul]
  -- Measurability of the inner set (orbit map preimage of Borel).
  have h_S_meas :
      MeasurableSet {U : Matrix.unitaryGroup ι ℂ | U • p₀ ∈ B} :=
    orbit_map_measurable p₀ hB
  rw [h_set_eq, ← MeasureTheory.Measure.map_apply
        (continuous_mul_const V_p).measurable h_S_meas,
      MeasureTheory.map_mul_right_eq_self]

/-! ## Uniqueness of the `U(N)`-invariant probability measure

Main theorem: any U(N)-invariant probability measure on
`ℂℙ^(N-1)` equals `fsMeasure p₀` for any reference point `p₀`.

Proof via Fubini chain:

  μ B = ∫⁻ U, μ B ∂λ                          -- λ is prob
      = ∫⁻ U, ∫⁻ p, B.indicator 1 (U • p) ∂μ ∂λ  -- invariance of μ
      = ∫⁻ p, ∫⁻ U, B.indicator 1 (U • p) ∂λ ∂μ  -- Fubini swap
      = ∫⁻ p, ν B ∂μ                          -- haar_orbit_indicator_eq
      = ν B                                    -- μ is prob

where λ = `unitaryHaarProb`, ν = `fsMeasure p₀`.
-/

/-- **Uniqueness of the `U(N)`-invariant probability measure**
on `ℂℙ^(N-1)`: any invariant probability measure `μ` equals
`fsMeasure p₀`. (`[Nonempty ι]` is required by the implicit
transitivity-instance synthesis through `haar_orbit_indicator_eq`,
auto-included from the section variable.) -/
theorem fsMeasure_unique
    (p₀ : ℙ ℂ (EuclideanSpace ℂ ι))
    (μ : MeasureTheory.Measure (ℙ ℂ (EuclideanSpace ℂ ι)))
    [MeasureTheory.IsProbabilityMeasure μ]
    (hμ_inv : ∀ U : Matrix.unitaryGroup ι ℂ,
       MeasureTheory.Measure.map (fun p => U • p) μ = μ) :
    μ = fsMeasure p₀ := by
  apply MeasureTheory.Measure.ext
  intro B hB
  -- Joint measurability of (U, p) ↦ U • p, from the joint continuity of the action.
  have h_smul_meas : Measurable
      (fun Up : Matrix.unitaryGroup ι ℂ
            × ℙ ℂ (EuclideanSpace ℂ ι) => Up.1 • Up.2) :=
    continuous_smul.measurable
  -- Measurability of the indicator function `B.indicator (fun _ => 1)`.
  have h_ind_meas :
      Measurable (B.indicator (fun _ : ℙ ℂ (EuclideanSpace ℂ ι) =>
                                  (1 : ENNReal))) :=
    measurable_const.indicator hB
  -- The integrand f(U, p) := B.indicator 1 (U • p) is measurable (joint).
  have h_indicator_meas : Measurable
      (fun Up : Matrix.unitaryGroup ι ℂ
            × ℙ ℂ (EuclideanSpace ℂ ι) =>
        B.indicator (fun _ => (1 : ENNReal)) (Up.1 • Up.2)) :=
    h_ind_meas.comp h_smul_meas
  -- Inner integral over μ, with U fixed: equals μ B by invariance.
  have h_inner_mu (U : Matrix.unitaryGroup ι ℂ) :
      ∫⁻ p, B.indicator (fun _ => (1 : ENNReal)) (U • p) ∂μ = μ B := by
    have hcont : Measurable (fun p : ℙ ℂ (EuclideanSpace ℂ ι) => U • p) :=
      (continuous_const_smul U).measurable
    rw [← MeasureTheory.lintegral_map h_ind_meas hcont, hμ_inv U,
        MeasureTheory.lintegral_indicator_const hB 1, one_mul]
  -- fsMeasure p₀ in terms of unitaryHaarProb (unfold the def).
  have h_fubini_def : fsMeasure p₀ B
      = unitaryHaarProb {U : Matrix.unitaryGroup ι ℂ | U • p₀ ∈ B} := by
    change (MeasureTheory.Measure.map (orbitMap p₀) unitaryHaarProb) B = _
    rw [MeasureTheory.Measure.map_apply (orbit_map_measurable p₀) hB]
    rfl
  -- Inner integral over λ, with p fixed: equals fsMeasure p₀ B by haar_orbit_indicator_eq.
  have h_inner_haar (p : ℙ ℂ (EuclideanSpace ℂ ι)) :
      ∫⁻ U : Matrix.unitaryGroup ι ℂ,
          B.indicator (fun _ => (1 : ENNReal)) (U • p) ∂unitaryHaarProb
        = fsMeasure p₀ B := by
    have hcont : Measurable (fun U : Matrix.unitaryGroup ι ℂ => U • p) :=
      (orbit_map_continuous p).measurable
    rw [← MeasureTheory.lintegral_map h_ind_meas hcont,
        MeasureTheory.lintegral_indicator_const hB 1, one_mul,
        MeasureTheory.Measure.map_apply hcont hB]
    change unitaryHaarProb {U | U • p ∈ B} = fsMeasure p₀ B
    rw [haar_orbit_indicator_eq hB p₀ p, h_fubini_def]
  -- λ univ = 1 (probability measure).
  have h_lam_univ : unitaryHaarProb
      (Set.univ : Set (Matrix.unitaryGroup ι ℂ)) = 1 :=
    MeasureTheory.measure_univ
  -- μ univ = 1 (probability measure).
  have h_mu_univ : μ (Set.univ : Set (ℙ ℂ (EuclideanSpace ℂ ι))) = 1 :=
    MeasureTheory.measure_univ
  -- Compose the chain via Fubini.
  calc μ B
      = ∫⁻ _ : Matrix.unitaryGroup ι ℂ, μ B ∂unitaryHaarProb := by
            rw [MeasureTheory.lintegral_const, h_lam_univ, mul_one]
    _ = ∫⁻ U, ∫⁻ p, B.indicator (fun _ => (1 : ENNReal)) (U • p) ∂μ
            ∂unitaryHaarProb := by
            congr 1 with U
            exact (h_inner_mu U).symm
    _ = ∫⁻ p, ∫⁻ U, B.indicator (fun _ => (1 : ENNReal)) (U • p) ∂unitaryHaarProb ∂μ :=
            MeasureTheory.lintegral_lintegral_swap h_indicator_meas.aemeasurable
    _ = ∫⁻ _ : ℙ ℂ (EuclideanSpace ℂ ι), fsMeasure p₀ B ∂μ := by
            congr 1 with p
            exact h_inner_haar p
    _ = fsMeasure p₀ B := by
            rw [MeasureTheory.lintegral_const, h_mu_univ, mul_one]

end Matrix.UnitaryGroup
