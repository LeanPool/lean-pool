/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Density
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.Defs
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import LeanPool.SolaUnique.Library.Common.TestPairs

/-!
# Extension of a bounded test action to the zero-trace dual

`existsUnique_energyExtension`: a finite positive measure `μ` on the open `D` whose action on
smooth tests is bounded by `A` times the `W^{1,p}` norm of their graph classes extends to a
continuous linear functional `L` on `W^{1,p}_0(D)` with `‖L‖ ≤ A`, unique among all continuous
linear functionals representing `μ` on smooth tests (`RepresentsOnTests`).

The pairs `(φ, w)` of a smooth test and its
graph class form a submodule `EP3_pairs D p` of `((Fin n → ℝ) → ℝ) × W^{1,p}_0(D)`, on which
`(φ, w) ↦ ∫ φ dμ` is linear (`EP3_integralMap`). Working on pairs rather than on graph classes
makes well-definedness automatic; the bound `hA` then says `|∫ φ dμ| ≤ A ‖w‖` on every pair. The
projection `(φ, w) ↦ w` has dense range by `EP3_denseRange_proj`, and
`LinearMap.extendOfNorm` along it gives `L`. Its values on tests come from
`LinearMap.extendOfNorm_eq`; the bound `‖L‖ ≤ A` from `LinearMap.norm_extendOfNorm_apply_le` and
the operator-norm bound (`EP3_opNorm_le`); uniqueness from density and continuity
(`DenseRange.equalizer`, with `EP3_apply_proj_eq`).

The additive group of the test pairs (`EP3_addCommGroup`) and the normed-space structure of
`W^{1,p}_0(D)` in `EP3_opNorm_le` are passed explicitly, to keep instance synthesis
away from the transported structure of the frozen Sobolev space.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Capacity

section EP3Helpers

variable {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]

/-- The submodule of pairs `(φ, w)` of a smooth test and its graph class. -/
@[expose] def EP3_pairs : Submodule ℝ (((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p) :=
  PLaplace.smoothTestPairs D p


/-- Integration `(φ, w) ↦ ∫ φ dμ` on the test pairs. -/
@[expose] noncomputable def EP3_integralMap (μ : Measure D) [IsFiniteMeasure μ] :
    EP3_pairs D p →ₗ[ℝ] ℝ :=
  PLaplace.smoothTestPairIntegral D p μ

/-- The projection `(φ, w) ↦ w` on the test pairs. -/
@[expose] noncomputable def EP3_proj : EP3_pairs D p →ₗ[ℝ] zeroTraceSubspace D p :=
  PLaplace.smoothTestPairProj D p

theorem EP3_denseRange_proj (hp : 1 < p) : DenseRange (EP3_proj D p) := by
  intro w
  obtain ⟨φ, z, hz, hzw⟩ := exists_smooth_approx_zero hp D w
  refine mem_closure_of_tendsto hzw (Eventually.of_forall fun j => ?_)
  exact ⟨⟨(φ j, z j), hz j⟩, rfl⟩

theorem EP3_opNorm_le (L : zeroTraceSubspace D p →L[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ y, ‖L y‖ ≤ A * ‖y‖) : ‖L‖ ≤ A :=
  @ContinuousLinearMap.opNorm_le_bound ℝ ℝ _ ℝ _ _ _ _
    (zeroTraceSubspace D p).normedSpace _ (RingHom.id ℝ) L _ hA h

/-- The additive group structure of the test pairs, supplied explicitly so that
`LinearMap.extendOfNorm` does not synthesize it through the transported structure of the frozen
Sobolev space. -/
noncomputable abbrev EP3_addCommGroup : AddCommGroup (EP3_pairs D p) :=
  (EP3_pairs D p).addCommGroup

/-- A functional representing `μ` on smooth tests agrees with integration on the test pairs. -/
theorem EP3_apply_proj_eq (μ : Measure D) [IsFiniteMeasure μ]
    (L' : zeroTraceSubspace D p →L[ℝ] ℝ) (hL' : RepresentsOnTests D p μ L')
    (x : EP3_pairs D p) : L' (EP3_proj D p x) = EP3_integralMap D p μ x :=
  PLaplace.representsOnTests_apply_smoothTestPairProj D p μ L' hL' x

end EP3Helpers

/-- A finite positive measure `μ` on the open `D` whose action on smooth tests is bounded by
`A` times the `W^{1,p}` norm of their graph classes extends to a continuous linear functional on
`W^{1,p}_0(D)` of norm at most `A`, unique among all continuous linear functionals agreeing with
`μ` on smooth tests. -/
theorem existsUnique_energyExtension {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (μ : Measure D) [IsFiniteMeasure μ] (A : ℝ≥0)
    (hA : ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace D p),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (D : Set (Fin n → ℝ)) →
      (w : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp ((w : SobolevSpace D p).grad x))
        =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      |∫ y, φ y ∂μ| ≤ (A : ℝ) * ‖w‖) :
    ∃ L : zeroTraceSubspace D p →L[ℝ] ℝ, RepresentsOnTests D p μ L ∧ ‖L‖ ≤ (A : ℝ) ∧
      ∀ L' : zeroTraceSubspace D p →L[ℝ] ℝ, RepresentsOnTests D p μ L' → L' = L := by
  let _ : AddCommGroup (EP3_pairs D p) := EP3_addCommGroup D p
  have hdense : DenseRange (EP3_proj D p) := EP3_denseRange_proj D p hp
  have hnorm : ∀ x, ‖EP3_integralMap D p μ x‖ ≤ (A : ℝ) * ‖EP3_proj D p x‖ := by
    intro x
    obtain ⟨hφ, hφc, hφs, hφv, hφg⟩ := (PLaplace.mem_smoothTestPairs D p).1 x.2
    have h : ‖EP3_integralMap D p μ x‖ ≤
        (A : ℝ) * ‖(x : ((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p).2‖ :=
      (Real.norm_eq_abs _).trans_le (hA _ _ hφ hφc hφs hφv hφg)
    exact h.trans_eq (congrArg (fun t => (A : ℝ) * ‖t‖) (PLaplace.smoothTestPairProj_apply D p
        x)).symm
  refine ⟨LinearMap.extendOfNorm (E := EP3_pairs D p) (EP3_integralMap D p μ) (EP3_proj D p),
    ?_, ?_, ?_⟩
  · intro φ w hφ hφc hφs hφv hφg
    let y : EP3_pairs D p := ⟨(φ, w), (PLaplace.mem_smoothTestPairs D p).2 ⟨hφ, hφc, hφs, hφv, hφg⟩⟩
    have h := LinearMap.extendOfNorm_eq (E := EP3_pairs D p) (f := EP3_integralMap D p μ)
      (e := EP3_proj D p) hdense ⟨_, hnorm⟩ y
    exact (congrArg (LinearMap.extendOfNorm (E := EP3_pairs D p) (EP3_integralMap D p μ)
      (EP3_proj D p)) (PLaplace.smoothTestPairProj_apply D p y)).symm.trans (h.trans
          (PLaplace.smoothTestPairIntegral_apply D p μ y))
  · exact EP3_opNorm_le D p _ A.2 fun y =>
      LinearMap.norm_extendOfNorm_apply_le (E := EP3_pairs D p) (f := EP3_integralMap D p μ)
        (e := EP3_proj D p) hdense _ hnorm y
  · intro L' hL'
    have hL : ∀ x, LinearMap.extendOfNorm (E := EP3_pairs D p) (EP3_integralMap D p μ)
        (EP3_proj D p) (EP3_proj D p x) = EP3_integralMap D p μ x := fun x =>
      LinearMap.extendOfNorm_eq (E := EP3_pairs D p) (f := EP3_integralMap D p μ)
        (e := EP3_proj D p) hdense ⟨_, hnorm⟩ x
    refine DFunLike.coe_injective (hdense.equalizer L'.continuous
      (LinearMap.extendOfNorm (E := EP3_pairs D p) (EP3_integralMap D p μ)
        (EP3_proj D p)).continuous (funext fun x => ?_))
    exact (EP3_apply_proj_eq D p μ L' hL' x).trans (hL x).symm

end PLaplace.Capacity

end
