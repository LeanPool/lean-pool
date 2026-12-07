/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Ratio.TagSupport
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # HS Tail -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function Module ContinuousLinearMap
open scoped Topology InnerProductSpace InnerProduct
namespace C182Ratio

open U22V C182TriadOp C182Aperture

variable {d : ℕ} (a : TriadExteriorData d) (θ : ℝ)

theorem actualFiniteCovariance_eq_aperture (m : ℕ) :
    let X := a.aperture θ
    let T := actualFiniteAdjoint a θ m
    T.comp T.adjoint =
      X.adjoint.comp ((ApertureSpace a θ m).starProjection.comp X) := by
  dsimp only [actualFiniteAdjoint]
  rw [adjoint_comp,Submodule.adjoint_subtypeL,adjoint_adjoint]
  ext v : 1
  rfl

private theorem norm_residual_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (E : Submodule ℂ F) [E.HasOrthogonalProjection] (x : F) :
    ‖x-E.starProjection x‖ ≤ ‖x‖ := by
  rw [← E.starProjection_orthogonal_val]
  exact (Eᗮ.starProjection.le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right Eᗮ.starProjection_norm_le (norm_nonneg _)).trans_eq (one_mul _))

/-- Genuine Hilbert–Schmidt tail control in every orthonormal input family,
with domination by the exact synthesis energy already checked in DRE16.
A Hilbert basis is a valid special case. -/
theorem synthesis_hs_tail_tendsto {I : Type*} (e : I → a.Mode) (he : Orthonormal ℂ e) :
    Tendsto (fun m => ∑' i, ‖a.aperture θ (e i) -
      (ApertureSpace a θ m).starProjection (a.aperture θ (e i))‖^2) atTop (𝓝 0) := by
  let X := a.aperture θ
  have hs : Summable fun i => ‖X (e i)‖^2 :=
    original_HS_summable a.pockets a.Ω a.A a.boundedPockets a.finiteAperture a.R θ e he
  have hpoint (i : I) :
      Tendsto (fun m => (ApertureSpace a θ m).starProjection (X (e i))) atTop (𝓝 (X (e i))) :=
    common_projection_tendsto_synthesis a.pockets a.Ω a.A a.boundedPockets
      a.finiteAperture a.R θ (e i)
  have h := tendsto_tsum_of_dominated_convergence hs
    (fun i => ((tendsto_const_nhds (x := X (e i))).sub (hpoint i)).norm.pow 2)
    (Eventually.of_forall fun m i => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_residual_le (ApertureSpace a θ m) (X (e i))) 2)
  simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),tsum_zero] using h

/-- The genuine input covariance sections converge in squared basis energy
to the actual full covariance. This is not a normalized-CFC trace theorem. -/
theorem covariance_hs_tail_tendsto {I : Type*} (e : I → a.Mode) (he : Orthonormal ℂ e) :
    Tendsto (fun m =>
      ∑' i, ‖(a.covariance θ-(actualFiniteAdjoint a θ m).comp
        (actualFiniteAdjoint a θ m).adjoint) (e i)‖^2) atTop (𝓝 0) := by
  let X := a.aperture θ
  let Y (m : ℕ) := (ApertureSpace a θ m).starProjection
  have eqn (m : ℕ) (i : I) :
      (a.covariance θ - (actualFiniteAdjoint a θ m).comp
        (actualFiniteAdjoint a θ m).adjoint) (e i) =
        X.adjoint (X (e i) - Y m (X (e i))) := by
    rw [actualFiniteCovariance_eq_aperture,TriadExteriorData.covariance]
    exact (map_sub X.adjoint _ _).symm
  have hs : Summable fun i => ‖X‖^2 * ‖X (e i)‖^2 :=
    (original_HS_summable a.pockets a.Ω a.A a.boundedPockets
      a.finiteAperture a.R θ e he).mul_left _
  have hpoint (i : I) :
      Tendsto (fun m => Y m (X (e i))) atTop (𝓝 (X (e i))) :=
    common_projection_tendsto_synthesis a.pockets a.Ω a.A a.boundedPockets
      a.finiteAperture a.R θ (e i)
  have h := tendsto_tsum_of_dominated_convergence hs
    (fun i => (X.adjoint.continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := X (e i))).sub (hpoint i))).norm.pow 2)
    (Eventually.of_forall fun m i => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((X.adjoint.le_opNorm _).trans ?_) 2
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (norm_residual_le (ApertureSpace a θ m) _) (norm_nonneg _))
  simpa only [eqn,Function.comp_apply,sub_self,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      tsum_zero] using h

end C182Ratio
