/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.UniversalCoverSL2R.FiniteSubgroups
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.UniversalCoverSL2R Topology
open scoped MatrixGroups

public theorem problem_exists_lift_zero_eq_iff :
    ∀ (u : SL(2, ℝ)) (t : ℝ),
      (∃ p : CoverSL2R, proj p = u ∧ lift p 0 = t) ↔
        unitExp t = matrixAction u 1 / ‖matrixAction u 1‖ :=
  exists_lift_zero_eq_iff

public theorem problem_nonempty_homeomorph_euclideanSpace :
    Nonempty (CoverSL2R ≃ₜ EuclideanSpace ℝ (Fin 3)) :=
  nonempty_homeomorph_euclideanSpace

public theorem problem_simplyConnectedSpace_coverSL2R :
    SimplyConnectedSpace CoverSL2R :=
  simplyConnectedSpace_coverSL2R

public theorem problem_tendsto_nhds_iff :
    ∀ {ι : Type*} {l : Filter ι} {p : ι → CoverSL2R} {q : CoverSL2R},
      Filter.Tendsto p l (𝓝 q) ↔ Filter.Tendsto (fun i => proj (p i)) l (𝓝 (proj q)) ∧
        TendstoUniformly (fun i t => lift (p i) t) (lift q) l :=
  tendsto_nhds_iff

public theorem problem_comap_range_rotation :
    rotation.range.comap proj = translation.range :=
  comap_range_rotation

public theorem problem_ker_proj :
    proj.ker = Subgroup.zpowers translationOne :=
  ker_proj

public theorem problem_isCoveringMap_proj :
    IsCoveringMap proj :=
  isCoveringMap_proj

public theorem problem_projHom_coverMulEquivUniversalCover :
    ∀ p : CoverSL2R,
      TauCeti.UniversalCover.projHom (coverMulEquivUniversalCover p) = proj p :=
  projHom_coverMulEquivUniversalCover

public theorem problem_fundamentalGroupMulEquiv_rotationLoop :
    fundamentalGroupMulEquiv (.fromPath (.mk rotationLoop)) = .ofAdd 1 :=
  fundamentalGroupMulEquiv_rotationLoop

public theorem problem_center_eq_zpowers :
    Subgroup.center CoverSL2R = Subgroup.zpowers translationHalf :=
  center_eq_zpowers

public theorem problem_nonempty_center_mulEquiv_int :
    Nonempty (Subgroup.center CoverSL2R ≃* Multiplicative ℤ) :=
  nonempty_center_mulEquiv_int

public theorem problem_existsUnique_generator_comap :
    ∀ (F : Subgroup SL(2, ℝ)) [Finite F],
      ∃! w : CoverSL2R, w ^ Nat.card F = translationOne ∧ F.comap proj = Subgroup.zpowers w :=
  existsUnique_generator_comap

public theorem problem_nonempty_comap_mulEquiv_int :
    ∀ (F : Subgroup SL(2, ℝ)) [Finite F],
      Nonempty (F.comap proj ≃* Multiplicative ℤ) :=
  nonempty_comap_mulEquiv_int

public theorem problem_isCyclic_of_finite :
    ∀ (F : Subgroup SL(2, ℝ)) [Finite F], IsCyclic F :=
  isCyclic_of_finite
