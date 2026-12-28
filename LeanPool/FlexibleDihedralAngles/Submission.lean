/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FlexibleDihedralAngles.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open FlexibleDihedralAngles

public theorem problem_thrm1_flexible_polyhedron_all_dihedrals_change :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (K : AbstractSimplicialComplex V) (p₀ : V → EuclideanSpace ℝ (Fin 3)),
      K.toPreAbstractSimplicialComplex.IsPure 2 ∧
      K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 ∧
      HasNoSelfIntersections K p₀ ∧
      Nonempty (polyhedronSet K p₀ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∃ β > 0, ∃ P : ℝ → V → EuclideanSpace ℝ (Fin 3),
        IsSpatialFlex K p₀ 0 β P ∧
        (∀ t ∈ Set.Ico 0 β, HasNoSelfIntersections K (P t)) ∧
        (∀ e : Finset V, e ∈ K → e.card = 2 →
          ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β, edgeDihedralAngle K (P t) e = θ) :=
  _root_.FlexibleDihedralAngles.thrm1_flexible_polyhedron_all_dihedrals_change

public theorem problem_isSpatialFlex_steffenFlex :
    IsSpatialFlex modSteffenComplex steffenPos 0 steffenFlexRadius steffenFlex :=
  _root_.FlexibleDihedralAngles.isSpatialFlex_steffenFlex

public theorem problem_hasNoSelfIntersections_steffenFlex :
    ∀ {t : ℝ}, |t| < steffenFlexRadius →
      HasNoSelfIntersections modSteffenComplex (steffenFlex t) :=
  fun ht ↦ _root_.FlexibleDihedralAngles.hasNoSelfIntersections_steffenFlex ht
