/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPairNormalization
public import LeanPool.LPPCommonDirection.Busemann.Process.RightmostThreeRayEvent
public import LeanPool.LPPCommonDirection.Busemann.Process.RightmostThreeRayBoundaryEvent
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.FiniteBoundaryThreshold
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.CoordinateLaw
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Boundary weight bounds on a three-ray event

A positive event of disjoint rays yields a positive three-ray event with west and north boundary
weight bounds. The argument follows Appendix A in the proof of Theorem 4.5 of
arXiv:1510.00860v1. It supports Theorem A.4(b) of arXiv:1908.09040v3.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability
open scoped ENNReal NNReal Topology BigOperators

namespace LPP.Busemann

/-- A boundary sum is strictly above its common lower bound when one site exceeds that bound.
This is the boundary-weight step in arXiv:1510.00860v1, Appendix A, Case 1, (A.9). -/
private theorem strict_west_boundary_sum
    (w : LPPDifferentiability.Environment) (K : ℝ) (ell M2 : ℕ)
    (hTop : ell < M2)
    (hLower : ∀ j ∈ Finset.Ico (ell : ℤ) (M2 : ℤ), K ≤ w (0, j))
    (hStrict : ∃ j ∈ Finset.Ico (ell : ℤ) (M2 : ℤ), K < w (0, j)) :
    (((M2 : ℤ) - (ell : ℤ) : ℤ) : ℝ) * K <
      ∑ j ∈ Finset.Ico (ell : ℤ) (M2 : ℤ), w (0, j) := by
  have hcardZ : ((Finset.Ico (ell : ℤ) (M2 : ℤ)).card : ℤ) =
      (M2 : ℤ) - (ell : ℤ) :=
    Int.card_Ico_of_le _ _ (by exact_mod_cast hTop.le)
  have hcardR : ((Finset.Ico (ell : ℤ) (M2 : ℤ)).card : ℝ) =
      ((M2 : ℤ) - (ell : ℤ) : ℤ) := by exact_mod_cast hcardZ
  have hSum := Finset.sum_lt_sum hLower hStrict
  simpa only [Finset.sum_const, nsmul_eq_mul, hcardR] using hSum

/-- A positive event of two disjoint rays yields a positive three-ray event with
boundary geometry and weight bounds. The proof treats both possibilities for
attainment of the essential lower bound. It follows Appendix A, (A.8)–(A.9)
and Case 2 in the proof of Theorem 4.5 of arXiv:1510.00860v1.
This supports Theorem A.4(b) of arXiv:1908.09040v3. -/
theorem exists_positive_three_ray_boundary_weight_event_of_coordinate_escape
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Lattice → Ω → Ω) (weights : Ω → LPPDifferentiability.Environment)
    (hzero : ∀ ω : Ω, T 0 ω = ω)
    (hadd : ∀ z w : Lattice, ∀ ω : Ω, T (z + w) ω = T z (T w ω))
    (hShift : ∀ z : Lattice, MeasurePreserving (T z) P P)
    (hWeightsMeas : Measurable weights)
    (hMarginal : P.map weights = environmentLaw μ)
    (hWeightsShift : ∀ z x : Lattice, ∀ ω : Ω,
      weights (T z ω) x = weights ω (z + x))
    (B : Lattice → Lattice → Ω → ℝ)
    (hB : isShiftCovariantCocycle P T B)
    (hEscape : ∀ᵐ ω ∂P, ∀ x : Lattice,
      Tendsto (fun n => (rightmostCocyclePath (fun y z => B y z ω) x n).1) atTop atTop ∧
      Tendsto (fun n => (rightmostCocyclePath (fun y z => B y z ω) x n).2) atTop atTop)
    (a b : Lattice)
    (hPositive : 0 < P {ω : Ω | ∀ r s : ℕ,
      rightmostCocyclePath (fun x y => B x y ω) a r ≠
        rightmostCocyclePath (fun x y => B x y ω) b s})
    :
    ∃ (m ell M1 M2 : ℕ) (K : ℝ) (A : Set Ω),
      0 < m ∧ m < ell ∧ 0 < M1 ∧ ell < M2 ∧
      0 < μ (Set.Iic K) ∧ MeasurableSet A ∧ 0 < P A ∧
      ∀ ω ∈ A,
        (∀ r s : ℕ, rightmostCocyclePath (fun x y => B x y ω) 0 r ≠
          rightmostCocyclePath (fun x y => B x y ω) (0, (m : ℤ)) s) ∧
        (∀ r s : ℕ, rightmostCocyclePath (fun x y => B x y ω) (0, (m : ℤ)) r ≠
          rightmostCocyclePath (fun x y => B x y ω) (0, (ell : ℤ)) s) ∧
        rightmostCocycleSuccessor (fun x y => B x y ω) 0 = (1, 0) ∧
        rightmostCocycleSuccessor (fun x y => B x y ω) (0, (ell : ℤ)) =
          (1, (ell : ℤ)) ∧
        rightmostCocyclePath (fun x y => B x y ω) 0 (M1 + M2) =
          ((M1 : ℤ), (M2 : ℤ)) ∧
        rightmostCocyclePath (fun x y => B x y ω) 0 (M1 + M2 - 1) =
          ((M1 : ℤ), ((M2 : ℤ) - 1)) ∧
        (∃ (a1 a2 H : ℤ) (nM nU nEast : ℕ),
          0 < a1 ∧ a1 < a2 ∧ a2 < (M1 : ℤ) ∧ (ell : ℤ) ≤ H ∧
          rightmostCocyclePath (fun x y => B x y ω) (0, (m : ℤ)) nM =
            (a2, (M2 : ℤ)) ∧
          rightmostCocyclePath (fun x y => B x y ω) (0, (ell : ℤ)) nU =
            (a1, (M2 : ℤ)) ∧
          rightmostCocyclePath (fun x y => B x y ω) (0, (ell : ℤ)) nEast =
            ((M1 : ℤ), H)) ∧
        (∀ j : ℤ, 0 ≤ j → j < (ell : ℤ) → K ≤ weights ω (0, j)) ∧
        (((M2 : ℤ) - (ell : ℤ) : ℤ) : ℝ) * K <
          ∑ j ∈ Finset.Ico (ell : ℤ) (M2 : ℤ), weights ω (0, j) ∧
        (∀ i : ℤ, 0 ≤ i → i ≤ (M1 : ℤ) → K ≤ weights ω (i, (M2 : ℤ))) := by
  classical
  -- Measurable cocycle sections and eastward escape support the normalization steps.
  have hBmeas (x y : Lattice) : Measurable (B x y) := by
    have hSection : Measurable (fun s : Ω => ((x, y), s)) :=
      measurable_const.prodMk measurable_id
    exact hB.1.comp hSection
  have hEast : ∀ᵐ ω ∂P, ∀ x : Lattice,
      Tendsto (fun n => (rightmostCocyclePath (fun y z => B y z ω) x n).1) atTop atTop :=
    hEscape.mono fun _ hω x => (hω x).1
  -- The environment marginal gives every scalar coordinate law.
  have hCoordMeas (z : Lattice) : Measurable (fun ω => weights ω z) :=
    (measurable_environment_eval z).comp hWeightsMeas
  have hCoordLaw (z : Lattice) : P.map (fun ω => weights ω z) = μ := by
    calc
      P.map (fun ω => weights ω z) =
          (P.map weights).map (fun w : LPPDifferentiability.Environment => w z) :=
        (Measure.map_map (measurable_environment_eval z) hWeightsMeas).symm
      _ = μ := by rw [hMarginal, environmentLaw_map_eval]
  -- Split according to whether the essential lower bound is attained as an atom.
  by_cases hAtom : ∃ K : ℝ, (∀ᵐ t ∂μ, K ≤ t) ∧ 0 < μ {K}
  · obtain ⟨K, hLower, hAtomPos⟩ := hAtom
    -- Nondegeneracy supplies the strict upper tail above the attained minimum.
    have hHigh : 0 < μ (Set.Ioi K) := by
      apply pos_iff_ne_zero.mpr
      intro hZero
      have hUpper : ∀ᵐ (t : ℝ) ∂μ, t ≤ K := by
        apply ae_iff.mpr
        have hSet : {t : ℝ | ¬ t ≤ K} = Set.Ioi K := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_le]
        rw [hSet]
        exact hZero
      have hConstant : ({K} : Set ℝ) =ᵐ[μ] Set.univ := by
        filter_upwards [hLower, hUpper] with t ht₁ ht₂
        exact ⟨fun _ => Set.mem_univ t, fun _ => le_antisymm ht₂ ht₁⟩
      have hMass : μ {K} = 1 := by
        rw [measure_congr hConstant, measure_univ]
      exact (ne_of_lt (hμ K)) hMass
    have hCutPos : 0 < μ (Set.Iic K) :=
      lt_of_lt_of_le hAtomPos (measure_mono (Set.singleton_subset_iff.mpr (by simp)))
    -- Normalize the positive nonintersection event with a late high-weight column.
    obtain ⟨m, hm, hDMeas, hDPos⟩ :=
      exists_high_weight_pair_of_coordinate_escape μ P T weights
        hShift hWeightsMeas hMarginal hWeightsShift B hB hEast
        a b hPositive K hHigh
    let D : Set Ω := {ω |
      (∀ r s : ℕ, rightmostCocyclePath (fun x y => B x y ω) 0 r ≠
        rightmostCocyclePath (fun x y => B x y ω) (0, (m : ℤ)) s) ∧
      rightmostCocycleSuccessor (fun x y => B x y ω) 0 = (1, 0) ∧
      rightmostCocycleSuccessor (fun x y => B x y ω) (0, (m : ℤ)) =
        (0, (m : ℤ)) + (1, 0) ∧
      ∃ r : ℕ, m < r ∧ K < weights ω (0, (r : ℤ))}
    -- Stationary recurrence moves this event to a fixed positive height.
    obtain ⟨i, hmi, E, hEMeas, hEPos, hSub, hGeometry⟩ :=
      exists_positive_three_ray_event_of_recurrence P T hzero hadd hShift B hB m hm
        D hDMeas hDPos (fun _ hω => hω.1) (fun _ hω => hω.2.1)
        (fun _ hω => by simpa only [Prod.mk_add_mk, zero_add, add_zero] using hω.2.2.1)
    let ell := i + m
    have hmell : m < ell := by dsimp only [ell]; omega
    -- The shifted occurrence retained by recurrence gives a high point above ell.
    have hHighPoint : ∀ ω ∈ E, ∃ r : ℕ, ell < r ∧ K < weights ω (0, (r : ℤ)) := by
      intro ω hω
      obtain ⟨r, hmr, hr⟩ := (hSub hω).2.2.2.2
      refine ⟨i + r, by dsimp only [ell]; omega, ?_⟩
      simpa only [hWeightsShift, Prod.mk_add_mk, zero_add, ← Nat.cast_add] using hr
    -- A countable union fixes a measurable height above the recurrent geometry.
    let F (r : ℕ) : Set Ω := E ∩ {ω | ell < r ∧ K < weights ω (0, (r : ℤ))}
    have hFMeas (r : ℕ) : MeasurableSet (F r) := by
      by_cases hr : ell < r
      · have hh : MeasurableSet {ω : Ω | K < weights ω (0, (r : ℤ))} :=
          measurableSet_lt measurable_const (hCoordMeas (0, (r : ℤ)))
        exact hEMeas.inter (by simpa only [hr, true_and] using hh)
      · have hEmpty : F r = ∅ := by ext ω; simp only [F, hr, false_and, Set.ofPred_false,
        Set.inter_empty]
        rw [hEmpty]
        exact MeasurableSet.empty
    have hCover : E ⊆ ⋃ r : ℕ, F r := by
      intro ω hω
      obtain ⟨r, hr, hHighR⟩ := hHighPoint ω hω
      exact Set.mem_iUnion.mpr ⟨r, hω, hr, hHighR⟩
    have hUnionPos : 0 < P (⋃ r : ℕ, F r) :=
      lt_of_lt_of_le hEPos (measure_mono hCover)
    obtain ⟨r, hrPos⟩ := exists_measure_pos_of_not_measure_iUnion_null hUnionPos.ne'
    obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hrPos.ne'
    have hr : ell < r := hω₀.2.1
    let M2 := r + 1
    have hTop : ell < M2 := by dsimp only [M2]; omega
    -- Intersect with one measurable all-lattice lower-bound event.
    let G : Set Ω := {ω | ∀ z : Lattice, K ≤ weights ω z}
    have hGMeas : MeasurableSet G := by
      simp only [G, Set.ofPred_forall]
      exact MeasurableSet.iInter fun z => measurableSet_le measurable_const (hCoordMeas z)
    have hGAE : ∀ᵐ ω ∂P, ω ∈ G := by
      apply ae_all_iff.mpr
      intro z
      have hMapped : ∀ᵐ t ∂P.map (fun ω => weights ω z), K ≤ t := by
        rw [hCoordLaw z]
        exact hLower
      exact (Measure.tendsto_ae_map (hCoordMeas z).aemeasurable).eventually hMapped
    let E' := G ∩ F r
    have hE'Meas : MeasurableSet E' := hGMeas.inter (hFMeas r)
    have hE'Pos : 0 < P E' := by
      have hMass : P E' = P (F r) := Measure.measure_inter_eq_of_ae hGAE
      rw [hMass]
      exact hrPos
    -- Select the boundary event at the fixed height while retaining the global lower bound.
    obtain ⟨M1, hM1, A, hAMeas, hAPos, hASub, hHits⟩ :=
      exists_positive_three_ray_boundary_event_of_coordinate_escape P B hBmeas hEscape m ell M2 hm
        hmell
        hTop E' hE'Meas hE'Pos (fun ω hω => hGeometry ω hω.2.1)
    refine ⟨m, ell, M1, M2, K, A, hm, hmell, hM1, hTop, hCutPos, hAMeas, hAPos, ?_⟩
    intro ω hω
    have hOld := hASub hω
    obtain ⟨hLM, hMU, hEL, hEU⟩ := hGeometry ω hOld.2.1
    obtain ⟨hNorth, hPred, hWitness⟩ := hHits ω hω
    -- The high site makes the west-boundary sum strict; the lower bounds cover both sides.
    have hTail := strict_west_boundary_sum (weights ω) K ell M2 hTop
      (fun j _ => hOld.1 (0, j))
      ⟨(r : ℤ), Finset.mem_Ico.mpr ⟨by exact_mod_cast hr.le, by dsimp only [M2]; omega⟩,
        hOld.2.2.2⟩
    exact ⟨hLM, hMU, hEL, hEU, hNorth, hPred, hWitness,
      fun j _ _ => hOld.1 (0, j), hTail, fun j _ _ => hOld.1 (j, (M2 : ℤ))⟩
  · -- Without an attained minimum, choose the whole geometry before the cut.
    -- First obtain the positive normalized pair and recurrent three-ray geometry.
    obtain ⟨m, hm, hDMeas, hDPos⟩ :=
      exists_normalized_pair_of_coordinate_escape P T hShift B hB hEast a b hPositive
    let D : Set Ω := {ω |
      (∀ r s : ℕ, rightmostCocyclePath (fun x y => B x y ω) 0 r ≠
        rightmostCocyclePath (fun x y => B x y ω) (0, (m : ℤ)) s) ∧
      rightmostCocycleSuccessor (fun x y => B x y ω) 0 = (1, 0) ∧
      rightmostCocycleSuccessor (fun x y => B x y ω) (0, (m : ℤ)) =
        (0, (m : ℤ)) + (1, 0)}
    obtain ⟨i, hmi, E, hEMeas, hEPos, _, hGeometry⟩ :=
      exists_positive_three_ray_event_of_recurrence P T hzero hadd hShift B hB m hm
        D hDMeas hDPos (fun _ hω => hω.1) (fun _ hω => hω.2.1)
        (fun _ hω => by simpa only [Prod.mk_add_mk, zero_add, add_zero] using hω.2.2)
    let ell := i + m
    have hmell : m < ell := by dsimp only [ell]; omega
    let M2 := ell + 1
    have hTop : ell < M2 := by dsimp only [M2]; omega
    obtain ⟨M1, hM1, A, hAMeas, hAPos, hASub, hHits⟩ :=
      exists_positive_three_ray_boundary_event_of_coordinate_escape P B hBmeas hEscape m ell M2 hm
        hmell
        hTop E hEMeas hEPos hGeometry
    -- The finite boundary cut supplies a strict lower weight on both sides.
    let F : Finset Lattice :=
      (Finset.Icc (0 : ℤ) (M2 : ℤ)).image (fun j => (0, j)) ∪
        (Finset.Icc (0 : ℤ) (M1 : ℤ)).image (fun j => (j, (M2 : ℤ)))
    rcases ProbabilityBasics.exists_lower_bound_atom_or_positive_finite_boundary_cut μ P
      (fun z ω => weights ω z) hCoordMeas hCoordLaw A hAMeas hAPos F with
      hAttained | ⟨K, hCutPos, hCutEventPos⟩
    · exact (hAtom hAttained).elim
    · let A' := A ∩ {ω | ∀ z ∈ F, K < weights ω z}
      have hA'Meas : MeasurableSet A' := by
        apply hAMeas.inter
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
          measurableSet_lt measurable_const (hCoordMeas z)
      refine ⟨m, ell, M1, M2, K, A', hm, hmell, hM1, hTop, hCutPos,
        hA'Meas, hCutEventPos, ?_⟩
      intro ω hω
      obtain ⟨hLM, hMU, hEL, hEU⟩ := hGeometry ω (hASub hω.1)
      obtain ⟨hNorth, hPred, hWitness⟩ := hHits ω hω.1
      have hWest (j : ℤ) (hj : 0 ≤ j) (hjTop : j ≤ (M2 : ℤ)) :
          K < weights ω (0, j) := by
        apply hω.2 (0, j)
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hjTop⟩,
          rfl⟩)
      have hNorthWeight (j : ℤ) (hj : 0 ≤ j) (hjTop : j ≤ (M1 : ℤ)) :
          K < weights ω (j, (M2 : ℤ)) := by
        apply hω.2 (j, (M2 : ℤ))
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hjTop⟩,
          rfl⟩)
      -- Convert strict boundary weights to the west sum and preserve the north bound.
      have hTail := strict_west_boundary_sum (weights ω) K ell M2 hTop
        (fun j hj => (hWest j (by have hh := Finset.mem_Ico.mp hj; omega)
          (Finset.mem_Ico.mp hj).2.le).le)
        ⟨(ell : ℤ), Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hTop⟩,
          hWest (ell : ℤ) (by omega) (by exact_mod_cast hTop.le)⟩
      exact ⟨hLM, hMU, hEL, hEU, hNorth, hPred, hWitness,
        fun j hj hje => (hWest j hj (by dsimp only [M2]; omega)).le,
        hTail, fun j hj hjM => (hNorthWeight j hj hjM).le⟩

/-- The moment assumptions give coordinate escape and hence a positive three-ray
boundary event with weight bounds. This is the event selection in the proof of
Theorem 4.5 of arXiv:1510.00860v1, supporting Theorem A.4(b) of arXiv:1908.09040v3. -/
theorem exists_positive_three_ray_boundary_weight_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Lattice → Ω → Ω) (weights : Ω → LPPDifferentiability.Environment)
    (hzero : ∀ ω : Ω, T 0 ω = ω)
    (hadd : ∀ z w : Lattice, ∀ ω : Ω, T (z + w) ω = T z (T w ω))
    (hShift : ∀ z : Lattice, MeasurePreserving (T z) P P)
    (hWeightsMeas : Measurable weights)
    (hMarginal : P.map weights = environmentLaw μ)
    (hWeightsShift : ∀ z x : Lattice, ∀ ω : Ω,
      weights (T z ω) x = weights ω (z + x))
    (B : Lattice → Lattice → Ω → ℝ)
    (hB : isShiftCovariantCocycle P T B)
    (hRec : recoversWeightMapAE P weights B)
    (hInt₁ : Integrable (B 0 (1, 0)) P)
    (hInt₂ : Integrable (B 0 (0, 1)) P)
    (a b : Lattice)
    (hPositive : 0 < P {ω : Ω | ∀ r s : ℕ,
      rightmostCocyclePath (fun x y => B x y ω) a r ≠
        rightmostCocyclePath (fun x y => B x y ω) b s})
    :
    ∃ (m ell M1 M2 : ℕ) (K : ℝ) (A : Set Ω),
      0 < m ∧ m < ell ∧ 0 < M1 ∧ ell < M2 ∧
      0 < μ (Set.Iic K) ∧ MeasurableSet A ∧ 0 < P A ∧
      ∀ ω ∈ A,
        (∀ r s : ℕ, rightmostCocyclePath (fun x y => B x y ω) 0 r ≠
          rightmostCocyclePath (fun x y => B x y ω) (0, (m : ℤ)) s) ∧
        (∀ r s : ℕ, rightmostCocyclePath (fun x y => B x y ω) (0, (m : ℤ)) r ≠
          rightmostCocyclePath (fun x y => B x y ω) (0, (ell : ℤ)) s) ∧
        rightmostCocycleSuccessor (fun x y => B x y ω) 0 = (1, 0) ∧
        rightmostCocycleSuccessor (fun x y => B x y ω) (0, (ell : ℤ)) =
          (1, (ell : ℤ)) ∧
        rightmostCocyclePath (fun x y => B x y ω) 0 (M1 + M2) =
          ((M1 : ℤ), (M2 : ℤ)) ∧
        rightmostCocyclePath (fun x y => B x y ω) 0 (M1 + M2 - 1) =
          ((M1 : ℤ), ((M2 : ℤ) - 1)) ∧
        (∃ (a1 a2 H : ℤ) (nM nU nEast : ℕ),
          0 < a1 ∧ a1 < a2 ∧ a2 < (M1 : ℤ) ∧ (ell : ℤ) ≤ H ∧
          rightmostCocyclePath (fun x y => B x y ω) (0, (m : ℤ)) nM =
            (a2, (M2 : ℤ)) ∧
          rightmostCocyclePath (fun x y => B x y ω) (0, (ell : ℤ)) nU =
            (a1, (M2 : ℤ)) ∧
          rightmostCocyclePath (fun x y => B x y ω) (0, (ell : ℤ)) nEast =
            ((M1 : ℤ), H)) ∧
        (∀ j : ℤ, 0 ≤ j → j < (ell : ℤ) → K ≤ weights ω (0, j)) ∧
        (((M2 : ℤ) - (ell : ℤ) : ℤ) : ℝ) * K <
          ∑ j ∈ Finset.Ico (ell : ℤ) (M2 : ℤ), weights ω (0, j) ∧
        (∀ i : ℤ, 0 ≤ i → i ≤ (M1 : ℤ) → K ≤ weights ω (i, (M2 : ℤ))) := by
  -- The moment assumptions give the required coordinate escape.
  have hEscape := ae_rightmostCocyclePath_tendsto_coordinates_of_action
    μ hμ hmoment P T weights hzero hadd hShift hWeightsMeas hMarginal
    hWeightsShift B hB hRec hInt₁ hInt₂
  exact exists_positive_three_ray_boundary_weight_event_of_coordinate_escape μ hμ P T weights hzero
    hadd hShift
    hWeightsMeas hMarginal hWeightsShift B hB hEscape a b hPositive

end LPP.Busemann
