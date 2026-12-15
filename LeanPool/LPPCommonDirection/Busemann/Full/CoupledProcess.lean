/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.NativeFullFamily
public import LeanPool.LPPCommonDirection.Busemann.Geometry.NativeGeometry
public import LeanPool.LPPCommonDirection.Busemann.Process.FixedDirectionLimitSqueeze
import LeanPool.LPPCommonDirection.Busemann.Process.FixedDirectionSqueeze
import LeanPool.LPPCommonDirection.Busemann.Geometry.OutwardEndpointSequences
import LeanPool.LPPCommonDirection.Busemann.Process.FullEventCocycles
import LeanPool.LPPCommonDirection.Busemann.Geometry.EndpointReach
import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.AbsoluteMomentShape
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.AbsoluteMomentLowerTail
import LeanPool.LPPCommonDirection.Martin2004.Frozen.Martin.Shape
import LeanPool.LPPCommonDirection.Martin2004.Shape.MartinShapeExpectedRate
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# A coupled Busemann process with passage bounds

We construct a coupled zero-temperature Busemann process and bound passage differences along
every sequence approaching a fixed direction face. The passage bounds are those of Theorem 3.4
of arXiv:1510.00860v2.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LPP.Busemann.Proof

private theorem two_level_extended_bounds (side : Prop) [Decidable side]
    (lower upper : EReal) (inner : ℕ → ℕ → ℝ) (middle : ℕ → ℝ) (limit : ℝ)
    (hin : ∀ j, Tendsto (inner j) atTop (𝓝 (middle j)))
    (hout : Tendsto middle atTop (𝓝 limit))
    (h : ∀ j k, if side then (inner j k : EReal) ≤ lower else upper ≤ (inner j k : EReal)) :
    if side then (limit : EReal) ≤ lower else upper ≤ (limit : EReal) := by
  by_cases hs : side
  · simp only [ite_eq_left hs] at h ⊢
    have hm (j : ℕ) : (middle j : EReal) ≤ lower :=
      le_of_tendsto (EReal.tendsto_coe.mpr (hin j)) (Eventually.of_forall (h j))
    exact le_of_tendsto (EReal.tendsto_coe.mpr hout) (Eventually.of_forall hm)
  · simp only [ite_eq_right hs] at h ⊢
    have hm (j : ℕ) : upper ≤ (middle j : EReal) :=
      ge_of_tendsto (EReal.tendsto_coe.mpr (hin j)) (Eventually.of_forall (h j))
    exact ge_of_tendsto (EReal.tendsto_coe.mpr hout) (Eventually.of_forall hm)

/-- There is a coupled zero-temperature Busemann process whose one-sided fields bound passage
differences along every sequence approaching a fixed direction face. These are the
fixed-direction bounds of Theorem 3.4 of arXiv:1510.00860v2. -/
theorem exists_coupled_busemann_process_and_fixed_direction_squeeze
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞) :
    ∃ (g : Quadrant → ℝ)
      (P : Measure ProcessSample)
      (Bminus Bplus : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ)
      (hL hR : InteriorDirection → SupportTilt g)
      (leftEndpoint rightEndpoint : InteriorDirection → InteriorDirection)
      (C : Set ProcessSample),
      LPPStatements.IsShapeFunction μ g ∧
      LPPDifferentiability.IsExpectedRateShape μ g ∧
      P Set.univ = 1 ∧
      P.map processEnvironment = environmentLaw μ ∧
      (∀ z : Lattice, P.map (processShift z) = P) ∧
      Measurable (fun q : SupportTilt g × (Lattice × (Lattice × ProcessSample)) =>
        Bminus q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      Measurable (fun q : SupportTilt g × (Lattice × (Lattice × ProcessSample)) =>
        Bplus q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∀ I : Set Lattice,
        ProbabilityTheory.IndepFun
          (futureVariables g I Bminus Bplus) (pastVariables I) P) ∧
      (∀ h : SupportTilt g, ∀ x y : Lattice,
        Integrable (Bminus h x y) P ∧ Integrable (Bplus h x y) P) ∧
      (∀ h : SupportTilt g, ∀ x : Lattice,
        (∫ s, Bminus h x (x + ((1 : ℤ), (0 : ℤ))) s ∂P) = -h.1.1 ∧
        (∫ s, Bplus h x (x + ((1 : ℤ), (0 : ℤ))) s ∂P) = -h.1.1 ∧
        (∫ s, Bminus h x (x + ((0 : ℤ), (1 : ℤ))) s ∂P) = -h.1.2 ∧
        (∫ s, Bplus h x (x + ((0 : ℤ), (1 : ℤ))) s ∂P) = -h.1.2) ∧
      MeasurableSet C ∧ P C = 1 ∧
      (∀ z : Lattice, ∀ s ∈ C, processShift z s ∈ C) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y z : Lattice,
        Bminus h (x + z) (y + z) s = Bminus h x y (processShift z s) ∧
        Bplus h (x + z) (y + z) s = Bplus h x y (processShift z s) ∧
        Bminus h x y s + Bminus h y z s = Bminus h x z s ∧
        Bplus h x y s + Bplus h y z s = Bplus h x z s) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g,
        recoversEnvironment (processEnvironment s) (fun x y => Bminus h x y s) ∧
        recoversEnvironment (processEnvironment s) (fun x y => Bplus h x y s)) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x : Lattice,
        Bminus h x (x + ((1 : ℤ), (0 : ℤ))) s ≥
          Bplus h x (x + ((1 : ℤ), (0 : ℤ))) s ∧
        Bminus h x (x + ((0 : ℤ), (1 : ℤ))) s ≤
          Bplus h x (x + ((0 : ℤ), (1 : ℤ))) s) ∧
      (∀ s ∈ C, ∀ h h' : SupportTilt g, h.1.1 < h'.1.1 → ∀ x : Lattice,
        Bplus h x (x + ((1 : ℤ), (0 : ℤ))) s ≥
          Bminus h' x (x + ((1 : ℤ), (0 : ℤ))) s ∧
        Bplus h x (x + ((0 : ℤ), (1 : ℤ))) s ≤
          Bminus h' x (x + ((0 : ℤ), (1 : ℤ))) s) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y : Lattice,
        ∀ hs : ℕ → SupportTilt g,
          (∀ n, (hs n).1.1 < h.1.1) → Tendsto hs atTop (𝓝 h) →
            Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bminus h x y s)) ∧
            Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bminus h x y s))) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y : Lattice,
        ∀ hs : ℕ → SupportTilt g,
          (∀ n, h.1.1 < (hs n).1.1) → Tendsto hs atTop (𝓝 h) →
            Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bplus h x y s)) ∧
            Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bplus h x y s))) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y : Lattice,
        Bminus h x y s = Bplus h x y s →
        ∀ hs : ℕ → SupportTilt g, Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bminus h x y s)) ∧
          Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bminus h x y s))) ∧
      (∀ h : SupportTilt g, ∃ E : Set ProcessSample,
        MeasurableSet E ∧ E ⊆ C ∧ P E = 1 ∧
        ∀ s ∈ E, ∀ x y : Lattice,
          Bminus h x y s = Bplus h x y s) ∧
      (∀ ξ : InteriorDirection,
        SupportsAt g ξ (hL ξ).1 ∧ SupportsAt g ξ (hR ξ).1 ∧
        ∀ h : SupportTilt g, SupportsAt g ξ h.1 →
          (hL ξ).1.1 ≤ h.1.1 ∧ h.1.1 ≤ (hR ξ).1.1) ∧
      (∀ ξ η : InteriorDirection,
        η ∈ supportFacesUnion g (hL ξ) (hR ξ) ↔
          (leftEndpoint ξ).1.1 ≤ η.1.1 ∧
            η.1.1 ≤ (rightEndpoint ξ).1.1) ∧
      (∀ ξ : InteriorDirection, ∃ E : Set ProcessSample,
        MeasurableSet E ∧ E ⊆ C ∧ P E = 1 ∧
        ∀ s ∈ E, ∀ x : Lattice, ∀ i : Fin 2,
          ∀ v : ℕ → ℕ × ℕ,
            approachesFaceInterval v (leftEndpoint ξ) (rightEndpoint ξ) →
            ∃ (N : ℕ)
              (hreach : ∀ n : ℕ, N ≤ n →
                x ≤ latticeEndpoint (v n) ∧
                x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
              (if i = 0 then Bplus (hR (rightEndpoint (rightEndpoint ξ))) x (x + finiteEdgeStep i) s
                else Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                  (x + finiteEdgeStep i) s : EReal) ≤
                liminf (fun n : {k : ℕ // N ≤ k} =>
                  (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal))
                  atTop ∧
              limsup (fun n : {k : ℕ // N ≤ k} =>
                  (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal))
                  atTop ≤
                (if i = 0 then Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                  (x + finiteEdgeStep i) s
                  else Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                    (x + finiteEdgeStep i) s : EReal) ∧
              ((if i = 0 then Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                (x + finiteEdgeStep i) s
                  else Bminus (hL (leftEndpoint (leftEndpoint ξ))) x (x + finiteEdgeStep i) s) =
                (if i = 0 then Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                  (x + finiteEdgeStep i) s
                  else Bplus (hR (rightEndpoint (rightEndpoint ξ))) x (x + finiteEdgeStep i) s) →
                Tendsto (passageDifferenceOnTail (processEnvironment s) x i v N hreach)
                  atTop
                  (𝓝 (if i = 0 then Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                    (x + finiteEdgeStep i) s
                    else Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                      (x + finiteEdgeStep i) s)))) := by
  classical
  obtain ⟨pMoment, hpMoment, hmMoment⟩ := hmoment
  have hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞ :=
    ⟨pMoment, hpMoment, hmMoment⟩
  have hpos :=
    (ProbabilityBasics.negative_moment_and_positive_tail_of_absolute_moment
      μ hpMoment hmMoment).2
  have hneg :=
    ProbabilityBasics.integrated_sqrt_lower_tail_lt_top_of_absolute_moment
      μ hpMoment hmMoment
  obtain ⟨g, hShape, _⟩ :=
    LPPDifferentiability.exists_unique_shape_martin μ hneg hpos
  have hRate : IsExpectedRateShape μ g :=
    LPPDifferentiability.Martin.martin_shape_tendsto_expected_rate
      μ hneg hpos g hShape
  obtain ⟨P, Bminus, Bplus, C, hP, hMarginal, hShift, hMeasMinus,
    hMeasPlus, hIndep, hInt, hMeans, hCMeas, hCProb, hCShift, hCAdd,
    hCRec, hWithin, hCross, hLower, hUpper, hEqual, hFixed⟩ :=
    exists_native_full_family μ hμ hmoment g hRate
  obtain ⟨hL, hR, leftEndpoint, rightEndpoint, hExtreme, hInterval⟩ :=
    exists_native_extreme_tilts_and_face_endpoints μ hμ hmoment g hRate
  have hShiftMP (z : Lattice) : MeasurePreserving (processShift z) P P :=
    ⟨measurable_processShift z, hShift z⟩
  have hOnMinus : ∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y z : Lattice,
      Bminus h (x + z) (y + z) s = Bminus h x y (processShift z s) ∧
      Bminus h x y s + Bminus h y z s = Bminus h x z s := by
    intro s hs h x y z
    exact ⟨(hCAdd s hs h x y z).1, (hCAdd s hs h x y z).2.2.1⟩
  have hOnPlus : ∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y z : Lattice,
      Bplus h (x + z) (y + z) s = Bplus h x y (processShift z s) ∧
      Bplus h x y s + Bplus h y z s = Bplus h x z s := by
    intro s hs h x y z
    exact ⟨(hCAdd s hs h x y z).2.1, (hCAdd s hs h x y z).2.2.2⟩
  have hBminus : ∀ h : SupportTilt g,
      isShiftCovariantCocycle P processShift (Bminus h) ∧
      recoversWeightMapAE P processEnvironment (Bminus h) :=
    @cocycle_and_recovery_ae_of_full_event g P ⟨hP⟩ Bminus C
      hCMeas hCProb hMeasMinus hOnMinus
      (fun s hs h => (hCRec s hs h).1)
  have hBplus : ∀ h : SupportTilt g,
      isShiftCovariantCocycle P processShift (Bplus h) ∧
      recoversWeightMapAE P processEnvironment (Bplus h) :=
    @cocycle_and_recovery_ae_of_full_event g P ⟨hP⟩ Bplus C
      hCMeas hCProb hMeasPlus hOnPlus
      (fun s hs h => (hCRec s hs h).2)
  have hMeanMinus : ∀ h : SupportTilt g, ∀ i : Fin 2,
      (∫ s, Bminus h 0 (finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate h.1 i := by
    intro h i
    fin_cases i
    · simpa [finiteEdgeStep, finiteTiltCoordinate] using (hMeans h 0).1
    · simpa [finiteEdgeStep, finiteTiltCoordinate] using (hMeans h 0).2.2.1
  have hMeanPlus : ∀ h : SupportTilt g, ∀ i : Fin 2,
      (∫ s, Bplus h 0 (finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate h.1 i := by
    intro h i
    fin_cases i
    · simpa [finiteEdgeStep, finiteTiltCoordinate] using (hMeans h 0).2.1
    · simpa [finiteEdgeStep, finiteTiltCoordinate] using (hMeans h 0).2.2.2
  refine ⟨g, P, Bminus, Bplus, hL, hR, leftEndpoint, rightEndpoint,
    C, hShape, hRate, hP, hMarginal, hShift, hMeasMinus, hMeasPlus,
    hIndep, hInt, hMeans, hCMeas, hCProb, hCShift, hCAdd, hCRec,
    hWithin, hCross, hLower, hUpper, hEqual, hFixed, hExtreme,
    hInterval, ?_⟩
  intro ξ
  obtain ⟨p, _pr, hpSides, hpLim, _⟩ :=
    exists_strict_left_right_direction_sequences (leftEndpoint ξ)
  obtain ⟨_ql, q, hqSides, _, hqLim⟩ :=
    exists_strict_left_right_direction_sequences (rightEndpoint ξ)
  have hpSide (j : ℕ) : (p j).1.1 < (leftEndpoint ξ).1.1 := (hpSides j).1
  have hqSide (j : ℕ) : (rightEndpoint ξ).1.1 < (q j).1.1 := (hqSides j).2
  have hInnerR (j : ℕ) : ∃ t : ℕ → InteriorDirection,
      (∀ k, (rightEndpoint (q j)).1.1 < (t k).1.1) ∧
      Tendsto t atTop (𝓝 (rightEndpoint (q j))) := by
    obtain ⟨_, t, hs, _, ht⟩ :=
      exists_strict_left_right_direction_sequences (rightEndpoint (q j))
    exact ⟨t, (fun k => (hs k).2), ht⟩
  choose t htSide htLim using hInnerR
  have hInnerL (j : ℕ) : ∃ u : ℕ → InteriorDirection,
      (∀ k, (u k).1.1 < (leftEndpoint (p j)).1.1) ∧
      Tendsto u atTop (𝓝 (leftEndpoint (p j))) := by
    obtain ⟨u, _, hs, hu, _⟩ :=
      exists_strict_left_right_direction_sequences (leftEndpoint (p j))
    exact ⟨u, (fun k => (hs k).1), hu⟩
  choose u huSide huLim using hInnerL
  obtain ⟨E, hEmeas, hEsub, hEprob, hEvent⟩ :=
    @exists_common_fixed_ray_bounds_event μ inferInstance hμ hmoment
      P ⟨hP⟩ hMarginal hShiftMP g hRate Bminus Bplus
      hBminus hBplus (fun h x y => (hInt h x y).1)
      (fun h x y => (hInt h x y).2) hMeanMinus hMeanPlus
      hL hR leftEndpoint rightEndpoint hExtreme hInterval
      C hCMeas hCProb q p t u htSide huSide
  refine ⟨E, hEmeas, hEsub, hEprob, ?_⟩
  intro s hs x i v hv
  obtain ⟨N, hreach⟩ :=
    eventually_reaches_of_approachesFaceInterval v
      (leftEndpoint ξ) (rightEndpoint ξ) hv x i
  let wR : ℕ → ℕ → ℕ × ℕ := fun j n =>
    (⌊((((v n).1 + (v n).2 : ℕ) : ℝ) * ((q j).1.1 : ℝ))⌋₊,
      (v n).1 + (v n).2 -
        ⌊((((v n).1 + (v n).2 : ℕ) : ℝ) * ((q j).1.1 : ℝ))⌋₊)
  let wL : ℕ → ℕ → ℕ × ℕ := fun j n =>
    (⌊((((v n).1 + (v n).2 : ℕ) : ℝ) * ((p j).1.1 : ℝ))⌋₊,
      (v n).1 + (v n).2 -
        ⌊((((v n).1 + (v n).2 : ℕ) : ℝ) * ((p j).1.1 : ℝ))⌋₊)
  let aInf : EReal := liminf (fun n : {k : ℕ // N ≤ k} =>
    (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop
  let aSup : EReal := limsup (fun n : {k : ℕ // N ≤ k} =>
    (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop
  have hRightRay (j : ℕ) :
      (∀ n, (wR j n).1 + (wR j n).2 = (v n).1 + (v n).2) ∧
      approachesFaceInterval (wR j) (q j) (q j) := by
    simpa only [wR] using
      sampled_floor_ray_same_horizon_and_approaches v (q j) hv.1
  have hLeftRay (j : ℕ) :
      (∀ n, (wL j n).1 + (wL j n).2 = (v n).1 + (v n).2) ∧
      approachesFaceInterval (wL j) (p j) (p j) := by
    simpa only [wL] using
      sampled_floor_ray_same_horizon_and_approaches v (p j) hv.1
  have hRightNative (j k : ℕ) :
      if i = 0 then
        (Bplus (hR (t j k)) x (x + finiteEdgeStep i) s : EReal) ≤ aInf
      else aSup ≤ (Bplus (hR (t j k)) x (x + finiteEdgeStep i) s : EReal) := by
    have hEventually : ∀ᶠ n in atTop, (v n).1 ≤ (wR j n).1 := by
      simpa only [wR] using
        eventually_first_le_sampled_right_ray v (leftEndpoint ξ)
          (rightEndpoint ξ) (q j) hv (by exact_mod_cast hqSide j)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hEventually
    obtain ⟨M, hreachW, hNative⟩ :=
      (hEvent s hs j k).1 x (wR j) (hRightRay j).2 i
    have hTransfer := right_ray_bounds_transfer
      (processEnvironment s) x i v (wR j) N M K hreach hreachW
      (fun n => ((hRightRay j).1 n).symm) hK
      (Bplus (hR (t j k)) x (x + finiteEdgeStep i) s : EReal) hNative
    simpa only [aInf, aSup] using hTransfer
  have hLeftNative (j k : ℕ) :
      if i = 0 then
        aSup ≤ (Bminus (hL (u j k)) x (x + finiteEdgeStep i) s : EReal)
      else (Bminus (hL (u j k)) x (x + finiteEdgeStep i) s : EReal) ≤ aInf := by
    have hEventually : ∀ᶠ n in atTop, (wL j n).1 ≤ (v n).1 := by
      simpa only [wL] using
        eventually_sampled_left_ray_first_le v (leftEndpoint ξ)
          (rightEndpoint ξ) (p j) hv (by exact_mod_cast hpSide j)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hEventually
    obtain ⟨M, hreachW, hNative⟩ :=
      (hEvent s hs j k).2 x (wL j) (hLeftRay j).2 i
    have hTransfer := left_ray_bounds_transfer
      (processEnvironment s) x i v (wL j) N M K hreach hreachW
      (hLeftRay j).1 hK
      (Bminus (hL (u j k)) x (x + finiteEdgeStep i) s : EReal) hNative
    simpa only [aInf, aSup] using hTransfer
  have hContRight := right_two_level_continuity
    μ hμ hmoment g hRate Bminus Bplus s (hLower s (hEsub hs))
    (hUpper s (hEsub hs)) hL hR leftEndpoint rightEndpoint
    hExtreme hInterval ξ q hqSide hqLim t htSide htLim
    x (x + finiteEdgeStep i)
  have hContLeft := left_two_level_continuity
    μ hμ hmoment g hRate Bminus Bplus s (hLower s (hEsub hs))
    (hUpper s (hEsub hs)) hL hR leftEndpoint rightEndpoint
    hExtreme hInterval ξ p hpSide hpLim u huSide huLim
    x (x + finiteEdgeStep i)
  have hRightBound := two_level_extended_bounds (i = 0) aInf aSup
    (fun j k => Bplus (hR (t j k)) x (x + finiteEdgeStep i) s)
    (fun j => Bplus (hR (rightEndpoint (q j))) x (x + finiteEdgeStep i) s)
    (Bplus (hR (rightEndpoint (rightEndpoint ξ))) x (x + finiteEdgeStep i) s)
    hContRight.1 hContRight.2 hRightNative
  have hLeftBound := two_level_extended_bounds (i ≠ 0) aInf aSup
    (fun j k => Bminus (hL (u j k)) x (x + finiteEdgeStep i) s)
    (fun j => Bminus (hL (leftEndpoint (p j))) x (x + finiteEdgeStep i) s)
    (Bminus (hL (leftEndpoint (leftEndpoint ξ))) x (x + finiteEdgeStep i) s)
    hContLeft.1 hContLeft.2 (fun j k => by
      by_cases hi : i = 0 <;> simpa [hi] using hLeftNative j k)
  refine ⟨N, hreach, ?_, ?_, ?_⟩
  · by_cases hi : i = 0
    · simpa only [ite_eq_left hi, aInf] using hRightBound
    · simpa [hi, aInf] using hLeftBound
  · by_cases hi : i = 0
    · simpa [hi, aSup] using hLeftBound
    · simpa only [ite_eq_right hi, aSup] using hRightBound
  · intro heq
    by_cases hi : i = 0
    · simp only [ite_eq_left hi] at heq ⊢
      have hLimE := tendsto_of_le_liminf_of_limsup_le
        (by simpa only [ite_eq_left hi, aInf] using hRightBound)
        (by rw [heq]; simpa [hi, aSup] using hLeftBound)
      exact EReal.tendsto_coe.mp hLimE
    · simp only [ite_eq_right hi] at heq ⊢
      have hLimE := tendsto_of_le_liminf_of_limsup_le
        (by simpa [hi, aInf] using hLeftBound)
        (by rw [heq]; simpa only [ite_eq_right hi, aSup] using hRightBound)
      exact EReal.tendsto_coe.mp hLimE

end LPP.Busemann.Proof
