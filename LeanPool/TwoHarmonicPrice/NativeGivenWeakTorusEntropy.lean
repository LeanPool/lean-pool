/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGivenWeakPathEntropy
public import LeanPool.TwoHarmonicPrice.NativeWeakPrincipalLift

/-! # Physical weak-path entropy with a common torus initial law -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace C201.AppendixB.Path

/-- The stationary inverse-mobility energy controls the native KL of the
actual physical torus paths of the two supplied signed weak solutions,
using only equality of their actual initial torus laws. The real lift
representatives can have different initial distributions. If the second
physical law equals literal reversal of the first, the same budget
controls the actual reversal KL and the symmetric likelihood entropy,
and the two reversal laws are mutually absolutely continuous. -/
theorem nativeStationaryWindowWeakSolution_torus_klDiv_le_energy {Ω Ξ m : Type*} {d : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype m] (P : ProbabilityMeasure Ω)
    (Q : ProbabilityMeasure Ξ) {a b : ℝ≥0} (hab : a < b)
    (F : Icc (a : ℝ) (b : ℝ) → MeasurableSpace Ω)
    (G : Icc (a : ℝ) (b : ℝ) → MeasurableSpace Ξ) (W : Icc (a : ℝ) (b : ℝ) → Ω → m → ℝ)
    (V : Icc (a : ℝ) (b : ℝ) → Ξ → m → ℝ) (wd : NativeWindowDriverWitness (P : Measure Ω) F W)
    (vd : NativeWindowDriverWitness (Q : Measure Ξ) G V)
    (gaussW :
      ∀ s t,
        s ≤ t →
          HasLaw (fun ω j ↦ W t ω j - W s ω j)
            (Measure.pi fun _ : m ↦ gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ))))
            (P : Measure Ω))
    (gaussV :
      ∀ s t,
        s ≤ t →
          HasLaw (fun ξ j ↦ V t ξ j - V s ξ j)
            (Measure.pi fun _ : m ↦ gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ))))
            (Q : Measure Ξ))
    (Wcont : ∀ᵐ ω ∂(P : Measure Ω), ∀ j, Continuous (fun t ↦ W t ω j))
    (Vcont : ∀ᵐ ξ ∂(Q : Measure Ξ), ∀ j, Continuous (fun t ↦ V t ξ j))
    (β v : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) m ℝ) (Y : Ω → Fin d → ℝ)
    (Z : Ξ → Fin d → ℝ)
    (Ym :
      @Measurable Ω (Fin d → ℝ) (F ⟨a, left_mem_Icc.2 (NNReal.coe_le_coe.mpr hab.le)⟩) _ Y)
    (Zm :
      @Measurable Ξ (Fin d → ℝ) (G ⟨a, left_mem_Icc.2 (NNReal.coe_le_coe.mpr hab.le)⟩) _ Z)
    (X : Icc (a : ℝ) (b : ℝ) → Ω → Fin d → ℝ) (R : Icc (a : ℝ) (b : ℝ) → Ξ → Fin d → ℝ)
    (hX :
      NativeWindowWeakSolution (P : Measure Ω) (NNReal.coe_le_coe.mpr hab.le) F W
        (nativeLiftSignedDrift .forward β v) σ Y X)
    (hR :
      NativeWindowWeakSolution (Q : Measure Ξ) (NNReal.coe_le_coe.mpr hab.le) G V
        (nativeLiftSignedDrift .reversed β v) σ Z R)
    (period : Fin d → ℝ) (pp : ∀ i, 0 < period i) (βc : ∀ i, ContDiff ℝ 1 (fun x ↦ β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x ↦ v x i)) (sc : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x)
    (hM : ∀ x, (σ x * (σ x).transpose).PosDef) (π : Measure (LiftedPathTorus period))
    (hπ : ∀ t, HasLaw (fun ω ↦ liftedPathTorusQuotient period (X t ω)) π (P : Measure Ω))
    (hInitTor :
      (P : Measure Ω).map
          (fun ω ↦
            liftedPathTorusQuotient period
              (X ⟨a, left_mem_Icc.2 (NNReal.coe_le_coe.mpr hab.le)⟩ ω)) =
        (Q : Measure Ξ).map
          (fun ξ ↦
            liftedPathTorusQuotient period
              (R ⟨a, left_mem_Icc.2 (NNReal.coe_le_coe.mpr hab.le)⟩ ξ))) :
    let ab : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab.le
    let Ltor := (P : Measure Ω).map (nativeWeakPhysicalWindowPath period ab X)
    let Mtor := (Q : Measure Ξ).map (nativeWeakPhysicalWindowPath period ab R)
    let rev := Ltor.map (reverseTorusLiftedPath period)
    let B := ((b : ℝ) - (a : ℝ)) * ∫ q, nativeEulerTorusMobilityEnergy period v σ q ∂π
    klDiv Ltor Mtor ≤ ENNReal.ofReal B ∧
      (Mtor = rev →
        klDiv Ltor rev ≤ ENNReal.ofReal B ∧
          Ltor ≪ rev ∧
            rev ≪ Ltor ∧
              Integrable
                  (fun x ↦
                    2 * |midpointRNLog Ltor rev x| * Real.tanh |midpointRNLog Ltor rev x|)
                  (ENNReal.ofReal (1 / 2 : ℝ) • (Ltor + rev)) ∧
                (∫ x,
                    2 * |midpointRNLog Ltor rev x| *
                      Real.tanh
                        |midpointRNLog Ltor rev
                            x| ∂(ENNReal.ofReal (1 / 2 : ℝ) • (Ltor + rev))) ≤
                  B) := by
  classical
  let ab : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab.le
  let l : Icc (a : ℝ) (b : ℝ) := ⟨a, left_mem_Icc.2 ab⟩
  let q := liftedPathTorusQuotient period
  let lift := nativePrincipalTorusLift period pp
  let Y' := lift ∘ q ∘ Y
  let Z' := lift ∘ q ∘ Z
  let X' (t : Icc (a : ℝ) (b : ℝ)) (ω : Ω) := X t ω + nativePrincipalLiftShift period pp (Y ω)
  let R' (t : Icc (a : ℝ) (b : ℝ)) (ξ : Ξ) := R t ξ + nativePrincipalLiftShift period pp (Z ξ)
  have hqm : Measurable q := (continuous_liftedPathTorusQuotient period).measurable
  have hlm : Measurable lift := measurable_nativePrincipalTorusLift period pp
  have hY₀ :=
    nativeWindowWeakSolution_at_left (P : Measure Ω) ab F W
      (nativeLiftSignedDrift .forward β v) σ Y X hX
  have hZ₀ :=
    nativeWindowWeakSolution_at_left (Q : Measure Ξ) ab G V
      (nativeLiftSignedDrift .reversed β v) σ Z R hR
  have hStartX : (P : Measure Ω).map (q ∘ X l) = (P : Measure Ω).map (q ∘ Y) :=
    Measure.map_congr (hY₀.fun_comp q)
  have hStartR : (Q : Measure Ξ).map (q ∘ R l) = (Q : Measure Ξ).map (q ∘ Z) :=
    Measure.map_congr (hZ₀.fun_comp q)
  have hInit : (P : Measure Ω).map (q ∘ Y) = (Q : Measure Ξ).map (q ∘ Z) :=
    hStartX.symm.trans (hInitTor.trans hStartR)
  have hQY : @Measurable Ω (LiftedPathTorus period) (F l) _ (q ∘ Y) := hqm.comp Ym
  have hQZ : @Measurable Ξ (LiftedPathTorus period) (G l) _ (q ∘ Z) := hqm.comp Zm
  have hY'm : @Measurable Ω (Fin d → ℝ) (F l) _ Y' := hlm.comp hQY
  have hZ'm : @Measurable Ξ (Fin d → ℝ) (G l) _ Z' := hlm.comp hQZ
  have hInit' : (P : Measure Ω).map Y' = (Q : Measure Ξ).map Z' := by
    change (P : Measure Ω).map (lift ∘ (q ∘ Y)) = (Q : Measure Ξ).map (lift ∘ (q ∘ Z))
    rw [← Measure.map_map hlm (hQY.mono (wd.pastLe l) le_rfl), ←
      Measure.map_map hlm (hQZ.mono (vd.pastLe l) le_rfl), hInit]
  have hDrift (sign : NativeCurrentSign) (x : Fin d → ℝ) (z : Fin d → ℤ) :
    nativeLiftSignedDrift sign β v (x + nativeRectPeriod period z) =
      nativeLiftSignedDrift sign β v x := by
    funext i
    simp only [nativeLiftSignedDrift, βp, vp]
  have hX' :
    NativeWindowWeakSolution (P : Measure Ω) ab F W (nativeLiftSignedDrift .forward β v) σ Y'
      X' :=
    nativeWindowWeakSolution_principalLift (P : Measure Ω) ab F W wd
      (nativeLiftSignedDrift .forward β v) σ Y X Ym hX period pp (hDrift .forward) sp
  have hR' :
    NativeWindowWeakSolution (Q : Measure Ξ) ab G V (nativeLiftSignedDrift .reversed β v) σ Z'
      R' :=
    nativeWindowWeakSolution_principalLift (Q : Measure Ξ) ab G V vd
      (nativeLiftSignedDrift .reversed β v) σ Z R Zm hR period pp (hDrift .reversed) sp
  have hπ' (t : Icc (a : ℝ) (b : ℝ)) : HasLaw (fun ω ↦ q (X' t ω)) π (P : Measure Ω) :=
    (hπ t).congr
      (Eventually.of_forall fun ω ↦ nativePrincipalLiftShift_position period pp _ _)
  have hL :
    (P : Measure Ω).map (nativeWeakPhysicalWindowPath period ab X') =
      (P : Measure Ω).map (nativeWeakPhysicalWindowPath period ab X) :=
    Measure.map_congr
      (nativeWeakPhysicalWindowPath_principalLift_ae_eq (P : Measure Ω) ab period pp Y X
        hX.continuous)
  have hM' :
    (Q : Measure Ξ).map (nativeWeakPhysicalWindowPath period ab R') =
      (Q : Measure Ξ).map (nativeWeakPhysicalWindowPath period ab R) :=
    Measure.map_congr
      (nativeWeakPhysicalWindowPath_principalLift_ae_eq (Q : Measure Ξ) ab period pp Z R
        hR.continuous)
  have hKL :=
    nativeStationaryWindowWeakSolution_klDiv_le_energy P Q hab F G W V wd vd gaussW gaussV
      Wcont Vcont β v σ Y' Z' hY'm hZ'm hInit' X' R' hX' hR' period pp βc vc sc βp vp sp hM π
      hπ'
  dsimp only at hKL
  rw [hL, hM'] at hKL
  exact hKL.2.2.2

end C201.AppendixB.Path
