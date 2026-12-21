/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeStationaryEulerPathKL
public import LeanPool.TwoHarmonicPrice.NativeSignedWeakEulerIdentification
public import LeanPool.TwoHarmonicPrice.NativeWeakPhysicalPath

/-! # Entropy of actual signed weak solutions on their given filtrations -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace C201.AppendixB.Path

private theorem normalizedPath_ae_eq {Ω d : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a b : ℝ} (ab : a ≤ b) {X Y : Icc a b → Ω → d → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (hXY : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    nativePolygonalLimitPath ab X =ᵐ[P] nativePolygonalLimitPath ab Y := by
  filter_upwards [hX, hY, hXY] with ω hx hy h
  apply ContinuousMap.ext
  intro r
  rw [nativePolygonalLimitPath_apply ab X ω hx, nativePolygonalLimitPath_apply ab Y ω hy]
  exact h _

/-- The directed path-KL budget for supplied forward and reversed-drift
weak solutions on their original filtered probability spaces. The bound
holds both on normalized real lift paths and on the physical torus paths
retaining the entire based real increment. If the second physical law is
the literal reversal of the first, it controls both reversal likelihoods
and the actual symmetric-observation entropy. -/
theorem nativeStationaryWindowWeakSolution_klDiv_le_energy {Ω Ξ m : Type*} {d : ℕ}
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
    (hInit : (P : Measure Ω).map Y = (Q : Measure Ξ).map Z)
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
    (hπ : ∀ t, HasLaw (fun ω ↦ liftedPathTorusQuotient period (X t ω)) π (P : Measure Ω)) :
    let ab : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab.le
    let L := (P : Measure Ω).map (nativePolygonalLimitPath ab X)
    let M := (Q : Measure Ξ).map (nativePolygonalLimitPath ab R)
    let Ltor := (P : Measure Ω).map (nativeWeakPhysicalWindowPath period ab X)
    let Mtor := (Q : Measure Ξ).map (nativeWeakPhysicalWindowPath period ab R)
    let rev := Ltor.map (reverseTorusLiftedPath period)
    let B := ((b : ℝ) - (a : ℝ)) * ∫ q, nativeEulerTorusMobilityEnergy period v σ q ∂π
    AEMeasurable (nativePolygonalLimitPath ab X) (P : Measure Ω) ∧
      AEMeasurable (nativePolygonalLimitPath ab R) (Q : Measure Ξ) ∧
        klDiv L M ≤ ENNReal.ofReal B ∧
          klDiv Ltor Mtor ≤ ENNReal.ofReal B ∧
            (Mtor = rev →
              klDiv Ltor rev ≤ ENNReal.ofReal B ∧
                Ltor ≪ rev ∧
                  rev ≪ Ltor ∧
                    Integrable
                        (fun x ↦
                          2 * |midpointRNLog Ltor rev x| *
                            Real.tanh |midpointRNLog Ltor rev x|)
                        (ENNReal.ofReal (1 / 2 : ℝ) • (Ltor + rev)) ∧
                      (∫ x,
                          2 * |midpointRNLog Ltor rev x| *
                            Real.tanh
                              |midpointRNLog Ltor rev
                                  x| ∂(ENNReal.ofReal (1 / 2 : ℝ) • (Ltor + rev))) ≤
                        B) := by
  classical
  let ab : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab.le
  let X₀ := nativePeriodicWindowEulerLimit ab .forward β v σ W Y
  let R₀ := nativePeriodicWindowEulerLimit ab .reversed β v σ V Z
  let Xpath := nativePolygonalLimitPath ab X
  let Rpath := nativePolygonalLimitPath ab R
  let L := (P : Measure Ω).map Xpath
  let M := (Q : Measure Ξ).map Rpath
  let Ltor := (P : Measure Ω).map (nativeWeakPhysicalWindowPath period ab X)
  let Mtor := (Q : Measure Ξ).map (nativeWeakPhysicalWindowPath period ab R)
  let rev := Ltor.map (reverseTorusLiftedPath period)
  let B := ((b : ℝ) - (a : ℝ)) * ∫ q, nativeEulerTorusMobilityEnergy period v σ q ∂π
  have hwX :=
    native_periodic_signed_euler_identifies_weak_solution (P : Measure Ω) ab F W wd Wcont
      .forward β v σ Y Ym period pp βc vc sc βp vp sp
  have hwR :=
    native_periodic_signed_euler_identifies_weak_solution (Q : Measure Ξ) ab G V vd Vcont
      .reversed β v σ Z Zm period pp βc vc sc βp vp sp
  have hXeq : ∀ᵐ ω ∂(P : Measure Ω), ∀ t, X t ω = X₀ t ω := hwX.2 X hX
  have hReq : ∀ᵐ ξ ∂(Q : Measure Ξ), ∀ t, R t ξ = R₀ t ξ := hwR.2 R hR
  have hXPath : Xpath =ᵐ[(P : Measure Ω)] nativePolygonalLimitPath ab X₀ :=
    normalizedPath_ae_eq (P : Measure Ω) ab hX.continuous hwX.1.continuous hXeq
  have hRPath : Rpath =ᵐ[(Q : Measure Ξ)] nativePolygonalLimitPath ab R₀ :=
    normalizedPath_ae_eq (Q : Measure Ξ) ab hR.continuous hwR.1.continuous hReq
  have hπ₀ (t : Icc (a : ℝ) (b : ℝ)) :
    HasLaw (fun ω ↦ liftedPathTorusQuotient period (X₀ t ω)) π (P : Measure Ω) := by
    apply (hπ t).congr
    filter_upwards [hXeq] with ω hω
    exact congrArg (liftedPathTorusQuotient period) (hω t).symm
  obtain ⟨_, _, hX₀m, _⟩ :=
    nativePeriodicSignedEulerPolygonalLaw_tendsto P ab F W wd gaussW Wcont .forward β v σ Y Ym
      period pp βc vc sc βp vp sp
  obtain ⟨_, _, hR₀m, _⟩ :=
    nativePeriodicSignedEulerPolygonalLaw_tendsto Q ab G V vd gaussV Vcont .reversed β v σ Z
      Zm period pp βc vc sc βp vp sp
  have hXm : AEMeasurable Xpath (P : Measure Ω) := hX₀m.congr hXPath.symm
  have hRm : AEMeasurable Rpath (Q : Measure Ξ) := hR₀m.congr hRPath.symm
  have hReal : klDiv L M ≤ ENNReal.ofReal B := by
    change klDiv ((P : Measure Ω).map Xpath) ((Q : Measure Ξ).map Rpath) ≤ ENNReal.ofReal B
    rw [Measure.map_congr hXPath, Measure.map_congr hRPath]
    exact
      nativeStationaryPeriodicEulerPathLaw_klDiv_le_energy P Q hab F G W V wd vd gaussW gaussV
        Wcont Vcont β v σ Y Z Ym Zm hInit period pp βc vc sc βp vp sp hM π hπ₀
  have hPhys : klDiv Ltor Mtor ≤ ENNReal.ofReal B := by
    have hf := measurable_nativePhysicalTorusPath period
    have hL : L.map (nativePhysicalTorusPath period) = Ltor :=
      hf.aemeasurable.map_map_of_aemeasurable hXm
    have hM' : M.map (nativePhysicalTorusPath period) = Mtor :=
      hf.aemeasurable.map_map_of_aemeasurable hRm
    rw [← hL, ← hM']
    exact (klDiv_map_le L M hf).trans hReal
  refine ⟨hXm, hRm, hReal, hPhys, ?_⟩
  intro hReverse
  change Mtor = rev at hReverse
  have hRev : klDiv Ltor rev ≤ ENNReal.ofReal B := by
    rw [← hReverse]
    exact hPhys
  have hForwardAC : Ltor ≪ rev :=
    (klDiv_ne_top_iff.mp (hRev.trans_lt ENNReal.ofReal_lt_top).ne).1
  have hRevKL : klDiv rev Ltor ≤ ENNReal.ofReal B :=
    (klDiv_involutive_reverse Ltor (measurable_reverseTorusLiftedPath period)
          (reverseLiftedPath_involutive _
            (continuous_liftedPathTorusQuotient period))).trans_le
      hRev
  have hReverseAC : rev ≪ Ltor :=
    (klDiv_ne_top_iff.mp (hRevKL.trans_lt ENNReal.ofReal_lt_top).ne).1
  have hB : 0 ≤ B := by
    apply mul_nonneg (sub_nonneg.mpr ab)
    apply integral_nonneg
    intro q
    obtain ⟨x, rfl⟩ := (liftedPathTorusQuotient_isOpenQuotientMap period).surjective q
    rw [nativeEulerTorusMobilityEnergy_quotient period v σ vp sp]
    exact nativeEulerMobilityEnergy_nonneg v σ x (hM x)
  exact
    ⟨hRev, hForwardAC, hReverseAC, torusPath_midpointRN_entropy_budget period Ltor hB hRev⟩

end C201.AppendixB.Path
