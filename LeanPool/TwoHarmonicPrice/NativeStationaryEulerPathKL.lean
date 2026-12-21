/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerPolygonalLaw
public import LeanPool.TwoHarmonicPrice.NativeStationaryEulerEnergyBudget

/-! # Entropy of the two canonical signed periodic Euler limit laws -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace C201.AppendixB.Path

/-- The native same-driver signed limit on the original physical window. -/
def nativePeriodicWindowEulerLimit {Ω d m : Type*} [Fintype m] {a b : ℝ} (ab : a ≤ b)
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ)
    (W : Icc a b → Ω → m → ℝ) (Y : Ω → d → ℝ) : Icc a b → Ω → d → ℝ :=
  nativeEulerPathLimit
    (fun n (t : Icc a b) ↦
      nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
        (fun s ↦ W (projIcc a b ab s)) Y n t)

private theorem nnrealStep_readback (a b : ℝ≥0) (ab : a ≤ b) (n : ℕ) :
    Real.toNNReal (((b : ℝ) - (a : ℝ)) / (n : ℝ)) = (b - a) / (n : ℝ≥0) := by
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _
      (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ab)) (by positivity)),
    NNReal.coe_div, NNReal.coe_sub ab, NNReal.coe_natCast]

private theorem nnrealUniformPhysicalDate_readback (a b : ℝ≥0) (ab : a ≤ b) (n : ℕ) :
    nativeUniformPhysicalDate (a : ℝ) (b : ℝ) n = fun k : ℕ ↦
      ((a + (k : ℝ≥0) * ((b - a) / (n : ℝ≥0)) : ℝ≥0) : ℝ) := by
  funext k
  simp only [nativeUniformPhysicalDate, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_sub ab, NNReal.coe_natCast]
  ring

/-- The forward-to-reversed-drift entropy of the actual continuous lifted
limits is at most duration times the stationary torus inverse-mobility
energy. The two signed drivers can live on different filtered probability
spaces and have the same initial lift law. The supplied stationarity is
of the forward limit's torus marginal at every physical date. -/
theorem nativeStationaryPeriodicEulerPathLaw_klDiv_le_energy {Ω Ξ m : Type*} {d : ℕ}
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
    (hInit : (P : Measure Ω).map Y = (Q : Measure Ξ).map Z) (period : Fin d → ℝ)
    (pp : ∀ i, 0 < period i) (βc : ∀ i, ContDiff ℝ 1 (fun x ↦ β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x ↦ v x i)) (sc : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x)
    (hM : ∀ x, (σ x * (σ x).transpose).PosDef) (π : Measure (LiftedPathTorus period))
    (hπ :
      ∀ t,
        HasLaw
          (fun ω ↦
            liftedPathTorusQuotient period
              (nativePeriodicWindowEulerLimit (NNReal.coe_le_coe.mpr hab.le) .forward β v σ W
                Y t ω))
          π (P : Measure Ω)) :
    let ab : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab.le
    let X := nativePeriodicWindowEulerLimit ab .forward β v σ W Y
    let R := nativePeriodicWindowEulerLimit ab .reversed β v σ V Z
    let L := (P.map (nativePolygonalLimitPath ab X)).toMeasure
    let M := (Q.map (nativePolygonalLimitPath ab R)).toMeasure
    klDiv L M ≤
      ENNReal.ofReal
        (((b : ℝ) - (a : ℝ)) * ∫ q, nativeEulerTorusMobilityEnergy period v σ q ∂π) := by
  classical
  let ab : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab.le
  let X := nativePeriodicWindowEulerLimit ab .forward β v σ W Y
  let R := nativePeriodicWindowEulerLimit ab .reversed β v σ V Z
  let W' (s : ℝ) := W (projIcc (a : ℝ) (b : ℝ) ab s)
  let n := nativeEulerLimitGrid
  let h (j : ℕ) : ℝ≥0 := (b - a) / (n j : ℝ≥0)
  let T (j k : ℕ) : ℝ := ((a + (k : ℝ≥0) * h j : ℝ≥0) : ℝ)
  have hn (j : ℕ) : 0 < n j := by
    dsimp [n, nativeEulerLimitGrid]
    positivity
  have hh (j : ℕ) : 0 < h j := div_pos (tsub_pos_of_lt hab) (Nat.cast_pos.mpr (hn j))
  have hstep (j : ℕ) : Real.toNNReal (((b : ℝ) - (a : ℝ)) / (n j : ℝ)) = h j :=
    nnrealStep_readback a b hab.le (n j)
  have hdate (j : ℕ) : nativeUniformPhysicalDate a b (n j) = T j :=
    nnrealUniformPhysicalDate_readback a b hab.le (n j)
  obtain ⟨μ, hμ, _, hP⟩ :=
    nativePeriodicSignedEulerPolygonalLaw_tendsto P ab F W wd gaussW Wcont .forward β v σ Y Ym
      period pp βc vc sc βp vp sp
  obtain ⟨ν, hν, _, hQ⟩ :=
    nativePeriodicSignedEulerPolygonalLaw_tendsto Q ab G V vd gaussV Vcont .reversed β v σ Z
      Zm period pp βc vc sc βp vp sp
  obtain ⟨X₀, hX₀, hXm, _, hXc, hU, _⟩ :=
    native_periodic_signed_euler_continuous_adapted_limit (P : Measure Ω) ab F W wd Wcont
      .forward β v σ Y Ym period pp βc vc sc βp vp sp
  have hXsame : X₀ = X := hX₀
  rw [hXsame] at hXm hXc hU
  have hXmeas (t : Icc (a : ℝ) (b : ℝ)) : Measurable (X t) :=
    (hXm t).mono (wd.pastLe t) le_rfl
  have hβ : Measurable β := Measurable.of_eval fun i ↦ (βc i).continuous.measurable
  have hv : Measurable v := Measurable.of_eval fun i ↦ (vc i).continuous.measurable
  have hσ (i : Fin d) (j : m) : Measurable (fun x ↦ σ x i j) := (sc i j).continuous.measurable
  have hY : Measurable Y := Ym.mono (wd.pastLe _) le_rfl
  have hW (s : ℝ≥0) (j : m) : Measurable (fun ω ↦ W' s ω j) :=
    (wd.eval (projIcc (a : ℝ) (b : ℝ) ab (s : ℝ)) j).mono (wd.pastLe _) le_rfl
  have hclip : (fun s : ℝ ↦ W' (projIcc (a : ℝ) (b : ℝ) ab s)) = W' := by
    funext s
    change
      W (projIcc (a : ℝ) (b : ℝ) ab (projIcc (a : ℝ) (b : ℝ) ab s)) =
        W (projIcc (a : ℝ) (b : ℝ) ab s)
    rw [projIcc_val ab]
  have hc :=
    (nativeOriginalBrownianSampledEulerHistory_energy_tendsto (P : Measure Ω) a b hab.le β v σ
        W' Y (fun i ↦ (βc i).continuous.measurable) (fun i ↦ (vc i).continuous)
        (fun i j ↦ (sc i j).continuous) hY hW hM period pp vp sp π X hXmeas hXc hπ
        (by simpa only [hclip] using hU)).2
  let H (j : ℕ) := nativeSampledEulerHistory .forward β v σ (T j) W' Y (n j)
  let cost (j : ℕ) (p : Fin (n j + 1) → Fin d → ℝ) : ℝ≥0∞ :=
    ∑ k : Fin (n j), nativeGaussianEulerEnergyCharge v σ (h j) (p k.castSucc)
  have costMeas (j : ℕ) : Measurable (cost j) :=
    Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_nativeGaussianEulerEnergyCharge v σ (h j) hv hσ).comp
        (measurable_pi_apply k.castSucc)
  have hf (j : ℕ) :
    (μ j).toMeasure =
      nativeGaussianEulerHistoryLaw .forward β v σ (h j) ((P : Measure Ω).map Y) (n j) := by
    rw [← hstep j]
    exact hμ j
  have hr (j : ℕ) :
    (ν j).toMeasure =
      nativeGaussianEulerHistoryLaw .reversed β v σ (h j) ((P : Measure Ω).map Y) (n j) := by
    rw [← hstep j, hInit]
    exact hν j
  have hH (j : ℕ) : HasLaw (H j) (μ j).toMeasure (P : Measure Ω) := by
    rw [hf j]
    simpa only [H, W', hdate j, hstep j] using
      nativeUniformWindowSampledEulerHistory_hasLaw P ab F W wd gaussW .forward β v σ Y Ym hβ
        hv hσ (n j) (hn j)
  have hb (j : ℕ) :
    klDiv (μ j).toMeasure (ν j).toMeasure ≤ ∫⁻ ω, cost j (H j ω) ∂(P : Measure Ω) := by
    calc
      _ ≤ ∫⁻ p, cost j p ∂(μ j).toMeasure := by
        rw [hf j, hr j]
        exact
          nativeGaussianEulerHistoryLaw_klDiv_le_energy β v σ (h j) ((P : Measure Ω).map Y) hβ
            hv hσ (hh j) hM (n j)
      _ = _ := by
        rw [← (hH j).map_eq, lintegral_map' (costMeas j).aemeasurable (hH j).aemeasurable]
  change
    klDiv (P.map (nativePolygonalLimitPath ab X)).toMeasure
        (Q.map (nativePolygonalLimitPath ab R)).toMeasure ≤
      _
  exact nativePolygonalPathLaw_klDiv_le_budget μ ν hP hQ hc hb

end C201.AppendixB.Path
