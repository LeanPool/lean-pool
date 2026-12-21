/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.NativePolygonalInterpolation
public import LeanPool.TwoHarmonicPrice.NativeSignedEulerContinuousLimit
public import LeanPool.TwoHarmonicPrice.NativeSampledEulerHistory
public import LeanPool.TwoHarmonicPrice.NativeEntropyWeakLimit

/-! # The deterministic images of the actual node laws converge to the signed Euler limits -/

@[expose] public section

noncomputable section

open Filter MeasureTheory InformationTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators BoundedContinuousFunction ENNReal Topology

namespace C201.AppendixB.Path

private theorem physicalClock_at_node {a b : ℝ} (ab : a ≤ b) (n : ℕ) (k : Fin (n + 1)) :
    (nativePolygonalPhysicalClock ab (nativePolygonalNodeDate n k) : ℝ) =
      nativeUniformPhysicalDate a b n k := by
  change a + (b - a) * ((k.1 : ℝ) / (n : ℝ)) = a + (b - a) * (k.1 : ℝ) / (n : ℝ)
  rw [mul_div_assoc]

theorem nativePolygonalLimitPath_apply {Ω d : Type*} {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → d → ℝ) (ω : Ω) (hx : Continuous (fun t ↦ X t ω))
    (t : NativePolygonalClock) :
    nativePolygonalLimitPath ab X ω t = X (nativePolygonalPhysicalClock ab t) ω := by
  have h : Continuous (fun t ↦ X (nativePolygonalPhysicalClock ab t) ω) :=
    hx.comp (nativePolygonalPhysicalClock ab).continuous
  simp only [nativePolygonalLimitPath, dite_eq_left h, ContinuousMap.coe_mk]

theorem nativePolygonalUniformPhysicalDate_monotone (a b : ℝ) (ab : a ≤ b) (n : ℕ) :
    Monotone (nativeUniformPhysicalDate a b n) := by
  intro k l hkl
  unfold nativeUniformPhysicalDate
  have hkl' : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
  exact
    add_le_add (le_refl _)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkl' (sub_nonneg.mpr ab))
        (by positivity))

private theorem signedEuler_at_earlier_node {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (hT : Monotone T) (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (ω : Ω) {k n : ℕ} (hk : k ≤ n) :
    nativeSignedLiftEulerPath sign β v σ T W Y n (T k) ω =
      nativeSignedLiftEulerNode sign β v σ T W Y k ω := by
  induction n with
  | zero =>
    have h : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases h : k ≤ n
    · simpa only [nativeSignedLiftEulerPath, ite_eq_left (hT h)] using ih h
    · have eq : k = n + 1 := by omega
      subst k
      exact native_signed_lift_euler_path_node sign β v σ T hT W Y (n + 1) ω

/-- The polygonal image reads precisely the finite sampled history. The
original continuous interpolation agrees with the history at the grid dates. -/
theorem nativeSampledEulerHistory_eq_normalized_nodes {Ω d m : Type*} [Fintype m]
    {a b : ℝ} (ab : a ≤ b) (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → d → m → ℝ) (W : Icc a b → Ω → m → ℝ) (Y : Ω → d → ℝ) (n : ℕ) (ω : Ω)
    (k : Fin (n + 1)) :
    let T := nativeUniformPhysicalDate a b n
    let W' := fun s ↦ W (projIcc a b ab s)
    nativeSampledEulerHistory sign β v σ T W' Y n ω k =
      nativeSignedLiftEulerPath sign β v σ T W' Y n
        (nativePolygonalPhysicalClock ab (nativePolygonalNodeDate n k)) ω := by
  dsimp only
  rw [physicalClock_at_node]
  exact
    (signedEuler_at_earlier_node sign β v σ _
        (nativePolygonalUniformPhysicalDate_monotone a b ab n) _ Y ω
        (Nat.le_of_lt_succ k.isLt)).symm

/-- Almost sure convergence of random paths implies weak convergence of
their actual pushforward probability laws. -/
theorem nativeProbabilityMeasure_map_tendsto_of_ae {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure Ω) (A : ℕ → Ω → E) (X : Ω → E)
    (hA : ∀ j, AEMeasurable (A j) (P : Measure Ω))
    (hc : ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun j ↦ A j ω) atTop (𝓝 (X ω))) :
    AEMeasurable X (P : Measure Ω) ∧ Tendsto (fun j ↦ P.map (A j)) atTop (𝓝 (P.map X)) := by
  have hX := aemeasurable_of_tendsto_metrizable_ae' hA hc
  refine ⟨hX, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_⟩
  have hmap (g : Ω → E) (hg : AEMeasurable g (P : Measure Ω)) :
    (∫ x, f x ∂(P.map g : Measure E)) = ∫ ω, f (g ω) ∂(P : Measure Ω) :=
    integral_map hg f.continuous.aestronglyMeasurable
  simp only [hmap _ hX, fun j ↦ hmap (A j) (hA j)]
  exact
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun j ↦ f.continuous.measurable.aestronglyMeasurable.comp_aemeasurable (hA j))
      (integrable_const _) (fun j ↦ ae_of_all _ (fun ω ↦ f.norm_coe_le_norm (A j ω)))
      (hc.mono fun ω h ↦ f.continuous.continuousAt.tendsto.comp h)

private theorem limitGrid_mesh :
    Tendsto (fun j ↦ 1 / (nativeEulerLimitGrid j : ℝ)) atTop (𝓝 0) := by
  have h (j : ℕ) : (1 : ℝ) / (nativeEulerLimitGrid j : ℝ) = ((1 : ℝ) / 16) ^ j := by
    simp [nativeEulerLimitGrid]
  simpa only [h] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 16) (by norm_num) (by norm_num))

/-- Applying the single deterministic polygonal map to the actual signed Euler
node histories produces paths converging almost surely to the same normalized
continuous Euler limit. The original Brownian interpolation is used only at
its exact nodes and as the available uniform approximation. -/
theorem nativeSampledEulerPolygonal_ae_tendsto {Ω d m : Type*} [MeasurableSpace Ω] [Fintype d]
    [Fintype m] (P : ProbabilityMeasure Ω) {a b : ℝ} (ab : a ≤ b) (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (W : Icc a b → Ω → m → ℝ)
    (Y : Ω → d → ℝ) (X : Icc a b → Ω → d → ℝ)
    (hc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t ↦ X t ω))
    (hu :
      ∀ᵐ ω ∂(P : Measure Ω),
        TendstoUniformly
          (fun j (t : Icc a b) ↦
            nativeSignedLiftEulerPath sign β v σ
              (nativeUniformPhysicalDate a b (nativeEulerLimitGrid j))
              (fun s ↦ W (projIcc a b ab s)) Y (nativeEulerLimitGrid j) t ω)
          (fun t ↦ X t ω) atTop) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto
        (fun j ↦
          nativePolygonalInterpolation (nativeEulerLimitGrid j)
            (nativeSampledEulerHistory sign β v σ
              (nativeUniformPhysicalDate a b (nativeEulerLimitGrid j))
              (fun s ↦ W (projIcc a b ab s)) Y (nativeEulerLimitGrid j) ω))
        atTop (𝓝 (nativePolygonalLimitPath ab X ω)) := by
  filter_upwards [hc, hu] with ω hcont hunif
  let A (j : ℕ) (t : NativePolygonalClock) :=
    nativeSignedLiftEulerPath sign β v σ
      (nativeUniformPhysicalDate a b (nativeEulerLimitGrid j)) (fun s ↦ W (projIcc a b ab s))
      Y (nativeEulerLimitGrid j) (nativePolygonalPhysicalClock ab t) ω
  have hpos (j : ℕ) : 0 < nativeEulerLimitGrid j := by
    unfold nativeEulerLimitGrid
    positivity
  have hx (t : NativePolygonalClock) :
    nativePolygonalLimitPath ab X ω t = X (nativePolygonalPhysicalClock ab t) ω :=
    nativePolygonalLimitPath_apply ab X ω hcont t
  have hA : TendstoUniformly A (nativePolygonalLimitPath ab X ω) atTop := by
    have he :
      (fun t ↦ X (nativePolygonalPhysicalClock ab t) ω) =
        (nativePolygonalLimitPath ab X ω : NativePolygonalClock → d → ℝ) :=
      funext fun t ↦ (hx t).symm
    have hcomp : TendstoUniformly A (fun t ↦ X (nativePolygonalPhysicalClock ab t) ω) atTop :=
      hunif.comp (nativePolygonalPhysicalClock ab)
    rw [he] at hcomp
    exact hcomp
  have he (j : ℕ) (k : Fin (nativeEulerLimitGrid j + 1)) :
    nativeSampledEulerHistory sign β v σ
        (nativeUniformPhysicalDate a b (nativeEulerLimitGrid j))
        (fun s ↦ W (projIcc a b ab s)) Y (nativeEulerLimitGrid j) ω k =
      A j (nativePolygonalNodeDate (nativeEulerLimitGrid j) k) :=
    nativeSampledEulerHistory_eq_normalized_nodes ab sign β v σ W Y (nativeEulerLimitGrid j) ω
      k
  convert nativePolygonalInterpolation_tendsto hpos limitGrid_mesh A _ hA using 1
  funext j
  congr 1
  exact funext (he j)

/-- If the supplied history has its matching signed Gaussian law, the
deterministic image converges weakly to the law of the actual continuous limit.
No second moment of the initial lift is required. -/
theorem nativeSampledEulerPolygonalLaw_tendsto {Ω d m : Type*} [MeasurableSpace Ω] [Fintype d]
    [Fintype m] (P : ProbabilityMeasure Ω) {a b : ℝ} (ab : a ≤ b) (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (W : Icc a b → Ω → m → ℝ)
    (Y : Ω → d → ℝ) (X : Icc a b → Ω → d → ℝ)
    (hc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t ↦ X t ω))
    (hu :
      ∀ᵐ ω ∂(P : Measure Ω),
        TendstoUniformly
          (fun j (t : Icc a b) ↦
            nativeSignedLiftEulerPath sign β v σ
              (nativeUniformPhysicalDate a b (nativeEulerLimitGrid j))
              (fun s ↦ W (projIcc a b ab s)) Y (nativeEulerLimitGrid j) t ω)
          (fun t ↦ X t ω) atTop)
    (μ : (j : ℕ) → ProbabilityMeasure (Fin (nativeEulerLimitGrid j + 1) → d → ℝ))
    (hμ :
      ∀ j,
        HasLaw
          (nativeSampledEulerHistory sign β v σ
            (nativeUniformPhysicalDate a b (nativeEulerLimitGrid j))
            (fun s ↦ W (projIcc a b ab s)) Y (nativeEulerLimitGrid j))
          (μ j : Measure _) (P : Measure Ω)) :
    AEMeasurable (nativePolygonalLimitPath ab X) (P : Measure Ω) ∧
      Tendsto (fun j ↦ (μ j).map (nativePolygonalInterpolation (nativeEulerLimitGrid j)))
        atTop (𝓝 (P.map (nativePolygonalLimitPath ab X))) := by
  let H j :=
    nativeSampledEulerHistory sign β v σ
      (nativeUniformPhysicalDate a b (nativeEulerLimitGrid j)) (fun s ↦ W (projIcc a b ab s))
      Y (nativeEulerLimitGrid j)
  let I j := nativePolygonalInterpolation (E := d → ℝ) (nativeEulerLimitGrid j)
  have hm (j : ℕ) : AEMeasurable (I j ∘ H j) (P : Measure Ω) :=
    (nativePolygonalInterpolation_measurable _).comp_aemeasurable (hμ j).aemeasurable
  obtain ⟨hmX, hlim⟩ :=
    nativeProbabilityMeasure_map_tendsto_of_ae P (fun j ↦ I j ∘ H j)
      (nativePolygonalLimitPath ab X) hm
      (nativeSampledEulerPolygonal_ae_tendsto P ab sign β v σ W Y X hc hu)
  refine ⟨hmX, ?_⟩
  have he (j : ℕ) : (μ j).map (I j) = P.map (I j ∘ H j) := by
    apply Subtype.ext
    change (μ j : Measure _).map (I j) = (P : Measure Ω).map (I j ∘ H j)
    rw [← (hμ j).map_eq]
    exact
      (nativePolygonalInterpolation_measurable _).aemeasurable.map_map_of_aemeasurable
        (hμ j).aemeasurable
  simpa only [← he] using hlim

/-- Both signs use exactly the same deterministic map; hence the weak limit
bound uses only KL of node histories. The finite budget can be the actual
Euler energy sum, separately supplied with its convergence proof. -/
theorem nativePolygonalPathLaw_klDiv_le_budget {d : Type*} [Fintype d]
    {P Q : ProbabilityMeasure C(NativePolygonalClock, d → ℝ)}
    (μ ν : (j : ℕ) → ProbabilityMeasure (Fin (nativeEulerLimitGrid j + 1) → d → ℝ))
    (hP :
      Tendsto (fun j ↦ (μ j).map (nativePolygonalInterpolation (nativeEulerLimitGrid j)))
        atTop (𝓝 P))
    (hQ :
      Tendsto (fun j ↦ (ν j).map (nativePolygonalInterpolation (nativeEulerLimitGrid j)))
        atTop (𝓝 Q))
    {c : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hc : Tendsto c atTop (𝓝 C))
    (h : ∀ j, klDiv (μ j).toMeasure (ν j).toMeasure ≤ c j) :
    klDiv (P : Measure C(NativePolygonalClock, d → ℝ))
        (Q : Measure C(NativePolygonalClock, d → ℝ)) ≤
      C := by
  apply klDiv_weak_limit_le_budget hP hQ hc
  intro j
  exact (klDiv_map_le _ _ (nativePolygonalInterpolation_measurable _)).trans (h j)

end C201.AppendixB.Path
