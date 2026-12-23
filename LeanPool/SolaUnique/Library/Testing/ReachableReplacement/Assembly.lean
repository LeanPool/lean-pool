/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.UniformMass
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.Subsequence
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.Finite
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.Stability
public import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Load
public import LeanPool.SolaUnique.Library.FunctionalAnalysis.BrowderMinty.Surjective
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Instances.EReal.Lemmas
public import LeanPool.SolaUnique.Library.Common.Sobolev.CarrierMeasures
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergySolutions
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests

/-!
# Zero-load replacement of reaching sequences

This file proves `PLaplace.Testing.exists_zero_load_approximation`: on a bounded open `Ω ⊆ ℝⁿ`, `n
≥ 2`, `1 < p ≤ n`, for a DMM field `a` with
`a(x, 0) = 0`, a reaching sequence `v j → u` (data `g j - div F j`, `g j dx ⇀* μ`,
`F j → 0` in `L^{p'}`) has `u` finite a.e., and the same `u` is the a.e. limit of solutions
`U j ∈ W^{1,p}_0(Ω)` of `-div a(x, DU j) = f j` with smooth `f j dx ⇀* μ` of bounded mass.

1. `ae_finite_of_reaching` gives finiteness of `u` almost everywhere.
2. `exists_truncation_data` gives heights `k j → ∞`, `T j = T_{k j} u ∈ W^{1,p}_0(Ω)` with
   `-div a(x, D T j) = ℓ j`, measures `lam j ⇀* μ` representing `ℓ j` on smooth tests, of
   bounded total variation.
3. `exists_smooth_density_of_measure_load` gives smooth `f_{j,m}` with mass at most
   `|lam j|(Ω)` and `|∫ f_{j,m} w - ℓ j w| ≤ ‖Dw‖ / (m + 1)`, so their loads `L_{j,m}` converge to
   `ℓ j` in the dual norm (`RR6_tendsto_of_bound`).
4. Browder–Minty (`existsUnique_of_strict_monotone_hemicontinuous`, with completeness of the
Sobolev graph and
   reflexivity) solves `-div a(x, DU_{j,m}) = f_{j,m}` (`RR6_exists_solution`): the operator
   `U ↦ (z ↦ ∫ a(x, DU)·Dz)` is strictly monotone (`RR6_strictMono`, by the Poincaré bound
   `RR6_norm_le_grad`), hemicontinuous (`continuous_flux_dual_along_line`, dominated convergence in
   `continuous_flux_pairing_along_line`) and coercive (`flux_dual_apply_self_lower_bound`,
   `exists_coercive_radius`).
5. `tendsto_of_dual_tendsto` gives `U_{j,m} → T j` in `W^{1,p}_0(Ω)` as `m → ∞`.
6. A diagonal choice `m_j ≥ j` with `‖U_{j,m_j} - T j‖ < 1/(j+1)`. Weak-* convergence is first
   checked on smooth tests (dual error plus `lam j ⇀* μ`, through the classes of the tests,
   `exists_sobolev_of_smooth_compactSupport`), then extended to `C₀(Ω)` by density of smooth tests
   with the uniform masses of
   `f j` and of `g j` (uniform total variation bounds) (`RR6_tendsto_of_dense`,
   `RR6_abs_integral_sub_le`).
7. `U j - T j → 0` in `Lᵖ`, hence in measure; `exists_seq_tendsto_ae` extracts an a.e.
   convergent subsequence, along which `T j → u` (eventually `k j ≥ |u|`) gives `U j → u` a.e.;
   the data convergence and the mass bound persist along the subsequence.
-/

public section

section RR6Helpers

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty ENNReal

namespace PLaplace.Testing

variable {n : ℕ}

/-! ### The frozen dot product and length -/

/-! ### The flux functional -/

/-! ### Classes of smooth tests -/

/-! ### Loads of smooth densities and the Poincaré bound -/

/-- A Dirichlet smooth test is integrable on `Ω`. -/
theorem RR6_integrable {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : Problem.dirichlet.IsSmoothTest Ω f) :
    Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).restrict

/-- On a set of finite measure, a Dirichlet smooth test times an `Lᵖ(Ω)` class is integrable. -/
theorem RR6_integrable_mul {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) {f : (Fin n → ℝ) → ℝ}
    (hf : Problem.dirichlet.IsSmoothTest Ω f) {p : ℝ} [Fact (1 ≤ p)]
    (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (fun x => f x * u x) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ
  obtain ⟨B, hB⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2.1
  have hui : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp u).integrable (ENNReal.one_le_ofReal.2 (Fact.out : (1 : ℝ) ≤ p))
  exact hui.bdd_mul (c := B) hf.1.continuous.aestronglyMeasurable (ae_of_all _ hB)

/-- On a set of finite measure, the `L¹(Ω)` norm is bounded by a multiple of the `Lᵖ(Ω)` norm. -/
theorem RR6_integral_abs_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) (p : ℝ) [Fact (1 ≤ p)] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))),
      ∫ x in (Ω : Set (Fin n → ℝ)), |u x| ≤ K * ‖u‖ := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  set c := volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^
    (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) with hc_def
  have hc : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ ?_
    · rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith), sub_nonneg,
        div_le_div_iff_of_pos_left one_pos (by linarith) one_pos]
      exact hp1
    · rw [Measure.restrict_apply_univ]
      exact hΩ
  refine ⟨c.toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    (p := 1) (q := ENNReal.ofReal p) (ENNReal.one_le_ofReal.2 hp1) (Lp.aestronglyMeasurable u)
  have h2 : ∫ x in (Ω : Set (Fin n → ℝ)), |u x| =
      (eLpNorm u 1 (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
    rfl
  rw [h2, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) hc) h1

/-- The load `w ↦ ∫_Ω f w` of a Dirichlet smooth test `f` is continuous on `W^{1,p}_0(Ω)` when
`Ω` has finite measure. -/
theorem RR6_exists_load {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) (p : ℝ) [Fact (1 ≤ p)] {f : (Fin n → ℝ) → ℝ}
    (hf : Problem.dirichlet.IsSmoothTest Ω f) :
    ∃ F : StrongDual ℝ (zeroTraceSubspace Ω p), ∀ w : zeroTraceSubspace Ω p,
      F w = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (w : SobolevSpace Ω p).value x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  obtain ⟨B, hB⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨K, hK0, hK⟩ := RR6_integral_abs_le hΩ p
  let L : zeroTraceSubspace Ω p →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∫ x in (Ω : Set (Fin n → ℝ)), f x * (w : SobolevSpace Ω p).value x
      map_add' := fun w w' => by
        have hv : ((w + w' : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value =
            (w : SobolevSpace Ω p).value + (w' : SobolevSpace Ω p).value := rfl
        rw [hv, ← integral_add (RR6_integrable_mul hΩ hf _) (RR6_integrable_mul hΩ hf _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (w : SobolevSpace Ω p).value
          (w' : SobolevSpace Ω p).value] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c w => by
        have hv : ((c • w : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value =
            c • (w : SobolevSpace Ω p).value := rfl
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [hv, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (w : SobolevSpace Ω p).value] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
  refine ⟨L.mkContinuous (B * K) fun w => ?_, fun w => rfl⟩
  have hui : Integrable (w : SobolevSpace Ω p).value (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp _).integrable (ENNReal.one_le_ofReal.2 hp1)
  calc ‖L w‖ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), B * |(w : SobolevSpace Ω p).value x| :=
        norm_integral_le_of_norm_le (hui.abs.const_mul B) (ae_of_all _ fun x => by
          rw [norm_mul, Real.norm_eq_abs (((w : SobolevSpace Ω p).value : _ → ℝ) x)]
          exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))
    _ = B * ∫ x in (Ω : Set (Fin n → ℝ)), |(w : SobolevSpace Ω p).value x| :=
        integral_const_mul _ _
    _ ≤ B * (K * ‖(w : SobolevSpace Ω p).value‖) := mul_le_mul_of_nonneg_left (hK _) hB0
    _ ≤ B * (K * ‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sobolev_norm_value_le _) hK0) hB0
    _ = B * K * ‖w‖ := by ring

/-- On a bounded open set, the graph norm on `W^{1,p}_0(Ω)` is controlled by the gradient norm. -/
theorem RR6_norm_le_grad [NeZero n] (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] :
    ∃ K : ℝ, 0 < K ∧ ∀ w : zeroTraceSubspace Ω p,
      ‖w‖ ≤ K * ‖(w : SobolevSpace Ω p).grad‖ := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  obtain ⟨CP, hCP⟩ := norm_le_grad_of_memW10_boundedOpen hn p Ω hΩb
  refine ⟨1 + CP, by positivity, fun w => ?_⟩
  have h2 : ‖(w : SobolevSpace Ω p).value‖ ≤ CP * ‖(w : SobolevSpace Ω p).grad‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    calc _ ≤ ((CP : ℝ≥0∞) * eLpNorm (⇑(w : SobolevSpace Ω p).grad) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
          (hCP w)
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  calc ‖w‖ = ‖(w : SobolevSpace Ω p)‖ := rfl
    _ ≤ ‖(w : SobolevSpace Ω p).value‖ + ‖(w : SobolevSpace Ω p).grad‖ := sobolev_norm_le_add _
    _ ≤ CP * ‖(w : SobolevSpace Ω p).grad‖ + ‖(w : SobolevSpace Ω p).grad‖ := by linarith
    _ = (1 + (CP : ℝ)) * ‖(w : SobolevSpace Ω p).grad‖ := by ring

/-! ### The monotonicity defect -/

/-! ### The Leray–Lions operator: existence of solutions (Browder–Minty) -/

/-- The gradient norm of a Sobolev element is at most its graph norm. -/
theorem RR6_norm_grad_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace Ω p) : ‖w.grad‖ ≤ ‖w‖ :=
  WithLp.norm_snd_le (x := w.1)

/-- Strict monotonicity of the Leray–Lions operator `A`: for `u ≠ v`, the defect
`∫ (a(x, Du) - a(x, Dv))·(Du - Dv)` is positive, since it vanishes only when `Du = Dv` a.e.,
and then `u = v` by the Poincaré bound. -/
theorem RR6_strictMono {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (A : zeroTraceSubspace Ω p → StrongDual ℝ (zeroTraceSubspace Ω p))
    (hA : ∀ u z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = A u z)
    (hstrict : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η))
    {K : ℝ} (hK : ∀ w : zeroTraceSubspace Ω p, ‖w‖ ≤ K * ‖(w : SobolevSpace Ω p).grad‖)
    (u v : zeroTraceSubspace Ω p) (huv : u ≠ v) : 0 < (A u - A v) (u - v) := by
  obtain ⟨hi, he⟩ := integral_fluxDefect_eq_dual_sub a (A v) (A u) v u (hA v) (hA u)
  rw [← he]
  have hδ0 : 0 ≤ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x =>
      dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((u : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) := by
    filter_upwards [hstrict] with x hx
    by_cases h : WithLp.ofLp ((u : SobolevSpace Ω p).grad x) =
        WithLp.ofLp ((v : SobolevSpace Ω p).grad x)
    · rw [h, sub_self, sub_self]
      simp [dot]
    · exact (hx _ _ h).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hδ0) fun h0 => huv ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hδ0 hi).1 h0.symm
  have hg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (u : SobolevSpace Ω p).grad x = (v : SobolevSpace Ω p).grad x := by
    filter_upwards [hz, hstrict] with x hx hx'
    by_contra h
    have h' : WithLp.ofLp ((u : SobolevSpace Ω p).grad x) ≠
        WithLp.ofLp ((v : SobolevSpace Ω p).grad x) := fun e => h (WithLp.ofLp_injective _ e)
    have h2 := hx' _ _ h'
    have h3 : dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((u : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) = 0 := hx
    linarith
  have hgz : ((u - v : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad = 0 := by
    rw [zeroTrace_grad_sub]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (u : SobolevSpace Ω p).grad (v : SobolevSpace Ω p).grad,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))), hg] with x h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3, sub_self, Pi.zero_apply]
  have h := hK (u - v)
  rw [hgz, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- Existence of solutions of `-div a(x, DU) = L` in `W^{1,p}_0(Ω)` for every
`L ∈ (W^{1,p}_0(Ω))′`: the operator `U ↦ (z ↦ ∫ a(x, DU)·Dz)` is strictly monotone,
hemicontinuous and coercive on the reflexive Banach space `W^{1,p}_0(Ω)` by Browder–Minty. -/
theorem RR6_exists_solution [NeZero n] {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    (haDMM : ∃ (c₀ c₁ : ℝ) (a₀ a₁ : (Fin n → ℝ) → ℝ), 0 < c₀ ∧ 0 < c₁ ∧
      Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (L : StrongDual ℝ (zeroTraceSubspace Ω p)) :
    ∃ U : zeroTraceSubspace Ω p, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = L z := by
  obtain ⟨c₀, c₁, a₀, a₁, hc₀, hc₁, ha₀, ha₁, hstr⟩ := haDMM
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x :=
    hstr.mono fun x hx => ⟨hx.2.1, fun ξ => (hx.2.2.2.2 ξ).2⟩
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ :=
    hstr.mono fun x hx ξ => (hx.2.2.2.2 ξ).1
  have hI₀ : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), a₀ x :=
    integral_nonneg_of_ae (hstr.mono fun x hx => hx.1)
  choose A hA using fun u : zeroTraceSubspace Ω p =>
    exists_dual_of_flux hp ha hc₁ ha₁ hgrow (u : SobolevSpace Ω p)
  obtain ⟨K, hK0, hK⟩ := RR6_norm_le_grad Ω hΩ p
  have hmono := RR6_strictMono A hA (hstr.mono fun x hx => hx.2.2.2.1) hK
  have hhemi := continuous_flux_dual_along_line hp ha hc₁ ha₁ hgrow A hA
  have hcoerc := exists_coercive_radius hp hK0 hc₀ hI₀ (fun u => A u u)
    (fun u : zeroTraceSubspace Ω p => ‖(u : SobolevSpace Ω p).grad‖) hK
    (flux_dual_apply_self_lower_bound A hA ha₀ hcoer)
  -- Browder–Minty on the reflexive space `W^{1,p}_0(Ω)`
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  obtain ⟨U, hU, -⟩ := existsUnique_of_strict_monotone_hemicontinuous
    (reflexive_w1pZero Ω p hp) A hmono hhemi hcoerc L
  exact ⟨U, fun z => ⟨(hA U z).1, (hA U z).2.trans (by rw [hU])⟩⟩

/-- Dual-norm convergence from pointwise error bounds `|L m w - ℓ w| ≤ N w / (m + 1)` with
`N w ≤ ‖w‖`. -/
theorem RR6_tendsto_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ls : ℕ → StrongDual ℝ E) (ℓ : StrongDual ℝ E) (N : E → ℝ) (hN : ∀ w, N w ≤ ‖w‖)
    (h : ∀ (m : ℕ) (w : E), |Ls m w - ℓ w| ≤ 1 / ((m : ℝ) + 1) * N w) :
    Tendsto Ls atTop (𝓝 ℓ) := by
  have hb : ∀ m : ℕ, ‖Ls m - ℓ‖ ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    refine ContinuousLinearMap.opNorm_le_bound _ Nat.one_div_pos_of_nat.le fun w => ?_
    rw [sub_apply, Real.norm_eq_abs]
    exact (h m w).trans (mul_le_mul_of_nonneg_left (hN w) Nat.one_div_pos_of_nat.le)
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun m => norm_nonneg _) hb tendsto_one_div_add_atTop_nhds_zero_nat)

/-! ### Weak-* convergence of densities -/

/-- Integration against an integrable density is Lipschitz on `C₀(X)` with constant `∫ |f|`. -/
theorem RR6_abs_integral_sub_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} {f : X → ℝ} (hf : Integrable f ν)
    (ψ φ : C₀(X, ℝ)) :
    |∫ y, f y * ψ y ∂ν - ∫ y, f y * φ y ∂ν| ≤ (∫ y, |f y| ∂ν) * ‖ψ - φ‖ := by
  have hi : ∀ χ : C₀(X, ℝ), Integrable (fun y => f y * χ y) ν := fun χ =>
    hf.mul_bdd χ.continuous.aestronglyMeasurable
      (ae_of_all _ fun y => χ.toBCF.norm_coe_le_norm y)
  rw [← integral_sub (hi ψ) (hi φ)]
  have e : (fun y => f y * ψ y - f y * φ y) = fun y => f y * (ψ - φ) y := by
    funext y
    rw [sub_apply, mul_sub]
  rw [e, ← Real.norm_eq_abs]
  calc ‖∫ y, f y * (ψ - φ) y ∂ν‖ ≤ ∫ y, |f y| * ‖ψ - φ‖ ∂ν := by
        refine norm_integral_le_of_norm_le (hf.abs.mul_const _) (ae_of_all _ fun y => ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((ψ - φ).toBCF.norm_coe_le_norm y) (abs_nonneg _)
    _ = (∫ y, |f y| ∂ν) * ‖ψ - φ‖ := integral_mul_const _ _

/-- Convergence on a dense set extends to every point for uniformly Lipschitz maps, when the limit
is itself the pointwise limit of uniformly Lipschitz maps. -/
theorem RR6_tendsto_of_dense {E : Type*} [SeminormedAddCommGroup E] (Fs Gs : ℕ → E → ℝ)
    (Λ : E → ℝ) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ j x y, |Fs j x - Fs j y| ≤ M * ‖x - y‖)
    (hG : ∀ j x y, |Gs j x - Gs j y| ≤ M * ‖x - y‖)
    (hGΛ : ∀ x, Tendsto (fun j => Gs j x) atTop (𝓝 (Λ x))) (D : Set E) (hD : Dense D)
    (hFD : ∀ x ∈ D, Tendsto (fun j => Fs j x) atTop (𝓝 (Λ x))) (x : E) :
    Tendsto (fun j => Fs j x) atTop (𝓝 (Λ x)) := by
  have hΛ : ∀ x y, |Λ x - Λ y| ≤ M * ‖x - y‖ := fun x y =>
    le_of_tendsto' ((continuous_abs.tendsto _).comp ((hGΛ x).sub (hGΛ y))) fun j => hG j x y
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.1 hD x (ε / (3 * (M + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hFD y hyD) (ε / 3) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hxy : ‖x - y‖ < ε / (3 * (M + 1)) := by
    rw [← dist_eq_norm, dist_comm]
    exact hy
  have hMb : M * ‖x - y‖ ≤ ε / 3 := by
    calc M * ‖x - y‖ ≤ (M + 1) * (ε / (3 * (M + 1))) :=
          mul_le_mul (by linarith) hxy.le (norm_nonneg _) (by linarith)
      _ = ε / 3 := by field_simp
  have h1 := abs_le.1 (hF j x y)
  have h2 := hN j hj
  rw [Real.dist_eq] at h2 ⊢
  have h2' := abs_lt.1 h2
  have h3 := hΛ y x
  rw [norm_sub_rev] at h3
  have h3' := abs_le.1 h3
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2'.1, h2'.2, h3'.1, h3'.2]

end PLaplace.Testing

end RR6Helpers

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty

namespace PLaplace.Testing

/-- DMM, Remark 3.6: on a bounded open `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 < p ≤ n`, for a DMM field with
`a(x, 0) = 0`, a sequence `v j ∈ W^{1,p}_0(Ω)` solving `-div a(x, Dv j) = g j - div F j` with
smooth `g j dx ⇀* μ` on `C₀(Ω)`, smooth `F j → 0` in `L^{p'}` and `v j → u` a.e. in the extended
reals has `u` finite a.e. and admits smooth `f j` and `U j ∈ W^{1,p}_0(Ω)` with
`-div a(x, DU j) = f j`, `f j dx ⇀* μ`, uniformly bounded `‖f j‖_{L¹}` and `U j → u` a.e.. -/
theorem exists_zero_load_approximation {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hn : 2 ≤ n)
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (haDMM : ∃ (c₀ c₁ : ℝ) (a₀ a₁ : (Fin n → ℝ) → ℝ), 0 < c₀ ∧ 0 < c₁ ∧
      Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hμ : μ.toJordanDecomposition.posPart.Regular ∧ μ.toJordanDecomposition.negPart.Regular)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (hgt : ∀ j, Problem.dirichlet.IsSmoothTest Ω (g j))
    (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hFt : ∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧
      tsupport (F j) ⊆ (Ω : Set (Fin n → ℝ)))
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hg : (∀ j, Integrable (fun y : ↥(Problem.dirichlet.carrier Ω) => g j y)
        (Measure.comap Subtype.val volume)) ∧
      ∀ ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ y, g j y * ψ y ∂(Measure.comap Subtype.val volume)) atTop
          (𝓝 (∫ᵛ y, ψ y ∂<•μ)))
    (hF : Tendsto (fun j => eLpNorm (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x))) :
    (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), u x ≠ ⊤ ∧ u x ≠ ⊥) ∧
      ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (U : ℕ → zeroTraceSubspace Ω p),
        (∀ j, Problem.dirichlet.IsSmoothTest Ω (f j)) ∧
        (∀ j, ∀ z : zeroTraceSubspace Ω p,
          Integrable (fun x => dot (a x (WithLp.ofLp ((U j : SobolevSpace Ω p).grad x)))
              (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          Integrable (fun x => f j x * (z : SobolevSpace Ω p).value x)
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)),
              dot (a x (WithLp.ofLp ((U j : SobolevSpace Ω p).grad x)))
                (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
            ∫ x in (Ω : Set (Fin n → ℝ)), f j x * (z : SobolevSpace Ω p).value x) ∧
        ((∀ j, Integrable (fun y : ↥(Problem.dirichlet.carrier Ω) => f j y)
            (Measure.comap Subtype.val volume)) ∧
          ∀ ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ),
            Tendsto (fun j => ∫ y, f j y * ψ y ∂(Measure.comap Subtype.val volume)) atTop
              (𝓝 (∫ᵛ y, ψ y ∂<•μ))) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |f j x| ≤ M) ∧
        ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
          Tendsto (fun j => (((U j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop
            (𝓝 (u x)) := by
  -- step 1: almost-everywhere finiteness of the reaching limit
  have hfin := ae_finite_of_reaching Ω hΩ hn p hp hpn a ha haDMM μ hμ u v g hgt F hFt hv hg hF hlim
  refine ⟨hfin, ?_⟩
  -- step 2: truncation data
  obtain ⟨k, T, lam, ℓ, -, hkt, hTval, hTeq, hℓlam, hlamw, Mlam, hMlam⟩ :=
    exists_truncation_data Ω hΩ hn p hp hpn a ha haDMM μ hμ u v g hgt F hFt hv hg hF hlim
  have : NeZero n := ⟨by omega⟩
  -- the normed structure of `W^{1,p}_0(Ω)` is bound locally to keep instance search short
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  have hΩfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩ.measure_lt_top.ne
  -- step 3: approximation by smooth densities and their loads
  choose fs hfs hfsM hfsE using fun (j m : ℕ) =>
    exists_smooth_density_of_measure_load Ω hΩ hp (lam j) (ℓ j) (hℓlam j)
      (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose Ls hLs using fun (j m : ℕ) => RR6_exists_load hΩfin p (hfs j m)
  have hLconv : ∀ j, Tendsto (Ls j) atTop (𝓝 (ℓ j)) := by
    intro j
    refine RR6_tendsto_of_bound (Ls j) (ℓ j)
      (fun w : zeroTraceSubspace Ω p => ‖(w : SobolevSpace Ω p).grad‖)
      (fun w => RR6_norm_grad_le (w : SobolevSpace Ω p)) fun m w => ?_
    rw [hLs j m w]
    exact hfsE j m w
  -- step 4: regularized solutions (Browder–Minty)
  choose Us hUs using fun (j m : ℕ) => RR6_exists_solution hΩ hp ha haDMM (Ls j m)
  -- step 5: stability under dual convergence
  have hUconv : ∀ j, Tendsto (Us j) atTop (𝓝 (T j)) := fun j =>
    tendsto_of_dual_tendsto (lt_of_lt_of_le (by decide : 0 < 2) hn) Ω hΩ p hp a ha haDMM (ℓ j)
      (T j) (hTeq j) (Ls j) (Us j) (hUs j) (hLconv j)
  -- step 6: diagonalization
  have hdiag : ∀ j : ℕ, ∃ m : ℕ, j ≤ m ∧ dist (Us j m) (T j) < 1 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hUconv j) _ Nat.one_div_pos_of_nat
    exact ⟨max N j, le_max_right _ _, hN _ (le_max_left _ _)⟩
  choose ms hmsj hmsd using hdiag
  -- uniform masses
  have hmass : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |fs j (ms j) x| ≤ max Mlam 0 := fun j =>
    (hfsM j (ms j)).trans ((hMlam j).trans (le_max_left _ _))
  obtain ⟨Mg, hMg0, hMg⟩ := uniformMass_of_densityWeakStar Ω g hgt μ hμ hg
  have hmeas : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  have hfi : ∀ j, Integrable (fun y : ↥(Problem.dirichlet.carrier Ω) => fs j (ms j) y)
      (Measure.comap Subtype.val volume) := fun j =>
    (integrableOn_iff_comap_subtypeVal hmeas).1 (RR6_integrable (hfs j (ms j)))
  -- weak-* convergence of the densities
  have hweak : ∀ ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ y, fs j (ms j) y * ψ y ∂(Measure.comap Subtype.val volume)) atTop
        (𝓝 (∫ᵛ y, ψ y ∂<•μ)) := by
    refine RR6_tendsto_of_dense
      (fun j ψ => ∫ y, fs j (ms j) y * ψ y ∂(Measure.comap Subtype.val volume))
      (fun j ψ => ∫ y, g j y * ψ y ∂(Measure.comap Subtype.val volume))
      (fun ψ => ∫ᵛ y, ψ y ∂<•μ) (M := max (max Mlam 0) Mg) (le_max_of_le_right hMg0)
      (fun j ψ φ => ?_) (fun j ψ φ => ?_) hg.2 _ (dense_smooth_testSpace Problem.dirichlet Ω hΩ)
      (fun ψ hψ => ?_)
    · refine (RR6_abs_integral_sub_le (hfi j) ψ φ).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [integral_subtype_comap hmeas fun x => |fs j (ms j) x|]
      exact (hmass j).trans (le_max_left _ _)
    · refine (RR6_abs_integral_sub_le (hg.1 j) ψ φ).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [integral_subtype_comap hmeas fun x => |g j x|]
      exact (hMg j).trans (le_max_right _ _)
    · obtain ⟨φ, hφ, hφx⟩ := exists_smoothTest_of_mem_smoothTestSubmodule hΩ ψ hψ
      obtain ⟨zS, hzv, hzg⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := p) hφ.1 hφ.2.1
      have hzmem : zS ∈ zeroTraceSubspace Ω p :=
        Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨φ, hφ.1, hφ.2.1, hφ.2.2, hzv, hzg⟩)
      obtain ⟨z, hz⟩ : ∃ z : zeroTraceSubspace Ω p, (z : SobolevSpace Ω p) = zS :=
        ⟨⟨zS, hzmem⟩, rfl⟩
      rw [← hz] at hzv hzg
      have hFz : ∀ j, ∫ y, fs j (ms j) y * ψ y ∂(Measure.comap Subtype.val volume) =
          ∫ x in (Ω : Set (Fin n → ℝ)), fs j (ms j) x * (z : SobolevSpace Ω p).value x := by
        intro j
        simp only [hφx]
        rw [integral_subtype_comap hmeas fun x => fs j (ms j) x * φ x]
        refine integral_congr_ae ?_
        filter_upwards [hzv] with x hx
        rw [hx]
      have hlz : ∀ j, ∫ᵛ y, ψ y ∂<•(lam j) = ℓ j z := by
        intro j
        rw [hℓlam j φ z hφ hzv hzg]
        simp only [hφx]
      have hdiff : Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)),
          fs j (ms j) x * (z : SobolevSpace Ω p).value x) - ℓ j z) atTop (𝓝 0) := by
        have h0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) * ‖(z : SobolevSpace Ω p).grad‖) atTop
            (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
            ‖(z : SobolevSpace Ω p).grad‖
        refine squeeze_zero_norm (fun j => ?_) h0
        rw [Real.norm_eq_abs]
        refine (hfsE j (ms j) z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (hmsj j) 1)
      have h2 := hdiff.add (hlamw ψ)
      rw [zero_add] at h2
      refine h2.congr fun j => ?_
      rw [hFz j, hlz j]
      ring
  -- step 7: the same limit, along an a.e.-convergent subsequence
  have hval : Tendsto (fun j =>
      ((Us j (ms j) - T j : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    calc ‖((Us j (ms j) - T j : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value‖
        ≤ ‖((Us j (ms j) - T j : zeroTraceSubspace Ω p) : SobolevSpace Ω p)‖ :=
          sobolev_norm_value_le _
      _ = dist (Us j (ms j)) (T j) := (dist_eq_norm _ _).symm
      _ ≤ 1 / ((j : ℝ) + 1) := (hmsd j).le
  obtain ⟨σ, hσ, hσae⟩ := exists_seq_tendsto_ae Ω
    (fun j => ⇑((Us j (ms j) - T j : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value)
    ⇑(0 : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (tendstoInMeasure_of_tendsto_Lp hval)
  refine ⟨fun j => fs (σ j) (ms (σ j)), fun j => Us (σ j) (ms (σ j)),
    fun j => hfs _ _, fun j z => ⟨(hUs _ _ z).1, RR6_integrable_mul hΩfin (hfs _ _) _,
      (hUs _ _ z).2.trans (hLs _ _ z)⟩,
    ⟨fun j => hfi (σ j), fun ψ => (hweak ψ).comp hσ.tendsto_atTop⟩,
    ⟨max Mlam 0, le_max_right _ _, fun j => hmass (σ j)⟩, ?_⟩
  have hTae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ j,
      (((T j : SobolevSpace Ω p).value x : ℝ) : EReal) =
        max (-((k j : ℝ) : EReal)) (min ((k j : ℝ) : EReal) (u x)) := ae_all_iff.2 hTval
  have hsub : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ j,
      ((Us j (ms j) - T j : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value x =
        (Us j (ms j) : SobolevSpace Ω p).value x - (T j : SobolevSpace Ω p).value x :=
    ae_all_iff.2 fun j => Lp.coeFn_sub _ _
  filter_upwards [hσae, hfin, hTae, hsub,
    Lp.coeFn_zero ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))]
    with x hx hux hTx hsx h0x
  obtain ⟨hut, hub⟩ := hux
  obtain ⟨r, hur⟩ : ∃ r : ℝ, ((r : ℝ) : EReal) = u x := ⟨_, EReal.coe_toReal hut hub⟩
  have hkσ : Tendsto (fun j => k (σ j)) atTop atTop := hkt.comp hσ.tendsto_atTop
  have hT : Tendsto (fun j => (T (σ j) : SobolevSpace Ω p).value x) atTop (𝓝 r) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hkσ.eventually_ge_atTop |r|] with j hj
    have h := hTx (σ j)
    rw [← hur] at h
    have h1 : min ((k (σ j) : ℝ) : EReal) (r : EReal) = r :=
      min_eq_right (EReal.coe_le_coe_iff.2 ((le_abs_self r).trans hj))
    have h2 : max (-((k (σ j) : ℝ) : EReal)) (r : EReal) = r := by
      refine max_eq_right ?_
      rw [← EReal.coe_neg]
      exact EReal.coe_le_coe_iff.2 (by linarith [neg_abs_le r])
    rw [h1, h2] at h
    exact (EReal.coe_eq_coe_iff.1 h).symm
  have hW : Tendsto (fun j =>
      ((Us (σ j) (ms (σ j)) - T (σ j) : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value x)
      atTop (𝓝 0) := by
    have h := hx
    rw [h0x, Pi.zero_apply] at h
    exact h
  have hU : Tendsto (fun j => (Us (σ j) (ms (σ j)) : SobolevSpace Ω p).value x) atTop (𝓝 r) := by
    have h := hW.add hT
    rw [zero_add] at h
    refine h.congr fun j => ?_
    rw [hsx (σ j)]
    ring
  rw [← hur]
  exact EReal.tendsto_coe.2 hU

end PLaplace.Testing

end
