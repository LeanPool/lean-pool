/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.UniformMass
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Instances.EReal.Lemmas
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Limits of reaching sequences are finite almost everywhere

Let `v j ∈ W^{1,p}_0(Ω)` solve `-div a(x, D v j) = g j - div F j` on a bounded open `Ω`, for a
DMM field `a`, with `g j dx` weak-* convergent on `C₀(Ω)` and `F j → 0` in `L^{p'}`. If `v j → u`
a.e. in the extended reals, then `u` is finite a.e. `PLaplace.Testing.ae_finite_of_reaching`.

Proof. The uniform mass bound `∫ |g j| ≤ M` comes from
`PLaplace.Testing.uniformMass_of_densityWeakStar`. Testing the equation of `v j` with the
truncation `T_k v j ∈ W^{1,p}_0(Ω)` gives the energy bound
`c₀ ∫ |D T_k v j|^p ≤ 2 (k ∫ |g j| + ∫ a₀ + K ∫ |F j|^{p'})` (`PLaplace.Testing.RR3_energy`,
coercivity and Young's inequality), so `∫ |D T_k v j|^p ≤ C k` for `k ≥ 1` and all large `j`.
Zero-trace Poincaré and Chebyshev give `k^p |{|v j| ≥ k}| ≤ C' k` (`PLaplace.Testing.RR3_level`).
At a point where `v j → ±∞`, eventually `|v j| ≥ k`, so `|{u = ±∞}| ≤ C' k^{1-p} → 0`.
-/

public section

section RR3Helpers

open MeasureTheory Filter Topology

namespace PLaplace.Testing

/-- The real norm of the frozen length is the length. -/
theorem RR3_norm_len {n : ℕ} (ξ : Fin n → ℝ) : ‖len ξ‖ = len ξ :=
  Real.norm_of_nonneg (PLaplace.len_nonneg ξ)

/-- Cauchy–Schwarz for the frozen dot product and length. -/
theorem RR3_dot_le {n : ℕ} (ξ η : Fin n → ℝ) : dot ξ η ≤ len ξ * len η := by
  have h := real_inner_le_norm (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 η)
  rw [PLaplace.norm_ofLp_eq_len, PLaplace.norm_ofLp_eq_len, PiLp.inner_apply] at h
  simpa [dot, mul_comm] using h

/-- Where `|t| ≥ k`, the truncation has modulus exactly `k`. -/
theorem RR3_abs_trunc_of_le (k : ℝ) (hk : 0 < k) {t : ℝ} (ht : k ≤ |t|) :
    |trunc k hk t| = k := by
  unfold trunc
  rcases le_abs'.1 ht with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, abs_neg, abs_of_pos hk]
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_pos hk]

/-- Truncation energy estimate (DMM, Theorem 2.5 (i), first step): if `w` solves
`-div a(x, D w) = g - div F` tested with its truncation `z = T_k w`, and `a` is coercive with
constants `c₀`, `a₀`, then
`c₀ ∫ |D z|^p ≤ 2 (k ∫ |g| + ∫ a₀ + K ∫ |F|^{p'})`, with `K` depending only on `p` and `c₀`. -/
theorem RR3_energy {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (a₀ : (Fin n → ℝ) → ℝ),
      Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ) →
      ∀ (k : ℝ) (hk : 0 < k) (w z : SobolevSpace Ω p), IsTruncationOf k hk w z →
      ∀ (g : (Fin n → ℝ) → ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ)),
      Integrable g (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp (fun x => len (F x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => g x * z.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (F x) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp (z.grad x)) →
      c₀ * ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤
        2 * (k * ∫ x in (Ω : Set (Fin n → ℝ)), |g x|) + 2 * (∫ x in (Ω : Set (Fin n → ℝ)), a₀ x) +
          2 * (K * ∫ x in (Ω : Set (Fin n → ℝ)), len (F x) ^ (p / (p - 1))) := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  obtain ⟨K, hK, hY⟩ := young_mul_le_with_constant hpq (half_pos hc₀)
  refine ⟨K, hK, fun a a₀ ha₀ hcoer k hk w z hz g F hg hF h1 h2 h3 heq => ?_⟩
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := hpq.symm.pos
  have hX : Integrable (fun x => ‖z.grad x‖ ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    integrable_norm_rpow z.grad
  have hYi : Integrable (fun x => len (F x) ^ (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := hF.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at h
    simpa only [RR3_norm_len] using h
  -- coercivity on `{|w| < k}`, and `D z = 0` off it
  have hlow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), c₀ * ‖z.grad x‖ ^ p - a₀ x ≤
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) := by
    filter_upwards [hcoer, hz.2] with x hx hzx
    rw [hzx]
    split_ifs with hlt
    · rw [PLaplace.norm_ofLp_eq_len]
      exact hx.2 _
    · have h0 : dot (a x (WithLp.ofLp (w.grad x)))
          (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n))) = 0 := by
        simp [dot]
      rw [norm_zero, Real.zero_rpow hp0.ne', mul_zero, zero_sub, h0]
      linarith [hx.1]
  -- the load term: `|T_k w| ≤ k`
  have hgz : ∫ x in (Ω : Set (Fin n → ℝ)), g x * z.value x ≤
      k * ∫ x in (Ω : Set (Fin n → ℝ)), |g x| := by
    have hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ‖g x * z.value x‖ ≤ k * |g x| := by
      filter_upwards [hz.1] with x hzx
      rw [hzx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm k]
      exact mul_le_mul_of_nonneg_left (abs_trunc_le_height k hk _) (abs_nonneg _)
    calc ∫ x in (Ω : Set (Fin n → ℝ)), g x * z.value x
        ≤ ‖∫ x in (Ω : Set (Fin n → ℝ)), g x * z.value x‖ := Real.le_norm_self _
      _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), k * |g x| :=
          norm_integral_le_of_norm_le (hg.abs.const_mul k) hb
      _ = k * ∫ x in (Ω : Set (Fin n → ℝ)), |g x| := integral_const_mul _ _
  -- the flux term: Cauchy–Schwarz and Young
  have hFz : ∀ x, dot (F x) (WithLp.ofLp (z.grad x)) ≤
      c₀ / 2 * ‖z.grad x‖ ^ p + K * len (F x) ^ (p / (p - 1)) := by
    intro x
    calc dot (F x) (WithLp.ofLp (z.grad x))
        ≤ len (F x) * len (WithLp.ofLp (z.grad x)) := RR3_dot_le _ _
      _ = ‖z.grad x‖ * len (F x) := by rw [PLaplace.norm_ofLp_eq_len, mul_comm]
      _ ≤ _ := hY _ _ (norm_nonneg _) (PLaplace.len_nonneg _)
  have hFint : ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp (z.grad x)) ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), (c₀ / 2 * ‖z.grad x‖ ^ p + K * len (F x) ^ (p / (p - 1))) :=
    integral_mono h3 ((hX.const_mul _).add (hYi.const_mul _)) hFz
  rw [integral_add (hX.const_mul _) (hYi.const_mul _), integral_const_mul,
    integral_const_mul] at hFint
  have hlowint : ∫ x in (Ω : Set (Fin n → ℝ)), (c₀ * ‖z.grad x‖ ^ p - a₀ x) ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) :=
    integral_mono_ae ((hX.const_mul c₀).sub ha₀) h1 hlow
  rw [integral_sub (hX.const_mul c₀) ha₀, integral_const_mul] at hlowint
  linarith

/-- Poincaré and Chebyshev on the truncation: `k^p |{|w| ≥ k}| ≤ C^p ∫ |D T_k w|^p`. -/
theorem RR3_level {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))] (C : NNReal) (k : ℝ) (hk : 0 < k)
    (w z : SobolevSpace Ω p) (hz : IsTruncationOf k hk w z)
    (hC : eLpNorm (⇑z.value) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      (C : ENNReal) * eLpNorm (⇑z.grad) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    k ^ p * (volume.restrict (Ω : Set (Fin n → ℝ))).real {x | k ≤ |w.value x|} ≤
      (C : ℝ) ^ p * ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p := by
  have hp : 0 ≤ p := zero_le_one.trans Fact.out
  have hnorm : ‖z.value‖ ≤ C * ‖z.grad‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) hC
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  have hS : (volume.restrict (Ω : Set (Fin n → ℝ))).real {x | k ≤ |w.value x|} ≤
      (volume.restrict (Ω : Set (Fin n → ℝ))).real {x | k ^ p ≤ ‖z.value x‖ ^ p} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hz.1] with x hx hxk
    rw [hx, Real.norm_eq_abs, RR3_abs_trunc_of_le k hk hxk]
  have hcheb := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (z.value x)) p)
    (integrable_norm_rpow z.value) (k ^ p)
  rw [integral_Lp_norm_rpow] at hcheb
  calc k ^ p * (volume.restrict (Ω : Set (Fin n → ℝ))).real {x | k ≤ |w.value x|}
      ≤ k ^ p * (volume.restrict (Ω : Set (Fin n → ℝ))).real
          {x | k ^ p ≤ ‖z.value x‖ ^ p} :=
        mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hk.le _)
    _ ≤ ‖z.value‖ ^ p := hcheb
    _ ≤ ((C : ℝ) * ‖z.grad‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hnorm hp
    _ = (C : ℝ) ^ p * ‖z.grad‖ ^ p := Real.mul_rpow C.coe_nonneg (norm_nonneg _)
    _ = (C : ℝ) ^ p * ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p := by
        rw [integral_Lp_norm_rpow]

end PLaplace.Testing

end RR3Helpers

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty

namespace PLaplace.Testing

/-- Under the hypotheses of `exists_zero_load_approximation`, the extended-real a.e.
limit `u` of a reaching sequence is finite a.e. (DMM, Theorem 2.5 (i): test with `T_k v j`, bound
`∫ |D T_k v j|^p ≤ C (k + 1)` uniformly in `j`, then Poincaré and Fatou). -/
theorem ae_finite_of_reaching {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), u x ≠ ⊤ ∧ u x ≠ ⊥ := by
  -- the bound `p ≤ n`, the Carathéodory regularity of `a` and the smoothness of `F j` are not
  -- needed: only coercivity, `L^{p'}` bounds of `|F j|` and Poincaré on the bounded `Ω` enter
  obtain ⟨-, -⟩ := ha
  have _hpn : p ≤ (n : ℝ) := hpn
  have _hFt : ∀ j, HasCompactSupport (F j) := fun j => (hFt j).2.1
  obtain ⟨c₀, _c₁, a₀, _a₁, hc₀, -, ha₀, -, hstr⟩ := haDMM
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- step 1: uniform mass of the loads
  obtain ⟨M, hM0, hM⟩ := uniformMass_of_densityWeakStar Ω g hgt μ hμ hg
  obtain ⟨K, hK0, hE⟩ := RR3_energy (Ω := Ω) hp hc₀
  obtain ⟨C, hC⟩ := norm_le_grad_of_memW10_boundedOpen (by omega : 1 ≤ n) p Ω hΩ
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧
      ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ :=
    hstr.mono fun x hx => ⟨hx.1, fun ξ => (hx.2.2.2.2 ξ).1⟩
  have hA₀ : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), a₀ x :=
    integral_nonneg_of_ae (hstr.mono fun x hx => hx.1)
  -- the fluxes are eventually bounded in `L^{p'}`
  have hFev : ∀ᶠ j in atTop, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1 := by
    filter_upwards [hF.eventually (Iio_mem_nhds zero_lt_one)] with j hj
    have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
    have hmem : MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      memLp_iff.2 (lt_trans hj ENNReal.one_lt_top)
    refine ⟨hmem, ?_⟩
    have he := hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at he
    simp only [RR3_norm_len] at he
    by_contra hcon
    rw [not_le] at hcon
    have h1 := Real.one_lt_rpow hcon (inv_pos.2 hq0)
    have h2 : (1 : ENNReal) < eLpNorm (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := by
      rw [he]
      exact ENNReal.one_lt_ofReal.2 h1
    exact absurd hj (not_lt.2 h2.le)
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = (C : ℝ) ^ p * (2 / c₀) *
      (M + (∫ x in (Ω : Set (Fin n → ℝ)), a₀ x) + K) := ⟨_, rfl⟩
  -- steps 2 and 3: the level sets of `v j` at height `k ≥ 1`, eventually in `j`
  have hlev : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      volume.restrict (Ω : Set (Fin n → ℝ)) {x | k ≤ |(v j : SobolevSpace Ω p).value x|} ≤
        ENNReal.ofReal (Cst * k ^ (1 - p)) := by
    intro k hk1
    have hk : 0 < k := by linarith
    filter_upwards [hFev] with j hj
    obtain ⟨hFj, hΦ⟩ := hj
    obtain ⟨z, hz, -⟩ := exists_truncation k hk (v j : SobolevSpace Ω p)
    have hz0 : z ∈ zeroTraceSubspace Ω p := truncW_mem_zero k hk (v j).2 hz
    obtain ⟨h1, h2, h3, h4⟩ := hv j ⟨z, hz0⟩
    have hgi : Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      ((hgt j).1.continuous.integrable_of_hasCompactSupport (hgt j).2.1).integrableOn
    have hen := hE a a₀ ha₀ hcoer k hk _ z hz (g j) (F j) hgi hFj h1 h2 h3 h4
    have hlv := RR3_level C k hk _ z hz (hC ⟨z, hz0⟩)
    have hI0 : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p :=
      integral_nonneg fun x => by positivity
    have e1 := mul_le_mul_of_nonneg_left (hM j) hk.le
    have e2 := mul_le_mul_of_nonneg_left hΦ hK0
    have e3 := le_mul_of_one_le_left hA₀ hk1
    have e4 := le_mul_of_one_le_left hK0 hk1
    have hI : ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤
        2 / c₀ * (M + (∫ x in (Ω : Set (Fin n → ℝ)), a₀ x) + K) * k := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₀]
      linarith
    have hCp : 0 ≤ (C : ℝ) ^ p := Real.rpow_nonneg C.coe_nonneg _
    have hkp : 0 < k ^ p := Real.rpow_pos_of_pos hk _
    have hfin : k ^ p * (volume.restrict (Ω : Set (Fin n → ℝ))).real
        {x | k ≤ |(v j : SobolevSpace Ω p).value x|} ≤ k ^ p * (Cst * k ^ (1 - p)) := by
      have e : k ^ p * (Cst * k ^ (1 - p)) = Cst * k := by
        rw [Real.rpow_sub hk, Real.rpow_one]
        field_simp
      rw [e]
      calc _ ≤ (C : ℝ) ^ p * ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p := hlv
        _ ≤ (C : ℝ) ^ p * (2 / c₀ * (M + (∫ x in (Ω : Set (Fin n → ℝ)), a₀ x) + K) * k) :=
            mul_le_mul_of_nonneg_left hI hCp
        _ = Cst * k := by rw [hCst]; ring
    have hreal := le_of_mul_le_mul_left hfin hkp
    calc volume.restrict (Ω : Set (Fin n → ℝ)) {x | k ≤ |(v j : SobolevSpace Ω p).value x|}
        = ENNReal.ofReal ((volume.restrict (Ω : Set (Fin n → ℝ))).real
            {x | k ≤ |(v j : SobolevSpace Ω p).value x|}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Cst * k ^ (1 - p)) := ENNReal.ofReal_le_ofReal hreal
  -- step 4: where `v j → ±∞`, eventually `|v j| ≥ k`
  have hbad : ∀ k : ℝ, 1 ≤ k → volume.restrict (Ω : Set (Fin n → ℝ))
      {x | (u x = ⊤ ∨ u x = ⊥) ∧
        Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x))} ≤
      ENNReal.ofReal (Cst * k ^ (1 - p)) := by
    intro k hk1
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlev k hk1)
    have hSmono : Monotone fun N : ℕ =>
        {x | ∀ j, N ≤ j → k ≤ |(v j : SobolevSpace Ω p).value x|} := by
      intro N N' hNN' x hx
      have hx' : ∀ j, N ≤ j → k ≤ |(v j : SobolevSpace Ω p).value x| := hx
      exact fun j hj => hx' j (hNN'.trans hj)
    have hsub : {x | (u x = ⊤ ∨ u x = ⊥) ∧
        Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x))} ⊆
        ⋃ N : ℕ, {x | ∀ j, N ≤ j → k ≤ |(v j : SobolevSpace Ω p).value x|} := by
      rintro x ⟨hu, ht⟩
      have hev : ∀ᶠ j in atTop, k ≤ |(v j : SobolevSpace Ω p).value x| := by
        rcases hu with hu | hu
        · rw [hu, EReal.tendsto_nhds_top_iff_real] at ht
          filter_upwards [ht k] with j hj
          exact (EReal.coe_lt_coe_iff.1 hj).le.trans (le_abs_self _)
        · rw [hu, EReal.tendsto_nhds_bot_iff_real] at ht
          filter_upwards [ht (-k)] with j hj
          have h := EReal.coe_lt_coe_iff.1 hj
          exact (by linarith : k ≤ -(v j : SobolevSpace Ω p).value x).trans (neg_le_abs _)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      exact Set.mem_iUnion.2 ⟨N, hN⟩
    refine (measure_mono hsub).trans ?_
    rw [hSmono.measure_iUnion]
    refine iSup_le fun N => (measure_mono fun x hx => ?_).trans (hN₀ (max N N₀) (le_max_right _ _))
    have hx' : ∀ j, N ≤ j → k ≤ |(v j : SobolevSpace Ω p).value x| := hx
    exact hx' (max N N₀) (le_max_left _ _)
  have hbad0 : volume.restrict (Ω : Set (Fin n → ℝ))
      {x | (u x = ⊤ ∨ u x = ⊥) ∧
        Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x))} =
      0 := by
    have hlim0 : Tendsto (fun k : ℝ => Cst * k ^ (1 - p)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hp1).const_mul Cst
      rw [mul_zero] at h
      refine h.congr fun k => ?_
      rw [neg_sub]
    have h := ENNReal.tendsto_ofReal hlim0
    rw [ENNReal.ofReal_zero] at h
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto h (eventually_atTop.2 ⟨1, hbad⟩))
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null hbad0 (ae_iff.1 hlim))
  intro x hx
  have hx' : ¬(u x ≠ ⊤ ∧ u x ≠ ⊥) := hx
  simp only [ne_eq, not_and_or, not_not] at hx'
  by_cases ht : Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop
    (𝓝 (u x))
  · exact Or.inl ⟨hx', ht⟩
  · exact Or.inr ht

end PLaplace.Testing

end
