/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.MollifierLimits
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.Mixture

/-! # Notation -/

@[expose] public section

/-!
# Domains and kernels for the multilevel Burke calculation

Z, `eq:mollification`, `eq:four-point-kernel`, `eq:covariance-kernel`,
and `eq:white-noise-kernel`. Every normalized measure comes from a model
on its proved integral domain. Bounded measurable primitives give integrable
kernels, including the half-sign primitive used in the limit.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOCY.BF

/-- Positive mollification scales at most one. -/
abbrev Scale := {ε : ℝ // 0 < ε ∧ ε ≤ 1}

/-- The positive-scale limit in Z, `eq:mollification`. -/
noncomputable def smoothingLimit : Filter Scale :=
  Filter.comap Subtype.val (𝓝[>] (0 : ℝ))

/-- Pinned environments with the finite polynomial envelope used in ZH-E6. -/
abbrev PolyModel (β : PositiveReal) (n : ℕ) :=
  {M : Model β n //
    (∀ i, M.val i 0 = 0) ∧
    polynomialBrownianEnvelope
      ⟨3 / 4, by norm_num, by norm_num⟩ M.val < (∞ : ℝ≥0∞)}

/-- The real mollifier has the deterministic smoothing domain;
Z, `eq:mollification`. -/
theorem mollifier_domain (φ : RealMollifier) : StationaryOneLevel.is_mollifier φ.toFun :=
  ⟨φ.smooth, φ.even,
    isCompact_Icc.of_isClosed_subset isClosed_closure φ.support_subset,
    φ.nonneg, φ.integrable, φ.integral_eq_one⟩

/-- The finite envelope bounds every coordinate at every real time;
R, `B_poly`, used in the localization of Z, `lem:mollified-ibp`. -/
theorem polynomial_bound {β : PositiveReal} {n : ℕ} (M : PolyModel β n) :
    ∀ i t, |M.val.val i t| ≤
      (polynomialBrownianEnvelope
        ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal *
          (1 + |t| ^ (3 / 4 : ℝ)) :=
  (polynomialBrownianEnvelope_bound_provider _ M.val.val M.property.2.ne).2

/-- The pinned mollification on the actual all-level integral domain;
Z, `eq:mollification`, R, `Beps_path`. -/
noncomputable def smoothedModel {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale) : Model β n :=
  mollifiedModel M.val.val
    (polynomialBrownianEnvelope
      ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
    ENNReal.toReal_nonneg (polynomial_bound M)
    φ.toFun (mollifier_domain φ) ⟨ε.val, ε.property.1.le⟩ ε.property.2

/-- The mollified free energy, Z, `eq:mollified-polymer`. -/
noncomputable def Fε {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (u : ℝ) (k : Fin (n + 1)) : ℝ := F (smoothedModel M φ ε) u k

/-- The mollified quenched law, Z, `eq:mollified-polymer`. -/
noncomputable def Qε {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (u : ℝ) (k : Fin (n + 1)) : Measure (JumpTimes (n - k.val)) :=
  Q (smoothedModel M φ ε) u k

/-- The spatial insertion before quenched averaging, Z, `lem:mollified-ibp`. -/
noncomputable def velocityε {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (u : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) : ℝ :=
  deriv (fun v => H (smoothedModel M φ ε).val v k γ) u

/-- The mollified noise, Z, `eq:mollification`. -/
noncomputable def noiseε {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (i : Fin (n + 1)) (u : ℝ) : ℝ :=
  deriv ((smoothedModel M φ ε).val i) u

/-- Marked free energies, Z, `thm:multilevel-identity`. -/
noncomputable def Fvec {β : PositiveReal} {n m : ℕ}
    (M : PolyModel β n) (y : Fin m → ℝ) (k : Fin m → Fin (n + 1)) : Fin m → ℝ :=
  fun j => F M.val (y j) (k j)

/-- Marked mollified free energies, Z, `lem:mollified-ibp`. -/
noncomputable def Fvecε {β : PositiveReal} {n m : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (y : Fin m → ℝ) (k : Fin m → Fin (n + 1)) : Fin m → ℝ :=
  fun j => Fε M φ ε (y j) (k j)

/-- The measurable primitive domain for the covariance kernels. -/
abbrev Primitive := {ψ : ℝ → ℝ // Measurable ψ ∧ ∀ r, |ψ r| ≤ 1 / 2}

/-- The mollified covariance primitive, Z, `eq:mollification`. -/
noncomputable def primitiveε (φ : RealMollifier) (ε : Scale) : Primitive :=
  ⟨φ.covariancePrimitive ⟨ε.val, ε.property.1⟩,
    (φ.covariancePrimitive_properties_provider _).2.1.continuous.measurable,
    (φ.covariancePrimitive_properties_provider _).2.2.2.2.1⟩

/-- The mollified primitive equals the literal integrable convolution in
Z, `eq:mollification`. The accepted scalar convolution identity identifies
it with the covariance primitive used by the Gaussian contraction API. -/
theorem primitiveε_spec (φ : RealMollifier) (ε : Scale) (r : ℝ) :
    Integrable (fun z => theta φ ⟨ε.val, ε.property.1⟩ (r - z) *
      φ.rescale ⟨ε.val, ε.property.1⟩ z) ∧
    (primitiveε φ ε).val r = ∫ z,
      theta φ ⟨ε.val, ε.property.1⟩ (r - z) * φ.rescale ⟨ε.val, ε.property.1⟩ z := by
  refine ⟨psi_integrable_provider φ _ r, ?_⟩
  change φ.covariancePrimitive ⟨ε.val, ε.property.1⟩ r = psi φ ⟨ε.val, ε.property.1⟩ r
  exact congrFun (psi_eq_covariancePrimitive_provider φ _).symm r

/-- The limiting half-sign primitive, Z, `eq:sign-kernel-convergence`. -/
noncomputable def primitive0 : Primitive :=
  ⟨fun r => (1 / 2 : ℝ) * Real.sign r, by
    unfold Real.sign
    exact measurable_const.mul
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_const measurable_const)), by
    intro r
    change |(1 / 2 : ℝ) * Real.sign r| ≤ 1 / 2
    rcases lt_trichotomy r 0 with h | h | h
    · rw [Real.sign_of_neg h]; norm_num
    · subst r; norm_num
    · rw [Real.sign_of_pos h]; norm_num⟩

/-- The literal four-point bulk sum and the two terminal terms;
Z, `eq:four-point-kernel`, `eq:covariance-kernel`. The upper replica is first. -/
noncomputable def pairingIntegrand {n : ℕ} (ψ : ℝ → ℝ)
    (k : Fin (n + 1)) (x y : ℝ)
    (z : JumpTimes (n - k.val) × JumpTimes n) : ℝ :=
  (∑ j : Fin (n - k.val),
    (ψ (y + jump z.1 j.succ - x - jump z.2 ⟨k.val + j.val + 1, by omega⟩) -
    ψ (y + jump z.1 j.castSucc - x - jump z.2 ⟨k.val + j.val + 1, by omega⟩) -
    ψ (y + jump z.1 j.succ - x - jump z.2 ⟨k.val + j.val, by omega⟩) +
    ψ (y + jump z.1 j.castSucc - x - jump z.2 ⟨k.val + j.val, by omega⟩))) +
    ψ (y + jump z.1 (Fin.last (n - k.val)) - x - jump z.2 (Fin.last n)) +
    ψ (x + jump z.2 (Fin.last n))

private theorem continuous_jump {m : ℕ} (j : Fin (m + 1)) :
    Continuous (fun γ : JumpTimes m => jump γ j) := by
  unfold jump
  split
  · exact continuous_const
  · exact continuous_apply _

/-- The four-point and terminal kernels are measurable;
Z, `eq:covariance-kernel`. -/
theorem pairing_measurable {n : ℕ} (ψ : Primitive)
    (k : Fin (n + 1)) (x y : ℝ) : Measurable (pairingIntegrand ψ.val k x y) := by
  have hupper (j : Fin (n - k.val + 1)) :
      Measurable (fun z : JumpTimes (n - k.val) × JumpTimes n => jump z.1 j) :=
    ((continuous_jump j).comp continuous_fst).measurable
  have hlower (j : Fin (n + 1)) :
      Measurable (fun z : JumpTimes (n - k.val) × JumpTimes n => jump z.2 j) :=
    ((continuous_jump j).comp continuous_snd).measurable
  have hcomp (i : Fin (n - k.val + 1)) (j : Fin (n + 1)) :
      Measurable (fun z : JumpTimes (n - k.val) × JumpTimes n =>
        ψ.val (y + jump z.1 i - x - jump z.2 j)) :=
    ψ.property.1.comp (((measurable_const.add (hupper i)).sub
      measurable_const).sub (hlower j))
  unfold pairingIntegrand
  exact ((Finset.measurable_sum _ fun (j : Fin (n - k.val)) _ =>
    (((hcomp j.succ _).sub (hcomp j.castSucc _)).sub
      (hcomp j.succ _)).add (hcomp j.castSucc _)).add (hcomp _ _)).add
    (ψ.property.1.comp (measurable_const.add (hlower _)))

/-- Each common level contributes at most two, and the terminal terms at
most one; Z, `eq:covariance-kernel`. -/
theorem pairing_bound {n : ℕ} (ψ : Primitive) (k : Fin (n + 1)) (x y : ℝ)
    (z : JumpTimes (n - k.val) × JumpTimes n) :
    |pairingIntegrand ψ.val k x y z| ≤ 2 * (n - k.val : ℕ) + 1 := by
  have hfour (a b c d : ℝ) : |ψ.val a - ψ.val b - ψ.val c + ψ.val d| ≤ 2 := by
    calc
      _ ≤ |ψ.val a - ψ.val b - ψ.val c| + |ψ.val d| := abs_add_le _ _
      _ ≤ (|ψ.val a| + |ψ.val b| + |ψ.val c|) + |ψ.val d| := by
        have h₁ := abs_sub (ψ.val a) (ψ.val b)
        have h₂ := abs_sub (ψ.val a - ψ.val b) (ψ.val c)
        linarith only [h₁, h₂]
      _ ≤ 2 := by linarith only [ψ.property.2 a, ψ.property.2 b,
        ψ.property.2 c, ψ.property.2 d]
  let b : Fin (n - k.val) → ℝ := fun j =>
    ψ.val (y + jump z.1 j.succ - x - jump z.2 ⟨k.val + j.val + 1, by omega⟩) -
    ψ.val (y + jump z.1 j.castSucc - x - jump z.2 ⟨k.val + j.val + 1, by omega⟩) -
    ψ.val (y + jump z.1 j.succ - x - jump z.2 ⟨k.val + j.val, by omega⟩) +
    ψ.val (y + jump z.1 j.castSucc - x - jump z.2 ⟨k.val + j.val, by omega⟩)
  have hb (j : Fin (n - k.val)) : |b j| ≤ 2 := hfour _ _ _ _
  have hsum : |∑ j, b j| ≤ 2 * (n - k.val : ℕ) := by
    calc
      _ ≤ ∑ j, |b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n - k.val), (2 : ℝ) := Finset.sum_le_sum fun j _ => hb j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
  have hterm := ψ.property.2
    (y + jump z.1 (Fin.last (n - k.val)) - x - jump z.2 (Fin.last n))
  have hanchor := ψ.property.2 (x + jump z.2 (Fin.last n))
  have h₁ := abs_add_le (∑ j, b j)
    (ψ.val (y + jump z.1 (Fin.last (n - k.val)) - x - jump z.2 (Fin.last n)))
  have h₂ := abs_add_le ((∑ j, b j) +
    ψ.val (y + jump z.1 (Fin.last (n - k.val)) - x - jump z.2 (Fin.last n)))
    (ψ.val (x + jump z.2 (Fin.last n)))
  change |(∑ j, b j) +
    ψ.val (y + jump z.1 (Fin.last (n - k.val)) - x - jump z.2 (Fin.last n)) +
    ψ.val (x + jump z.2 (Fin.last n))| ≤ _
  linarith only [hsum, hterm, hanchor, h₁, h₂]

/-- Bounded measurable pairing kernels are integrable under any two
probability laws; Z, `eq:covariance-kernel`, including its cutoff version. -/
theorem pairing_integrable {n : ℕ} (ψ : Primitive) (k : Fin (n + 1)) (x y : ℝ)
    (μ : Measure (JumpTimes (n - k.val))) (ν : Measure (JumpTimes n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (pairingIntegrand ψ.val k x y) (μ.prod ν) := by
  exact Integrable.of_bound (pairing_measurable ψ k x y).aestronglyMeasurable
    (2 * (n - k.val : ℕ) + 1) (Filter.Eventually.of_forall fun z =>
      (pairing_bound ψ k x y z : ‖pairingIntegrand ψ.val k x y z‖ ≤ _))

/-- The covariance kernel on its bounded measurable primitive domain;
Z, `eq:covariance-kernel`. -/
noncomputable def K {β : PositiveReal} {n : ℕ} (M : Model β n)
    (ψ : Primitive) (k : Fin (n + 1)) (x y : ℝ) : ℝ :=
  ∫ z, pairingIntegrand ψ.val k x y z ∂(Q M y k).prod (Q M x 0)

/-- The kernel denotes the literal integral and that integral is well defined;
Z, `eq:covariance-kernel`. -/
theorem kernel_spec {β : PositiveReal} {n : ℕ} (M : Model β n)
    (ψ : Primitive) (k : Fin (n + 1)) (x y : ℝ) :
    Integrable (pairingIntegrand ψ.val k x y) ((Q M y k).prod (Q M x 0)) ∧
    K M ψ k x y = ∫ z, pairingIntegrand ψ.val k x y z ∂(Q M y k).prod (Q M x 0) := by
  exact ⟨@pairing_integrable n ψ k x y (Q M y k) (Q M x 0)
    (Q_probability M y k).2 (Q_probability M x 0).2, rfl⟩

/-- The mollified covariance kernel, Z, `eq:covariance-kernel`. -/
noncomputable def Kε {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n + 1)) (x y : ℝ) : ℝ :=
  K (smoothedModel M φ ε) (primitiveε φ ε) k x y

/-- The half-sign covariance kernel, Z, `eq:sign-kernel-convergence`. -/
noncomputable def K0 {β : PositiveReal} {n : ℕ}
    (M : Model β n) (k : Fin (n + 1)) (x y : ℝ) : ℝ := K M primitive0 k x y

/-- The first-jump noise contraction, Z, `eq:white-noise-kernel`. -/
noncomputable def noiseIntegrand {n : ℕ+} (ψ : ℝ → ℝ) (x y : ℝ)
    (γ : JumpTimes n.val) : ℝ :=
  ψ (y + jump γ ⟨1, by have := n.pos; omega⟩ - x) - ψ (y - x)

/-- The first-jump noise contraction is bounded and integrable;
Z, `eq:white-noise-kernel`. -/
theorem noise_integrable {n : ℕ+} (ψ : Primitive) (x y : ℝ)
    (μ : Measure (JumpTimes n.val)) [IsProbabilityMeasure μ] :
    Integrable (noiseIntegrand ψ.val x y) μ := by
  have hm : Measurable (noiseIntegrand (n := n) ψ.val x y) :=
    (ψ.property.1.comp ((measurable_const.add
      (continuous_jump _).measurable).sub measurable_const)).sub measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards with γ
  have hb := ψ.property.2 (y + jump γ ⟨1, by have := n.pos; omega⟩ - x)
  have hc := ψ.property.2 (y - x)
  exact (abs_sub _ _).trans (by linarith only [hb, hc])

/-- The guarded first-jump kernel, Z, `eq:white-noise-kernel`. -/
noncomputable def J {β : PositiveReal} {n : ℕ+} (M : Model β n.val)
    (ψ : Primitive) (x y : ℝ) : ℝ :=
  ∫ γ, noiseIntegrand ψ.val x y γ ∂Q M y 0

/-- The first-jump kernel is its integrable literal formula;
Z, `eq:white-noise-kernel`. -/
theorem noise_kernel_spec {β : PositiveReal} {n : ℕ+} (M : Model β n.val)
    (ψ : Primitive) (x y : ℝ) :
    Integrable (noiseIntegrand ψ.val x y) (Q M y 0) ∧
    J M ψ x y = ∫ γ, noiseIntegrand ψ.val x y γ ∂Q M y 0 := by
  exact ⟨@noise_integrable n ψ x y (Q M y 0) (Q_probability M y 0).2, rfl⟩

/-- The mollified first-jump kernel, Z, `eq:white-noise-kernel`. -/
noncomputable def Jε {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale) (x y : ℝ) : ℝ :=
  J (smoothedModel M φ ε) (primitiveε φ ε) x y

/-- The limiting entrance coefficient, including the level-zero half-weight;
Z, `thm:multilevel-identity`. -/
noncomputable def κ {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (k : Fin (n.val + 1)) (x y : ℝ) : ℝ :=
  ((Q M x 0) {γ | -x < jump γ (Fin.last n.val)}).toReal -
  ((Q M x 0) {γ | y - x < jump γ k}).toReal -
  if y = x ∧ k = 0 then 1 / 2 else 0

/-- The off-diagonal compact kernel error, Z, `lem:covariance-kernel-limit`. -/
noncomputable def offError {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n.val + 1)) (y : ℝ) (J : Set ℝ) : ℝ≥0∞ :=
  StationaryOneLevel.compactError J
    (fun x => Kε M φ ε k x y) (fun x => κ M.val k x y)

/-- The diagonal compact kernel error, Z, `lem:covariance-kernel-limit`. -/
noncomputable def diagonalError {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n.val + 1)) (J : Set ℝ) : ℝ≥0∞ :=
  StationaryOneLevel.compactError J
    (fun x => Kε M φ ε k x x) (fun x => κ M.val k x x)

/-- The entire upper vector at the lowest corner, Z, `eq:one-corner-product-law`. -/
noncomputable def U {β : PositiveReal} {n : ℕ+} (M : Model β n.val)
    (x : DownRightPath n) {p q : ℕ} (k : Fin p → Fin (n.val + 1))
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val) :
    Fin (p + q) → ℝ :=
  Fin.append (fun r => horizontal M x (k r) (t r) - horizontal M x (k r) (s r))
    (fun r => G M (x.val (ℓ r)) (ℓ r))

/-- Successive level-zero increments, Z, `eq:global-Gaussian-Stein`. -/
noncomputable def X {β : PositiveReal} {n m : ℕ} (M : Model β n)
    (a : Fin (m + 1) → ℝ) (j : Fin m) : ℝ := F M (a j.succ) 0 - F M (a j.castSucc) 0

/-- The full corner variables, Z, `eq:one-corner-product-law`. -/
noncomputable def C {β : PositiveReal} {n : ℕ+} (M : Model β n.val)
    (x : DownRightPath n) {p q m : ℕ} (k : Fin p → Fin (n.val + 1))
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (a : Fin (m + 1) → ℝ) : (((Fin (p + q) → ℝ) × (Fin m → ℝ)) × ℝ) :=
  ((U M x k s t ℓ, X M a), G M (x.val 0) 0)

/-- Compact corner tests on the positive vertical domain;
Z, `rem:Stein-operators`. -/
abbrev FullCornerTest (p q m : ℕ) :=
  {f : (((Fin (p + q) → ℝ) × (Fin m → ℝ)) × ℝ) → ℝ //
    ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
    tsupport f ⊆ {z | 0 < z.2 ∧ ∀ r : Fin q, 0 < z.1.1 (Fin.natAdd p r)}}

/-- The derivative in one Gaussian increment, Z, `eq:global-Gaussian-Stein`. -/
noncomputable def horizontalPartial {p q m : ℕ} (f : FullCornerTest p q m) (j : Fin m)
    (z : (((Fin (p + q) → ℝ) × (Fin m → ℝ)) × ℝ)) : ℝ :=
  fderiv ℝ f.val z ((0, Pi.single j 1), 0)

/-- The derivative in the corner ratio, Z, `eq:global-Gamma-Stein`. -/
noncomputable def verticalPartial {p q m : ℕ} (f : FullCornerTest p q m)
    (z : (((Fin (p + q) → ℝ) × (Fin m → ℝ)) × ℝ)) : ℝ :=
  fderiv ℝ f.val z ((0, 0), 1)

end PathLaws.StationaryOCY.BF
