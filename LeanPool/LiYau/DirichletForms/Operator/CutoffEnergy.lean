/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Operator.MeasureRepresentation
public import LeanPool.LiYau.DirichletForms.Dirichlet.Contraction

/-! # Cutoff form of the Riesz–Markov energy identity

For f in C_c choose b in C_c, 0 ≤ b ≤ 1, b = 1 on supp f.
Then Q(f) = (1/2) ∫ b(x)b(y)(f(x)-f(y))² dσ
           + ∫ f² (1 - Jb) dμ.
Both terms are monotone under a normal contraction. This localized formula
avoids proving the global marginal and Radon–Nikodym formula first.
-/

@[expose] public section

namespace DirichletForms

open MeasureTheory Filter Topology
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.Regular]

/-- Apply a normal contraction without losing compact support. -/
def contractCc (φ : NormalContraction) (f : C_c(X, ℝ)) : C_c(X, ℝ) :=
  ⟨⟨fun x => φ.toFun (f x), φ.lipschitz.continuous.comp f.continuous⟩,
    HasCompactSupport.intro f.hasCompactSupport.isCompact (by
      intro x hx
      have h : f x = 0 := by
        by_contra hn
        exact hx (subset_closure hn)
      change φ.toFun (f x) = 0
      rw [h, φ.map_zero])⟩

omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
@[simp] theorem contractCc_apply (φ : NormalContraction) (f : C_c(X, ℝ)) (x : X) :
    contractCc φ f x = φ.toFun (f x) := rfl

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem ccToL2_contractCc (φ : NormalContraction) (f : C_c(X, ℝ)) :
    ccToL2 μ (contractCc φ f) = φ.onL2 μ (ccToL2 μ f) := by
  apply Lp.ext
  filter_upwards [ccToL2_ae_eq μ (contractCc φ f), ccToL2_ae_eq μ f,
    φ.lipschitz.coeFn_compLp φ.map_zero (ccToL2 μ f)] with x h₁ h₂ h₃
  change φ.onL2 μ (ccToL2 μ f) x = φ.toFun (ccToL2 μ f x) at h₃
  rw [h₁, h₃, h₂, contractCc_apply]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A compactly supported continuous cutoff for f. -/
theorem exists_ccCutoff (f : C_c(X, ℝ)) :
    ∃ b : C_c(X, ℝ), (∀ x, 0 ≤ b x ∧ b x ≤ 1) ∧
      (∀ x, f x ≠ 0 → b x = 1) := by
  obtain ⟨b, hb, _, hbc, hr⟩ := exists_continuous_one_zero_of_isCompact
    f.hasCompactSupport.isCompact isClosed_empty (Set.disjoint_empty _)
  exact ⟨⟨b, hbc⟩, hr, fun x hx => hb (subset_closure hx)⟩

/-- The compactly supported two-point integrand of the localized formula. -/
noncomputable def cutoffJumpTest (b f : C_c(X, ℝ)) : C_c(X × X, ℝ) :=
  ccTensor (f * f) b + ccTensor b (f * f) - (2 : ℝ) • ccTensor f f

omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem cutoffJumpTest_apply (b f : C_c(X, ℝ))
    (hb : ∀ x, f x ≠ 0 → b x = 1) (z : X × X) :
    cutoffJumpTest b f z = b z.1 * b z.2 * (f z.1 - f z.2) ^ 2 := by
  change f z.1 * f z.1 * b z.2 + b z.1 * (f z.2 * f z.2) -
    2 * (f z.1 * f z.2) = _
  by_cases hx : f z.1 = 0 <;> by_cases hy : f z.2 = 0
  · simp [hx, hy]
  · rw [hx, hb _ hy]; ring
  · rw [hy, hb _ hx]; ring
  · rw [hb _ hx, hb _ hy]; ring

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- Real L² pairing when the first function has a continuous representative. -/
theorem cc_inner_integral (f : C_c(X, ℝ)) (v : Lp ℝ 2 μ) :
    inner ℝ (ccToL2 μ f) v = ∫ x, f x * v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ccToL2_ae_eq μ f] with x hx
  rw [Real.inner_apply, hx]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- Product integrability follows from L² Cauchy–Schwarz. -/
theorem integrable_cc_mul_L2 (f : C_c(X, ℝ)) (v : Lp ℝ 2 μ) :
    Integrable (fun x => f x * v x) μ := by
  apply (L2.integrable_inner (ccToL2 μ f) v).congr
  filter_upwards [ccToL2_ae_eq μ f] with x hx
  rw [Real.inner_apply, hx]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem cc_inner_self_integral (f : C_c(X, ℝ)) :
    inner ℝ (ccToL2 μ f) (ccToL2 μ f) = ∫ x, f x * f x ∂μ := by
  rw [cc_inner_integral]
  apply integral_congr_ae
  filter_upwards [ccToL2_ae_eq μ f] with x hx
  rw [hx]

/-- Diagonal form of I - J. -/
noncomputable def operatorEnergy (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (f : Lp ℝ 2 μ) : ℝ :=
  inner ℝ (f - J f) f

/-- Exact cutoff decomposition, using the Riesz–Markov integral representation. -/
theorem operatorEnergy_cutoff (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J)
    (hJs : ∀ f g, inner ℝ (J f) g = inner ℝ f (J g))
    (b f : C_c(X, ℝ)) :
    operatorEnergy μ J (ccToL2 μ f) =
      (∫ z, cutoffJumpTest b f z ∂operatorMeasure μ J hJ) / 2 +
      (∫ x, f x * f x ∂μ) -
      inner ℝ (ccToL2 μ (f * f)) (J (ccToL2 μ b)) := by
  rw [integral_operatorMeasure]
  unfold cutoffJumpTest operatorEnergy
  simp only [map_sub, map_add, map_smul, smul_eq_mul, operatorProductFunctional_tensor,
    inner_sub_left]
  have he : inner ℝ (ccToL2 μ b) (J (ccToL2 μ (f * f))) =
      inner ℝ (ccToL2 μ (f * f)) (J (ccToL2 μ b)) := by
    rw [← hJs, real_inner_comm (ccToL2 μ (f * f)) (J (ccToL2 μ b))]
  rw [he, cc_inner_self_integral, hJs]
  ring

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- The cutoff killing term decreases under a normal contraction. -/
theorem cutoffKilling_contraction (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J) (b f : C_c(X, ℝ))
    (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) (φ : NormalContraction) :
    (∫ x, contractCc φ f x * contractCc φ f x ∂μ) -
        inner ℝ (ccToL2 μ (contractCc φ f * contractCc φ f)) (J (ccToL2 μ b)) ≤
      (∫ x, f x * f x ∂μ) - inner ℝ (ccToL2 μ (f * f)) (J (ccToL2 μ b)) := by
  let g := contractCc φ f
  let v := J (ccToL2 μ b)
  have hv : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ 1 := by
    apply hJ
    filter_upwards [ccToL2_ae_eq μ b] with x hx
    rw [hx]
    exact hb x
  have hf : Integrable (fun x => f x * f x) μ :=
    (f * f).continuous.integrable_of_hasCompactSupport (f * f).hasCompactSupport
  have hg : Integrable (fun x => g x * g x) μ :=
    (g * g).continuous.integrable_of_hasCompactSupport (g * g).hasCompactSupport
  have hfv : Integrable (fun x => (f x * f x) * v x) μ :=
    integrable_cc_mul_L2 μ (f * f) v
  have hgv : Integrable (fun x => (g x * g x) * v x) μ :=
    integrable_cc_mul_L2 μ (g * g) v
  have hh : (∫ x, g x * g x - (g x * g x) * v x ∂μ) ≤
      ∫ x, f x * f x - (f x * f x) * v x ∂μ := by
    apply integral_mono_ae (hg.sub hgv) (hf.sub hfv)
    filter_upwards [hv] with x hx
    have hsq : g x ^ 2 ≤ f x ^ 2 := by
      change (φ.toFun (f x)) ^ 2 ≤ f x ^ 2
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (φ.abs_apply_le (f x))
    have hm := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hx.2)
    change g x * g x - (g x * g x) * v x ≤
      f x * f x - (f x * f x) * v x
    calc
      g x * g x - (g x * g x) * v x = g x ^ 2 * (1 - v x) := by ring
      _ ≤ f x ^ 2 * (1 - v x) := hm
      _ = f x * f x - (f x * f x) * v x := by ring
  rw [integral_sub hg hgv, integral_sub hf hfv] at hh
  change (∫ x, g x * g x ∂μ) - inner ℝ (ccToL2 μ (g * g)) v ≤
    (∫ x, f x * f x ∂μ) - inner ℝ (ccToL2 μ (f * f)) v
  rw [cc_inner_integral, cc_inner_integral]
  exact hh

/-- Riesz–Markov proof of normal contraction on compactly supported tests. -/
theorem operatorEnergy_cc_contraction (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J)
    (hJs : ∀ f g, inner ℝ (J f) g = inner ℝ f (J g))
    (φ : NormalContraction) (f : C_c(X, ℝ)) :
    operatorEnergy μ J (ccToL2 μ (contractCc φ f)) ≤ operatorEnergy μ J (ccToL2 μ f) := by
  obtain ⟨b, hb, hbf⟩ := exists_ccCutoff f
  let g := contractCc φ f
  have hbg : ∀ x, g x ≠ 0 → b x = 1 := by
    intro x hx
    apply hbf
    intro hf
    exact hx (by change φ.toFun (f x) = 0; rw [hf, φ.map_zero])
  let σ := operatorMeasure μ J hJ
  let : σ.Regular := by dsimp [σ]; infer_instance
  have hjump : (∫ z, cutoffJumpTest b g z ∂σ) ≤ ∫ z, cutoffJumpTest b f z ∂σ := by
    apply integral_mono
      ((cutoffJumpTest b g).continuous.integrable_of_hasCompactSupport
        (cutoffJumpTest b g).hasCompactSupport)
      ((cutoffJumpTest b f).continuous.integrable_of_hasCompactSupport
        (cutoffJumpTest b f).hasCompactSupport)
    intro z
    change cutoffJumpTest b g z ≤ cutoffJumpTest b f z
    rw [cutoffJumpTest_apply b g hbg, cutoffJumpTest_apply b f hbf]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hb _).1 (hb _).1)
    have h := φ.lipschitz.dist_le_mul (f z.1) (f z.2)
    have ha : |g z.1 - g z.2| ≤ |f z.1 - f z.2| := by
      simpa only [g, contractCc_apply, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one,
        one_mul] using h
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 ha
  have hk := cutoffKilling_contraction μ J hJ b f hb φ
  change operatorEnergy μ J (ccToL2 μ g) ≤ operatorEnergy μ J (ccToL2 μ f)
  rw [operatorEnergy_cutoff μ J hJ hJs b g, operatorEnergy_cutoff μ J hJ hJs b f]
  change (∫ z, cutoffJumpTest b g z ∂σ) / 2 + _ - _ ≤
    (∫ z, cutoffJumpTest b f z ∂σ) / 2 + _ - _
  change (∫ x, g x * g x ∂μ) - _ ≤ _ at hk
  linarith only [hjump, hk]

/-- Extend from C_c to all of L² by density and continuity. -/
theorem operatorEnergy_contraction (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : IsSubMarkovOperator μ J)
    (hJs : ∀ f g, inner ℝ (J f) g = inner ℝ f (J g))
    (φ : NormalContraction) (f : Lp ℝ 2 μ) :
    operatorEnergy μ J (φ.onL2 μ f) ≤ operatorEnergy μ J f := by
  let S : Set (Lp ℝ 2 μ) := {u | operatorEnergy μ J (φ.onL2 μ u) ≤ operatorEnergy μ J u}
  have hc : Continuous (operatorEnergy μ J) :=
    (continuous_id.sub J.continuous).inner continuous_id
  have hS : IsClosed S := isClosed_le (hc.comp (φ.continuous_onL2 μ)) hc
  have hsub : Set.range (ccToL2 μ) ⊆ S := by
    rintro _ ⟨u, rfl⟩
    change operatorEnergy μ J (φ.onL2 μ (ccToL2 μ u)) ≤ _
    rw [← ccToL2_contractCc μ φ u]
    exact operatorEnergy_cc_contraction μ J hJ hJs φ u
  exact (closure_minimal hsub hS) (denseRange_ccToL2 μ f)

end DirichletForms
