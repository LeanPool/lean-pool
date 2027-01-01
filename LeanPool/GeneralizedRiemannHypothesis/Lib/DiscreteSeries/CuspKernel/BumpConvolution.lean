/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Haar.RegularRepL2

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of real and complex analysis (textbook or folklore).

Part of: Schur orthogonality; coefficients of integrable discrete series are cusp forms (known
result; see Lib.DiscreteSeries.CuspKernel.CircleMean).

This file: Convolution with compactly supported smooth functions is smooth; derivatives fall on the
bump. -/

@[expose] public section

namespace GRH

noncomputable section

open MeasureTheory ContinuousLinearMap Set Matrix Norms.L2Operator


variable {n} [Fintype n] (ε : n → _) {E} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complex subspace of smooth complex functions on U(diag ε) that have compact support. -/
abbrev Bumps : Submodule ℂ (SmoothU ε ℂ) :=
  ⟨⟨⟨{β | HasCompactSupport β.val}, .add⟩, .zero⟩, fun _ ↦ .smul_left⟩

variable {ε} (F : USign ε → E) (α : Bumps ε) (hF : Continuous F)

/-- The gl_n(ℂ)-module of compactly supported smooth complex functions on U(diag ε) under right
derivatives, a submodule of `rightDeriv`. -/
def bumpDeriv := (rightDeriv ..).restrictTo (Bumps ε) fun _ f ↦ (.intro · fun _ h ↦
  (rightDeriv_comp_clm (f := f) 0 (notMem_tsupport_iff_eventuallyEq.1 h)).eq_of_nhds)

include hF

lemma integrable_bump_inv_smul : Integrable fun y ↦ α.val.val y⁻¹ • F y := by
  have support : HasCompactSupport (fun y : USign ε ↦ α.val.val y⁻¹ • F y) :=
    (α.property.comp_homeomorph (.inv _)).smul_right
  have testContinuous : Continuous (fun y : USign ε ↦ α.val.val y⁻¹) :=
    (SmoothU.continuous α.val).comp continuous_inv
  have continuous : Continuous (fun y : USign ε ↦ α.val.val y⁻¹ • F y) :=
    testContinuous.smul hF
  exact continuous.integrable_of_hasCompactSupport support

/-- For continuous F : U(diag ε) → E, the linear map sending a compactly supported smooth α to
the function g ↦ ∫ α(y⁻¹)F(gy) dy. -/
@[simps] def smear : Bumps ε →ₗ[ℂ] USign ε → E where
  toFun α g := ∫ y, α.val.val y⁻¹ • F (g * y)
  map_add' := by
    intro α β
    funext g
    have translated : Continuous (fun y ↦ F (g * y)) := hF.comp (continuous_const.mul continuous_id)
    have left := integrable_bump_inv_smul (F <| g * ·) α translated
    have right := integrable_bump_inv_smul (F <| g * ·) β translated
    simp [add_smul, integral_add, left, right]
  map_smul' := by
    intro c α
    funext g
    simp [mul_smul, integral_smul]

/-- Derivatives of a convolution fall on the test function: if a curve γ in U(diag ε) has γ'(t)
= γ(t)X, then `smear` α along γ has derivative at t the value at γ(t) of
`smear` (Xα), Xα the right derivative. -/
lemma hasDerivAt_smear {γ : ℝ → USign ε} {t X} (h : HasDerivAt (γ · |>.val.val) ((γ t).val * X) t) :
    HasDerivAt (smear F hF α <| γ ·) (smear F hF (bumpDeriv X α) (γ t)) t := by
  obtain ⟨⟨A, a⟩, ⟨C, c⟩, N, k, m⟩ := α.val.property, h.isBigO_sub.bound,
      exists_compact_mem_nhds (γ t)
  obtain ⟨K, n⟩ := α.property.mul k.inv, mem_of_mem_nhds m
  obtain ⟨L, l⟩ := (contDiff_infty.1 A.property 1).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact ((K.mul k).image_auto (·.val.val))
  have ⟨i, j⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' (c.and
    (isClosedEmbedding_U.continuousAt_iff.2 h.continuousAt m)) (by fun_prop) (.congr
    ((integrable_bump_inv_smul (F <| γ t * ·) α
      (hF.comp (continuous_const.mul continuous_id))).comp_mul_left (γ t)⁻¹) (by simp))
    ((toSpanSingletonCLE (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable (by fun_prop))
    (.of_forall fun y s ⟨p, q⟩ ↦ by
    rw [indicator]; split_ifs with b
    · simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply, ← a,
        Real.norm_eq_abs, mem_ofPred_eq, mem_inv, LinearMap.funLeft_apply, Subgroup.coe_mul,
        InvMemClass.coe_inv, Units.val_mul, ← sub_smul, norm_smul, mul_assoc] at *
      grw [l.norm_sub_le, ← mul_sub, norm_mul_le, p, mul_comm] <;> exact ⟨_, mul_mem_mul b ‹_›, rfl⟩
    simp [fun x o ↦ image_eq_zero_of_notMem_tsupport (b ⟨y⁻¹ * x, ·, x⁻¹, o, by simp⟩), *])
    ((K.inv.integrableOn fun y ↦ ‖F y‖ * L * ‖y⁻¹.val.val‖ * C).integrable_indicator
    K.inv.measurableSet) (.of_forall fun y ↦ (hasDerivAt_curve α.val (γ := (y⁻¹ * γ ·)) (X := X)
    (by simp [mul_assoc, h.const_mul])).smul_const (F y))
  have translated (β : Bumps ε) (g : USign ε) :
      (∫ y, β.val.val (y⁻¹ * g) • F y) = smear F hF β g := by
    rw [smear_apply, ← integral_mul_left_eq_self _ g]
    congr 1
    funext y
    simp [mul_assoc]
  convert j.hasDerivAt using 1
  · funext s
    exact (translated α (γ s)).symm
  · rw [integral_apply i]
    have evaluate (y : E) : toSpanSingletonCLE (𝕜 := ℝ) y 1 = y :=
      ContinuousLinearMap.toSpanSingleton_apply_one ℝ y
    rw [← translated (bumpDeriv X α) (γ t)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y ↦ by
      change (bumpDeriv X α).val.val (y⁻¹ * γ t) • F y =
        toSpanSingletonCLE (𝕜 := ℝ) ((rightDeriv ε ℂ X α.val).val (y⁻¹ * γ t) • F y) 1
      rw [evaluate]
      rfl

lemma rightDeriv_smear {α : Bumps ε} {f : SmoothU ε E} (e : smear F hF α = f.val) X :
    smear F hF (bumpDeriv X α) = (rightDeriv ε E X f).val := by
  have realDirection (Y : unitaryLie (signMatrix ε)) :
      smear F hF (bumpDeriv Y α) = (rightDeriv ε E Y f).val := by
    funext g
    have derivative : HasDerivAt (fun s : ℝ ↦ smear F hF α (g * expU (s • Y)))
        ((rightDeriv ε E Y f).val g) 0 := by
      simpa [e, -smear_apply] using hasDerivAt_rightDeriv_expU f g Y 0
    simpa [-smear_apply] using (hasDerivAt_smear F α hF (hasDerivAt_expU Y g 0)).unique derivative
  rw [eq_unitaryLiePart_add_I_smul ε X]
  simp [-smear_apply, realDirection]

end

end GRH
