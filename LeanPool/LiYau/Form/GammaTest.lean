/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WeakProduct
public import LeanPool.LiYau.Form.GammaGlobal

/-! # The test identity for the extended energy density -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X] [SecondCountableTopology X]
    [SigmaFinite μ] in
theorem weighted_sq_continuous (k : D.coreSpace) :
    Continuous (fun w : Lp ℝ 2 μ => ∫ x, (w x)^2 * k.val x ∂μ) := by
  obtain ⟨B,hB⟩ := k.val.hasCompactSupport.exists_bound_of_continuous k.val.continuous
  have b (x) := (hB x).trans (le_abs_self B)
  have m (w : Lp ℝ 2 μ) : MemLp (fun x => k.val x * w x) 2 μ := by
    refine (Lp.memLp w).of_le_mul (c := |B|)
      (k.val.continuous.aestronglyMeasurable.mul (Lp.memLp w).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (b x) (norm_nonneg _))
  let T := fun w : Lp ℝ 2 μ => (m w).toLp _
  have e (w) : ∀ᵐ x ∂μ, T w x = k.val x * w x := (m w).coeFn_toLp
  have c : LipschitzWith ‖B‖₊ T := by
    apply LipschitzWith.of_dist_le_mul
    intro w v
    rw [dist_eq_norm,dist_eq_norm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [e w,e v,Lp.coeFn_sub (T w) (T v),Lp.coeFn_sub w v] with x a g i j
    rw [i,j,Pi.sub_apply,Pi.sub_apply,a,g,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (b x) (norm_nonneg _)
  have r : (fun w : Lp ℝ 2 μ => ∫ x, (w x)^2 * k.val x ∂μ) = fun w => inner ℝ (T w) w := by
    ext w
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e w] with x hx
    change (w x)^2 * k.val x = w x * T w x
    rw [hx]
    ring
  rw [r]
  exact c.continuous.inner continuous_id

theorem formGamma_test {u w z : F} {M : ℝ} (hu : ∀ᵐ x ∂μ, |D.j u x| ≤ M)
    (hw : ∀ᵐ x ∂μ, D.j w x = (D.j u x) ^ 2)
    (k : D.coreSpace) (hz : ∀ᵐ x ∂μ, D.j z x = D.j u x * D.j (h.coreLift k) x) :
    (∫ x, h.formGamma d u x * k.val x ∂μ) =
      D.energy u z - D.energy w (h.coreLift k) / 2 := by
  have m : 0 < |M|+1 := by positivity
  have bu : ∀ᵐ x ∂μ, |D.j u x| ≤ |M|+1 := hu.mono fun _ hx =>
    hx.trans (by linarith [le_abs_self M])
  obtain ⟨f,b,l⟩ := h.bounded_core_seq m bu
  have a (n) : ∀ᵐ x ∂μ, |D.j (h.coreLift (f n)) x| ≤ |M|+1 := by
    filter_upwards [h.coreLift_ae (f n)] with x he
    rw [he]
    exact b n x
  let p := fun n => h.coreMul (h.core_bound (f n)).choose_spec k
  have hp (n) : ∀ᵐ x ∂μ, D.j (p n) x =
      D.j (h.coreLift (f n)) x * D.j (h.coreLift k) x := h.coreMul_ae _ _
  have A := h.weak_product_limit m bu a l (h.core_bound k).choose_spec hw
    (fun n => h.coreSquare_ae (f n)) hz hp
  have B := h.weak_square_limit m bu a l (tendsto_const_nhds (x := h.coreLift k)) hw
    (fun n => h.coreSquare_ae (f n))
  have C := ((weighted_sq_continuous k).tendsto _).comp
    (((h.formSlope_lipschitz d).continuous.tendsto _).comp l)
  rw [h.symm w]
  apply tendsto_nhds_unique_of_eventuallyEq C (A.sub (B.div_const 2))
  filter_upwards with n
  change (∫ x, h.formGamma d (h.coreLift (f n)) x * k.val x ∂μ) =
    D.energy (h.coreLift (f n)) (p n) - D.energy (h.coreLift k) (h.coreSquare (f n)) / 2
  rw [h.symm (h.coreLift k)]
  refine Eq.trans (integral_congr_ae ?_) ((integral_toReal_rnDeriv_mul (d (f n))).trans
    (h.coreMeasure_integral (f n) k))
  filter_upwards [h.formGamma_core d (f n)] with x hx
  rw [hx]
  rfl

end
end LiYau.FormData.IsDirichlet
