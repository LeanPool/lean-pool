/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Orbit
public import LeanPool.LiYau.Form.SlopeIntegral
public import LeanPool.LiYau.L2Averaging

/-! # Gradient of a convolution, including measurable bounded coefficients -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L
variable {w : Lp ℝ 2 μ} {U : Set X}

section
variable (Z : LeftForm D)
omit K L
include Z

theorem form_convolution_gradient_map {Q : X → X} (hQ : Continuous Q)
    (l : D.HasOperator (D.j a) w)
    (e : ⇑(D.j a) =ᵐ[μ] f) (b : ∀ x, |f x| ≤ M) (i : Measurable f)
    (u : Continuous (fun z : X => Z.shift (Q z) a))
    (j : Measurable g) (k : ∀ z, |g z| ≤ N) (p : μ U ≠ 0) (v : μ U < ⊤) :
    ∃ y : F, (⇑(D.j y) =ᵐ[μ] fun x => ∫ z in U, g z * f (Q z*x) ∂μ) ∧
      ∀ᵐ x ∂μ, √(h.formGamma d y x) ≤
        ∫ z in U, |g z| * √(h.localGamma d f (Q z*x)) ∂μ := by
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr v.ne
  let T := fun z => g z • Z.shift (Q z) a
  let S := fun z => h.formSlope d (T z)
  have m : AEStronglyMeasurable T (μ.restrict U) :=
    j.aestronglyMeasurable.smul u.aestronglyMeasurable
  have n (z) : ‖T z‖ ≤ N*‖a‖ := by
    unfold T
    rw [norm_smul,Real.norm_eq_abs,Z.shift_norm (h:=h)]
    exact mul_le_mul_of_nonneg_right (k z) (norm_nonneg _)
  have it : IntegrableOn T U μ := (integrable_const _).mono' m (Eventually.of_forall n)
  have ns (z) : ‖S z‖ ≤ N*‖a‖ := by
    refine le_trans ?_ (n z)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    unfold S
    rw [h.formSlope_norm,h.graph]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have is' : IntegrableOn S U μ := (integrable_const _).mono'
    ((h.formSlope_lipschitz d).continuous.comp_aestronglyMeasurable m) (Eventually.of_forall ns)
  refine ⟨∫ z in U, T z ∂μ,?_,?_⟩
  · rw [← D.j.integral_comp_comm it]
    apply bounded_L2_ae (M:=N*‖a‖) (D.j.integrable_comp it)
    · unfold Function.uncurry
      fun_prop
    · intro z
      unfold T
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (g z) (D.j (Z.shift (Q z) a)),Z.shift_rep (Q z) e]
        with x hx hy
      rw [hx,Pi.smul_apply,smul_eq_mul,hy]
    intro z
    refine le_trans ?_ (n z)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [h.graph]
    exact le_add_of_nonneg_right (h.nonneg _)
  have r : ⇑(∫ z in U, S z ∂μ) =ᵐ[μ] fun x =>
      ∫ z in U, |g z| * √(h.localGamma d f (Q z*x)) ∂μ := by
    apply bounded_L2_ae is' _ _ ns
    · unfold Function.uncurry
      have := h.localGamma_measurable d f
      fun_prop
    intro z
    have q := (measurePreserving_mul_left μ (Q z)).quasiMeasurePreserving.ae
      (h.localGamma_global d e)
    have d' := form_translate_gamma d Z (Q z) l (e.mono fun x hx => hx.symm ▸ b x)
    unfold S T
    rw [h.formSlope_smul]
    filter_upwards [q,d',Lp.coeFn_smul |g z| (h.formSlope d (Z.shift (Q z) a)),
      h.formSlope_sqrt d (Z.shift (Q z) a)] with x hx hy hz he
    rw [hz,Pi.smul_apply,smul_eq_mul,he,hy,hx]
  filter_upwards [r,h.formSlope_sqrt d (∫ z in U, T z ∂μ),
    (Lp.coeFn_le _ _).mpr (h.formSlope_integral d p v.ne it is')] with x hx hy hz
  rw [← hx,← hy]
  exact hz

end

theorem convolution_gradient_map {Q : X → X} (hQ : Continuous Q)
    (l : D.HasOperator (D.j a) w)
    (e : ⇑(D.j a) =ᵐ[μ] f) (b : ∀ x, |f x| ≤ M) (i : Measurable f)
    (u : Continuous (fun z : X => K.translate L (Q z) a))
    (j : Measurable g) (k : ∀ z, |g z| ≤ N) (p : μ U ≠ 0) (v : μ U < ⊤) :
    ∃ y : F, (⇑(D.j y) =ᵐ[μ] fun x => ∫ z in U, g z * f (Q z*x) ∂μ) ∧
      ∀ᵐ x ∂μ, √(h.formGamma d y x) ≤
        ∫ z in U, |g z| * √(h.localGamma d f (Q z*x)) ∂μ := by
  rw [K.translate_eq_shift] at u
  exact form_convolution_gradient_map d (K.leftForm L) hQ l e b i u j k p v

theorem convolution_gradient (l : D.HasOperator (D.j a) w)
    (e : ⇑(D.j a) =ᵐ[μ] f) (b : ∀ x, |f x| ≤ M) (i : Measurable f)
    (u : Continuous (fun z : X => K.translate L z a))
    (j : Measurable g) (k : ∀ z, |g z| ≤ N) (p : μ U ≠ 0) (v : μ U < ⊤) :
    ∃ y : F, (⇑(D.j y) =ᵐ[μ] fun x => ∫ z in U, g z * f (z*x) ∂μ) ∧
      ∀ᵐ x ∂μ, √(h.formGamma d y x) ≤
        ∫ z in U, |g z| * √(h.localGamma d f (z*x)) ∂μ :=
  K.convolution_gradient_map d L continuous_id l e b i u j k p v

end Kernel
end
end LiYau.FormData.IsDirichlet
