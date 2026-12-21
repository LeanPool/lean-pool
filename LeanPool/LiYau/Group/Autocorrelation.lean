/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Convolution
public import LeanPool.LiYau.Form.RowLip
public import LeanPool.LiYau.IIKernel

/-! # Lipschitz bound for local autocorrelation on a unimodular group -/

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

omit K L [IsTopologicalGroup X] [μ.IsMulLeftInvariant] in
theorem correlation_slope_control (e : ⇑(D.j a) =ᵐ[μ] f) (hr : 0 < r)
    (x : X) (U : Set X)
    (H : ∀ g : X → ℝ, Integrable g μ → (∀ᵐ z ∂μ, 0 ≤ g z) →
      Integrable (fun z => g (z*x)) μ ∧ (∫ z, g (z*x) ∂μ) ≤ c * ∫ z, g z ∂μ) :
    (∫ z in U, |f z| * √(h.localGamma d f (z*x)) ∂μ) ≤
      ((∫ z in U, f z ^ 2 ∂μ) / r + r * (c * D.energy a a)) / 2 := by
  obtain ⟨i,t⟩ := h.localGamma_energy d e
  have j := ((sq_L2 (D.j a) e).1).integrableOn (s:=U)
  obtain ⟨J,J'⟩ := H _ i (Eventually.of_forall (h.localGamma_nonneg d f))
  have k := J.integrableOn (s:=U)
  have B := ((j.div_const r).add (k.const_mul r)).div_const 2
  have z (y : X) : |f y| * √(h.localGamma d f (y*x)) ≤
      (f y ^ 2/r + r*h.localGamma d f (y*x))/2 := by
    have q := sq_nonneg (|f y|-r*√(h.localGamma d f (y*x)))
    rw [sub_sq,sq_abs,mul_pow,sq_sqrt (h.localGamma_nonneg d f _)] at q
    field_simp
    linarith
  have g : IntegrableOn (fun y => |f y| * √(h.localGamma d f (y*x))) U μ := by
    apply B.mono'
    · have l := (Lp.memLp (D.j a)).aestronglyMeasurable.congr e
      exact l.aemeasurable.abs.aestronglyMeasurable.restrict.mul
        k.aemeasurable.sqrt.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact z y
  refine (integral_mono g B z).trans ?_
  erw [integral_div,integral_add (j.div_const _) (k.const_mul _),integral_div,
    integral_const_mul]
  have u := setIntegral_le_integral (s:=U) J
    (Eventually.of_forall fun y => h.localGamma_nonneg d f (y*x))
  rw [t]
  gcongr
  exact u.trans J'

variable (m : h.Intrinsic d) [CompleteSpace X]
include m
section
variable (Z : LeftForm D)
omit K L
include Z

theorem form_correlation_control (l : D.HasOperator (D.j a) w)
    (e : ⇑(D.j a) =ᵐ[μ] f) (b : ∀ x, |f x| ≤ M) (i : Continuous f)
    (u : Continuous (fun z : X => Z.shift z a))
    (p : μ U ≠ 0) (v : μ U < ⊤) (hr : 0 < r) (x : X)
    (hc : 0 ≤ c) {V : Set X} (oV : IsOpen V) (hV : closedBall 1 (dist x 1) ⊆ V)
    (H : ∀ y ∈ V, ∀ g : X → ℝ, Integrable g μ → (∀ᵐ z ∂μ, 0 ≤ g z) →
      Integrable (fun z => g (z*y)) μ ∧ (∫ z, g (z*y) ∂μ) ≤ c * ∫ z, g z ∂μ) :
    |(∫ z in U, f z ^ 2 ∂μ) - ∫ z in U, f z * f (z*x) ∂μ| ≤
      (((∫ z in U, f z ^ 2 ∂μ) / r + r * (c * D.energy a a)) / 2) * dist 1 x := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr v.ne
  let g := fun x => ∫ z in U, f z * f (z*x) ∂μ
  let A := ((∫ z in U, f z ^ 2 ∂μ) / r + r * (c * D.energy a a)) / 2
  have pA : 0 ≤ A := by
    have := h.nonneg a
    have := integral_nonneg (μ:=μ.restrict U) (fun z => sq_nonneg (f z))
    unfold A
    positivity
  have c : Continuous g := by
    apply continuous_of_dominated (bound:=fun _ => M*M)
    · intro x
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · intro x
      filter_upwards with z
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (b z) (b _) (abs_nonneg _) ((abs_nonneg _).trans (b z))
    · exact integrable_const _
    filter_upwards with z
    fun_prop
  obtain ⟨y,q,j⟩ :=
    form_convolution_gradient_map d Z continuous_id l e b i.measurable u i.measurable b p v
  have z : ∀ᵐ y ∂μ.restrict V, h.localGamma d g y ≤ A^2 := by
    filter_upwards [ae_restrict_of_ae j,ae_restrict_of_ae (h.localGamma_global d q),
      ae_restrict_mem oV.measurableSet] with y hy he hV'
    have t := pow_le_pow_left₀ (sqrt_nonneg _) (hy.trans (correlation_slope_control d e hr y U
      (H y hV'))) 2
    rw [sq_sqrt (h.formGamma_nonneg d _ _)] at t
    exact he.trans_le t
  nth_rw 1 [show (∫ z in U, f z ^ 2 ∂μ) = g 1 by simp [g,sq]]
  rw [abs_sub_comm,dist_comm 1 x]
  refine lipschitz_along (f:=g) pA ?_ x 1 hV
  intro w hw l r
  exact h.intrinsic_slope d m (q := fun _ => A^2) oV
    c.continuousOn (LocalDomain.of_global q) continuousOn_const z hw
    (by rw [sqrt_sq pA];exact r)

end

theorem correlation_control (l : D.HasOperator (D.j a) w)
    (e : ⇑(D.j a) =ᵐ[μ] f) (b : ∀ x, |f x| ≤ M) (i : Continuous f)
    (u : Continuous (fun z : X => K.translate L z a))
    (p : μ U ≠ 0) (v : μ U < ⊤) (hr : 0 < r) (x : X)
    (hc : 0 ≤ c) {V : Set X} (oV : IsOpen V) (hV : closedBall 1 (dist x 1) ⊆ V)
    (H : ∀ y ∈ V, ∀ g : X → ℝ, Integrable g μ → (∀ᵐ z ∂μ, 0 ≤ g z) →
      Integrable (fun z => g (z*y)) μ ∧ (∫ z, g (z*y) ∂μ) ≤ c * ∫ z, g z ∂μ) :
    |(∫ z in U, f z ^ 2 ∂μ) - ∫ z in U, f z * f (z*x) ∂μ| ≤
      (((∫ z in U, f z ^ 2 ∂μ) / r + r * (c * D.energy a a)) / 2) * dist 1 x := by
  rw [K.translate_eq_shift] at u
  exact form_correlation_control d m (K.leftForm L) l e b i u p v hr x hc oV hV H

variable [μ.IsMulRightInvariant]
omit K L m [CompleteSpace X] [μ.IsMulLeftInvariant] in
theorem correlation_slope (e : ⇑(D.j a) =ᵐ[μ] f) (hr : 0 < r)
    (x : X) (U : Set X) :
    (∫ z in U, |f z| * √(h.localGamma d f (z*x)) ∂μ) ≤
      ((∫ z in U, f z ^ 2 ∂μ) / r + r * D.energy a a) / 2 := by
  simpa only [one_mul] using correlation_slope_control d e hr x U (c:=1) (fun f i _ =>
    ⟨i.comp_mul_right x,by rw [integral_mul_right_eq_self,one_mul]⟩)

theorem correlation_lip (l : D.HasOperator (D.j a) w)
    (e : ⇑(D.j a) =ᵐ[μ] f) (b : ∀ x, |f x| ≤ M) (i : Continuous f)
    (u : Continuous (fun z : X => K.translate L z a))
    (p : μ U ≠ 0) (v : μ U < ⊤) (hr : 0 < r) (x : X) :
    |(∫ z in U, f z ^ 2 ∂μ) - ∫ z in U, f z * f (z*x) ∂μ| ≤
      (((∫ z in U, f z ^ 2 ∂μ) / r + r * D.energy a a) / 2) * dist 1 x := by
  simpa only [one_mul] using K.correlation_control d L m l e b i u p v hr x
    (c:=1) zero_le_one isOpen_univ (subset_univ _) (fun y _ f j _ =>
      ⟨j.comp_mul_right y,by rw [integral_mul_right_eq_self,one_mul]⟩)

end Kernel
end
end LiYau.FormData.IsDirichlet
