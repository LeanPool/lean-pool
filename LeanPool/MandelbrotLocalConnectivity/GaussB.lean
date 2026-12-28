/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import LeanPool.MandelbrotLocalConnectivity.Cusps

/-! # The derivative `W u = u_x - i u_y`, and the curvature of the hyperbolic density

For `u = log λ_X` the function `W u` is differentiable on `X`, and its derivative `∂_x + i ∂_y` is
`λ_X²` (`lam_curv`): the density has curvature `-1`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Gauss
open MLC.Cusp

/-- `u_x - i u_y` -/
noncomputable def W (u : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ u z 1 : ℝ) - I * (fderiv ℝ u z I : ℝ)

variable {u v : ℂ → ℝ} {z : ℂ}

lemma W_congr (h : u =ᶠ[𝓝 z] v) : W u z = W v z := by rw [W, W, h.fderiv_eq]

lemma W_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    W (fun x => u x + v x) z = W u z + W v z := by
  rw [W, W, W, fderiv_fun_add hu hv]; simp only [add_apply]; push_cast; ring

lemma W_const (c : ℝ) : W (fun _ => c) z = 0 := by simp [W]

lemma W_sub_const (c : ℝ) : W (fun x => u x - c) z = W u z := by rw [W, W, fderiv_sub_const]

/-- the chain rule for a real function of `u` -/
lemma W_real {k : ℝ → ℝ} {k' : ℝ} (hu : DifferentiableAt ℝ u z)
    (hk : HasDerivAt k k' (u z)) : W (fun x => k (u x)) z = k' * W u z :=
  by
  have h := (hk.comp_hasFDerivAt z hu.hasFDerivAt).fderiv
  rw [W, W, show (fun x => k (u x)) = k ∘ u from rfl, h]
  simp only [smul_apply, smul_eq_mul]; push_cast; ring

lemma fderiv_split (L : ℂ →L[ℝ] ℝ) (c : ℂ) : L c = c.re * L 1 + c.im * L I := by
  conv_lhs => rw [show c = c.re • (1 : ℂ) + c.im • I by apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- the chain rule for a holomorphic change of the variable -/
lemma W_comp {h : ℂ → ℂ} {h' : ℂ} (hh : HasDerivAt h h' z)
    (hu : DifferentiableAt ℝ u (h z)) : W (fun x => u (h x)) z = W u (h z) * h' :=
  by
  have h1 := (hu.hasFDerivAt.comp z (hh.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [W, W, show (fun x => u (h x)) = u ∘ h from rfl, h1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  rw [fderiv_split _ h', fderiv_split _ (I * h')]
  apply Complex.ext <;> simp <;> ring

lemma W_re {F : ℂ → ℂ} {F' : ℂ} (hF : HasDerivAt F F' z) : W (fun x => (F x).re) z = F' := by
  have h1 := (Complex.reCLM.hasFDerivAt.comp z (hF.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [W, show (fun x => (F x).re) = Complex.reCLM ∘ F from rfl, h1]
  apply Complex.ext <;> simp

lemma log_norm_eq {f : ℂ → ℂ} (hf : ContinuousAt f z) (h0 : f z ≠ 0) :
    (fun x => Real.log ‖f x‖) =ᶠ[𝓝 z] fun x =>
      (Complex.log (f x / f z)).re - (-Real.log ‖f z‖) :=
  by
  filter_upwards [hf.eventually_ne h0] with x hx
  rw [Complex.log_re, norm_div,
    Real.log_div (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 h0)];
  ring

lemma hd_log {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' z) (h0 : f z ≠ 0) :
    HasDerivAt (fun x => Complex.log (f x / f z)) (f' / f z) z :=
  by
  have h := (hf.div_const (f z)).clog (by rw [div_self h0]; exact Complex.one_mem_slitPlane)
  rwa [div_self h0, div_one] at h

/-- `W log |f| = f'/f` -/
lemma W_log_norm {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' z) (h0 : f z ≠ 0) :
    W (fun x => Real.log ‖f x‖) z = f' / f z := by
  rw [W_congr (log_norm_eq hf.continuousAt h0), W_sub_const, W_re (hd_log hf h0)]

lemma diff_log_norm {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' z) (h0 : f z ≠ 0) :
    DifferentiableAt ℝ (fun x => Real.log ‖f x‖) z :=
  by
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (log_norm_eq hf.continuousAt h0)
  exact
    ((Complex.reCLM.differentiableAt.comp z
          ((hd_log hf h0).differentiableAt.restrictScalars ℝ))).sub_const
      _

lemma W_norm_sq {g : ℂ → ℂ} {g' : ℂ} (hg : HasDerivAt g g' z) :
    W (fun x => ‖g x‖ ^ 2) z = 2 * conj (g z) * g' ∧
      DifferentiableAt ℝ (fun x => ‖g x‖ ^ 2) z :=
  by
  have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) (2 • innerSL ℝ (g z)) (g z) :=
    (hasStrictFDerivAt_norm_sq (g z)).hasFDerivAt
  refine ⟨?_, h1.differentiableAt.comp z (hg.differentiableAt.restrictScalars ℝ)⟩
  rw [W_comp (u := fun w => ‖w‖ ^ 2) hg h1.differentiableAt, W, h1.fderiv]
  congr 1
  apply Complex.ext <;> simp [Complex.inner]

/-- the derivative along a line -/
lemma line {F : ℂ → ℂ} {F' w : ℂ} (hF : DifferentiableAt ℝ F z)
    (h : HasDerivAt (fun s : ℝ => F (z + s * w)) F' 0) : fderiv ℝ F z w = F' :=
  by
  rw [← hF.lineDeriv_eq_fderiv, lineDeriv]
  simpa [Complex.real_smul] using h.deriv

/-- the curvature in terms of a holomorphic function `g` with values in the disk -/
lemma curv_model {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z) (hd : deriv g z ≠ 0) (hb : ‖g z‖ < 1) :
    ContDiffAt ℝ 1
        (fun y =>
          deriv (deriv g) y / deriv g y +
            2 * conj (g y) * deriv g y / (1 - g y * conj (g y)))
        z ∧
      fderiv ℝ
            (fun y =>
              deriv (deriv g) y / deriv g y +
                2 * conj (g y) * deriv g y / (1 - g y * conj (g y)))
            z 1 +
          I *
            fderiv ℝ
              (fun y =>
                deriv (deriv g) y / deriv g y +
                  2 * conj (g y) * deriv g y / (1 - g y * conj (g y)))
              z I =
        (((2 * ‖deriv g z‖ / (1 - ‖g z‖ ^ 2)) ^ 2 : ℝ) : ℂ) :=
  by
  have hn : g z * conj (g z) = ((‖g z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpos : 0 < 1 - ‖g z‖ ^ 2 := by nlinarith [norm_nonneg (g z)]
  have hne : 1 - g z * conj (g z) ≠ 0 := by rw [hn, ← ofReal_one, ← ofReal_sub]; exact_mod_cast
      hpos.ne'
  have c0 : ContDiffAt ℝ 1 g z := hg.contDiffAt.restrict_scalars ℝ
  have c1 : ContDiffAt ℝ 1 (deriv g) z := hg.deriv.contDiffAt.restrict_scalars ℝ
  have c2 : ContDiffAt ℝ 1 (deriv (deriv g)) z :=
    hg.deriv.deriv.contDiffAt.restrict_scalars ℝ
  have cc : ContDiffAt ℝ 1 (fun y => conj (g y)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z c0
  have C :
    ContDiffAt ℝ 1
      (fun y =>
        deriv (deriv g) y / deriv g y + 2 * conj (g y) * deriv g y / (1 - g y * conj (g y)))
      z :=
    by
    simp only [div_eq_mul_inv]
    exact
      (c2.mul (c1.inv hd)).add
        (((contDiffAt_const.mul cc).mul c1).mul
          ((contDiffAt_const.sub (c0.mul cc)).inv hne))
  refine ⟨C, ?_⟩
  have hl :
    ∀ {F : ℂ → ℂ},
      AnalyticAt ℂ F z →
        ∀ w : ℂ, HasDerivAt (fun s : ℝ => F (z + s * w)) (deriv F z * w) 0 :=
    fun {F} hF w =>
    by
    have a1 : HasDerivAt (fun s : ℝ => z + s * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).const_add z
    have a2 : HasDerivAt F (deriv F z) (z + ((0 : ℝ) : ℂ) * w) := by
      simpa using hF.differentiableAt.hasDerivAt
    exact a2.comp (0 : ℝ) a1
  have key :
    ∀ w : ℂ,
      HasDerivAt
        (fun s : ℝ =>
          deriv (deriv g) (z + s * w) / deriv g (z + s * w) +
            2 * conj (g (z + s * w)) * deriv g (z + s * w) /
              (1 - g (z + s * w) * conj (g (z + s * w))))
        ((deriv (deriv (deriv g)) z * w * deriv g z -
              deriv (deriv g) z * (deriv (deriv g) z * w)) /
            deriv g z ^ 2 +
          ((2 * conj (deriv g z * w) * deriv g z +
                  2 * conj (g z) * (deriv (deriv g) z * w)) *
                (1 - g z * conj (g z)) -
              2 * conj (g z) * deriv g z *
                (-(deriv g z * w * conj (g z) + g z * conj (deriv g z * w)))) /
            (1 - g z * conj (g z)) ^ 2)
        0 :=
    fun w => by
    have b0 := hl hg w
    have b1 := hl hg.deriv w
    have b2 := hl hg.deriv.deriv w
    have bc : HasDerivAt (fun s : ℝ => conj (g (z + s * w))) (conj (deriv g z * w)) 0 :=
      b0.star
    have e : z + ((0 : ℝ) : ℂ) * w = z := by simp
    have :=
      (b2.fun_div b1 (by rwa [e])).fun_add
        (((bc.const_mul 2).fun_mul b1).fun_div ((b0.fun_mul bc).const_sub 1) (by rwa [e]))
    simpa only [e] using this
  have hD := C.differentiableAt one_ne_zero
  rw [line hD (key 1), line hD (key I)]
  have hr :
    (((2 * ‖deriv g z‖ / (1 - ‖g z‖ ^ 2)) ^ 2 : ℝ) : ℂ) =
      4 * (deriv g z * conj (deriv g z)) / (1 - g z * conj (g z)) ^ 2 :=
    by
    rw [hn, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [div_pow, mul_pow]
    norm_num
  rw [hr]
  simp only [map_mul, map_one, Complex.conj_I]
  generalize conj (g z) = N at *
  generalize conj (deriv g z) = M at *
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

variable {X : Set ℂ} {P : ℂ → ℂ}

/-- **Curvature `-1`** -/
theorem lam_curv (h : Univ X P) (hX : IsOpen X) (hc : IsPreconnected X) (hz : z ∈ X) :
    0 < lam X z ∧
      ContDiffAt ℝ 1 (W fun y => Real.log (lam X y)) z ∧
        DifferentiableAt ℝ (fun y => Real.log (lam X y)) z ∧
          fderiv ℝ (W fun y => Real.log (lam X y)) z 1 +
              I * fderiv ℝ (W fun y => Real.log (lam X y)) z I =
            ((lam X z ^ 2 : ℝ) : ℂ) :=
  by
  obtain ⟨b, hb, rfl⟩ := h.surj hX hc z hz
  obtain ⟨g, hg, hgb, hPg⟩ := h.exists_section hb
  have hgn : ‖g (P b)‖ < 1 := by rw [hgb]; exact mem_ball_zero_iff.1 hb
  have ev1 : ∀ᶠ y in 𝓝 (P b), ‖g y‖ < 1 := hg.continuousAt.norm.eventually_lt_const hgn
  have hder : ∀ᶠ y in 𝓝 (P b), deriv P (g y) * deriv g y = 1 :=
    by
    filter_upwards [hPg.eventually_nhds, ev1, hg.eventually_analyticAt] with y h1 h2 h3
    have h4 :=
      (h.diff.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2))).hasDerivAt.comp
        y h3.differentiableAt.hasDerivAt
    exact h4.unique ((hasDerivAt_id y).congr_of_eventuallyEq h1)
  have hd : ∀ᶠ y in 𝓝 (P b), deriv g y ≠ 0 :=
    hder.mono fun y hy h0 => by rw [h0, mul_zero] at hy; exact zero_ne_one hy
  have hlam : ∀ᶠ y in 𝓝 (P b), lam X y = 2 * ‖deriv g y‖ / (1 - ‖g y‖ ^ 2) :=
    by
    filter_upwards [hPg, ev1, hder] with y h1 h2 h3
    have h4 := h.lam_mul hX (mem_ball_zero_iff.2 h2)
    rw [h1] at h4
    have h5 : ‖deriv P (g y)‖ * ‖deriv g y‖ = 1 := by rw [← norm_mul, h3, norm_one]
    calc
      lam X y = lam X y * ‖deriv P (g y)‖ * ‖deriv g y‖ := by rw [mul_assoc, h5, mul_one]
      _ = _ := by rw [h4]; ring
  have hlog :
    ∀ᶠ y in 𝓝 (P b),
      Real.log (lam X y) =
        (Real.log ‖deriv g y‖ + -Real.log (1 - ‖g y‖ ^ 2)) - (-Real.log 2) :=
    by
    filter_upwards [hlam, ev1, hd] with y h1 h2 h3
    have h4 : 0 < 1 - ‖g y‖ ^ 2 := by nlinarith [norm_nonneg (g y)]
    rw [h1, Real.log_div (mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 h3)) h4.ne',
      Real.log_mul two_ne_zero (norm_ne_zero_iff.2 h3)];
    ring
  have hW :
    ∀ᶠ y in 𝓝 (P b),
      DifferentiableAt ℝ (fun y => Real.log (lam X y)) y ∧
        W (fun y => Real.log (lam X y)) y =
          deriv (deriv g) y / deriv g y +
            2 * conj (g y) * deriv g y / (1 - g y * conj (g y)) :=
    by
    filter_upwards [hlog.eventually_nhds, ev1, hd, hg.eventually_analyticAt] with y h1 h2 h3
      h4
    have h5 : 0 < 1 - ‖g y‖ ^ 2 := by nlinarith [norm_nonneg (g y)]
    obtain ⟨e1, e2⟩ := W_norm_sq h4.differentiableAt.hasDerivAt
    have e3 :
      HasDerivAt (fun x : ℝ => -Real.log (1 - x)) (1 / (1 - ‖g y‖ ^ 2)) (‖g y‖ ^ 2) := by
      refine
        (((hasDerivAt_id' (‖g y‖ ^ 2)).const_sub 1).log h5.ne').fun_neg.congr_deriv
          (by ring)
    have e4 := h4.deriv.differentiableAt.hasDerivAt
    have d1 := diff_log_norm e4 h3
    have d2 : DifferentiableAt ℝ (fun x => -Real.log (1 - ‖g x‖ ^ 2)) y :=
      DifferentiableAt.comp (g := fun x : ℝ => -Real.log (1 - x)) (f := fun x => ‖g x‖ ^ 2)
        y e3.differentiableAt e2
    refine ⟨((d1.fun_add d2).sub_const _).congr_of_eventuallyEq h1, ?_⟩
    rw [W_congr h1, W_sub_const, W_add d1 d2, W_log_norm e4 h3,
      W_real (k := fun x => -Real.log (1 - x)) e2 e3, e1, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  obtain ⟨m1, m2⟩ := curv_model hg hd.self_of_nhds hgn
  have hWe : (W fun y => Real.log (lam X y)) =ᶠ[𝓝 (P b)] _ := hW.mono fun y hy => hy.2
  refine ⟨(h.lam_cont hX hb).2, m1.congr_of_eventuallyEq hWe, hW.self_of_nhds.1, ?_⟩
  rw [hWe.fderiv_eq, m2, hlam.self_of_nhds]

end MLC.Gauss
