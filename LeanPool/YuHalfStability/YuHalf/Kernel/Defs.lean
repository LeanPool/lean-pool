/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Spec
public import LeanPool.YuHalfStability.YuHalf.Cert.KernelEval
public import LeanPool.YuHalfStability.YuHalf.Cert.Ball96Sound
public import LeanPool.YuHalfStability.YuHalf.Cert.JetSound
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Deriv

/-!
# `YuHalf.Kernel.Defs`: Real Asymmetric Kernel `G`, Corner Functions, and Evaluator Soundness

Defines the real kernel and its normalizations from [Section 4.5](https://arxiv.org/html/2612.11578v1#S4.SS5).

The corner and second-difference formulas are from [Appendix F.1](https://arxiv.org/html/2612.11578v1#A6.SS1).
* Exact rational parameters `cL_real = 672/1000`, `cU_real = -174/1000`, `cV_real = 197/1000`.
* Symmetric excess kernel `b_kern p = 2 (√p + √(1 - p) - 1)` (`D(2p - 1) = 1 + b_kern p / 2`).
* Asymmetric kernel `G_kern p = b_kern p · (1 + (2p - 1) / (1 + b_kern p · λ(b_kern p)))`.
* Dictator normalization `s_real d = b_kern d`, `KOde_real d`, `dOverS2_real d`.
* Cancellation-free corner functions `psi_kern`, `phi1_kern`, `w0_kern`, `gtilde_kern`, `cg_kern`,
`cq_kern`.
* Second-difference kernel `Kd_real`, shift `fSh_real`, and two-point functionals `D_twoPt`,
`Spair_twoPt`, `sh_twoPt`.
* Soundness contracts connecting `YuHalf.Cert.KernelEval` to these real functions.
-/

@[expose] public section

namespace YuHalf.Kernel

open YuHalf.Cert
open YuHalf.Cert.KernelEval

/-! ## Real Rational Parameters & Band Semantics -/

/-- Rational lower interpolation coefficient in the real kernel. -/
noncomputable def cLReal : ℝ := 672 / 1000
/-- Rational signed correction coefficient in the real kernel. -/
noncomputable def cUReal : ℝ := -174 / 1000
/-- Rational quadratic correction coefficient in the real kernel. -/
noncomputable def cVReal : ℝ := 197 / 1000

/-- Real value represented by the exact rational pair. -/
noncomputable def _root_.YuHalf.Cert.KernelEval.RatPair.toR (p : RatPair) : ℝ :=
  (p.num : ℝ) / (p.den : ℝ)

theorem Bmem_RatPair_toB (p : RatPair) : Bmem p.toB p.toR :=
  Bmem_ofRat p.num p.den

/-- Lower correlation-band endpoint interpreted as a real number. -/
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.dLoR (b : BandSpec) : ℝ := b.dLo.toR
/-- Upper correlation-band endpoint interpreted as a real number. -/
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.dHiR (b : BandSpec) : ℝ := b.dHi.toR
/-- Interpolation coefficient of the band interpreted as a real number. -/
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.alR (b : BandSpec) : ℝ := b.al.toR
/-- Lower-bound coefficient of the band interpreted as a real number. -/
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.muR (b : BandSpec) : ℝ := b.mu.toR
/-- Additional pair-estimate coefficient of the band interpreted as a real number. -/
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.lamR (b : BandSpec) : ℝ := b.lam.toR

/-- Well-formedness of a band specification on `ℝ`. -/
structure _root_.YuHalf.Cert.KernelEval.BandSpec.Valid (b : BandSpec) : Prop where
  dLo_nonneg : 0 ≤ b.dLoR
  dLo_lt_dHi : b.dLoR < b.dHiR
  dHi_le_max : b.dHiR ≤ 1 / 20
  al_gt_half : 1 / 2 < b.alR
  al_lt_one  : b.alR < 1
  mu_pos     : 0 < b.muR
  mu_lt_lam  : b.muR < b.lamR

/-! ## Real Kernel & Auxiliary Functions -/

/-- `b(p) = 2 (√p + √(1 - p) - 1)` on `[0, 1]`. -/
noncomputable def bKern (p : ℝ) : ℝ :=
  2 * (Real.sqrt p + Real.sqrt (1 - p) - 1)

/-- `λ(h) = L + U h + V h²`. -/
noncomputable def lamPoly (h : ℝ) : ℝ :=
  cLReal + cUReal * h + cVReal * h ^ 2

/-- Asymmetric rational-algebraic kernel `G(p) = h (1 + (2p - 1) / (1 + h λ(h)))` where `h = b(p)`.
-/
noncomputable def GKern (p : ℝ) : ℝ :=
  let h := bKern p
  h * (1 + (2 * p - 1) / (1 + h * lamPoly h))

/-- Dictator normalization `s(d) = b(d) = 2 (√d + √(1 - d) - 1)` on `d ∈ [0, 1/2]`. -/
noncomputable def sReal (d : ℝ) : ℝ := bKern d

/-- Scale-free ODE normalization `K_ode(d) = 4 d (1 - d) / s(d)²` for `d > 0`, extended by `1` at `d
= 0`. -/
noncomputable def KOdeReal (d : ℝ) : ℝ :=
  if d = 0 then 1
  else (1 - d) / (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2

/-- Ratio `d / s(d)²` extended continuously by `1/4` at `d = 0`. -/
noncomputable def dOverS2Real (d : ℝ) : ℝ :=
  1 / (4 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2)

/-- Cancellation-free corner function `ψ(t) = (4 L t² - G(t²)) / t³` on `t ∈ [0, 3/4]`. -/
noncomputable def psiKern (t : ℝ) : ℝ :=
  let sq := Real.sqrt (1 - t ^ 2)
  let beta := 2 - 2 * t / (1 + sq)
  let h := t * beta
  let lam := cLReal + h * (cUReal + cVReal * h)
  (2 * cLReal * (2 + beta) / (1 + sq) - beta ^ 3 * (cUReal + cVReal * h)
    + 2 * beta * (2 * cLReal * lam - 1)) / (1 + h * lam)

/-- The scaled derivative expression from the real kernel. -/
noncomputable def phi1Kern (t : ℝ) : ℝ :=
  (3 * psiKern t + t * deriv psiKern t) / 2

/-- The real kernel expression used for the first boundary estimate. -/
noncomputable def w0Kern (t : ℝ) : ℝ :=
  (3 * psiKern t + 5 * t * deriv psiKern t + t ^ 2 * deriv (deriv psiKern) t) / 4

/-- Cancellation-free `G_tilde(t) = G(1 - t²) / t` on `t ∈ [0, 3/4]`. -/
noncomputable def gtildeKern (t : ℝ) : ℝ :=
  4 - 4 * t * (cLReal + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psiKern t / 4)

/-- Correction coefficient in the real estimate for the normalized kernel. -/
noncomputable def cgKern (t : ℝ) : ℝ :=
  cLReal + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psiKern t / 4

/-- Quadratic correction coefficient in the real boundary estimate. -/
noncomputable def cqKern (t : ℝ) : ℝ :=
  1 / Real.sqrt (1 - t ^ 2) - t * phi1Kern t / 2

/-- Exact square-root second-difference kernel `K_d(a, b)`. -/
noncomputable def KdReal (d a b : ℝ) : ℝ :=
  let m := a * b + d * (1 - d) * (b - a) ^ 2
  1 / ((Real.sqrt m + Real.sqrt (a * b)) *
       (Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b))

/-- Strictly increasing shift `f_sh(p) = p - G(p) / (4 L)`. -/
noncomputable def fShReal (p : ℝ) : ℝ :=
  p - GKern p / (4 * cLReal)

/-- First-order kernel derivative extended to `[0, 1)` with `G'_+(0) = 4 L`. -/
noncomputable def GDeriv1 (p : ℝ) : ℝ :=
  if p = 0 then 4 * cLReal else deriv GKern p

/-! ## Two-Point Functionals (Theorem 4.20) -/

/-- Difference term in the real two-point inequality. -/
noncomputable def DTwoPt (p0 p1 d : ℝ) : ℝ :=
  (GKern (p0 + d * (p1 - p0)) + GKern (p1 - d * (p1 - p0)) - GKern p0 - GKern p1) / 2

/-- Weighted profile term in the real two-point inequality. -/
noncomputable def SpairTwoPt (al p0 p1 : ℝ) : ℝ :=
  al * GKern p1 + (1 - al) * GKern p0

/-- Normalization factor in the real two-point inequality. -/
noncomputable def shTwoPt (p0 p1 : ℝ) : ℝ :=
  fShReal p1 - fShReal p0

/-! ## Fundamental Algebraic & Analytic Identities (Proposition 4.18 and corner identities) -/

theorem b_kern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ bKern p := by
  unfold bKern
  have h1mp : 0 ≤ 1 - p := by linarith
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hsq : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg (1 - p)
  have hmul : 0 ≤ Real.sqrt p * Real.sqrt (1 - p) := mul_nonneg hsp hsq
  have hsq1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hsq2 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt h1mp
  nlinarith [sq_nonneg (Real.sqrt p + Real.sqrt (1 - p) - 1)]

theorem b_kern_symm (p : ℝ) : bKern (1 - p) = bKern p := by
  unfold bKern
  rw [sub_sub_cancel]
  ring

/-- Bridge to `YuHalf.Spec.D`: `D (2p - 1) = 1 + b(p) / 2` for all `p ∈ [0, 1]`. -/
theorem D_spec_eq_b_kern {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    YuHalf.Spec.D (2 * p - 1) = 1 + bKern p / 2 := by
  unfold YuHalf.Spec.D bKern
  have h1mp : 0 ≤ 1 - p := by linarith
  have hprod : 1 - (2 * p - 1) ^ 2 = (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt h1mp]; ring
  have hnn1 : 0 ≤ 2 * Real.sqrt p * Real.sqrt (1 - p) := by positivity
  rw [hprod, Real.sqrt_sq hnn1]
  have hsum : 1 + 2 * Real.sqrt p * Real.sqrt (1 - p) = (Real.sqrt p + Real.sqrt (1 - p)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hp0, Real.sq_sqrt h1mp]; ring
  have hnn2 : 0 ≤ Real.sqrt p + Real.sqrt (1 - p) := by positivity
  rw [hsum, Real.sqrt_sq hnn2]; ring

/-- Pole-freedom: `λ(h) > 633 / 1000 > 0` for all `h ∈ ℝ`, so `1 + b(p) λ(b(p)) ≥ 1` on `[0, 1]`. -/
theorem lam_poly_pos (h : ℝ) : (633 : ℝ) / 1000 < lamPoly h := by
  unfold lamPoly cLReal cUReal cVReal
  have hsq : 0 ≤ (h - 174 / 394) ^ 2 := sq_nonneg _
  nlinarith

theorem den_G_ge_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ 1 + bKern p * lamPoly (bKern p) := by
  have hb := b_kern_nonneg hp0 hp1
  have hl := lam_poly_pos (bKern p)
  nlinarith

/-- Dual kernel sum identity (Proposition 4.18(1)): `G(p) + G(1 - p) = 2 b(p)`. -/
theorem G_kern_add_symm (p : ℝ) : GKern p + GKern (1 - p) = 2 * bKern p := by
  unfold GKern
  simp only [b_kern_symm]
  set d := 1 + bKern p * lamPoly (bKern p)
  by_cases hd : d = 0
  · simp [hd]; ring
  · field_simp [hd]; ring

theorem G_kern_zero : GKern 0 = 0 := by
  unfold GKern bKern; simp

theorem G_kern_one : GKern 1 = 0 := by
  unfold GKern bKern; simp

theorem s_real_pos {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) : 0 < sReal d := by
  unfold sReal bKern
  have h1md : 0 < 1 - d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsq : 0 < Real.sqrt (1 - d) := Real.sqrt_pos.mpr h1md
  have hmul : 0 < Real.sqrt d * Real.sqrt (1 - d) := mul_pos hsd hsq
  have hsq1 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  have hsq2 : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md.le
  nlinarith

theorem s_real_strictMonoOn : StrictMonoOn sReal (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  unfold sReal bKern
  have h1mx : 0 ≤ 1 - x := by linarith
  have h1my : 0 ≤ 1 - y := by linarith
  have hprod_lt : x * (1 - x) < y * (1 - y) := by
    have : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
    have hpos : 0 < (y - x) * (1 - x - y) := mul_pos (by linarith) (by linarith)
    linarith
  have hsqrt_lt : Real.sqrt (x * (1 - x)) < Real.sqrt (y * (1 - y)) :=
    Real.sqrt_lt_sqrt (mul_nonneg hx0 h1mx) hprod_lt
  rw [Real.sqrt_mul hx0, Real.sqrt_mul hy0] at hsqrt_lt
  set A := Real.sqrt x + Real.sqrt (1 - x)
  set Bv := Real.sqrt y + Real.sqrt (1 - y)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bv := by positivity
  have hA2 : A ^ 2 = 1 + 2 * (Real.sqrt x * Real.sqrt (1 - x)) := by
    dsimp [A]; rw [add_sq, Real.sq_sqrt hx0, Real.sq_sqrt h1mx]; ring
  have hB2 : Bv ^ 2 = 1 + 2 * (Real.sqrt y * Real.sqrt (1 - y)) := by
    dsimp [Bv]; rw [add_sq, Real.sq_sqrt hy0, Real.sq_sqrt h1my]; ring
  have hAB2 : A ^ 2 < Bv ^ 2 := by linarith
  have hAB : A < Bv := by nlinarith
  linarith

private theorem s_real_eq_sqrt_mul_den {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    sReal d = 2 * Real.sqrt d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) := by
  unfold sReal bKern
  have h1md : 0 ≤ 1 - d := by linarith
  have hden : 1 + Real.sqrt (1 - d) ≠ 0 := by positivity
  have hsq1 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
  have hsq2 : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md
  field_simp [hden]
  linear_combination hsq1 + hsq2

theorem KOde_real_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    KOdeReal d = 4 * d * (1 - d) / (sReal d) ^ 2 := by
  unfold KOdeReal
  rw [ite_eq_right hd0.ne']
  have hs := s_real_eq_sqrt_mul_den hd0.le (by linarith)
  have hsq : (sReal d) ^ 2 = 4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by
    rw [hs]
    have : (2 * Real.sqrt d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d)))) ^ 2 =
        4 * Real.sqrt d ^ 2 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by ring
    rw [this, Real.sq_sqrt hd0.le]
  rw [hsq]
  have hd_ne : (4 : ℝ) * d ≠ 0 := by positivity
  have : 4 * d * (1 - d) / (4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2) =
      ((4 * d) * (1 - d)) / ((4 * d) * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2) := by ring
  rw [this, mul_div_mul_left _ _ hd_ne]

theorem dOverS2_real_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    dOverS2Real d = d / (sReal d) ^ 2 := by
  unfold dOverS2Real
  have hs := s_real_eq_sqrt_mul_den hd0.le (by linarith)
  have hsq : (sReal d) ^ 2 = 4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by
    rw [hs]
    have : (2 * Real.sqrt d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d)))) ^ 2 =
        4 * Real.sqrt d ^ 2 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by ring
    rw [this, Real.sq_sqrt hd0.le]
  rw [hsq]
  have hd_ne : d ≠ 0 := hd0.ne'
  have : d / (4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2) =
      (d * 1) / (d * (4 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2)) := by ring
  rw [this, mul_div_mul_left _ _ hd_ne]

private theorem b_kern_sq_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bKern (t ^ 2) = t * (2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2))) := by
  unfold bKern
  rw [Real.sqrt_sq ht0]
  have h1mt2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  set sq := Real.sqrt (1 - t ^ 2)
  have hden : 1 + sq ≠ 0 := by positivity
  have hsq2 : sq ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt2
  field_simp [hden]
  linear_combination hsq2

private theorem G_kern_corner_zero_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    GKern (t ^ 2) = 4 * cLReal * t ^ 2 - t ^ 3 * psiKern t := by
  have hb := b_kern_sq_eq ht0 ht1
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 ≤ 1 := by nlinarith
  have hdenG : 1 + bKern (t ^ 2) * lamPoly (bKern (t ^ 2)) ≠ 0 := by
    linarith [den_G_ge_one ht2_0 ht2_1]
  unfold GKern psiKern
  dsimp only
  set sq := Real.sqrt (1 - t ^ 2)
  generalize hbeta_def : 2 - 2 * t / (1 + sq) = beta
  have hb' : bKern (t ^ 2) = t * beta := by rw [← hbeta_def]; exact hb
  have hlam : lamPoly (t * beta) = cLReal + t * beta * (cUReal + cVReal * (t * beta)) := by
    unfold lamPoly; ring
  rw [hb'] at hdenG ⊢
  rw [hlam] at hdenG ⊢
  set d := 1 + t * beta * (cLReal + t * beta * (cUReal + cVReal * (t * beta)))
  have hd_ne : d ≠ 0 := hdenG
  have hbeta_eq : 2 * t / (1 + sq) = 2 - beta := by rw [← hbeta_def]; ring
  have ht1_eq : t * (2 * cLReal * (2 + beta) / (1 + sq)) =
      cLReal * (2 + beta) * (2 - beta) := by
    calc t * (2 * cLReal * (2 + beta) / (1 + sq))
        = cLReal * (2 + beta) * (2 * t / (1 + sq)) := by ring
      _ = cLReal * (2 + beta) * (2 - beta) := by rw [hbeta_eq]
  apply mul_right_cancel₀ hd_ne
  have hlhs : t * beta * (1 + (2 * t ^ 2 - 1) / d) * d =
      t * beta * (d + (2 * t ^ 2 - 1)) := by
    rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd_ne]
  set num := 2 * cLReal * (2 + beta) / (1 + sq) -
      beta ^ 3 * (cUReal + cVReal * (t * beta)) +
      2 * beta * (2 * cLReal * (cLReal + t * beta * (cUReal + cVReal * (t * beta))) - 1)
  have hrhs : (4 * cLReal * t ^ 2 - t ^ 3 * (num / d)) * d =
      4 * cLReal * t ^ 2 * d - t ^ 3 * num := by
    rw [sub_mul, mul_div_assoc', div_mul_cancel₀ _ hd_ne]
  rw [hlhs, hrhs]
  dsimp [d, num]
  linear_combination t ^ 2 * ht1_eq

/-- Corner expansion `4 L t² - G(t²) = t³ ψ(t)` for `t ∈ [0, 3/4]`. -/
theorem G_kern_corner_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    GKern (t ^ 2) = 4 * cLReal * t ^ 2 - t ^ 3 * psiKern t :=
  G_kern_corner_zero_lt_one ht0 (by linarith)

/-- Corner expansion `G(1 - t²) = t G_tilde(t)` for `t ∈ [0, 3/4]`. -/
theorem G_kern_corner_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    GKern (1 - t ^ 2) = t * gtildeKern t := by
  have hsym := G_kern_add_symm (t ^ 2)
  have hcz := G_kern_corner_zero ht0 ht1
  have hb := b_kern_sq_eq ht0 (by linarith)
  have h1 : GKern (1 - t ^ 2) = 2 * bKern (t ^ 2) - GKern (t ^ 2) := by linarith
  rw [h1, hb, hcz]
  unfold gtildeKern
  set sq := Real.sqrt (1 - t ^ 2)
  have hden : 1 + sq ≠ 0 := by positivity
  field_simp [hden]
  ring

/-! ### Private Jet Composition Helpers for `G_kern` and `psi_kern` -/

private theorem ej2_var {p : B} {x : ℝ} (hx : Bmem p x) :
    ExistsJet2At (fun y => y) x (Jet2.var p) :=
  ⟨_, _, HasJet2At.var hx⟩

private theorem ej2_add {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y + g y) x (Jet2.add ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.add hb⟩

private theorem ej2_neg {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => -f y) x (Jet2.neg ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.neg⟩

private theorem ej2_sub {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y - g y) x (Jet2.sub ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.sub hb⟩

private theorem ej2_scale {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv * f y) x (Jet2.scale s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.scale hs⟩

private theorem ej2_addConst {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv + f y) x (Jet2.addConst s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.addConst hs⟩

private theorem ej2_mul {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y * g y) x (Jet2.mul ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.mul hb⟩

private theorem ej2_div {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) (hg : g x ≠ 0) :
    ExistsJet2At (fun y => f y / g y) x (Jet2.div ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.div hb hg⟩

private theorem ej2_sqrt {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hf : 0 < f x) :
    ExistsJet2At (fun y => Real.sqrt (f y)) x (Jet2.sqrt ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.sqrt hf⟩

private theorem ej2_congr {f g : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hfg : ∀ y, f y = g y) :
    ExistsJet2At g x ja := by
  rwa [← funext hfg]

private theorem G_kern_existsJet2At {pB : B} {p : ℝ}
    (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    ExistsJet2At GKern p (GTaylor2 pB) := by
  unfold GTaylor2
  have hcL : Bmem cL cLReal := by simpa [cLReal, cL] using Bmem_ofRat 672 1000
  have hcU : Bmem cU cUReal := by simpa [cUReal, cU, neg_div] using Bmem_ofRat (-174) 1000
  have hcV : Bmem cV cVReal := by simpa [cVReal, cV] using Bmem_ofRat 197 1000
  have hpj : ExistsJet2At (fun y => y) p (Jet2.var pB) := ej2_var hp
  have hom : ExistsJet2At (fun y => 1 - y) p ⟨B.sub B.one pB, B.neg B.one, B.zero⟩ :=
    ⟨fun _ => -1, fun _ => 0,
      Filter.Eventually.of_forall fun y => (hasDerivAt_id y).const_sub (1 : ℝ),
      hasDerivAt_const p (-1 : ℝ),
      Bmem_sub Bmem_one hp, Bmem_neg Bmem_one, by rw [zero_div]; exact Bmem_zero⟩
  have hsp := ej2_sqrt hpj hp0
  have hsom := ej2_sqrt hom (by linarith)
  have hh0 := ej2_scale Bmem_two (ej2_addConst (Bmem_neg Bmem_one) (ej2_add hsp hsom))
  have hh : ExistsJet2At bKern p
      (Jet2.scale B.two (Jet2.addConst (B.neg B.one)
        (Jet2.add (Jet2.sqrt (Jet2.var pB))
          (Jet2.sqrt ⟨B.sub B.one pB, B.neg B.one, B.zero⟩)))) :=
    ej2_congr hh0 fun y => by unfold bKern; ring
  have hh2 := ej2_mul hh hh
  have hlam0 := ej2_addConst hcL (ej2_add (ej2_scale hcU hh) (ej2_scale hcV hh2))
  have hlam : ExistsJet2At (fun y => lamPoly (bKern y)) p _ :=
    ej2_congr hlam0 fun y => by unfold lamPoly; ring
  have hhlam := ej2_mul hh hlam
  have hden := ej2_addConst Bmem_one hhlam
  have hden_ne : 1 + bKern p * lamPoly (bKern p) ≠ 0 := by
    linarith [den_G_ge_one hp0.le hp1.le]
  have hnum : ExistsJet2At (fun y => 2 * y - 1) p
      ⟨B.sub (B.mul B.two pB) B.one, B.two, B.zero⟩ :=
    ⟨fun _ => 2, fun _ => 0,
      Filter.Eventually.of_forall fun y =>
        (((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 1).congr_deriv (by ring),
      hasDerivAt_const p (2 : ℝ),
      Bmem_sub (Bmem_mul Bmem_two hp) Bmem_one, Bmem_two,
      by rw [zero_div]; exact Bmem_zero⟩
  have hfrac := ej2_div hnum hden hden_ne
  have hfac := ej2_addConst Bmem_one hfrac
  exact ej2_congr (ej2_mul hh hfac) fun y => by unfold GKern; rfl

private def psiJetRaw (t : B) : Jet2 :=
  let tj : Jet2 := Jet2.var t
  let om : Jet2 := ⟨B.sub B.one (B.sq t), B.neg (B.mul B.two t), B.neg B.one⟩
  let sq := Jet2.sqrt om
  let den1 := Jet2.addConst B.one sq
  let frac1 := Jet2.div ⟨B.mul B.two t, B.two, B.zero⟩ den1
  let beta := Jet2.addConst B.two (Jet2.neg frac1)
  let h := Jet2.mul tj beta
  let h2 := Jet2.mul h h
  let lam := Jet2.addConst cL (Jet2.add (Jet2.scale cU h) (Jet2.scale cV h2))
  let t1 := Jet2.div (Jet2.scale twoL (Jet2.addConst B.two beta)) den1
  let b2 := Jet2.mul beta beta
  let b3 := Jet2.mul b2 beta
  let t2 := Jet2.mul b3 (Jet2.addConst cU (Jet2.scale cV h))
  let t3 := Jet2.mul (Jet2.scale B.two beta) (Jet2.addConst (B.neg B.one) (Jet2.scale twoL lam))
  let num := Jet2.add (Jet2.sub t1 t2) t3
  let hl := Jet2.mul h lam
  Jet2.div num (Jet2.addConst B.one hl)

private theorem psi_kern_existsJet2At {tB : B} {t : ℝ}
    (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ExistsJet2At psiKern t (psiJetRaw tB) := by
  unfold psiJetRaw
  have hcL : Bmem cL cLReal := by simpa [cLReal, cL] using Bmem_ofRat 672 1000
  have hcU : Bmem cU cUReal := by simpa [cUReal, cU, neg_div] using Bmem_ofRat (-174) 1000
  have hcV : Bmem cV cVReal := by simpa [cVReal, cV] using Bmem_ofRat 197 1000
  have htwoL : Bmem twoL (2 * cLReal) := Bmem_mul Bmem_two hcL
  have htj := ej2_var ht
  have hom : ExistsJet2At (fun y => 1 - y ^ 2) t
      ⟨B.sub B.one (B.sq tB), B.neg (B.mul B.two tB), B.neg B.one⟩ :=
    ⟨fun y => -(2 * y), fun _ => -2,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_pow 2 y).const_sub (1 : ℝ)).congr_deriv (by ring),
      (((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg).congr_deriv (by ring),
      Bmem_sub Bmem_one (Bmem_sq ht),
      Bmem_neg (Bmem_mul Bmem_two ht),
      by norm_num; exact Bmem_neg Bmem_one⟩
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq := ej2_sqrt hom h1mt2_pos
  have hden1 := ej2_addConst Bmem_one hsq
  have hden1_ne : 1 + Real.sqrt (1 - t ^ 2) ≠ 0 := by positivity
  have h2t : ExistsJet2At (fun y => 2 * y) t ⟨B.mul B.two tB, B.two, B.zero⟩ :=
    ⟨fun _ => 2, fun _ => 0,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring),
      hasDerivAt_const t (2 : ℝ),
      Bmem_mul Bmem_two ht, Bmem_two, by rw [zero_div]; exact Bmem_zero⟩
  have hfrac1 := ej2_div h2t hden1 hden1_ne
  have hbeta := ej2_addConst Bmem_two (ej2_neg hfrac1)
  have hh := ej2_mul htj hbeta
  have hh2 := ej2_mul hh hh
  have hlam := ej2_addConst hcL (ej2_add (ej2_scale hcU hh) (ej2_scale hcV hh2))
  have ht1 := ej2_div (ej2_scale htwoL (ej2_addConst Bmem_two hbeta)) hden1 hden1_ne
  have hb3 := ej2_mul (ej2_mul hbeta hbeta) hbeta
  have ht2 := ej2_mul hb3 (ej2_addConst hcU (ej2_scale hcV hh))
  have ht3 := ej2_mul (ej2_scale Bmem_two hbeta)
    (ej2_addConst (Bmem_neg Bmem_one) (ej2_scale htwoL hlam))
  have hnum := ej2_add (ej2_sub ht1 ht2) ht3
  have hhl := ej2_mul hh hlam
  have hden2_ne :
      1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
        (cLReal + (cUReal * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
          cVReal * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
            (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) ≠ 0 := by
    set hval := t * (2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)))
    have hbeta_nonneg : 0 ≤ 2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)) := by
      have hden_gt : 1 < 1 + Real.sqrt (1 - t ^ 2) := by
        linarith [Real.sqrt_pos.mpr h1mt2_pos]
      have hle : 2 * t ≤ 2 * (1 + Real.sqrt (1 - t ^ 2)) := by linarith
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      exact hle
    have hh_nonneg : 0 ≤ hval := mul_nonneg ht0 hbeta_nonneg
    have hrewrite :
        1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
          (cLReal + (cUReal * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
            cVReal * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
              (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) =
        1 + hval * lamPoly hval := by
      unfold lamPoly; dsimp [hval]; ring
    rw [hrewrite]
    have hl := lam_poly_pos hval
    nlinarith
  exact ej2_congr (ej2_div hnum (ej2_addConst Bmem_one hhl) hden2_ne) fun y => by
    unfold psiKern
    dsimp only
    congr 1 <;> ring

/-- The first two derivatives of the reflected-corner kernel on [0, 1). -/
theorem psi_kern_derivs {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt psiKern (deriv psiKern t) t ∧
    HasDerivAt (deriv psiKern) (deriv (deriv psiKern) t) t := by
  -- An invalid ball imposes no enclosure, so the jet lemma gives the derivatives at any `t`.
  have ht : Bmem ⟨0, 0, false⟩ t := fun h => Bool.noConfusion h
  have hj := (psi_kern_existsJet2At ht ht0 ht1).to_deriv
  exact ⟨hj.deriv1.self_of_nhds, hj.deriv2⟩

/-- Exact corner derivative identities on `t ∈ (0, 3/4]`. -/
theorem G_deriv_corner_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 3 / 4) :
    deriv GKern (t ^ 2) = 4 * cLReal - t * phi1Kern t ∧
    -deriv (deriv GKern) (t ^ 2) = w0Kern t / t ∧
    -deriv (deriv GKern) (1 - t ^ 2) =
      (1 - t ^ 2 * w0Kern t) / t ^ 3 + (1 - t ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hdum : ∀ x : ℝ, Bmem ⟨0, 0, false⟩ x := fun _ h => Bool.noConfusion h
  have hG_jet : ∀ {p : ℝ}, 0 < p → p < 1 →
      HasJet2At GKern (deriv GKern) (deriv (deriv GKern)) p (GTaylor2 ⟨0, 0, false⟩) :=
    fun hp0 hp1 => (G_kern_existsJet2At (hdum _) hp0 hp1).to_deriv
  have hPsi_jet : ∀ {y : ℝ}, 0 ≤ y → y < 1 →
      HasJet2At psiKern (deriv psiKern) (deriv (deriv psiKern)) y (psiJetRaw ⟨0, 0, false⟩) :=
    fun hy0 hy1 => (psi_kern_existsJet2At (hdum _) hy0 hy1).to_deriv
  have hd1_all : ∀ y : ℝ, 0 < y → y < 1 →
      deriv GKern (y ^ 2) = 4 * cLReal - y * phi1Kern y := by
    intro y hy0 hy1
    have hy2_0 : 0 < y ^ 2 := sq_pos_of_pos hy0
    have hy2_1 : y ^ 2 < 1 := by nlinarith
    have hg := (hG_jet hy2_0 hy2_1).deriv1.self_of_nhds
    have hp2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y :=
      (hasDerivAt_pow 2 y).congr_deriv (by ring)
    have hcomp1 := hg.comp_of_eq y hp2 rfl
    have heq : (GKern ∘ fun z : ℝ => z ^ 2) =ᶠ[nhds y]
        (fun z : ℝ => 4 * cLReal * z ^ 2 - z ^ 3 * psiKern z) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hy0, hy1⟩] with z hz
      exact G_kern_corner_zero_lt_one hz.1.le hz.2.le
    have hpPsi := (hPsi_jet hy0.le hy1).deriv1.self_of_nhds
    have hp3 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y :=
      (hasDerivAt_pow 3 y).congr_deriv (by ring)
    have hrhs := (hp2.const_mul (4 * cLReal)).fun_sub (hp3.fun_mul hpPsi)
    have huniq := hcomp1.unique (hrhs.congr_of_eventuallyEq heq)
    have hy_ne : y ≠ 0 := hy0.ne'
    unfold phi1Kern
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hy_ne)
    calc deriv GKern (y ^ 2) * (2 * y)
        = 4 * cLReal * (2 * y) - (3 * y ^ 2 * psiKern y + y ^ 3 * deriv psiKern y) := by
          linarith [huniq]
      _ = (4 * cLReal - y * ((3 * psiKern y + y * deriv psiKern y) / 2)) * (2 * y) := by ring
  have ht_lt1 : t < 1 := by linarith
  have hpart1 : deriv GKern (t ^ 2) = 4 * cLReal - t * phi1Kern t :=
    hd1_all t ht0 ht_lt1
  have hpart2 : -deriv (deriv GKern) (t ^ 2) = w0Kern t / t := by
    have ht2_0 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht2_1 : t ^ 2 < 1 := by nlinarith
    have hg2 := (hG_jet ht2_0 ht2_1).deriv2
    have hp2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    have hcomp2 := hg2.comp_of_eq t hp2 rfl
    have heq2 : (deriv GKern ∘ fun z : ℝ => z ^ 2) =ᶠ[nhds t]
        (fun z : ℝ => 4 * cLReal - (3 * z * psiKern z + z ^ 2 * deriv psiKern z) / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht_lt1⟩] with z hz
      dsimp only [Function.comp_apply]
      rw [hd1_all z hz.1 hz.2]
      unfold phi1Kern; ring
    have hpPsi1 := (hPsi_jet ht0.le ht_lt1).deriv1.self_of_nhds
    have hpPsi2 := (hPsi_jet ht0.le ht_lt1).deriv2
    have hlin : HasDerivAt (fun z : ℝ => 3 * z) 3 t :=
      ((hasDerivAt_id t).const_mul (3 : ℝ)).congr_deriv (by ring)
    have htermA := hlin.fun_mul hpPsi1
    have htermB := hp2.fun_mul hpPsi2
    have hrhs2 := (hasDerivAt_const t (4 * cLReal)).fun_sub ((htermA.fun_add htermB).div_const 2)
    have huniq2 := hcomp2.unique (hrhs2.congr_of_eventuallyEq heq2)
    have ht_ne : t ≠ 0 := ht0.ne'
    rw [eq_div_iff ht_ne]
    unfold w0Kern
    linarith
  have hpart3 : -deriv (deriv GKern) (1 - t ^ 2) =
      (1 - t ^ 2 * w0Kern t) / t ^ 3 + (1 - t ^ 2) ^ (-(3 : ℝ) / 2) := by
    have ht2_0 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht2_1 : t ^ 2 < 1 := by nlinarith
    have hd_symm1 : ∀ p : ℝ, 0 < p → p < 1 →
        -deriv GKern (1 - p) =
          2 * p ^ (-(1 : ℝ) / 2) - 2 * (1 - p) ^ (-(1 : ℝ) / 2) - deriv GKern p := by
      intro p hp0 hp1
      have h1mp0 : 0 < 1 - p := by linarith
      have h1mp1 : 1 - p < 1 := by linarith
      have hg := (hG_jet h1mp0 h1mp1).deriv1.self_of_nhds
      have hm : HasDerivAt (fun q : ℝ => 1 - q) (-1) p :=
        (hasDerivAt_id p).const_sub (1 : ℝ)
      have hlhs1 := hg.comp_of_eq p hm rfl
      have heq_b : (GKern ∘ fun q : ℝ => 1 - q) =ᶠ[nhds p]
          (fun q : ℝ => 4 * q ^ ((1 : ℝ) / 2) + 4 * ((fun x : ℝ => x ^ ((1 : ℝ) / 2)) ∘ fun r => 1
            - r) q - 4 - GKern q) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩] with q hq
        dsimp only [Function.comp_apply]
        have hsym := G_kern_add_symm q
        have h1 : GKern (1 - q) = 2 * bKern q - GKern q := by linarith
        rw [h1]
        unfold bKern
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        ring
      have hr1 : HasDerivAt (fun q : ℝ => q ^ ((1 : ℝ) / 2))
          (((1 : ℝ) / 2) * p ^ ((1 : ℝ) / 2 - 1)) p :=
        Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
      have hr2 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl h1mp0.ne')).comp_of_eq p
        hm rfl
      have hg_p := (hG_jet hp0 hp1).deriv1.self_of_nhds
      have hrhs1 := (((hr1.const_mul 4).fun_add (hr2.const_mul 4)).sub_const 4).fun_sub hg_p
      have huniq1 := hlhs1.unique (hrhs1.congr_of_eventuallyEq heq_b)
      have hexp : ((1 : ℝ) / 2 - 1) = -(1 : ℝ) / 2 := by norm_num
      rw [hexp] at huniq1
      linarith
    have p0 := ht2_0
    have p1 := ht2_1
    have h1mp0 : 0 < 1 - t ^ 2 := by linarith
    have h1mp1 : 1 - t ^ 2 < 1 := by linarith
    have hg2 := (hG_jet h1mp0 h1mp1).deriv2
    have hm : HasDerivAt (fun q : ℝ => 1 - q) (-1) (t ^ 2) :=
      (hasDerivAt_id (t ^ 2)).const_sub (1 : ℝ)
    have hlhs2 := (hg2.comp_of_eq (t ^ 2) hm rfl).fun_neg
    have heq_d1 : (fun q : ℝ => -(deriv GKern ∘ fun r => 1 - r) q) =ᶠ[nhds (t ^ 2)]
        (fun q : ℝ => 2 * q ^ (-(1 : ℝ) / 2) - 2 * ((fun x : ℝ => x ^ (-(1 : ℝ) / 2)) ∘ fun r => 1
          - r) q - deriv GKern q) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨p0, p1⟩] with q hq
      dsimp only [Function.comp_apply]
      exact hd_symm1 q hq.1 hq.2
    have hr1' : HasDerivAt (fun q : ℝ => q ^ (-(1 : ℝ) / 2))
        ((-(1 : ℝ) / 2) * (t ^ 2) ^ (-(1 : ℝ) / 2 - 1)) (t ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl p0.ne')
    have hr2' := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl h1mp0.ne')).comp_of_eq (t
      ^ 2) hm rfl
    have hg2_p := (hG_jet p0 p1).deriv2
    have hrhs2 := ((hr1'.const_mul 2).fun_sub (hr2'.const_mul 2)).fun_sub hg2_p
    have huniq2 := hlhs2.unique (hrhs2.congr_of_eventuallyEq heq_d1)
    have hexp2 : (-(1 : ℝ) / 2 - 1) = -(3 : ℝ) / 2 := by norm_num
    rw [hexp2] at huniq2
    have ht2_rpow : (t ^ 2) ^ (-(3 : ℝ) / 2) = 1 / t ^ 3 := by
      have hsq_eq : (t ^ 2 : ℝ) = t ^ (2 : ℝ) := (Real.rpow_two t).symm
      rw [hsq_eq, ← Real.rpow_mul ht0.le]
      have hm3 : (2 : ℝ) * (-(3 : ℝ) / 2) = -(3 : ℝ) := by norm_num
      rw [hm3, Real.rpow_neg ht0.le]
      have hp3 : t ^ (3 : ℝ) = t ^ (3 : ℕ) := Real.rpow_natCast t 3
      rw [hp3, one_div]
    rw [ht2_rpow] at huniq2
    have hsub : 1 / t ^ 3 - w0Kern t / t = (1 - t ^ 2 * w0Kern t) / t ^ 3 := by
      have ht_ne : t ≠ 0 := ht0.ne'
      field_simp [ht_ne]
    linarith [hpart2, huniq2, hsub]
  exact ⟨hpart1, hpart2, hpart3⟩

/-- The square-root second-difference identity following Equation (101) in
[Appendix F.1](https://arxiv.org/html/2612.11578v1#A6.E101). -/
theorem sqrt_second_diff_eq {d a b : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hb0 : 0 < b) (had : 0 < a + d) :
    Real.sqrt (a + d * (b - a)) + Real.sqrt (b - d * (b - a)) - Real.sqrt a - Real.sqrt b =
      2 * d * (1 - d) * (b - a) ^ 2 * KdReal d a b := by
  unfold KdReal
  dsimp only
  set u := a + d * (b - a)
  set v := b - d * (b - a)
  set m := a * b + d * (1 - d) * (b - a) ^ 2
  have h1md : 0 ≤ 1 - d := by linarith
  have hba : 0 ≤ b - a := by linarith
  have hu0 : 0 ≤ u := by dsimp [u]; nlinarith
  have hv0 : 0 ≤ v := by dsimp [v]; nlinarith
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb0.le
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have huv_eq : u * v = m := by dsimp [u, v, m]; ring
  have hsqrt_uv : Real.sqrt u * Real.sqrt v = Real.sqrt m := by
    rw [← Real.sqrt_mul hu0, huv_eq]
  have hsum_sq : (Real.sqrt u + Real.sqrt v) ^ 2 = a + b + 2 * Real.sqrt m := by
    rw [add_sq, Real.sq_sqrt hu0, Real.sq_sqrt hv0, mul_assoc 2, hsqrt_uv]
    dsimp [u, v]; ring
  have hsqrt_sum : Real.sqrt (a + b + 2 * Real.sqrt m) = Real.sqrt u + Real.sqrt v := by
    rw [← hsum_sq, Real.sqrt_sq (by positivity)]
  have hab_sq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt (a * b) := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb0.le, mul_assoc 2, ← Real.sqrt_mul ha]
    ring
  have hm_sub : (Real.sqrt m - Real.sqrt (a * b)) * (Real.sqrt m + Real.sqrt (a * b)) =
      d * (1 - d) * (b - a) ^ 2 := by
    have : (Real.sqrt m - Real.sqrt (a * b)) * (Real.sqrt m + Real.sqrt (a * b)) =
        Real.sqrt m ^ 2 - Real.sqrt (a * b) ^ 2 := by ring
    rw [this, Real.sq_sqrt hm0, Real.sq_sqrt hab0]
    dsimp [m]; ring
  have hd1_pos : 0 < Real.sqrt m + Real.sqrt (a * b) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hd_pos : 0 < d := by linarith
      have h1md_pos : 0 < 1 - d := by linarith
      have hm_pos : 0 < m := by
        dsimp [m]; rw [sub_zero, zero_mul, zero_add]
        positivity
      exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
        (Real.sqrt_pos.mpr (mul_pos ha_pos hb0))
  have hd2_pos : 0 < Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b := by
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
    positivity
  have hprod_eq :
      (Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
        ((Real.sqrt m + Real.sqrt (a * b)) *
          (Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b)) =
        2 * d * (1 - d) * (b - a) ^ 2 := by
    rw [hsqrt_sum]
    have hdiff1 : (Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
        (Real.sqrt u + Real.sqrt v + Real.sqrt a + Real.sqrt b) =
        (Real.sqrt u + Real.sqrt v) ^ 2 - (Real.sqrt a + Real.sqrt b) ^ 2 := by ring
    have hdiff2 : (Real.sqrt u + Real.sqrt v) ^ 2 - (Real.sqrt a + Real.sqrt b) ^ 2 =
        2 * (Real.sqrt m - Real.sqrt (a * b)) := by
      rw [hsum_sq, hab_sq]; ring
    calc (Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
          ((Real.sqrt m + Real.sqrt (a * b)) *
            (Real.sqrt u + Real.sqrt v + Real.sqrt a + Real.sqrt b))
        = ((Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
            (Real.sqrt u + Real.sqrt v + Real.sqrt a + Real.sqrt b)) *
            (Real.sqrt m + Real.sqrt (a * b)) := by ring
      _ = 2 * ((Real.sqrt m - Real.sqrt (a * b)) * (Real.sqrt m + Real.sqrt (a * b))) := by
            rw [hdiff1, hdiff2]; ring
      _ = 2 * d * (1 - d) * (b - a) ^ 2 := by rw [hm_sub]; ring
  have hden_ne : (Real.sqrt m + Real.sqrt (a * b)) *
      (Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b) ≠ 0 :=
    (mul_pos hd1_pos hd2_pos).ne'
  have _ := hb1
  rw [mul_one_div, eq_div_iff hden_ne]
  exact hprod_eq

/-! ## Soundness of `YuHalf.Cert.KernelEval` Pure-Core Evaluators -/

theorem Bmem_cL : Bmem cL cLReal := by simpa [cLReal, cL] using Bmem_ofRat 672 1000
theorem Bmem_cU : Bmem cU cUReal := by simpa [cUReal, cU, neg_div] using Bmem_ofRat (-174) 1000
theorem Bmem_cV : Bmem cV cVReal := by simpa [cVReal, cV] using Bmem_ofRat 197 1000

theorem Bmem_bArb {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Bmem (bArb pB) (bKern p) := by
  have _ := hp0; have _ := hp1
  unfold bArb bKern
  exact Bmem_mul Bmem_two
    (Bmem_sub (Bmem_add (Bmem_sqrtNonneg hp) (Bmem_sqrtNonneg (Bmem_sub Bmem_one hp))) Bmem_one)

theorem Bmem_GArb {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Bmem (GArb pB) (GKern p) := by
  unfold GArb GKern
  have hb := Bmem_bArb hp hp0 hp1
  have hpoly : Bmem (B.add cL (B.add (B.mul cU (bArb pB)) (B.mul cV (B.sq (bArb pB)))))
      (lamPoly (bKern p)) := by
    have h := Bmem_add Bmem_cL
      (Bmem_add (Bmem_mul Bmem_cU hb) (Bmem_mul Bmem_cV (Bmem_sq hb)))
    have heq : cLReal + (cUReal * bKern p + cVReal * bKern p ^ 2) =
        lamPoly (bKern p) := by unfold lamPoly; ring
    rwa [heq] at h
  exact Bmem_mul hb
    (Bmem_add Bmem_one
      (Bmem_div (Bmem_sub (Bmem_mul Bmem_two hp) Bmem_one)
        (Bmem_add Bmem_one (Bmem_mul hb hpoly))))

theorem Bmem_sArb {dB : B} {d : ℝ} (hd : Bmem dB d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (sArb dB) (sReal d) := by
  unfold sArb eta0Arb
  by_cases heq : B.exactEq dB B.zero = true
  · rw [ite_eq_left heq]
    have hd_zero : d = 0 := B.exactEq_sound heq hd Bmem_zero
    subst hd_zero
    have hs0 : sReal 0 = 2 * 0 := by unfold sReal bKern; simp
    rw [hs0]
    exact Bmem_mul Bmem_two Bmem_zero
  · rw [ite_eq_right heq]
    have h1md : 0 ≤ 1 - d := by linarith
    have hden_ne : 1 + Real.sqrt (1 - d) ≠ 0 := by positivity
    have hsq : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md
    have heta_eq : 2 * (Real.sqrt d - d / (1 + Real.sqrt (1 - d))) = sReal d := by
      unfold sReal bKern
      field_simp [hden_ne]
      linear_combination -hsq
    rw [← heta_eq]
    exact Bmem_mul Bmem_two
      (Bmem_sub (Bmem_sqrtNonneg hd)
        (Bmem_div hd (Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hd)))))

theorem Bmem_KOdeArb {dB : B} {d : ℝ} (hd : Bmem dB d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (KOdeArb dB) (KOdeReal d) := by
  have _ := hd0; have _ := hd1
  have hk_eq : KOdeReal d = (1 - d) / (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by
    unfold KOdeReal
    by_cases h0 : d = 0
    · subst h0; simp
    · rw [ite_eq_right h0]
  unfold KOdeArb
  by_cases heq : B.exactEq dB B.zero = true
  · rw [ite_eq_left heq]
    have hd_zero : d = 0 := B.exactEq_sound heq hd Bmem_zero
    subst hd_zero
    have : KOdeReal 0 = 1 := by unfold KOdeReal; simp
    rw [this]; exact Bmem_one
  · rw [ite_eq_right heq, hk_eq]
    exact Bmem_div (Bmem_sub Bmem_one hd)
      (Bmem_sq (Bmem_sub Bmem_one
        (Bmem_div (Bmem_sqrtNonneg hd)
          (Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hd))))))

theorem Bmem_dOverS2Arb {dB : B} {d : ℝ} (hd : Bmem dB d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (dOverS2Arb dB) (dOverS2Real d) := by
  have _ := hd0; have _ := hd1
  unfold dOverS2Arb dOverS2Real
  by_cases heq : B.exactEq dB B.zero = true
  · rw [ite_eq_left heq]
    have hd_zero : d = 0 := B.exactEq_sound heq hd Bmem_zero
    subst hd_zero
    simpa using Bmem_ofRat 1 4
  · rw [ite_eq_right heq]
    exact Bmem_div Bmem_one
      (Bmem_mul Bmem_four
        (Bmem_sq (Bmem_sub Bmem_one
          (Bmem_div (Bmem_sqrtNonneg hd)
            (Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hd)))))))

theorem Bmem_psiVal {tB : B} {t : ℝ} (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Bmem (psiVal tB) (psiKern t) := by
  have _ := ht0; have _ := ht1
  unfold psiVal psiKern
  have htwoL : Bmem twoL (2 * cLReal) := Bmem_mul Bmem_two Bmem_cL
  set sq := Real.sqrt (1 - t ^ 2)
  set beta := 2 - 2 * t / (1 + sq)
  set h := t * beta
  set lam := cLReal + h * (cUReal + cVReal * h)
  have hsq : Bmem (B.sqrt (B.sub B.one (B.sq tB))) sq :=
    Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq ht))
  have hden1 : Bmem (B.add B.one (B.sqrt (B.sub B.one (B.sq tB)))) (1 + sq) :=
    Bmem_add Bmem_one hsq
  have hbeta : Bmem (B.sub B.two (B.div (B.mul B.two tB)
      (B.add B.one (B.sqrt (B.sub B.one (B.sq tB)))))) beta :=
    Bmem_sub Bmem_two (Bmem_div (Bmem_mul Bmem_two ht) hden1)
  have hh : Bmem (B.mul tB (B.sub B.two (B.div (B.mul B.two tB)
      (B.add B.one (B.sqrt (B.sub B.one (B.sq tB))))))) h :=
    Bmem_mul ht hbeta
  have hlam : Bmem (B.add cL (B.mul (B.mul tB (B.sub B.two (B.div (B.mul B.two tB)
      (B.add B.one (B.sqrt (B.sub B.one (B.sq tB)))))))
      (B.add cU (B.mul cV (B.mul tB (B.sub B.two (B.div (B.mul B.two tB)
        (B.add B.one (B.sqrt (B.sub B.one (B.sq tB))))))))))) lam :=
    Bmem_add Bmem_cL (Bmem_mul hh (Bmem_add Bmem_cU (Bmem_mul Bmem_cV hh)))
  have ht1B := Bmem_div (Bmem_mul htwoL (Bmem_add Bmem_two hbeta)) hden1
  have hb3B := Bmem_mul hbeta (Bmem_sq hbeta)
  have hb3_eq : beta * beta ^ 2 = beta ^ 3 := by ring
  rw [hb3_eq] at hb3B
  have ht2B := Bmem_mul hb3B (Bmem_add Bmem_cU (Bmem_mul Bmem_cV hh))
  have ht3B := Bmem_mul (Bmem_mul Bmem_two hbeta) (Bmem_sub (Bmem_mul htwoL hlam) Bmem_one)
  have hres := Bmem_div (Bmem_add (Bmem_sub ht1B ht2B) ht3B)
    (Bmem_add Bmem_one (Bmem_mul hh hlam))
  have heq : (((2 * cLReal) * (2 + beta)) / (1 + sq) - beta ^ 3 * (cUReal + cVReal * h) +
      (2 * beta) * ((2 * cLReal) * lam - 1)) / (1 + h * lam) =
      (2 * cLReal * (2 + beta) / (1 + sq) - beta ^ 3 * (cUReal + cVReal * h) +
        2 * beta * (2 * cLReal * lam - 1)) / (1 + h * lam) := by ring
  rwa [heq] at hres

theorem Bmem_gtildeVal {tB : B} {t : ℝ} (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Bmem (gtildeVal tB) (gtildeKern t) := by
  unfold gtildeVal gtildeKern
  have hpsi := Bmem_psiVal ht ht0 ht1
  have hsq := Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq ht))
  have hinner := Bmem_sub
    (Bmem_add Bmem_cL (Bmem_div Bmem_one (Bmem_add Bmem_one hsq)))
    (Bmem_div (Bmem_mul ht hpsi) Bmem_four)
  have hres := Bmem_sub Bmem_four (Bmem_mul (Bmem_mul Bmem_four ht) hinner)
  have heq : 4 - (4 * t) * (cLReal + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psiKern t / 4) =
      4 - 4 * t * (cLReal + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psiKern t / 4) := by ring
  rwa [heq] at hres

theorem Bmem_KdRArb {rB dB : B} {r d : ℝ} (hr : Bmem rB r) (hd : Bmem dB d)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (KdRArb rB dB) (KdReal d (r ^ 2) 1) := by
  have _ := hr1; have _ := hd0; have _ := hd1
  unfold KdRArb KdReal
  dsimp only
  rw [mul_one, Real.sqrt_sq hr0, Real.sqrt_one]
  have hm := Bmem_add (Bmem_sq hr)
    (Bmem_mul (Bmem_mul hd (Bmem_sub Bmem_one hd)) (Bmem_sq (Bmem_sub Bmem_one (Bmem_sq hr))))
  have hsm := Bmem_sqrt hm
  have hd1 := Bmem_add hsm hr
  have hd2 := Bmem_add
    (Bmem_add (Bmem_sqrt (Bmem_add (Bmem_add (Bmem_sq hr) Bmem_one) (Bmem_mul Bmem_two hsm))) hr)
    Bmem_one
  exact Bmem_div Bmem_one (Bmem_mul hd1 hd2)

theorem Bmem_KdAbArb {aB bB dB : B} {a b d : ℝ}
    (ha : Bmem aB a) (hb : Bmem bB b) (hd : Bmem dB d)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (KdAbArb aB bB dB) (KdReal d a b) := by
  have _ := hab; have _ := hb1; have _ := hd0; have _ := hd1
  unfold KdAbArb KdReal
  dsimp only
  rw [Real.sqrt_mul ha0]
  have hm := Bmem_add (Bmem_mul ha hb)
    (Bmem_mul (Bmem_mul hd (Bmem_sub Bmem_one hd)) (Bmem_sq (Bmem_sub hb ha)))
  have hsm := Bmem_sqrtNonneg hm
  have hsa := Bmem_sqrtNonneg ha
  have hsb := Bmem_sqrtNonneg hb
  have hd1 := Bmem_add hsm (Bmem_mul hsa hsb)
  have hd2 := Bmem_add
    (Bmem_add (Bmem_sqrtNonneg (Bmem_add (Bmem_add ha hb) (Bmem_mul Bmem_two hsm))) hsa)
    hsb
  exact Bmem_div Bmem_one (Bmem_mul hd1 hd2)

theorem GTaylor2_sound {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    HasJet2At GKern (deriv GKern) (deriv (deriv GKern)) p (GTaylor2 pB) :=
  (G_kern_existsJet2At hp hp0 hp1).to_deriv

/-! ### Private Order-4 Jet Composition Helpers for `GTaylor4_sound` -/

private theorem ej4_var {p : B} {x : ℝ} (hx : Bmem p x) :
    ExistsJet4At (fun y => y) x (Jet4.var p) :=
  ⟨_, _, _, _, HasJet4At.var hx⟩

private theorem ej4_add {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : ExistsJet4At f x ja) (hb : ExistsJet4At g x jb) :
    ExistsJet4At (fun y => f y + g y) x (Jet4.add ja jb) := by
  rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
  exact ⟨_, _, _, _, ha.add hb⟩

private theorem ej4_scale {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : ExistsJet4At f x ja) :
    ExistsJet4At (fun y => sv * f y) x (Jet4.scale s ja) := by
  rcases ha with ⟨_, _, _, _, ha⟩; exact ⟨_, _, _, _, ha.scale hs⟩

private theorem ej4_addConst {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : ExistsJet4At f x ja) :
    ExistsJet4At (fun y => sv + f y) x (Jet4.addConst s ja) := by
  rcases ha with ⟨_, _, _, _, ha⟩; exact ⟨_, _, _, _, ha.addConst hs⟩

private theorem ej4_mul {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : ExistsJet4At f x ja) (hb : ExistsJet4At g x jb) :
    ExistsJet4At (fun y => f y * g y) x (Jet4.mul ja jb) := by
  rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
  exact ⟨_, _, _, _, ha.mul hb⟩

private theorem ej4_div {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : ExistsJet4At f x ja) (hb : ExistsJet4At g x jb) (hg : g x ≠ 0) :
    ExistsJet4At (fun y => f y / g y) x (Jet4.div ja jb) := by
  rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
  exact ⟨_, _, _, _, ha.div hb hg⟩

private theorem ej4_sqrt {f : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : ExistsJet4At f x ja) (hf : 0 < f x) :
    ExistsJet4At (fun y => Real.sqrt (f y)) x (Jet4.sqrt ja) := by
  rcases ha with ⟨_, _, _, _, ha⟩; exact ⟨_, _, _, _, ha.sqrt hf⟩

private theorem ej4_congr {f g : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : ExistsJet4At f x ja) (hfg : ∀ y, f y = g y) :
    ExistsJet4At g x ja := by
  rwa [← funext hfg]

theorem GTaylor4_sound {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    HasJet4At GKern (deriv GKern) (deriv^[2] GKern) (deriv^[3] GKern) (deriv^[4] GKern)
      p (GTaylor4 pB) := by
  apply ExistsJet4At.to_deriv
  unfold GTaylor4
  have hpj := ej4_var hp
  have hom_jet : HasJet4At (fun y => 1 - y) (fun _ => -1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      p ⟨B.sub B.one pB, B.neg B.one, B.zero, B.zero, B.zero⟩ :=
    ⟨Filter.Eventually.of_forall fun y => (hasDerivAt_id y).const_sub (1 : ℝ),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (-1 : ℝ),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (0 : ℝ),
      hasDerivAt_const p (0 : ℝ),
      Bmem_sub Bmem_one hp, Bmem_neg Bmem_one,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero⟩
  have hom : ExistsJet4At (fun y => 1 - y) p
      ⟨B.sub B.one pB, B.neg B.one, B.zero, B.zero, B.zero⟩ :=
    ⟨_, _, _, _, hom_jet⟩
  have hsp := ej4_sqrt hpj hp0
  have hsom := ej4_sqrt hom (by linarith)
  have hh : ExistsJet4At bKern p _ := ej4_congr
    (ej4_scale Bmem_two (ej4_addConst (Bmem_neg Bmem_one) (ej4_add hsp hsom)))
    fun y => by unfold bKern; ring
  have hh2 := ej4_mul hh hh
  have hlam : ExistsJet4At (fun y => lamPoly (bKern y)) p _ := ej4_congr
    (ej4_addConst Bmem_cL (ej4_add (ej4_scale Bmem_cU hh) (ej4_scale Bmem_cV hh2)))
    fun y => by unfold lamPoly; ring
  have hden := ej4_addConst Bmem_one (ej4_mul hh hlam)
  have hden_ne : 1 + bKern p * lamPoly (bKern p) ≠ 0 := by
    linarith [den_G_ge_one hp0.le hp1.le]
  have hnum_jet : HasJet4At (fun y => 2 * y - 1) (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      p ⟨B.sub (B.mul B.two pB) B.one, B.two, B.zero, B.zero, B.zero⟩ :=
    ⟨Filter.Eventually.of_forall fun y =>
        (((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 1).congr_deriv (by ring),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (2 : ℝ),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (0 : ℝ),
      hasDerivAt_const p (0 : ℝ),
      Bmem_sub (Bmem_mul Bmem_two hp) Bmem_one, Bmem_two,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero⟩
  have hnum : ExistsJet4At (fun y => 2 * y - 1) p
      ⟨B.sub (B.mul B.two pB) B.one, B.two, B.zero, B.zero, B.zero⟩ :=
    ⟨_, _, _, _, hnum_jet⟩
  have hfrac := ej4_div hnum hden hden_ne
  have hfac := ej4_addConst Bmem_one hfrac
  exact ej4_congr (ej4_mul hh hfac) fun y => by unfold GKern; rfl

theorem psiJet_sound {tB : B} {t : ℝ} (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    let (pj0, pj1, pj2) := psiJet tB
    Bmem pj0 (psiKern t) ∧ Bmem pj1 (deriv psiKern t) ∧
    Bmem pj2 (deriv (deriv psiKern) t) := by
  have hj := (psi_kern_existsJet2At ht ht0 (by linarith)).to_deriv
  have heq : psiJet tB =
      ((psiJetRaw tB).c0, (psiJetRaw tB).c1, B.mul B.two (psiJetRaw tB).c2) := rfl
  rw [heq]
  refine ⟨hj.mem0, hj.mem1, ?_⟩
  have h2 := Bmem_mul Bmem_two hj.mem2
  have hmul : 2 * (deriv (deriv psiKern) t / 2) = deriv (deriv psiKern) t := by ring
  rwa [hmul] at h2

theorem quadMinInterval_sound {q0B q1B q2B xLoB xHiB : B} {q0 q1 q2 xLo xHi x : ℝ}
    (hq0 : Bmem q0B q0) (hq1 : Bmem q1B q1) (hq2 : Bmem q2B q2)
    (hlo : Bmem xLoB xLo) (hhi : Bmem xHiB xHi)
    (hx : xLo ≤ x ∧ x ≤ xHi) :
    ∃ y : ℝ, Bmem (quadMinInterval q0B q1B q2B xLoB xHiB) y ∧
      y ≤ q0 + q1 * x + q2 * x ^ 2 := by
  unfold quadMinInterval
  set P := fun u : ℝ => q0 + u * (q1 + q2 * u)
  have hP_eq : ∀ u : ℝ, P u = q0 + q1 * u + q2 * u ^ 2 := fun u => by dsimp [P]; ring
  rw [← hP_eq x]
  have hvLo : Bmem (B.add q0B (B.mul xLoB (B.add q1B (B.mul q2B xLoB)))) (P xLo) :=
    Bmem_add hq0 (Bmem_mul hlo (Bmem_add hq1 (Bmem_mul hq2 hlo)))
  have hvHi : Bmem (B.add q0B (B.mul xHiB (B.add q1B (B.mul q2B xHiB)))) (P xHi) :=
    Bmem_add hq0 (Bmem_mul hhi (Bmem_add hq1 (Bmem_mul hq2 hhi)))
  set bestB := B.min (B.add q0B (B.mul xLoB (B.add q1B (B.mul q2B xLoB))))
                     (B.add q0B (B.mul xHiB (B.add q1B (B.mul q2B xHiB))))
  have hbest : Bmem bestB (min (P xLo) (P xHi)) := Bmem_min hvLo hvHi
  by_cases hpos : B.pos q2B = true
  · rw [ite_eq_left hpos]
    have hq2_pos : 0 < q2 := B.pos_sound hpos hq2
    set xvB := B.div (B.neg q1B) (B.mul B.two q2B)
    set xv := -q1 / (2 * q2)
    have hxv : Bmem xvB xv := Bmem_div (Bmem_neg hq1) (Bmem_mul Bmem_two hq2)
    have hvert : ∀ u : ℝ, P u = (q0 - q1 ^ 2 / (4 * q2)) + q2 * (u - xv) ^ 2 := by
      intro u; dsimp [P, xv]; have : q2 ≠ 0 := hq2_pos.ne'; field_simp; ring
    by_cases hbor : bor (B.lt xvB xLoB) (B.lt xHiB xvB) = true
    · rw [ite_eq_left hbor]
      refine ⟨min (P xLo) (P xHi), hbest, ?_⟩
      rcases bor_eq_true_iff.mp hbor with hlt1 | hlt2
      · have hxv_lt : xv < xLo := B.lt_sound hlt1 hxv hlo
        have hsq_le : (xLo - xv) ^ 2 ≤ (x - xv) ^ 2 := by nlinarith [hx.1]
        have hPle : P xLo ≤ P x := by rw [hvert xLo, hvert x]; nlinarith
        exact le_trans (min_le_left _ _) hPle
      · have hxv_gt : xHi < xv := B.lt_sound hlt2 hhi hxv
        have hsq_le : (xHi - xv) ^ 2 ≤ (x - xv) ^ 2 := by nlinarith [hx.2]
        have hPle : P xHi ≤ P x := by rw [hvert xHi, hvert x]; nlinarith
        exact le_trans (min_le_right _ _) hPle
    · rw [ite_eq_right hbor]
      have hvtxB : Bmem (B.sub q0B (B.div (B.sq q1B) (B.mul B.four q2B)))
          (q0 - q1 ^ 2 / (4 * q2)) :=
        Bmem_sub hq0 (Bmem_div (Bmem_sq hq1) (Bmem_mul Bmem_four hq2))
      refine ⟨min (min (P xLo) (P xHi)) (q0 - q1 ^ 2 / (4 * q2)), Bmem_min hbest hvtxB, ?_⟩
      have hle : q0 - q1 ^ 2 / (4 * q2) ≤ P x := by
        rw [hvert x]; nlinarith [sq_nonneg (x - xv)]
      exact le_trans (min_le_right _ _) hle
  · rw [ite_eq_right hpos]
    by_cases hnp : B.nonpos q2B = true
    · rw [ite_eq_left hnp]
      have hq2_np : q2 ≤ 0 := B.nonpos_sound hnp hq2
      refine ⟨min (P xLo) (P xHi), hbest, ?_⟩
      rcases hx.1.eq_or_lt with rfl | hlt_lo
      · exact min_le_left _ _
      · rcases hx.2.eq_or_lt with rfl | hlt_hi
        · exact min_le_right _ _
        · by_contra hlt
          rw [not_le] at hlt
          have h1 : P x < P xLo := lt_of_lt_of_le hlt (min_le_left _ _)
          have h2 : P x < P xHi := lt_of_lt_of_le hlt (min_le_right _ _)
          have hid : (P x - P xLo) * (xHi - x) + (P x - P xHi) * (x - xLo) =
              (-q2) * (x - xLo) * (xHi - x) * (xHi - xLo) := by
            dsimp [P]; ring
          have hrhs_nn : 0 ≤ (-q2) * (x - xLo) * (xHi - x) * (xHi - xLo) := by
            have : 0 ≤ -q2 := by linarith
            have : 0 ≤ x - xLo := by linarith
            have : 0 ≤ xHi - x := by linarith
            have : 0 ≤ xHi - xLo := by linarith
            positivity
          have hlhs_neg : (P x - P xLo) * (xHi - x) + (P x - P xHi) * (x - xLo) < 0 := by
            nlinarith
          linarith
    · rw [ite_eq_right hnp]
      have hxIv : Bmem (B.hull xLoB xHiB) x :=
        Bmem_hull hlo hhi
          ⟨le_trans (min_le_left _ _) hx.1, le_trans hx.2 (le_max_right _ _)⟩
      have hvIv : Bmem (B.add q0B (B.mul (B.hull xLoB xHiB)
          (B.add q1B (B.mul q2B (B.hull xLoB xHiB))))) (P x) :=
        Bmem_add hq0 (Bmem_mul hxIv (Bmem_add hq1 (Bmem_mul hq2 hxIv)))
      exact ⟨min (min (P xLo) (P xHi)) (P x), Bmem_min hbest hvIv, min_le_right _ _⟩

end YuHalf.Kernel
