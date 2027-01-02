/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.CTFourierSeries
public import LeanPool.SignalProcessingLib.Signals.Symmetry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Properties of Continuous-Time Fourier Series (Oppenheim § 3.5, Table 3.1)

This module proves the algebraic, symmetry, differentiation, and periodic
convolution properties of continuous-time Fourier series coefficients.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace SignalProcessingLib

/-- Linearity (additivity) of continuous-time Fourier coefficients. -/
theorem ctFourierCoeff_add {T : ℝ} {x y : CTSignal ℂ}
    (hx : IntervalIntegrable x volume 0 T) (hy : IntervalIntegrable y volume 0 T) (k : ℤ) :
    ctFourierCoeff T (fun t => x t + y t) k = ctFourierCoeff T x k + ctFourierCoeff T y k := by
  unfold ctFourierCoeff
  have hx' : IntervalIntegrable
      (fun t => x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) volume 0 T :=
    hx.mul_continuousOn (continuous_star_ctTone _).continuousOn
  have hy' : IntervalIntegrable
      (fun t => y t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) volume 0 T :=
    hy.mul_continuousOn (continuous_star_ctTone _).continuousOn
  have hadd :
      (fun t => (x t + y t) * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
        fun t => x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) +
          y t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) := by
    ext t; ring
  rw [hadd, intervalIntegral.integral_add hx' hy', mul_add]

/-- Linearity (scaling) of continuous-time Fourier coefficients. -/
theorem ctFourierCoeff_smul (T : ℝ) (c : ℂ) (x : CTSignal ℂ) (k : ℤ) :
    ctFourierCoeff T (fun t => c * x t) k = c * ctFourierCoeff T x k := by
  unfold ctFourierCoeff
  have hmul :
      (fun t => c * x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
        fun t => c * (x t * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by
    ext t; ring
  rw [hmul, intervalIntegral.integral_const_mul]
  ring_nf

/-- Subtraction property of continuous-time Fourier coefficients. -/
theorem ctFourierCoeff_sub {T : ℝ} {x y : CTSignal ℂ}
    (hx : IntervalIntegrable x volume 0 T) (hy : IntervalIntegrable y volume 0 T) (k : ℤ) :
    ctFourierCoeff T (fun t => x t - y t) k = ctFourierCoeff T x k - ctFourierCoeff T y k := by
  have hrew : (fun t => x t - y t) = fun t => x t + (-1 : ℂ) * y t := by
    ext t; simp [sub_eq_add_neg]
  rw [hrew, ctFourierCoeff_add hx (hy.const_mul (-1 : ℂ)) k, ctFourierCoeff_smul]
  ring_nf

/-- Time-shift property (Table 3.1): delaying `x` by `t₀` multiplies `a_k` by
`e^{-j k ω₀ t₀}`. -/
theorem ctFourierCoeff_shift {T : ℝ} (hT : T ≠ 0) {x : CTSignal ℂ}
    (hx : Function.Periodic x T) (t₀ : ℝ) (k : ℤ) :
    ctFourierCoeff T (shift t₀ x) k =
      ctTone (-((k : ℝ) * ctFundamentalFreq T)) t₀ * ctFourierCoeff T x k := by
  unfold ctFourierCoeff shift
  have hfact : ∀ t : ℝ,
      x (t - t₀) * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) =
        ctTone (-((k : ℝ) * ctFundamentalFreq T)) t₀ *
          (x (t - t₀) * star (ctTone ((k : ℝ) * ctFundamentalFreq T) (t - t₀))) := by
    intro t
    have hsplit : ctTone ((k : ℝ) * ctFundamentalFreq T) t =
        ctTone ((k : ℝ) * ctFundamentalFreq T) t₀ *
          ctTone ((k : ℝ) * ctFundamentalFreq T) (t - t₀) := by
      rw [← ctTone_add]
      congr 1
      ring_nf
    rw [hsplit, star_mul, conj_ctTone, conj_ctTone]
    ring_nf
  simp_rw [hfact]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
    (fun u => x u * star (ctTone ((k : ℝ) * ctFundamentalFreq T) u)) t₀]
  have hper : Function.Periodic
      (fun u => x u * star (ctTone ((k : ℝ) * ctFundamentalFreq T) u)) T := by
    intro u
    dsimp only
    rw [hx u, (ctTone_harmonic_periodic k hT) u]
  have hshift := hper.intervalIntegral_add_eq (0 - t₀) 0
  rw [show 0 - t₀ + T = T - t₀ by ring, zero_add] at hshift
  rw [hshift]
  ring_nf

/-- Frequency-shift (modulation) property (Table 3.1): multiplying `x(t)` by
`e^{j m ω₀ t}` shifts the Fourier coefficients to index `k - m`. -/
theorem ctFourierCoeff_modulate (T : ℝ) (x : CTSignal ℂ) (m k : ℤ) :
    ctFourierCoeff T (fun t => ctTone ((m : ℝ) * ctFundamentalFreq T) t * x t) k =
      ctFourierCoeff T x (k - m) := by
  unfold ctFourierCoeff
  congr 1
  congr 1
  ext t
  have hmul : ctTone ((m : ℝ) * ctFundamentalFreq T) t *
      star (ctTone ((k : ℝ) * ctFundamentalFreq T) t) =
      star (ctTone (((k - m : ℤ) : ℝ) * ctFundamentalFreq T) t) := by
    rw [conj_ctTone, conj_ctTone]
    simp only [ctTone, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  calc ctTone ((m : ℝ) * ctFundamentalFreq T) t * x t *
        star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)
      = x t * (ctTone ((m : ℝ) * ctFundamentalFreq T) t *
          star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) := by ring
    _ = x t * star (ctTone (((k - m : ℤ) : ℝ) * ctFundamentalFreq T) t) := by rw [hmul]

/-- Time-reversal property (Table 3.1):
`ctFourierCoeff T (reflect x) k = ctFourierCoeff T x (-k)`. -/
theorem ctFourierCoeff_reflect {T : ℝ} (hT : T ≠ 0) {x : CTSignal ℂ}
    (hx : Function.Periodic x T) (k : ℤ) :
    ctFourierCoeff T (reflect x) k = ctFourierCoeff T x (-k) := by
  unfold ctFourierCoeff reflect
  have heq :
      (fun t => x (-t) * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
        fun t =>
          x (-t) * star (ctTone (((-k : ℤ) : ℝ) * ctFundamentalFreq T) (-t)) := by
    ext t
    rw [conj_ctTone, conj_ctTone]
    simp only [ctTone]
    congr 1
    push_cast
    ring_nf
  rw [heq, intervalIntegral.integral_comp_neg
    (fun u => x u * star (ctTone (((-k : ℤ) : ℝ) * ctFundamentalFreq T) u))]
  have hper : Function.Periodic
      (fun u => x u * star (ctTone (((-k : ℤ) : ℝ) * ctFundamentalFreq T) u)) T := by
    intro u
    dsimp only
    rw [hx u, (ctTone_harmonic_periodic (-k) hT) u]
  have hshift := hper.intervalIntegral_add_eq (-T) 0
  rw [neg_add_cancel, zero_add] at hshift
  simp only [neg_zero]
  rw [hshift]

/-- Conjugation property (Table 3.1): conjugating `x` conjugates and reflects
its Fourier coefficients. -/
theorem ctFourierCoeff_conj (T : ℝ) (x : CTSignal ℂ) (k : ℤ) :
    ctFourierCoeff T (fun t => star (x t)) k = star (ctFourierCoeff T x (-k)) := by
  unfold ctFourierCoeff
  have heq :
      (fun t => star (x t) * star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)) =
        fun t => star (x t * star (ctTone (((-k : ℤ) : ℝ) * ctFundamentalFreq T) t)) := by
    ext t
    rw [star_mul, star_star, mul_comm]
    congr 1
    rw [conj_ctTone]
    congr 1
    simp
  rw [heq]
  simp only [Complex.star_def]
  rw [intervalIntegral.intervalIntegral_conj]
  simp

/-- Real-valued signals have conjugate-symmetric Fourier coefficients:
`star (a_{-k}) = a_k`. -/
theorem ctFourierCoeff_real_conj_symm (T : ℝ) {x : CTSignal ℂ}
    (hx : ∀ t, star (x t) = x t) (k : ℤ) :
    star (ctFourierCoeff T x (-k)) = ctFourierCoeff T x k := by
  rw [← ctFourierCoeff_conj T x k]
  simp [hx]

/-- Even `T`-periodic signals have even Fourier coefficients: `a_{-k} = a_k`. -/
theorem ctFourierCoeff_even {T : ℝ} (hT : T ≠ 0) {x : CTSignal ℂ}
    (hx : Function.Periodic x T) (heven : Function.Even x) (k : ℤ) :
    ctFourierCoeff T x (-k) = ctFourierCoeff T x k := by
  rw [← ctFourierCoeff_reflect hT hx k]
  congr 1
  exact funext fun t => heven t

/-- Odd `T`-periodic signals have odd Fourier coefficients: `a_{-k} = -a_k`. -/
theorem ctFourierCoeff_odd {T : ℝ} (hT : T ≠ 0) {x : CTSignal ℂ}
    (hx : Function.Periodic x T) (hodd : Function.Odd x) (k : ℤ) :
    ctFourierCoeff T x (-k) = -ctFourierCoeff T x k := by
  have href : reflect x = fun t => (-1 : ℂ) * x t := funext fun t => by simp [reflect, hodd t]
  rw [← ctFourierCoeff_reflect hT hx k, href, ctFourierCoeff_smul]
  ring_nf

/-- Real and even `T`-periodic signals have purely real Fourier coefficients. -/
theorem ctFourierCoeff_real_even_im {T : ℝ} (hT : T ≠ 0) {x : CTSignal ℂ}
    (hx : Function.Periodic x T) (hreal : ∀ t, star (x t) = x t)
    (heven : Function.Even x) (k : ℤ) :
    (ctFourierCoeff T x k).im = 0 := by
  have hsym := ctFourierCoeff_real_conj_symm T hreal k
  rw [ctFourierCoeff_even hT hx heven k, Complex.star_def, Complex.conj_eq_iff_im] at hsym
  exact hsym

/-- Real and odd `T`-periodic signals have purely imaginary Fourier coefficients. -/
theorem ctFourierCoeff_real_odd_re {T : ℝ} (hT : T ≠ 0) {x : CTSignal ℂ}
    (hx : Function.Periodic x T) (hreal : ∀ t, star (x t) = x t)
    (hodd : Function.Odd x) (k : ℤ) :
    (ctFourierCoeff T x k).re = 0 := by
  have hsym := ctFourierCoeff_real_conj_symm T hreal k
  rw [ctFourierCoeff_odd hT hx hodd k, Complex.star_def] at hsym
  have hre := congrArg Complex.re hsym
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith

/-- Differentiation property (Table 3.1): differentiating a `C¹` `T`-periodic
signal multiplies `a_k` by `j k ω₀`. -/
theorem ctFourierCoeff_deriv {T : ℝ} (hT : T ≠ 0) {x x' : CTSignal ℂ}
    (hx_per : Function.Periodic x T)
    (hx_deriv : ∀ t, HasDerivAt x (x' t) t)
    (hx'_int : IntervalIntegrable x' volume 0 T) (k : ℤ) :
    ctFourierCoeff T x' k =
      ((k : ℝ) * ctFundamentalFreq T : ℂ) * Complex.I * ctFourierCoeff T x k := by
  set v : ℝ → ℂ := fun t => star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)
  set c : ℂ := -(((k : ℝ) * ctFundamentalFreq T : ℝ) * Complex.I)
  have hv_deriv : ∀ t, HasDerivAt v (c * v t) t := by
    intro t
    have hv_eq : v = fun s : ℝ => Complex.exp (c * (s : ℂ)) := by
      ext s
      dsimp only [v]
      rw [conj_ctTone]
      simp only [ctTone, c]
      congr 1
      push_cast
      ring_nf
    rw [hv_eq]
    have hmul : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    simpa [mul_comm] using hmul.cexp
  have hv'_int : IntervalIntegrable (fun t => c * v t) volume 0 T := by
    have hcont : Continuous (fun t => c * v t) := (continuous_star_ctTone _).const_mul c
    exact hcont.intervalIntegrable 0 T
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hx_deriv t) (fun t _ => hv_deriv t) hx'_int hv'_int
  have hbdry : x T * v T - x 0 * v 0 = 0 := by
    have hx0 : x T = x 0 := by simpa using hx_per 0
    have hv0 : v T = v 0 := by
      dsimp only [v]
      congr 1
      simpa using (ctTone_harmonic_periodic k hT) 0
    rw [hx0, hv0, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hlhs : ∫ t in (0 : ℝ)..T, x t * (c * v t) =
      c * ∫ t in (0 : ℝ)..T, x t * v t := by
    have hrew : (fun t => x t * (c * v t)) = fun t => c * (x t * v t) := by ext t; ring
    rw [hrew, intervalIntegral.integral_const_mul]
  rw [hlhs] at hibp
  have hint_eq : ∫ t in (0 : ℝ)..T, x' t * v t = -(c * ∫ t in (0 : ℝ)..T, x t * v t) :=
    (neg_eq_iff_eq_neg.mpr hibp).symm
  unfold ctFourierCoeff
  change ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, x' t * v t = _
  rw [hint_eq]
  simp only [v, c, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring_nf

/-- Periodic convolution of two `T`-periodic signals over `[0, T]`
(Oppenheim Table 3.1). -/
noncomputable def ctPeriodicConv (T : ℝ) (x y : CTSignal ℂ) : CTSignal ℂ :=
  fun t => ∫ τ in (0 : ℝ)..T, x τ * y (t - τ)

/-- If `y` is `T`-periodic, then `ctPeriodicConv T x y` is `T`-periodic. -/
theorem ctPeriodicConv_periodic {T : ℝ} {x y : CTSignal ℂ} (hy : Function.Periodic y T) :
    Function.Periodic (ctPeriodicConv T x y) T := by
  intro t
  unfold ctPeriodicConv
  congr 1
  ext τ
  have hsub : t + T - τ = (t - τ) + T := by ring
  rw [hsub, hy (t - τ)]

/-- Periodic convolution property (Table 3.1): Fourier coefficients of the
periodic convolution of continuous `T`-periodic signals satisfy
`c_k = T · a_k · b_k`. -/
theorem ctFourierCoeff_periodicConv {T : ℝ} (hT : 0 < T) {x y : CTSignal ℂ}
    (hx_cont : Continuous x) (hy_cont : Continuous y) (hy_per : Function.Periodic y T) (k : ℤ) :
    ctFourierCoeff T (ctPeriodicConv T x y) k =
      (T : ℂ) * ctFourierCoeff T x k * ctFourierCoeff T y k := by
  set φ : ℝ → ℂ := fun t => star (ctTone ((k : ℝ) * ctFundamentalFreq T) t)
  have hφ_cont : Continuous φ := continuous_star_ctTone _
  have hφ_per : Function.Periodic φ T := fun t => by
    dsimp only [φ]
    congr 1
    exact (ctTone_harmonic_periodic k hT.ne') t
  have hprod_cont : Continuous (fun p : ℝ × ℝ => x p.2 * y (p.1 - p.2) * φ p.1) := by
    refine ((hx_cont.comp continuous_snd).mul
      (hy_cont.comp (continuous_fst.sub continuous_snd))).mul
      (hφ_cont.comp continuous_fst)
  have hcomp_eq :
      Function.uncurry (fun t τ : ℝ => x τ * y (t - τ) * φ t) =
        fun p : ℝ × ℝ => x p.2 * y (p.1 - p.2) * φ p.1 := rfl
  have hswap :
      ∫ t in (0 : ℝ)..T, (∫ τ in (0 : ℝ)..T, x τ * y (t - τ) * φ t) =
        ∫ τ in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, x τ * y (t - τ) * φ t := by
    refine intervalIntegral_intervalIntegral_swap ?_
    rw [hcomp_eq]
    have hcomp_set : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
      isCompact_Icc.prod isCompact_Icc
    have hsubI : Set.uIoc (0 : ℝ) T ⊆ Set.Icc (0 : ℝ) T :=
      Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le hT.le])
    exact (hprod_cont.continuousOn.integrableOn_compact hcomp_set).mono_set
      (Set.prod_mono hsubI hsubI)
  have hinner_pull :
      (fun t => ctPeriodicConv T x y t * φ t) =
        fun t => ∫ τ in (0 : ℝ)..T, x τ * y (t - τ) * φ t := by
    ext t
    unfold ctPeriodicConv
    exact (intervalIntegral.integral_mul_const _ _).symm
  have hτ_eval : ∀ τ : ℝ,
      (∫ t in (0 : ℝ)..T, x τ * y (t - τ) * φ t) =
        (x τ * φ τ) * ∫ u in (0 : ℝ)..T, y u * φ u := by
    intro τ
    have hrew :
        (fun t => x τ * y (t - τ) * φ t) =
          fun t => (x τ * φ τ) * (y (t - τ) * φ (t - τ)) := by
      ext t
      have hφ_split : φ t = φ τ * φ (t - τ) := by
        dsimp only [φ]
        rw [conj_ctTone, conj_ctTone, conj_ctTone, ← ctTone_add]
        congr 1
        ring_nf
      rw [hφ_split]
      ring_nf
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun u => y u * φ u) τ]
    have hper_yφ : Function.Periodic (fun u => y u * φ u) T := fun u => by
      dsimp only
      rw [hy_per u, hφ_per u]
    have hshift := hper_yφ.intervalIntegral_add_eq (0 - τ) 0
    rw [show 0 - τ + T = T - τ by ring, zero_add] at hshift
    rw [hshift]
  unfold ctFourierCoeff
  change ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, ctPeriodicConv T x y t * φ t =
    (T : ℂ) * (((1 / T : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..T, x τ * φ τ) *
      (((1 / T : ℝ) : ℂ) * ∫ u in (0 : ℝ)..T, y u * φ u)
  rw [hinner_pull, hswap]
  simp_rw [hτ_eval]
  rw [intervalIntegral.integral_mul_const]
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  push_cast
  field_simp [hTC]

end SignalProcessingLib
