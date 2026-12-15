/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic

/-! Annular Log Lift for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology

namespace C153.AnnularLogLift

/-- The vertical logarithmic strip with real part between `-ρ` and `ρ`. -/
def strip (ρ : ℝ) : Set ℂ := {t | -ρ < t.re ∧ t.re < ρ}
/-- The open annulus between the radii `exp (-ρ)` and `exp ρ`. -/
def annulus (ρ : ℝ) : Set ℂ := {z | Real.exp (-ρ) < ‖z‖ ∧ ‖z‖ < Real.exp ρ}
/-- The imaginary period of the complex exponential, `2πi`. -/
def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem strip_open (ρ : ℝ) : IsOpen (strip ρ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem strip_convex (ρ : ℝ) : Convex ℝ (strip ρ) :=
  (convex_halfSpace_re_gt (-ρ)).inter (convex_halfSpace_re_lt ρ)

theorem zero_mem_strip {ρ : ℝ} (hρ : 0 < ρ) : (0 : ℂ) ∈ strip ρ := by
  simp [strip, hρ]

theorem strip_simplyConnected {ρ : ℝ} (hρ : 0 < ρ) : IsSimplyConnected (strip ρ) := by
  let := (strip_convex ρ).contractibleSpace ⟨0, zero_mem_strip hρ⟩
  change SimplyConnectedSpace (strip ρ)
  infer_instance

theorem exp_mem_annulus {ρ : ℝ} {t : ℂ} (ht : t ∈ strip ρ) :
    Complex.exp t ∈ annulus ρ := by
  change Real.exp (-ρ) < ‖Complex.exp t‖ ∧ ‖Complex.exp t‖ < Real.exp ρ
  rw [Complex.norm_exp]
  exact ⟨Real.exp_lt_exp.mpr ht.1, Real.exp_lt_exp.mpr ht.2⟩

theorem one_mem_annulus {ρ : ℝ} (hρ : 0 < ρ) : (1 : ℂ) ∈ annulus ρ := by
  simpa using exp_mem_annulus (zero_mem_strip hρ)

theorem strip_add_int_period {ρ : ℝ} {t : ℂ} (ht : t ∈ strip ρ) (b : ℤ) :
    t + b • period ∈ strip ρ := by
  simpa [strip, period, Complex.mul_re, Complex.mul_im, zsmul_eq_mul] using ht

theorem exp_add_int_period (t : ℂ) (b : ℤ) :
    Complex.exp (t + b • period) = Complex.exp t := by
  simpa only [period, zsmul_eq_mul] using (Complex.exp_periodic.int_mul b) t

/-- Every continuous logarithmic lift of a holomorphic function is holomorphic.
The local equality uses the principal logarithm only for a quotient close to 1. -/
theorem analyticAt_of_continuous_log_lift {g L : ℂ → ℂ} {x : ℂ}
    (hg : AnalyticAt ℂ g x) (hL : ContinuousAt L x)
    (hexp : (fun z => Complex.exp (L z)) =ᶠ[𝓝 x] g) : AnalyticAt ℂ L x := by
  have hx : Complex.exp (L x) = g x := hexp.self_of_nhds
  have hne : g x ≠ 0 := hx ▸ Complex.exp_ne_zero (L x)
  have ha : AnalyticAt ℂ (fun z => Complex.log (g z / g x) + L x) x :=
    ((hg.div analyticAt_const hne).clog (by simp [hne])).add analyticAt_const
  have hc : ContinuousAt (fun z => L z - L x) x := hL.sub continuousAt_const
  have hr : Tendsto (fun z => (L z - L x).im) (𝓝 x) (𝓝 (0 : ℝ)) := by
    simpa only [ContinuousAt, Function.comp_def, sub_self, Complex.zero_im] using
      (Complex.continuous_im.continuousAt.comp hc)
  have hlo : ∀ᶠ z in 𝓝 x, -Real.pi < (L z - L x).im :=
    hr.eventually (lt_mem_nhds (by linarith [Real.pi_pos]))
  have hhi : ∀ᶠ z in 𝓝 x, (L z - L x).im < Real.pi :=
    hr.eventually (gt_mem_nhds Real.pi_pos)
  apply ha.congr
  filter_upwards [hexp, hlo, hhi] with z hz hlo hhi
  rw [← hz, ← hx, ← Complex.exp_sub, Complex.log_exp hlo hhi.le]
  abel

/-- An arbitrary analytic, zero-free target on the annulus has a normalized
analytic logarithm on its vertical-strip exponential cover. -/
theorem exists_normalized_analytic_lift {ρ : ℝ} (hρ : 0 < ρ)
    (T : ℂ → ℂ) (hT : AnalyticOnNhd ℂ T (annulus ρ))
    (hT0 : ∀ z ∈ annulus ρ, T z ≠ 0) (hT1 : T 1 = 1) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (strip ρ) ∧ L 0 = 0 ∧
      ∀ t ∈ strip ρ, Complex.exp (L t) = T (Complex.exp t) := by
  have hg : AnalyticOnNhd ℂ (fun t => T (Complex.exp t)) (strip ρ) := by
    intro t ht
    exact (hT _ (exp_mem_annulus ht)).comp
      ((analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) t).cexp)
  have hgz : 0 ∉ (fun t => T (Complex.exp t)) '' strip ρ := by
    rintro ⟨t, ht, he⟩
    exact hT0 _ (exp_mem_annulus ht) he
  obtain ⟨L, hLc, hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (strip_simplyConnected hρ) (strip_open ρ) hg.continuousOn hgz
  have hLa : AnalyticOnNhd ℂ L (strip ρ) := by
    intro t ht
    apply analyticAt_of_continuous_log_lift (hg t ht)
      ((hLc t ht).continuousAt ((strip_open ρ).mem_nhds ht))
    filter_upwards [(strip_open ρ).mem_nhds ht] with z hz
    exact hLe hz
  have hL0 : Complex.exp (L 0) = 1 := by
    simpa [hT1] using hLe (zero_mem_strip hρ)
  refine ⟨fun t => L t - L 0, hLa.sub analyticOnNhd_const, by simp, ?_⟩
  intro t ht
  simp only [Complex.exp_sub, hL0, div_one]
  exact hLe ht

/-- The logarithmic deck increment is an integer multiple of `2πi`, and the
same increment applies at every point of the connected annular cover. -/
theorem exists_integer_deck_increment {ρ : ℝ} (hρ : 0 < ρ)
    (T L : ℂ → ℂ) (hL : ContinuousOn L (strip ρ))
    (hLe : ∀ t ∈ strip ρ, Complex.exp (L t) = T (Complex.exp t)) :
    ∃ w : ℤ, ∀ t ∈ strip ρ, ∀ b : ℤ,
      L (t + b • period) = L t + b • (w • period) := by
  have hshift : ∀ t ∈ strip ρ, t + period ∈ strip ρ := by
    intro t ht
    simpa using strip_add_int_period ht (1 : ℤ)
  have hper (t : ℂ) : Complex.exp (t + period) = Complex.exp t := by
    simpa using exp_add_int_period t (1 : ℤ)
  have hdcont : ContinuousOn (fun t => L (t + period) - L t) (strip ρ) :=
    (hL.comp (continuousOn_id.add continuousOn_const) hshift).sub hL
  have hdexp (t : ℂ) (ht : t ∈ strip ρ) :
      Complex.exp (L (t + period) - L t) = 1 := by
    rw [Complex.exp_sub, hLe _ (hshift t ht), hLe _ ht, hper]
    apply div_self
    rw [← hLe _ ht]
    exact Complex.exp_ne_zero _
  have hconst (t : ℂ) (ht : t ∈ strip ρ) :
      L (t + period) - L t = L period - L 0 := by
    have he := Complex.isCoveringMap_exp.constOn_of_comp
      (strip_convex ρ).isPreconnected hdcont
      (fun a ha b hb => Subtype.ext ((hdexp a ha).trans (hdexp b hb).symm))
      ht (zero_mem_strip hρ)
    simpa using he
  have hd0 : Complex.exp (L period - L 0) = 1 := by
    simpa using hdexp 0 (zero_mem_strip hρ)
  obtain ⟨w, hw⟩ := Complex.exp_eq_one_iff.mp hd0
  have hw' : L period - L 0 = w • period := by simpa [period, zsmul_eq_mul] using hw
  have hone (t : ℂ) (ht : t ∈ strip ρ) : L (t + period) = L t + w • period := by
    have he := (hconst t ht).trans hw'
    linear_combination he
  have hnat (n : ℕ) (t : ℂ) (ht : t ∈ strip ρ) :
      L (t + n • period) = L t + n • (w • period) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have htn : t + n • period ∈ strip ρ := by
        simpa using strip_add_int_period ht (n : ℤ)
      calc
        L (t + (n + 1) • period) = L ((t + n • period) + period) := by
          congr 1
          simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
        _ = L (t + n • period) + w • period := hone _ htn
        _ = L t + (n + 1) • (w • period) := by
          rw [ih]
          simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  refine ⟨w, fun t ht b => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := b.eq_nat_or_neg
  · simpa using hnat n t ht
  · have htn : t + (-(n : ℤ)) • period ∈ strip ρ := strip_add_int_period ht _
    have hn := hnat n (t + (-(n : ℤ)) • period) htn
    have he : t + (-(n : ℤ)) • period + n • period = t := by simp
    rw [he] at hn
    simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_neg, Int.cast_natCast] at hn ⊢
    linear_combination -hn


end C153.AnnularLogLift
