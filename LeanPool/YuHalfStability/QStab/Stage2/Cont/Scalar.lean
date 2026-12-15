/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 10.1: analytic properties of `φ`, `F`, `e`, `w`, `Φ` and the two-variable test functions

Contracts for `(M)` Section 10.1 (`refs/M/qstability_below_one_v6.txt`, l. 3300–3412) and the
derivative/parity identities of `(M)` Sections 10.4–10.5 and `(C)` Lemma `continuationcert`
(`refs/check/corrections_and_improvements.tex`, l. 518–562):

* **Lemma 10.2** (l. 3304–3322): derivatives `D' = -φ`, `φ'`, `φ''`, `φ'''`; parity and positivity
  on `(-1, 1)`; monotonicity of `φ`, `φ'`, `φ''`, `φ'''`, and `y ↦ y φ(y)` on `[0, 1)`.
* **Lemma 10.3** (l. 3326–3375): properties of `F` and `F' = √(φ')`; monotonicity of `α(ρ) =
F(ρ)/ρ`;
  substitution formula `F(x) = F(1) - J(s(x))` via `e(s)` and `J(t) = ∫_0^t e(s) ds`; monotonicity
  and convexity of `e` on `[0, 2^{-1/4}]`.
* **Lemma 10.4** (l. 3376–3393): concavity of `w = 1/F' = (φ')^{-1/2}` on `(-1, 1)`.
* **Lemma 10.5** (l. 3399–3411): `F(x)^2 ≤ x φ(x)` on `[0, 1)` (i.e. `Φ ≥ 0`), `K = M + Φ(M)`.
* Parity, zeros at `x = ρ`, `x`-derivatives, and `ρ`-derivatives (including the exact cancellations
  `∂_ρ Γ = -p_*' Θ`, `∂_ρ l_M = p_*' Θ`, and `∂_ρ Q_w` of `(C)` l. 536–551).
-/

@[expose] public section

namespace QStab.Cont

open Set Real

/-! ## Lemma 10.2: `D`, `φ`, and its derivatives (`(M)` l. 3304–3322) -/

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma strictMonoOn_of_hasDerivAt_pos' {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ D, 0 < f' x) : StrictMonoOn f D :=
  strictMonoOn_of_hasDerivWithinAt_pos hD
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma abs_lt_one_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

private lemma abs_lt_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

private lemma sigmaP_pos {x : ℝ} (hx : |x| < 1) : 0 < sigmaP x := by
  unfold sigmaP
  linarith [(abs_lt.mp hx).1]

private lemma sigmaM_pos {x : ℝ} (hx : |x| < 1) : 0 < sigmaM x := by
  unfold sigmaM
  linarith [(abs_lt.mp hx).2]

private lemma sigmaM_le_sigmaP {x : ℝ} (hx : 0 ≤ x) : sigmaM x ≤ sigmaP x := by
  unfold sigmaM sigmaP
  linarith

private lemma hasDerivAt_sigmaP (x : ℝ) : HasDerivAt sigmaP (1 / 2) x := by
  unfold sigmaP
  simpa using ((hasDerivAt_id x).const_add 1).div_const 2

private lemma hasDerivAt_sigmaM (x : ℝ) : HasDerivAt sigmaM (-1 / 2) x := by
  unfold sigmaM
  have hd : (0 - 1) / (2 : ℝ) = -1 / 2 := by ring
  rw [← hd]
  exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const 2

private lemma hasDerivAt_sigmaP_rpow {x : ℝ} (hx : |x| < 1) (p : ℝ) :
    HasDerivAt (fun t => sigmaP t ^ p) ((1 / 2) * p * sigmaP x ^ (p - 1)) x :=
  (hasDerivAt_sigmaP x).rpow_const (Or.inl (sigmaP_pos hx).ne')

private lemma hasDerivAt_sigmaM_rpow {x : ℝ} (hx : |x| < 1) (p : ℝ) :
    HasDerivAt (fun t => sigmaM t ^ p) ((-1 / 2) * p * sigmaM x ^ (p - 1)) x :=
  (hasDerivAt_sigmaM x).rpow_const (Or.inl (sigmaM_pos hx).ne')

/-- `D'(x) = -φ(x)` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3303–3306). -/
theorem hasDerivAt_D {x : ℝ} (hx : |x| < 1) : HasDerivAt Spec.D (-phi x) x := by
  have hEq : Spec.D =ᶠ[nhds x] fun t => sigmaP t ^ (1 / 2 : ℝ) + sigmaM t ^ (1 / 2 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2] with t ht
    rw [D_eq_add_sqrt (abs_le.mpr ⟨ht.1.le, ht.2.le⟩), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hd : (1 / 2) * (1 / 2 : ℝ) * sigmaP x ^ ((1 / 2 : ℝ) - 1) +
      (-1 / 2) * (1 / 2 : ℝ) * sigmaM x ^ ((1 / 2 : ℝ) - 1) = -phi x := by
    unfold phi
    norm_num
    ring
  rw [← hd]
  exact (hasDerivAt_sigmaP_rpow hx (1 / 2)).add (hasDerivAt_sigmaM_rpow hx (1 / 2))

/-- `(φ)'(x) = dphi x` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3306). -/
theorem hasDerivAt_phi {x : ℝ} (hx : |x| < 1) : HasDerivAt phi (dphi x) x := by
  unfold phi
  have hd : ((-1 / 2) * -(1 / 2 : ℝ) * sigmaM x ^ (-(1 / 2 : ℝ) - 1) -
      (1 / 2) * -(1 / 2 : ℝ) * sigmaP x ^ (-(1 / 2 : ℝ) - 1)) / 4 = dphi x := by
    unfold dphi
    norm_num
    ring
  rw [← hd]
  exact ((hasDerivAt_sigmaM_rpow hx (-(1 / 2))).sub
    (hasDerivAt_sigmaP_rpow hx (-(1 / 2)))).div_const 4

/-- `(φ')'(x) = ddphi x` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3310). -/
theorem hasDerivAt_dphi {x : ℝ} (hx : |x| < 1) : HasDerivAt dphi (ddphi x) x := by
  unfold dphi
  have hd : ((-1 / 2) * -(3 / 2 : ℝ) * sigmaM x ^ (-(3 / 2 : ℝ) - 1) +
      (1 / 2) * -(3 / 2 : ℝ) * sigmaP x ^ (-(3 / 2 : ℝ) - 1)) / 16 = ddphi x := by
    unfold ddphi
    norm_num
    ring
  rw [← hd]
  exact ((hasDerivAt_sigmaM_rpow hx (-(3 / 2))).add
    (hasDerivAt_sigmaP_rpow hx (-(3 / 2)))).div_const 16

/-- `(φ'')'(x) = d3phi x` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3312). -/
theorem hasDerivAt_ddphi {x : ℝ} (hx : |x| < 1) : HasDerivAt ddphi (d3phi x) x := by
  unfold ddphi
  have hd : 3 * ((-1 / 2) * -(5 / 2 : ℝ) * sigmaM x ^ (-(5 / 2 : ℝ) - 1) -
      (1 / 2) * -(5 / 2 : ℝ) * sigmaP x ^ (-(5 / 2 : ℝ) - 1)) / 64 = d3phi x := by
    unfold d3phi
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_sigmaM_rpow hx (-(5 / 2))).sub
    (hasDerivAt_sigmaP_rpow hx (-(5 / 2)))).const_mul 3).div_const 64

private noncomputable def d4phi (x : ℝ) : ℝ :=
  105 * (sigmaM x ^ (-(9 / 2 : ℝ)) - sigmaP x ^ (-(9 / 2 : ℝ))) / 1024

private lemma hasDerivAt_d3phi {x : ℝ} (hx : |x| < 1) : HasDerivAt d3phi (d4phi x) x := by
  unfold d3phi
  have hd : 15 * ((-1 / 2) * -(7 / 2 : ℝ) * sigmaM x ^ (-(7 / 2 : ℝ) - 1) +
      (1 / 2) * -(7 / 2 : ℝ) * sigmaP x ^ (-(7 / 2 : ℝ) - 1)) / 256 = d4phi x := by
    unfold d4phi
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_sigmaM_rpow hx (-(7 / 2))).add
    (hasDerivAt_sigmaP_rpow hx (-(7 / 2)))).const_mul 15).div_const 256

/-- `φ` is odd (`(M)` Lemma 10.2, l. 3317). -/
theorem phi_odd (x : ℝ) : phi (-x) = -phi x := by
  unfold phi sigmaM sigmaP
  have h1 : (1 - -x) / 2 = (1 + x) / 2 := by ring
  have h2 : (1 + -x) / 2 = (1 - x) / 2 := by ring
  rw [h1, h2]
  ring

/-- `φ(0) = 0` (`(M)` Lemma 10.2, l. 3321). -/
theorem phi_zero : phi 0 = 0 := by
  unfold phi sigmaM sigmaP
  norm_num

/-- `φ'` is even (`(M)` Lemma 10.2, l. 3317). -/
theorem dphi_even (x : ℝ) : dphi (-x) = dphi x := by
  unfold dphi sigmaM sigmaP
  have h1 : (1 - -x) / 2 = (1 + x) / 2 := by ring
  have h2 : (1 + -x) / 2 = (1 - x) / 2 := by ring
  rw [h1, h2]
  ring

/-- `φ''` is odd (`(M)` Lemma 10.2, l. 3310). -/
theorem ddphi_odd (x : ℝ) : ddphi (-x) = -ddphi x := by
  unfold ddphi sigmaM sigmaP
  have h1 : (1 - -x) / 2 = (1 + x) / 2 := by ring
  have h2 : (1 + -x) / 2 = (1 - x) / 2 := by ring
  rw [h1, h2]
  ring

/-- `φ'(x) > 0` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3317). -/
theorem dphi_pos {x : ℝ} (hx : |x| < 1) : 0 < dphi x := by
  unfold dphi
  have hM : 0 < sigmaM x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (sigmaM_pos hx) _
  have hP : 0 < sigmaP x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (sigmaP_pos hx) _
  linarith

/-- `φ'''(x) > 0` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3320). -/
theorem d3phi_pos {x : ℝ} (hx : |x| < 1) : 0 < d3phi x := by
  unfold d3phi
  have hM : 0 < sigmaM x ^ (-(7 / 2 : ℝ)) := Real.rpow_pos_of_pos (sigmaM_pos hx) _
  have hP : 0 < sigmaP x ^ (-(7 / 2 : ℝ)) := Real.rpow_pos_of_pos (sigmaP_pos hx) _
  linarith

private lemma phi_strictMonoOn : StrictMonoOn phi (Ico 0 1) :=
  strictMonoOn_of_hasDerivAt_pos' (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_phi (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => dphi_pos (abs_lt_one_of_mem_Ico hx))

/-- `φ(x) ≥ 0` on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem phi_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ phi x := by
  rw [← phi_zero]
  exact phi_strictMonoOn.monotoneOn ⟨le_rfl, zero_lt_one⟩ hx hx.1

/-- `φ(x) > 0` on `(0, 1)` (`(M)` Lemma 10.2, l. 3321). -/
theorem phi_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < phi x := by
  rw [← phi_zero]
  exact phi_strictMonoOn ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-- `φ''(x) ≥ 0` on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem ddphi_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ ddphi x := by
  unfold ddphi
  have hle : sigmaP x ^ (-(5 / 2 : ℝ)) ≤ sigmaM x ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (sigmaM_pos (abs_lt_one_of_mem_Ico hx))
      (sigmaM_le_sigmaP hx.1) (by norm_num)
  linarith

private lemma d4phi_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ d4phi x := by
  unfold d4phi
  have hle : sigmaP x ^ (-(9 / 2 : ℝ)) ≤ sigmaM x ^ (-(9 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (sigmaM_pos (abs_lt_one_of_mem_Ico hx))
      (sigmaM_le_sigmaP hx.1) (by norm_num)
  linarith

/-- `φ` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem phi_monoOn : MonotoneOn phi (Ico 0 1) :=
  phi_strictMonoOn.monotoneOn

/-- `φ'` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem dphi_monoOn : MonotoneOn dphi (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_dphi (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => ddphi_nonneg hx)

/-- `φ''` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.2, l. 3318). -/
theorem ddphi_monoOn : MonotoneOn ddphi (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_ddphi (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => (d3phi_pos (abs_lt_one_of_mem_Ico hx)).le)

/-- `φ'''` is nondecreasing on `[0, 1)` (`(M)` Remark 10.15, l. 3847). -/
theorem d3phi_monoOn : MonotoneOn d3phi (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_d3phi (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => d4phi_nonneg hx)

/-- `y ↦ y φ(y)` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.9 proof, l. 3553). -/
theorem mul_phi_monoOn : MonotoneOn (fun y => y * phi y) (Ico 0 1) := by
  intro a ha b hb hab
  exact mul_le_mul hab (phi_monoOn ha hb hab) (phi_nonneg ha) hb.1

/-! ## Lemma 10.3: `F`, `e`, `J`, and the substitution formula (`(M)` l. 3326–3375; `(C)` l.
518–532) -/

/-- `F'(x) = √(φ'(x)) > 0` on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem dF_pos {x : ℝ} (hx : |x| < 1) : 0 < dF x :=
  Real.sqrt_pos.mpr (dphi_pos hx)

/-- `F'` is even (`(M)` Lemma 10.3(i), l. 3326). -/
theorem dF_even (x : ℝ) : dF (-x) = dF x := by
  unfold dF
  rw [dphi_even]

/-- `F'` is nondecreasing on `[0, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem dF_monoOn : MonotoneOn dF (Ico 0 1) := by
  intro a ha b hb hab
  exact Real.sqrt_le_sqrt (dphi_monoOn ha hb hab)

private lemma convexOn_of_hasDerivAt2_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' f'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ D, HasDerivAt f (f' x) x) (hd2 : ∀ x ∈ D, HasDerivAt f' (f'' x) x)
    (h0 : ∀ x ∈ D, 0 ≤ f'' x) : ConvexOn ℝ D f :=
  convexOn_of_hasDerivWithinAt2_nonneg hD
    (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd1 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hd2 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma hasDerivAt_dF_aux {x : ℝ} (hx : |x| < 1) : HasDerivAt dF (ddF x) x := by
  unfold dF ddF
  exact (hasDerivAt_dphi hx).sqrt (dphi_pos hx).ne'

/-- `F'(x) = dF x` on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem hasDerivAt_F {x : ℝ} (hx : |x| < 1) : HasDerivAt F (dF x) x := by
  unfold F
  have hsub : Set.uIcc 0 x ⊆ Ioo (-1) 1 := by
    intro z hz
    rw [mem_uIcc] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
  have hcont : ContinuousOn dF (Ioo (-1) 1) :=
    fun z hz => (hasDerivAt_dF_aux (abs_lt.mpr hz)).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.mono hsub).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo x (abs_lt.mp hx))
    (hasDerivAt_dF_aux hx).continuousAt

/-- `(F')'(x) = ddF x` on `(-1, 1)` (`(M)` l. 3537). -/
theorem hasDerivAt_dF {x : ℝ} (hx : |x| < 1) : HasDerivAt dF (ddF x) x :=
  hasDerivAt_dF_aux hx

/-- `F(0) = 0` (`(M)` l. 3324). -/
theorem F_zero : F 0 = 0 := by
  unfold F
  exact intervalIntegral.integral_same

/-- `F` is odd on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem F_odd {x : ℝ} (hx : |x| < 1) : F (-x) = -F x := by
  have _ := hx
  unfold F
  have h1 : (∫ z in (0 : ℝ)..x, dF z) = ∫ z in (0 : ℝ)..x, dF (-z) := by
    simp_rw [dF_even]
  rw [h1, intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]

/-- `F` is strictly increasing on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
theorem F_strictMonoOn : StrictMonoOn F (Ioo (-1) 1) :=
  strictMonoOn_of_hasDerivAt_pos' (convex_Ioo (-1) 1)
    (fun _ hx => hasDerivAt_F (abs_lt.mpr hx))
    (fun _ hx => dF_pos (abs_lt.mpr hx))

/-- `F(x) > 0` for `x ∈ (0, 1)`. -/
theorem F_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < F x := by
  rw [← F_zero]
  exact F_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨ by linarith [hx.1], hx.2⟩ hx.1

/-- `F(x) ≥ 0` for `x ∈ [0, 1)`. -/
theorem F_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ F x := by
  rcases hx.1.eq_or_lt with rfl | hpos
  · rw [F_zero]
  · exact (F_pos ⟨hpos, hx.2⟩).le

/-- `F` is convex on `[0, 1)` (`(M)` Lemma 10.3(i), l. 3327). -/
theorem F_convexOn : ConvexOn ℝ (Ico 0 1) F :=
  convexOn_of_hasDerivAt2_nonneg (convex_Ico 0 1)
    (fun _ hx => hasDerivAt_F (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => hasDerivAt_dF (abs_lt_one_of_mem_Ico hx))
    (fun _ hx => div_nonneg (ddphi_nonneg hx)
      (mul_nonneg zero_le_two (dF_pos (abs_lt_one_of_mem_Ico hx)).le))

private lemma F_le_mul_dF {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : F x ≤ x * dF x := by
  have hm : MonotoneOn (fun t => t * dF x - F t) (Icc 0 x) := by
    refine monotoneOn_of_hasDerivAt_nonneg (f' := fun t => dF x - dF t)
      (convex_Icc 0 x) (fun t ht => ?_) (fun t ht => ?_)
    · have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
      have hd : 1 * dF x - dF t = dF x - dF t := by ring
      rw [← hd]
      exact ((hasDerivAt_id t).mul_const (dF x)).sub (hasDerivAt_F ht')
    · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, hx.2]⟩
      linarith [dF_monoOn ht' hx ht.2]
  have h0 := hm ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
  linarith [F_zero]

private lemma hasDerivAt_alpha_aux {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt alpha (dalpha ρ) ρ := by
  unfold alpha
  have hne : ρ ≠ 0 := hρ.1.ne'
  have hd : (dF ρ * ρ - F ρ * 1) / ρ ^ 2 = dalpha ρ := by
    unfold dalpha
    field_simp
  rw [← hd]
  exact (hasDerivAt_F (abs_lt_one_of_mem_Ioo hρ)).div (hasDerivAt_id ρ) hne

/-- `α(x) = F(x) / x` is nondecreasing on `(0, 1)` (`(M)` Lemma 10.3(i), l. 3328). -/
theorem alpha_monoOn : MonotoneOn alpha (Ioo 0 1) := by
  refine monotoneOn_of_hasDerivAt_nonneg (convex_Ioo 0 1)
    (fun _ hx => hasDerivAt_alpha_aux hx) (fun x hx => ?_)
  unfold dalpha
  have hne : x ≠ 0 := hx.1.ne'
  have h1 : dF x / x - F x / x ^ 2 = (x * dF x - F x) / x ^ 2 := by
    field_simp
  rw [h1]
  exact div_nonneg (sub_nonneg.mpr (F_le_mul_dF ⟨hx.1.le, hx.2⟩)) (sq_nonneg x)

private lemma concaveOn_of_hasDerivAt2_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' f'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ D, HasDerivAt f (f' x) x) (hd2 : ∀ x ∈ D, HasDerivAt f' (f'' x) x)
    (h0 : ∀ x ∈ D, f'' x ≤ 0) : ConcaveOn ℝ D f :=
  concaveOn_of_hasDerivWithinAt2_nonpos hD
    (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd1 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hd2 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma rpow_neg_half_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    a ^ (-((k : ℝ) / 2)) = (a ^ (-(1 / 2 : ℝ))) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  ring

private lemma s0_nonneg : 0 ≤ s0 := Real.sqrt_nonneg _

private lemma s0_sq : s0 ^ 2 = Real.sqrt (1 / 2) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

private lemma s0_pow_four : s0 ^ 4 = 1 / 2 := by
  have h : s0 ^ 4 = (s0 ^ 2) ^ 2 := by ring
  rw [h, s0_sq, Real.sq_sqrt (by norm_num)]

private lemma s0_pos : 0 < s0 := by
  unfold s0
  positivity

private lemma pow_four_le_half_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 s0) : s ^ 4 ≤ 1 / 2 := by
  rw [← s0_pow_four]
  exact pow_le_pow_left₀ hs.1 hs.2 4

private lemma pow_four_lt_one_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 s0) : s ^ 4 < 1 := by
  linarith [pow_four_le_half_of_mem_Icc hs]

private noncomputable def uFun (s : ℝ) : ℝ :=
  1 + s ^ 6 * (1 - s ^ 4) ^ (-(3 / 2 : ℝ))

private noncomputable def duFun (s : ℝ) : ℝ :=
  6 * s ^ 5 * (1 - s ^ 4) ^ (-(5 / 2 : ℝ))

private noncomputable def dduFun (s : ℝ) : ℝ :=
  30 * s ^ 4 * (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) + 60 * s ^ 8 * (1 - s ^ 4) ^ (-(7 / 2 : ℝ))

private noncomputable def deFun (s : ℝ) : ℝ :=
  duFun s / Real.sqrt (uFun s)

private noncomputable def ddeFun (s : ℝ) : ℝ :=
  (2 * uFun s * dduFun s - duFun s ^ 2) / (2 * uFun s * Real.sqrt (uFun s))

private lemma uFun_pos {s : ℝ} (hs : s ^ 4 < 1) : 0 < uFun s := by
  unfold uFun
  have hs6 : 0 ≤ s ^ 6 := by
    have : s ^ 6 = (s ^ 3) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  have hr : 0 < (1 - s ^ 4) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  nlinarith

private lemma hasDerivAt_one_sub_pow_four (s : ℝ) :
    HasDerivAt (fun t => 1 - t ^ 4) (-4 * s ^ 3) s := by
  have hd : 0 - ((4 : ℕ) : ℝ) * s ^ (4 - 1) * 1 = -4 * s ^ 3 := by
    norm_num
  rw [← hd]
  exact (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).pow 4)

private lemma hasDerivAt_one_sub_pow_four_rpow {s : ℝ} (hs : s ^ 4 < 1) (p : ℝ) :
    HasDerivAt (fun t => (1 - t ^ 4) ^ p) ((-4 * s ^ 3) * p * (1 - s ^ 4) ^ (p - 1)) s :=
  (hasDerivAt_one_sub_pow_four s).rpow_const (Or.inl (by linarith))

private lemma hasDerivAt_uFun {s : ℝ} (hs : s ^ 4 < 1) : HasDerivAt uFun (duFun s) s := by
  unfold uFun
  have h1 : (1 - s ^ 4) ^ (-(3 / 2 : ℝ)) = (1 - s ^ 4) * (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) := by
    have hr := Real.rpow_one_add' (by linarith : 0 ≤ 1 - s ^ 4)
      (by norm_num : (1 : ℝ) + -(5 / 2 : ℝ) ≠ 0)
    norm_num at hr
    exact hr
  have hd : 0 + (((6 : ℕ) : ℝ) * s ^ (6 - 1) * 1 * (1 - s ^ 4) ^ (-(3 / 2 : ℝ)) +
      s ^ 6 * ((-4 * s ^ 3) * -(3 / 2 : ℝ) * (1 - s ^ 4) ^ (-(3 / 2 : ℝ) - 1))) = duFun s := by
    unfold duFun
    norm_num
    rw [h1]
    ring
  rw [← hd]
  exact (hasDerivAt_const s (1 : ℝ)).add
    (((hasDerivAt_id s).pow 6).mul (hasDerivAt_one_sub_pow_four_rpow hs (-(3 / 2))))

private lemma hasDerivAt_duFun {s : ℝ} (hs : s ^ 4 < 1) : HasDerivAt duFun (dduFun s) s := by
  unfold duFun
  have hd : 6 * (((5 : ℕ) : ℝ) * s ^ (5 - 1) * 1) * (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) +
      6 * s ^ 5 * ((-4 * s ^ 3) * -(5 / 2 : ℝ) * (1 - s ^ 4) ^ (-(5 / 2 : ℝ) - 1)) =
      dduFun s := by
    unfold dduFun
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_id s).pow 5).const_mul 6).mul
    (hasDerivAt_one_sub_pow_four_rpow hs (-(5 / 2)))

private lemma hasDerivAt_eFun {s : ℝ} (hs : s ^ 4 < 1) : HasDerivAt eFun (deFun s) s := by
  unfold eFun
  have hu : Real.sqrt (uFun s) ≠ 0 := (Real.sqrt_pos.mpr (uFun_pos hs)).ne'
  have hd : 2 * (duFun s / (2 * Real.sqrt (uFun s))) = deFun s := by
    unfold deFun
    field_simp
  rw [← hd]
  exact ((hasDerivAt_uFun hs).sqrt (uFun_pos hs).ne').const_mul 2

private lemma hasDerivAt_deFun {s : ℝ} (hs : s ^ 4 < 1) : HasDerivAt deFun (ddeFun s) s := by
  unfold deFun
  have hu_pos : 0 < uFun s := uFun_pos hs
  have hsqrt_ne : Real.sqrt (uFun s) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hsq : Real.sqrt (uFun s) ^ 2 = uFun s := Real.sq_sqrt hu_pos.le
  have hd : (dduFun s * Real.sqrt (uFun s) - duFun s * (duFun s / (2 * Real.sqrt (uFun s)))) /
      Real.sqrt (uFun s) ^ 2 = ddeFun s := by
    unfold ddeFun
    have hu_ne : uFun s ≠ 0 := hu_pos.ne'
    field_simp
    linear_combination duFun s ^ 2 * hsq
  rw [← hd]
  exact (hasDerivAt_duFun hs).div ((hasDerivAt_uFun hs).sqrt hu_pos.ne') hsqrt_ne

private lemma eFun_nonneg (s : ℝ) : 0 ≤ eFun s := by
  unfold eFun
  positivity

private lemma hasDerivAt_J {t : ℝ} (ht : t ∈ Icc 0 s0) : HasDerivAt J (eFun t) t := by
  unfold J
  have hopen : IsOpen {s : ℝ | s ^ 4 < 1} :=
    isOpen_lt (continuous_id.pow 4) continuous_const
  have hsub : Set.uIcc 0 t ⊆ {s : ℝ | s ^ 4 < 1} := by
    intro s hs
    rw [mem_uIcc] at hs
    have hs_mem : s ∈ Icc 0 s0 := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2.trans ht.2⟩
      · exact ⟨ht.1.trans h1, h2.trans (le_trans le_rfl s0_nonneg)⟩
    exact pow_four_lt_one_of_mem_Icc hs_mem
  have hcont : ContinuousOn eFun {s : ℝ | s ^ 4 < 1} :=
    fun s hs => (hasDerivAt_eFun hs).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.mono hsub).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter hopen t (pow_four_lt_one_of_mem_Icc ht))
    (hasDerivAt_eFun (pow_four_lt_one_of_mem_Icc ht)).continuousAt

private lemma sOf_mem_Icc {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : sOf x ∈ Icc 0 s0 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold sOf s0
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  linarith [hx.1]

private lemma sOf_pos {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 < sOf x := by
  unfold sOf
  have h : 0 < (1 - x) / 2 := by linarith [hx.2]
  positivity

private lemma sOf_sq (x : ℝ) :
    sOf x ^ 2 = Real.sqrt (sigmaM x) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

private lemma sOf_pow_four {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    sOf x ^ 4 = sigmaM x := by
  have h : sOf x ^ 4 = (sOf x ^ 2) ^ 2 := by ring
  rw [h, sOf_sq x, Real.sq_sqrt (sigmaM_pos (abs_lt_one_of_mem_Ico hx)).le]

private lemma hasDerivAt_sOf {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    HasDerivAt sOf (-1 / (8 * sOf x ^ 3)) x := by
  change HasDerivAt (fun t => Real.sqrt (Real.sqrt ((1 - t) / 2))) (-1 / (8 * sOf x ^ 3)) x
  have hM : 0 < sigmaM x := sigmaM_pos (abs_lt_one_of_mem_Ico hx)
  have h1 : HasDerivAt (fun t => Real.sqrt ((1 - t) / 2)) (-1 / 2 / (2 * Real.sqrt (sigmaM x))) x :=
    (hasDerivAt_sigmaM x).sqrt hM.ne'
  have h2 := h1.sqrt (Real.sqrt_pos.mpr hM).ne'
  have hs_ne : sOf x ≠ 0 := (sOf_pos hx).ne'
  have hsq : Real.sqrt ((1 - x) / 2) = sOf x ^ 2 := (sOf_sq x).symm
  have hd : -1 / 2 / (2 * Real.sqrt (sigmaM x)) / (2 * Real.sqrt (Real.sqrt ((1 - x) / 2))) =
      -1 / (8 * sOf x ^ 3) := by
    change -1 / 2 / (2 * Real.sqrt ((1 - x) / 2)) / (2 * sOf x) = -1 / (8 * sOf x ^ 3)
    rw [hsq]
    field_simp
    ring
  rw [← hd]
  exact h2

private lemma eFun_sOf_div_eq_dF {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    eFun (sOf x) / (8 * sOf x ^ 3) = dF x := by
  set s := sOf x
  have hs_pos : 0 < s := sOf_pos hx
  have hs_mem : s ∈ Icc 0 s0 := sOf_mem_Icc hx
  have hs4 : s ^ 4 = sigmaM x := sOf_pow_four hx
  have hsP : 1 - s ^ 4 = sigmaP x := by
    rw [hs4]
    unfold sigmaM sigmaP
    ring
  have hM_rpow : sigmaM x ^ (-(3 / 2 : ℝ)) = (s ^ 6)⁻¹ := by
    rw [← hs4, ← Real.rpow_natCast s 4, ← Real.rpow_mul hs_pos.le]
    have he : ((4 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((6 : ℕ) : ℝ) := by norm_num
    rw [he, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
  have hu_pos : 0 < uFun s := uFun_pos (pow_four_lt_one_of_mem_Icc hs_mem)
  have hu_sq : Real.sqrt (uFun s) ^ 2 = uFun s := Real.sq_sqrt hu_pos.le
  symm
  unfold dF
  rw [Real.sqrt_eq_iff_eq_sq (dphi_pos (abs_lt_one_of_mem_Ico hx)).le
    (div_nonneg (eFun_nonneg s) (by positivity))]
  change dphi x = (2 * Real.sqrt (uFun s) / (8 * s ^ 3)) ^ 2
  have hs_ne : s ≠ 0 := hs_pos.ne'
  unfold dphi uFun at hu_sq ⊢
  rw [hM_rpow, ← hsP]
  field_simp
  linear_combination -64 * hu_sq

/-- Substitution formula `F(x) = F(1) - J(s(x))` for `x ∈ [0, 1)` (`(M)` Lemma 10.3(ii), l. 3334;
`(C)` l. 521). -/
theorem F_eq_Fsup_sub_J {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : F x = Fsup - J (sOf x) := by
  have hd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt (fun z => F z - (Fsup - J (sOf z))) 0 t := by
    intro t ht
    have hcomp : HasDerivAt (fun z => J (sOf z)) (eFun (sOf t) * (-1 / (8 * sOf t ^ 3))) t :=
      (hasDerivAt_J (sOf_mem_Icc ht)).comp t (hasDerivAt_sOf ht)
    have h0 : dF t - (0 - eFun (sOf t) * (-1 / (8 * sOf t ^ 3))) = 0 := by
      rw [← eFun_sOf_div_eq_dF ht]
      ring
    rw [← h0]
    exact (hasDerivAt_F (abs_lt_one_of_mem_Ico ht)).sub ((hasDerivAt_const t Fsup).sub hcomp)
  have hm1 : MonotoneOn (fun z => F z - (Fsup - J (sOf z))) (Ico 0 1) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 1) hd (fun _ _ => le_rfl)
  have hm2 : MonotoneOn (fun z => -(F z - (Fsup - J (sOf z)))) (Ico 0 1) :=
    monotoneOn_of_hasDerivAt_nonneg (f' := fun _ => -0) (convex_Ico 0 1)
      (fun t ht => (hd t ht).neg) (fun _ _ => by norm_num)
  have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hs0 : sOf 0 = s0 := by
    unfold sOf s0
    norm_num
  have hval0 : F 0 - (Fsup - J (sOf 0)) = 0 := by
    rw [F_zero, hs0]
    unfold Fsup
    ring
  have hle1 := hm1 h0_mem hx hx.1
  have hle2 := hm2 h0_mem hx hx.1
  linarith

/-- `F(x) ≤ F(1)` for `x ∈ [0, 1)` (`(M)` Lemma 10.3(ii), l. 3338). -/
theorem F_le_Fsup {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : F x ≤ Fsup := by
  rw [F_eq_Fsup_sub_J hx]
  have hJ : 0 ≤ J (sOf x) :=
    intervalIntegral.integral_nonneg (Real.sqrt_nonneg _) (fun s _ => eFun_nonneg s)
  linarith

/-- `e` is continuous on `[0, 2^{-1/4}]` (`(M)` Lemma 10.3(ii), l. 3355). -/
theorem eFun_continuousOn : ContinuousOn eFun (Icc 0 s0) :=
  fun _ hs => (hasDerivAt_eFun (pow_four_lt_one_of_mem_Icc hs)).continuousAt.continuousWithinAt

/-- `e` is nondecreasing on `[0, 2^{-1/4}]` (`(M)` Lemma 10.3(iii), l. 3340). -/
theorem eFun_monoOn : MonotoneOn eFun (Icc 0 s0) := by
  refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 s0)
    (fun _ hs => hasDerivAt_eFun (pow_four_lt_one_of_mem_Icc hs)) (fun s hs => ?_)
  unfold deFun duFun
  have hs0' : 0 ≤ s := hs.1
  have hr : 0 < (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith [pow_four_lt_one_of_mem_Icc hs]) _
  positivity

/-- `e` is convex on `[0, 2^{-1/4}]` (`(M)` Lemma 10.3(iii), l. 3340). -/
theorem eFun_convexOn : ConvexOn ℝ (Icc 0 s0) eFun := by
  refine convexOn_of_hasDerivAt2_nonneg (convex_Icc 0 s0)
    (fun _ hs => hasDerivAt_eFun (pow_four_lt_one_of_mem_Icc hs))
    (fun _ hs => hasDerivAt_deFun (pow_four_lt_one_of_mem_Icc hs))
    (fun s hs => ?_)
  unfold ddeFun
  have hu_pos : 0 < uFun s := uFun_pos (pow_four_lt_one_of_mem_Icc hs)
  refine div_nonneg ?_ (by positivity)
  have hs0' : 0 ≤ s := hs.1
  have hs4 : s ^ 4 ≤ 1 / 2 := pow_four_le_half_of_mem_Icc hs
  have hs2 : s ^ 2 ≤ 3 / 4 := by
    have : (s ^ 2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      calc (s ^ 2) ^ 2 = s ^ 4 := by ring
        _ ≤ 1 / 2 := hs4
        _ ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
    exact le_of_sq_le_sq this (by norm_num)
  have ha : 0 ≤ 1 - s ^ 4 := by linarith
  set w := (1 - s ^ 4) ^ (-(1 / 2 : ℝ))
  have hw0 : 0 ≤ w := Real.rpow_nonneg ha _
  have hw_le : w ≤ 3 / 2 := by
    have h1 : w ≤ (4 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
    have h2 : (4 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) = 3 / 2 := by
      have h49 : (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h49, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hw3 : (1 - s ^ 4) ^ (-(3 / 2 : ℝ)) = w ^ 3 := rpow_neg_half_pow ha 3
  have hw5 : (1 - s ^ 4) ^ (-(5 / 2 : ℝ)) = w ^ 5 := rpow_neg_half_pow ha 5
  have hw7 : (1 - s ^ 4) ^ (-(7 / 2 : ℝ)) = w ^ 7 := rpow_neg_half_pow ha 7
  have hid : 2 * uFun s * dduFun s - duFun s ^ 2 =
      60 * s ^ 4 * w ^ 5 + 60 * s ^ 10 * w ^ 8 + 120 * s ^ 14 * w ^ 10 +
      12 * s ^ 8 * w ^ 7 * (10 - 3 * s ^ 2 * w ^ 3) := by
    unfold uFun dduFun duFun
    rw [hw3, hw5, hw7]
    ring
  rw [hid]
  have hw3_le : w ^ 3 ≤ (3 / 2) ^ 3 := pow_le_pow_left₀ hw0 hw_le 3
  have hsw : 0 ≤ 10 - 3 * s ^ 2 * w ^ 3 := by
    have : s ^ 2 * w ^ 3 ≤ (3 / 4) * (3 / 2) ^ 3 :=
      mul_le_mul hs2 hw3_le (by positivity) (by norm_num)
    linarith
  positivity

/-- `e(2^{-1/4}) = 2√2` (`(M)` Lemma 10.3(iii), l. 3340). -/
theorem eFun_s0 : eFun s0 = 2 * Real.sqrt 2 := by
  unfold eFun
  have h1 : 1 - s0 ^ 4 = s0 ^ 4 := by linarith [s0_pow_four]
  have h2 : (s0 ^ 4) ^ (-(3 / 2 : ℝ)) = (s0 ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast s0 4, ← Real.rpow_mul s0_nonneg]
    have he : ((4 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((6 : ℕ) : ℝ) := by norm_num
    rw [he, Real.rpow_neg s0_nonneg, Real.rpow_natCast]
  have hs6 : s0 ^ 6 ≠ 0 := pow_ne_zero 6 s0_pos.ne'
  rw [h1, h2, mul_inv_cancel₀ hs6, (by norm_num : (1 : ℝ) + 1 = 2)]

/-- For any `z_-, z_+ ∈ (-1, 1)`, the half-gap `|F(z_+) - F(z_-)| / 2` lies in the range `F([0, 1))`
(`(M)` Lemma 10.8 proof, l. 3508). -/
theorem exists_F_eq_half_gap {zm zp : ℝ} (hzm : |zm| < 1) (hzp : |zp| < 1) :
    ∃ x0 ∈ Ico (0 : ℝ) 1, F x0 = |F zp - F zm| / 2 := by
  set b := max |zm| |zp|
  have hb0 : 0 ≤ b := le_max_of_le_left (abs_nonneg zm)
  have hb1 : b < 1 := max_lt hzm hzp
  have hb_mem : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hb1⟩
  have hnb_mem : -b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hzm_mem : zm ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hzm
  have hzp_mem : zp ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hzp
  have hzm_le : |zm| ≤ b := le_max_left _ _
  have hzp_le : |zp| ≤ b := le_max_right _ _
  have hFm_hi : F zm ≤ F b := F_strictMonoOn.monotoneOn hzm_mem hb_mem (le_of_max_le_left hzm_le)
  have hFm_lo : -F b ≤ F zm := by
    rw [← F_odd (abs_lt.mpr hb_mem)]
    exact F_strictMonoOn.monotoneOn hnb_mem hzm_mem (by linarith [(abs_le.mp hzm_le).1])
  have hFp_hi : F zp ≤ F b := F_strictMonoOn.monotoneOn hzp_mem hb_mem (le_of_max_le_left hzp_le)
  have hFp_lo : -F b ≤ F zp := by
    rw [← F_odd (abs_lt.mpr hb_mem)]
    exact F_strictMonoOn.monotoneOn hnb_mem hzp_mem (by linarith [(abs_le.mp hzp_le).1])
  have hgap : |F zp - F zm| / 2 ∈ Icc (F 0) (F b) := by
    rw [F_zero]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ two_pos, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn F (Icc 0 b) :=
    fun x hx => (hasDerivAt_F (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2,
      hb1]⟩)).continuousAt.continuousWithinAt
  obtain ⟨x0, hx0, hFx0⟩ := intermediate_value_Icc hb0 hcont hgap
  exact ⟨x0, ⟨hx0.1, lt_of_le_of_lt hx0.2 hb1⟩, hFx0⟩

/-! ## Lemma 10.4: concavity of `w = 1/F'` (`(M)` l. 3376–3393) -/

private noncomputable def dwFun (x : ℝ) : ℝ :=
  -ddphi x / (2 * dphi x * dF x)

private noncomputable def ddwFun (x : ℝ) : ℝ :=
  (3 * ddphi x ^ 2 - 2 * dphi x * d3phi x) / (4 * dphi x ^ 2 * dF x)

private lemma hasDerivAt_wFun {x : ℝ} (hx : |x| < 1) : HasDerivAt wFun (dwFun x) x := by
  unfold wFun
  have hdF_ne : dF x ≠ 0 := (dF_pos hx).ne'
  have hsq : dF x ^ 2 = dphi x := Real.sq_sqrt (dphi_pos hx).le
  have hd : (0 * dF x - 1 * ddF x) / dF x ^ 2 = dwFun x := by
    unfold dwFun ddF
    rw [hsq]
    have hdphi_ne : dphi x ≠ 0 := (dphi_pos hx).ne'
    field_simp
    ring
  rw [← hd]
  exact (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_dF hx) hdF_ne

private lemma hasDerivAt_dwFun {x : ℝ} (hx : |x| < 1) : HasDerivAt dwFun (ddwFun x) x := by
  unfold dwFun
  have hdF_ne : dF x ≠ 0 := (dF_pos hx).ne'
  have hdphi_ne : dphi x ≠ 0 := (dphi_pos hx).ne'
  have hsq : dF x ^ 2 = dphi x := Real.sq_sqrt (dphi_pos hx).le
  have hd_denom : HasDerivAt (fun t => 2 * dphi t * dF t)
      (2 * ddphi x * dF x + 2 * dphi x * ddF x) x :=
    ((hasDerivAt_dphi hx).const_mul 2).mul (hasDerivAt_dF hx)
  have hd : (-d3phi x * (2 * dphi x * dF x) -
      -ddphi x * (2 * ddphi x * dF x + 2 * dphi x * ddF x)) /
      (2 * dphi x * dF x) ^ 2 = ddwFun x := by
    unfold ddwFun ddF
    field_simp
    linear_combination -4 * ddphi x ^ 2 * hsq
  rw [← hd]
  exact ((hasDerivAt_ddphi hx).neg).div hd_denom (by positivity)

/-- `w = 1 / F' = (φ')^{-1/2}` is concave on `(-1, 1)` (`(M)` Lemma 10.4, l. 3376). -/
theorem wFun_concaveOn : ConcaveOn ℝ (Ioo (-1) 1) wFun := by
  refine concaveOn_of_hasDerivAt2_nonpos (convex_Ioo (-1) 1)
    (fun _ hx => hasDerivAt_wFun (abs_lt.mpr hx))
    (fun _ hx => hasDerivAt_dwFun (abs_lt.mpr hx))
    (fun x hx => ?_)
  unfold ddwFun
  have hx' : |x| < 1 := abs_lt.mpr hx
  have hdF_pos : 0 < dF x := dF_pos hx'
  have hdphi_pos : 0 < dphi x := dphi_pos hx'
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hM : 0 ≤ sigmaM x := (sigmaM_pos hx').le
  have hP : 0 ≤ sigmaP x := (sigmaP_pos hx').le
  set u := sigmaM x ^ (-(1 / 2 : ℝ))
  set v := sigmaP x ^ (-(1 / 2 : ℝ))
  have hu0 : 0 ≤ u := Real.rpow_nonneg hM _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hP _
  have hu3 : sigmaM x ^ (-(3 / 2 : ℝ)) = u ^ 3 := rpow_neg_half_pow hM 3
  have hv3 : sigmaP x ^ (-(3 / 2 : ℝ)) = v ^ 3 := rpow_neg_half_pow hP 3
  have hu5 : sigmaM x ^ (-(5 / 2 : ℝ)) = u ^ 5 := rpow_neg_half_pow hM 5
  have hv5 : sigmaP x ^ (-(5 / 2 : ℝ)) = v ^ 5 := rpow_neg_half_pow hP 5
  have hu7 : sigmaM x ^ (-(7 / 2 : ℝ)) = u ^ 7 := rpow_neg_half_pow hM 7
  have hv7 : sigmaP x ^ (-(7 / 2 : ℝ)) = v ^ 7 := rpow_neg_half_pow hP 7
  have hid : 2 * dphi x * d3phi x - 3 * ddphi x ^ 2 =
      (3 * u ^ 10 + 30 * u ^ 7 * v ^ 3 + 54 * u ^ 5 * v ^ 5 + 30 * u ^ 3 * v ^ 7 + 3 * v ^ 10) /
        4096 := by
    unfold dphi ddphi d3phi
    rw [hu3, hv3, hu5, hv5, hu7, hv7]
    ring
  have hpos : 0 ≤ 2 * dphi x * d3phi x - 3 * ddphi x ^ 2 := by
    rw [hid]
    positivity
  linarith

/-! ## Lemma 10.5: nonnegativity of `Φ` and `K = M + Φ(M)` (`(M)` l. 3399–3411) -/

/-- `F(x)^2 ≤ x φ(x)` for `x ∈ [0, 1)` (`(M)` Lemma 10.5, l. 3407). -/
theorem F_sq_le_mul_phi {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : F x ^ 2 ≤ x * phi x := by
  rcases hx.1.eq_or_lt with rfl | hpos
  · rw [F_zero]
    norm_num
  · have hm : MonotoneOn (fun t => F x ^ 2 * t - 2 * F x * x * F t + x ^ 2 * phi t) (Icc 0 x) := by
      refine monotoneOn_of_hasDerivAt_nonneg
        (f' := fun t => F x ^ 2 * 1 - 2 * F x * x * dF t + x ^ 2 * dphi t)
        (convex_Icc 0 x) (fun t ht => ?_) (fun t ht => ?_)
      · have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
        exact (((hasDerivAt_id t).const_mul (F x ^ 2)).sub
          ((hasDerivAt_F ht').const_mul (2 * F x * x))).add
          ((hasDerivAt_phi ht').const_mul (x ^ 2))
      · have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
        have hsq : dF t ^ 2 = dphi t := Real.sq_sqrt (dphi_pos ht').le
        have hid : F x ^ 2 * 1 - 2 * F x * x * dF t + x ^ 2 * dphi t = (F x - x * dF t) ^ 2 := by
          rw [← hsq]
          ring
        rw [hid]
        exact sq_nonneg _
    have h0 := hm ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
    simp only [F_zero, phi_zero, mul_zero, sub_zero, add_zero] at h0
    have h1 : 0 ≤ x * (x * phi x - F x ^ 2) := by linarith
    have h2 := nonneg_of_mul_nonneg_right h1 hpos
    linarith

/-- `Φ(F(x)^2) = x φ(x) - F(x)^2 ≥ 0` for `x ∈ [0, 1)` (`(M)` Lemma 10.5, l. 3399). -/
theorem PhiF_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ PhiF x :=
  sub_nonneg.mpr (F_sq_le_mul_phi hx)

/-- `K(ρ) = M(ρ) + Φ(M(ρ))` (`(M)` Lemma 10.5, l. 3405). -/
theorem K_eq_M_add_PhiM (ρ : ℝ) : K ρ = M ρ + PhiM ρ := by
  unfold PhiM
  ring

/-! ## Properties of `PhiHat`, `Theta`, `R`, `Z`, `Gamma`, `Q`, `Xi±` (`(M)` Sections 10.4–10.5) -/

/-- `Φ̂(ρ, v) ≥ 0`. -/
theorem PhiHat_nonneg (ρ v : ℝ) : 0 ≤ PhiHat ρ v :=
  le_max_left 0 _

/-- `Φ̂(ρ, v) ≥ Φ(M(ρ)) + p_*(ρ) (v - M(ρ))`. -/
theorem PhiHat_ge_linear (ρ v : ℝ) : PhiM ρ + pstar ρ * (v - M ρ) ≤ PhiHat ρ v :=
  le_max_right 0 _

/-- `Φ̂(ρ, ·)` is convex on `ℝ` (`(M)` Lemma 10.9, l. 3525–3529). -/
theorem PhiHat_convexOn (ρ : ℝ) : ConvexOn ℝ univ (PhiHat ρ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, PhiHat]
  refine max_le (by positivity) ?_
  have hx := le_max_right 0 (PhiM ρ + pstar ρ * (x - M ρ))
  have hy := le_max_right 0 (PhiM ρ + pstar ρ * (y - M ρ))
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have hlin : PhiM ρ + pstar ρ * (a * x + b * y - M ρ) =
      a * (PhiM ρ + pstar ρ * (x - M ρ)) + b * (PhiM ρ + pstar ρ * (y - M ρ)) := by
    linear_combination (PhiM ρ - pstar ρ * M ρ) * hab.symm
  linarith

/-- `Φ̂(ρ, ·)` is nondecreasing when `p_*(ρ) ≥ 0` (`(M)` Lemma 10.9, l. 3525–3529). -/
theorem PhiHat_mono {ρ : ℝ} (hps : 0 ≤ pstar ρ) : Monotone (PhiHat ρ) := by
  intro a b hab
  unfold PhiHat
  exact max_le_max le_rfl (by nlinarith)

/-- From `Γ(ρ, y) ≥ 0` and `y ∈ [0, 1)`, `Φ̂(ρ, F(y)^2) ≤ Φ(F(y)^2) = y φ(y) - F(y)^2`
(`(M)` Lemma 10.9, (10.6), l. 3522–3558). -/
theorem PhiHat_F_sq_le_PhiF {ρ y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (hG : 0 ≤ Gamma ρ y) :
    PhiHat ρ (F y ^ 2) ≤ PhiF y := by
  unfold PhiHat
  refine max_le (PhiF_nonneg hy) ?_
  unfold Gamma PhiF at *
  linarith

/-- `Θ(ρ, -x) = Θ(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem Theta_even (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : Theta ρ (-x) = Theta ρ x := by
  unfold Theta
  rw [F_odd hx, neg_sq]

/-- `R(ρ, -x) = -R(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem R_odd (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : R ρ (-x) = -R ρ x := by
  unfold R
  rw [F_odd hx]
  ring

/-- `Z(ρ, -x) = Z(ρ, x)` (`(M)` l. 3645). -/
theorem Z_even (ρ x : ℝ) : Z ρ (-x) = Z ρ x := by
  unfold Z
  rw [D_neg]

/-- `P_0(ρ, -x) = P_0(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem P0_even (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : P0 ρ (-x) = P0 ρ x := by
  unfold P0
  rw [Theta_even ρ hx, R_odd ρ hx, Z_even, neg_sq]

/-- `ϖ(-x) = ϖ(x)` (`(M)` l. 3645). -/
theorem varpi_even (x : ℝ) : varpi (-x) = varpi x := by
  unfold varpi
  rw [abs_neg]

/-- `P_β(ρ, -x) = P_β(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem Pbeta_even (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : Pbeta ρ (-x) = Pbeta ρ x := by
  unfold Pbeta
  rw [Theta_even ρ hx, varpi_even, R_odd ρ hx, Z_even, neg_sq]

/-- `Q(ρ, -x) = Q(ρ, x)` for `|x| < 1` (`(M)` l. 3645). -/
theorem Q_even (ρ : ℝ) {x : ℝ} (hx : |x| < 1) : Q ρ (-x) = Q ρ x := by
  unfold Q Qw
  rw [Theta_even ρ hx, varpi_even, R_odd ρ hx, Z_even, neg_sq]

/-- `Θ(ρ, ρ) = 0` (`(M)` l. 3645). -/
theorem Theta_self (ρ : ℝ) : Theta ρ ρ = 0 := by
  unfold Theta M
  ring

/-- `R(ρ, ρ) = 0` for `ρ ≠ 0` (`(M)` l. 3645). -/
theorem R_self {ρ : ℝ} (hρ : ρ ≠ 0) : R ρ ρ = 0 := by
  unfold R alpha
  rw [div_mul_cancel₀ _ hρ, sub_self]

/-- `Z(ρ, ρ) = 0` (`(M)` l. 3645). -/
theorem Z_self (ρ : ℝ) : Z ρ ρ = 0 := by
  unfold Z
  ring

/-- `Γ(ρ, ρ) = 0` (`(M)` l. 3536). -/
theorem Gamma_self (ρ : ℝ) : Gamma ρ ρ = 0 := by
  unfold Gamma PhiM K M
  ring

/-- `Γ'(ρ, ρ) = 0` for `ρ ∈ (0, 1)` (`(M)` l. 3536). -/
theorem Gamma1_self {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : Gamma1 ρ ρ = 0 := by
  have hdM : dM ρ ≠ 0 := by
    unfold dM
    have hF := F_pos hρ
    have hdF := dF_pos (abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩)
    positivity
  have hTh : Theta1 ρ = dM ρ := rfl
  unfold Gamma1 pstar
  rw [hTh, add_sub_cancel, div_mul_cancel₀ _ hdM]
  ring

/-- `Q_w(ρ, ρ) = 0` for `ρ ≠ 0` (`(M)` l. 3657). -/
theorem Qw_self (w : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : Qw w ρ ρ = 0 := by
  unfold Qw
  rw [Theta_self, R_self hρ, Z_self]
  ring

/-- `Q_w'(ρ, ρ) = 0` for `ρ ∈ (0, 1)` (`(M)` l. 3658). -/
theorem Qw1_self (w : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : Qw1 w ρ ρ = 0 := by
  have hphi : phi ρ ≠ 0 := (phi_pos hρ).ne'
  unfold Qw1
  rw [Theta_self, R_self hρ.1.ne']
  unfold Theta1 Z1 lam dM
  field_simp
  ring

/-- `Ξ_+(ρ, ρ) = 0` for `ρ ≠ 0` (`(M)` l. 3694). -/
theorem XiMinus_self {ρ : ℝ} (hρ : ρ ≠ 0) : XiMinus ρ ρ = 0 := by
  unfold XiMinus
  rw [Theta_self, R_self hρ]
  ring

/-- `Ξ_-(ρ, ρ) = 0` for `ρ ≠ 0` (`(M)` l. 3694). -/
theorem XiPlus_self {ρ : ℝ} (hρ : ρ ≠ 0) : XiPlus ρ ρ = 0 := by
  unfold XiPlus
  rw [Theta_self, R_self hρ]
  ring

/-! ## `x`-derivatives and `ρ`-derivatives (`(C)` l. 536–551) -/

private lemma hasDerivAt_Theta (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Theta ρ) (Theta1 x) x := by
  unfold Theta
  have hd : ((2 : ℕ) : ℝ) * F x ^ (2 - 1) * dF x = Theta1 x := by
    unfold Theta1
    norm_num
  rw [← hd]
  exact ((hasDerivAt_F hx).pow 2).sub_const (M ρ)

private lemma hasDerivAt_Theta1 {x : ℝ} (hx : |x| < 1) :
    HasDerivAt Theta1 (Theta2 x) x := by
  unfold Theta1
  have hsq : dF x ^ 2 = dphi x := Real.sq_sqrt (dphi_pos hx).le
  have hd : 2 * dF x * dF x + 2 * F x * ddF x = Theta2 x := by
    unfold Theta2
    linear_combination 2 * hsq
  rw [← hd]
  exact ((hasDerivAt_F hx).const_mul 2).mul (hasDerivAt_dF hx)

private lemma hasDerivAt_R (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (R ρ) (R1 ρ x) x := by
  unfold R
  have hd : dF x - alpha ρ * 1 = R1 ρ x := by
    unfold R1
    ring
  rw [← hd]
  exact (hasDerivAt_F hx).sub ((hasDerivAt_id x).const_mul (alpha ρ))

private lemma hasDerivAt_R1 (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (R1 ρ) (ddF x) x := by
  unfold R1
  exact (hasDerivAt_dF hx).sub_const (alpha ρ)

private lemma hasDerivAt_Z (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Z ρ) (Z1 ρ x) x := by
  unfold Z
  have hd : lam ρ * (-phi x) = Z1 ρ x := by
    unfold Z1
    ring
  rw [← hd]
  exact ((hasDerivAt_D hx).sub_const (Spec.D ρ)).const_mul (lam ρ)

private lemma hasDerivAt_Z1 (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Z1 ρ) (Z2 ρ x) x := by
  unfold Z1 Z2
  exact (hasDerivAt_phi hx).const_mul (-lam ρ)

/-- `(Γ(ρ, ·))'(y) = Gamma1 ρ y` on `(-1, 1)` (`(M)` l. 3536). -/
theorem hasDerivAt_Gamma (ρ : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (Gamma ρ) (Gamma1 ρ y) y := by
  unfold Gamma
  have hd : 1 * phi y + y * dphi y - (1 + pstar ρ) * (((2 : ℕ) : ℝ) * F y ^ (2 - 1) * dF y) =
      Gamma1 ρ y := by
    unfold Gamma1 Theta1
    norm_num
  rw [← hd]
  exact ((((hasDerivAt_id y).mul (hasDerivAt_phi hy)).sub
    (((hasDerivAt_F hy).pow 2).const_mul (1 + pstar ρ))).sub_const (PhiM ρ)).add_const
    (pstar ρ * M ρ)

/-- `(Γ'(ρ, ·))'(y) = Gamma2 ρ y` on `(-1, 1)` (`(M)` l. 3537). -/
theorem hasDerivAt_Gamma1 (ρ : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (Gamma1 ρ) (Gamma2 ρ y) y := by
  unfold Gamma1
  have hd : dphi y + (1 * dphi y + y * ddphi y) - (1 + pstar ρ) * Theta2 y = Gamma2 ρ y := by
    unfold Gamma2
    ring
  rw [← hd]
  exact ((hasDerivAt_phi hy).add ((hasDerivAt_id y).mul (hasDerivAt_dphi hy))).sub
    ((hasDerivAt_Theta1 hy).const_mul (1 + pstar ρ))

/-- `(l_M(ρ, ·))'(y) = p_*(ρ) Θ'(y)` on `(-1, 1)` (`continuation.py` l. 169). -/
theorem hasDerivAt_lM (ρ : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (lM ρ) (pstar ρ * Theta1 y) y := by
  unfold lM
  exact ((hasDerivAt_Theta ρ hy).const_mul (pstar ρ)).const_add (PhiM ρ)

/-- `(P_0(ρ, ·))'(x) = P01 ρ x` on `(-1, 1)` (`continuation.py` l. 171). -/
theorem hasDerivAt_P0 (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (P0 ρ) (P01 ρ x) x := by
  unfold P0
  have hd : Theta1 x - ((2 : ℕ) : ℝ) * R ρ x ^ (2 - 1) * R1 ρ x + Z1 ρ x = P01 ρ x := by
    unfold P01
    norm_num
  rw [← hd]
  exact ((hasDerivAt_Theta ρ hx).sub ((hasDerivAt_R ρ hx).pow 2)).add (hasDerivAt_Z ρ hx)

/-- `(Q_w(ρ, ·))'(x) = Qw1 w ρ x` on `(-1, 1)` (`continuation.py` l. 152). -/
theorem hasDerivAt_Qw (w ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Qw w ρ) (Qw1 w ρ x) x := by
  unfold Qw
  have hd : Theta1 x - w * (((2 : ℕ) : ℝ) * R ρ x ^ (2 - 1) * R1 ρ x) + Z1 ρ x -
      (C0 : ℝ) * (((2 : ℕ) : ℝ) * Theta ρ x ^ (2 - 1) * Theta1 x) = Qw1 w ρ x := by
    unfold Qw1
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_Theta ρ hx).sub (((hasDerivAt_R ρ hx).pow 2).const_mul w)).add
    (hasDerivAt_Z ρ hx)).sub (((hasDerivAt_Theta ρ hx).pow 2).const_mul (C0 : ℝ))

/-- `(Q_w'(ρ, ·))'(x) = Qw2 w ρ x` on `(-1, 1)` (`continuation.py` l. 154–155). -/
theorem hasDerivAt_Qw1 (w ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (Qw1 w ρ) (Qw2 w ρ x) x := by
  unfold Qw1
  have hd : Theta2 x - (2 * w * R1 ρ x * R1 ρ x + 2 * w * R ρ x * ddF x) + Z2 ρ x -
      (2 * (C0 : ℝ) * Theta1 x * Theta1 x + 2 * (C0 : ℝ) * Theta ρ x * Theta2 x) = Qw2 w ρ x := by
    unfold Qw2
    ring
  rw [← hd]
  exact (((hasDerivAt_Theta1 hx).sub
    (((hasDerivAt_R ρ hx).const_mul (2 * w)).mul (hasDerivAt_R1 ρ hx))).add
    (hasDerivAt_Z1 ρ hx)).sub
    (((hasDerivAt_Theta ρ hx).const_mul (2 * (C0 : ℝ))).mul (hasDerivAt_Theta1 hx))

/-- `(Ξ_+(ρ, ·))'(x) = XiMinus1 ρ x` on `(-1, 1)` (`continuation.py` l. 157). -/
theorem hasDerivAt_XiMinus (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (XiMinus ρ) (XiMinus1 ρ x) x := by
  unfold XiMinus XiMinus1
  exact ((hasDerivAt_Theta ρ hx).const_mul (k0 : ℝ)).sub (hasDerivAt_R ρ hx)

/-- `(Ξ_-(ρ, ·))'(x) = XiPlus1 ρ x` on `(-1, 1)` (`continuation.py` l. 159). -/
theorem hasDerivAt_XiPlus (ρ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (XiPlus ρ) (XiPlus1 ρ x) x := by
  unfold XiPlus XiPlus1
  exact ((hasDerivAt_Theta ρ hx).const_mul (k0 : ℝ)).add (hasDerivAt_R ρ hx)

/-- `M'(ρ) = dM ρ` on `(0, 1)` (`continuation.py` l. 91). -/
theorem hasDerivAt_M {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt M (dM ρ) ρ := by
  unfold M
  have hd : ((2 : ℕ) : ℝ) * F ρ ^ (2 - 1) * dF ρ = dM ρ := by
    unfold dM
    norm_num
  rw [← hd]
  exact (hasDerivAt_F (abs_lt_one_of_mem_Ioo hρ)).pow 2

private lemma dM_pos {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : 0 < dM ρ := by
  unfold dM
  have hF := F_pos hρ
  have hdF := dF_pos (abs_lt_one_of_mem_Ioo hρ)
  positivity

/-- `(Φ(M))'(ρ) = p_*(ρ) M'(ρ)` on `(0, 1)` (`(C)` l. 545). -/
theorem hasDerivAt_PhiM {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt PhiM (dPhiM ρ) ρ := by
  unfold PhiM K
  have hdM : dM ρ ≠ 0 := (dM_pos hρ).ne'
  have hd : (1 * phi ρ + ρ * dphi ρ) - dM ρ = dPhiM ρ := by
    unfold dPhiM pstar
    field_simp
  rw [← hd]
  exact ((hasDerivAt_id ρ).mul (hasDerivAt_phi (abs_lt_one_of_mem_Ioo hρ))).sub (hasDerivAt_M hρ)

/-- `(p_*)'(ρ) = dpstar ρ` on `(0, 1)` (`continuation.py` l. 93–94). -/
theorem hasDerivAt_pstar {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt pstar (dpstar ρ) ρ := by
  unfold pstar
  have hdM : dM ρ ≠ 0 := (dM_pos hρ).ne'
  have hρ' := abs_lt_one_of_mem_Ioo hρ
  have hdM_deriv : HasDerivAt dM (Theta2 ρ) ρ := hasDerivAt_Theta1 hρ'
  have hd : ((dphi ρ + (1 * dphi ρ + ρ * ddphi ρ)) * dM ρ -
      (phi ρ + ρ * dphi ρ) * Theta2 ρ) / dM ρ ^ 2 = dpstar ρ := by
    unfold dpstar pstar Theta2
    field_simp
    ring
  rw [← hd]
  exact (((hasDerivAt_phi hρ').add ((hasDerivAt_id ρ).mul (hasDerivAt_dphi hρ'))).div
    hdM_deriv hdM).sub_const 1

/-- `α'(ρ) = dalpha ρ` on `(0, 1)` (`continuation.py` l. 98). -/
theorem hasDerivAt_alpha {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt alpha (dalpha ρ) ρ :=
  hasDerivAt_alpha_aux hρ

/-- `λ'(ρ) = dlam ρ` on `(0, 1)` (`continuation.py` l. 96). -/
theorem hasDerivAt_lam {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : HasDerivAt lam (dlam ρ) ρ := by
  unfold lam
  have hphi : phi ρ ≠ 0 := (phi_pos hρ).ne'
  have hρ' := abs_lt_one_of_mem_Ioo hρ
  have hdM_deriv : HasDerivAt dM (Theta2 ρ) ρ := hasDerivAt_Theta1 hρ'
  have hd : (Theta2 ρ * phi ρ - dM ρ * dphi ρ) / phi ρ ^ 2 = dlam ρ := by
    unfold dlam lam Theta2
    field_simp
  rw [← hd]
  exact hdM_deriv.div (hasDerivAt_phi hρ') hphi

/-- Exact cancellation `∂_ρ Γ(ρ, y) = -p_*'(ρ) Θ(ρ, y)` on `(0, 1)` (`(C)` l. 537). -/
theorem hasDerivAt_Gamma_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun r => Gamma r y) (dGammaRho ρ y) ρ := by
  unfold Gamma
  have hd : 0 - dpstar ρ * F y ^ 2 - dPhiM ρ + (dpstar ρ * M ρ + pstar ρ * dM ρ) =
      dGammaRho ρ y := by
    unfold dGammaRho dPhiM Theta
    ring
  rw [← hd]
  exact ((((hasDerivAt_const ρ (y * phi y)).sub
    (((hasDerivAt_pstar hρ).const_add 1).mul_const (F y ^ 2))).sub
    (hasDerivAt_PhiM hρ)).add ((hasDerivAt_pstar hρ).mul (hasDerivAt_M hρ)))

/-- Exact cancellation `∂_ρ l_M(ρ, y) = p_*'(ρ) Θ(ρ, y)` on `(0, 1)` (`(C)` l. 538). -/
theorem hasDerivAt_lM_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun r => lM r y) (dlMRho ρ y) ρ := by
  unfold lM Theta
  have hd : dPhiM ρ + (dpstar ρ * (F y ^ 2 - M ρ) + pstar ρ * (0 - dM ρ)) = dlMRho ρ y := by
    unfold dlMRho dPhiM Theta
    ring
  rw [← hd]
  exact (hasDerivAt_PhiM hρ).add
    ((hasDerivAt_pstar hρ).mul ((hasDerivAt_const ρ (F y ^ 2)).sub (hasDerivAt_M hρ)))

private lemma hasDerivAt_Theta_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => Theta r x) (-dM ρ) ρ := by
  unfold Theta
  have hd : 0 - dM ρ = -dM ρ := by ring
  rw [← hd]
  exact (hasDerivAt_const ρ (F x ^ 2)).sub (hasDerivAt_M hρ)

private lemma hasDerivAt_R_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => R r x) (-dalpha ρ * x) ρ := by
  unfold R
  have hd : 0 - dalpha ρ * x = -dalpha ρ * x := by ring
  rw [← hd]
  exact (hasDerivAt_const ρ (F x)).sub ((hasDerivAt_alpha hρ).mul_const x)

private lemma hasDerivAt_Z_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => Z r x) (dlam ρ * (Spec.D x - Spec.D ρ) + dM ρ) ρ := by
  unfold Z
  have hphi : phi ρ ≠ 0 := (phi_pos hρ).ne'
  have hd : dlam ρ * (Spec.D x - Spec.D ρ) + lam ρ * (0 - -phi ρ) =
      dlam ρ * (Spec.D x - Spec.D ρ) + dM ρ := by
    unfold lam
    field_simp
    ring
  rw [← hd]
  exact (hasDerivAt_lam hρ).mul
    ((hasDerivAt_const ρ (Spec.D x)).sub (hasDerivAt_D (abs_lt_one_of_mem_Ioo hρ)))

/-- Exact cancellation `∂_ρ Q_w(ρ, x) = 2 w R α' x + λ' (D(x) - D(ρ)) + 2 C_0 Θ M'` on `(0, 1)`
(`(C)` l. 541–542). -/
theorem hasDerivAt_Qw_rho (w : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => Qw w r x) (dQwRho w ρ x) ρ := by
  unfold Qw
  have hd : -dM ρ - w * (((2 : ℕ) : ℝ) * R ρ x ^ (2 - 1) * (-dalpha ρ * x)) +
      (dlam ρ * (Spec.D x - Spec.D ρ) + dM ρ) -
      (C0 : ℝ) * (((2 : ℕ) : ℝ) * Theta ρ x ^ (2 - 1) * (-dM ρ)) = dQwRho w ρ x := by
    unfold dQwRho
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_Theta_rho hρ x).sub
    (((hasDerivAt_R_rho hρ x).pow 2).const_mul w)).add
    (hasDerivAt_Z_rho hρ x)).sub
    (((hasDerivAt_Theta_rho hρ x).pow 2).const_mul (C0 : ℝ))

/-- Partial `ρ`-derivative of `P_0(ρ, x) - Φ(M(ρ))/π_0` on `(0, 1)` (`continuation.py` l. 187–188).
-/
theorem hasDerivAt_P_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => P0 r x - PhiM r / (pi0 : ℝ)) (dPRho ρ x) ρ := by
  unfold P0
  have hd : -dM ρ - ((2 : ℕ) : ℝ) * R ρ x ^ (2 - 1) * (-dalpha ρ * x) +
      (dlam ρ * (Spec.D x - Spec.D ρ) + dM ρ) - dPhiM ρ / (pi0 : ℝ) = dPRho ρ x := by
    unfold dPRho
    norm_num
    ring
  rw [← hd]
  exact (((hasDerivAt_Theta_rho hρ x).sub ((hasDerivAt_R_rho hρ x).pow 2)).add
    (hasDerivAt_Z_rho hρ x)).sub ((hasDerivAt_PhiM hρ).div_const (pi0 : ℝ))

/-- Partial `ρ`-derivative of `Ξ_+(ρ, x)` on `(0, 1)` (`continuation.py` l. 190). -/
theorem hasDerivAt_XiMinus_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => XiMinus r x) (dXiMinusRho ρ x) ρ := by
  unfold XiMinus
  have hd : (k0 : ℝ) * (-dM ρ) - (-dalpha ρ * x) = dXiMinusRho ρ x := by
    unfold dXiMinusRho
    ring
  rw [← hd]
  exact ((hasDerivAt_Theta_rho hρ x).const_mul (k0 : ℝ)).sub (hasDerivAt_R_rho hρ x)

/-- Partial `ρ`-derivative of `Ξ_-(ρ, x)` on `(0, 1)` (`continuation.py` l. 192). -/
theorem hasDerivAt_XiPlus_rho {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun r => XiPlus r x) (dXiPlusRho ρ x) ρ := by
  unfold XiPlus
  have hd : (k0 : ℝ) * (-dM ρ) + (-dalpha ρ * x) = dXiPlusRho ρ x := by
    unfold dXiPlusRho
    ring
  rw [← hd]
  exact ((hasDerivAt_Theta_rho hρ x).const_mul (k0 : ℝ)).add (hasDerivAt_R_rho hρ x)

end QStab.Cont
