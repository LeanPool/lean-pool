/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-! Local Target Log for the selected C153 scope. -/

@[expose] public section


open Complex Set Filter
open scoped Topology

namespace C153.LocalTargetLog

/-- The canonical local domain where an analytic normalized target has its
principal logarithm. No zero-free annulus or global winding claim is made. -/
def logDomain (T : ℂ → ℂ) : Set ℂ :=
  {z | AnalyticAt ℂ T z ∧ T z ∈ slitPlane}

theorem one_mem_logDomain {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 1) (hT1 : T 1 = 1) :
    (1 : ℂ) ∈ logDomain T := by
  exact ⟨hT, by simpa only [hT1] using (one_mem_slitPlane : (1 : ℂ) ∈ slitPlane)⟩

theorem logDomain_mem_nhds {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 1) (hT1 : T 1 = 1) :
    logDomain T ∈ 𝓝 (1 : ℂ) := by
  have hslit : T ⁻¹' slitPlane ∈ 𝓝 (1 : ℂ) := by
    exact hT.continuousAt (isOpen_slitPlane.mem_nhds
      (by simpa only [hT1] using (one_mem_slitPlane : (1 : ℂ) ∈ slitPlane)))
  exact Filter.inter_mem hT.eventually_analyticAt hslit

theorem analyticOnNhd_log {T : ℂ → ℂ} :
    AnalyticOnNhd ℂ (fun z => Complex.log (T z)) (logDomain T) := by
  intro z hz
  exact hz.1.clog hz.2

theorem log_one {T : ℂ → ℂ} (hT1 : T 1 = 1) :
    Complex.log (T 1) = 0 := by simp [hT1]

theorem exp_log_eq_target {T : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ logDomain T) :
    Complex.exp (Complex.log (T z)) = T z := by
  exact Complex.exp_log (slitPlane_ne_zero hz.2)

/-- The exact noisy-shift target of DRE1, with real diffusion parameter. -/
noncomputable def noisyShiftTarget (D : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp ((D : ℂ) * (z + z ^ (-1 : ℤ) - 2))

theorem noisyShiftTarget_one (D : ℝ) : noisyShiftTarget D 1 = 1 := by
  norm_num [noisyShiftTarget]

theorem noisyShiftTarget_analyticAt_one (D : ℝ) :
    AnalyticAt ℂ (noisyShiftTarget D) 1 := by
  have hz : AnalyticAt ℂ (fun z : ℂ => z) 1 := analyticAt_id
  have hzi : AnalyticAt ℂ (fun z : ℂ => z ^ (-1 : ℤ)) 1 := hz.zpow (by norm_num)
  have hsum : AnalyticAt ℂ (fun z : ℂ => z + z ^ (-1 : ℤ) - 2) 1 :=
    (hz.add hzi).sub analyticAt_const
  have harg : AnalyticAt ℂ (fun z : ℂ => (D : ℂ) * (z + z ^ (-1 : ℤ) - 2)) 1 :=
    analyticAt_const.mul hsum
  exact hz.mul harg.cexp

theorem noisyShift_logDomain_mem_nhds (D : ℝ) :
    logDomain (noisyShiftTarget D) ∈ 𝓝 (1 : ℂ) :=
  logDomain_mem_nhds (noisyShiftTarget_analyticAt_one D) (noisyShiftTarget_one D)

theorem noisyShift_analyticOnNhd_log (D : ℝ) :
    AnalyticOnNhd ℂ (fun z => Complex.log (noisyShiftTarget D z))
      (logDomain (noisyShiftTarget D)) := analyticOnNhd_log

/-- DRE1's displayed local logarithm for the exact noisy-shift target. -/
noncomputable def noisyShiftBranch (D : ℝ) (z : ℂ) : ℂ :=
  Complex.log z + (D : ℂ) * (z + z ^ (-1 : ℤ) - 2)

theorem noisyShiftBranch_one (D : ℝ) : noisyShiftBranch D 1 = 0 := by
  norm_num [noisyShiftBranch]

theorem noisyShiftBranch_analyticOnNhd (D : ℝ) :
    AnalyticOnNhd ℂ (noisyShiftBranch D) slitPlane := by
  intro z hz
  have hid : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  have hpow : AnalyticAt ℂ (fun w : ℂ => w ^ (-1 : ℤ)) z :=
    hid.zpow (slitPlane_ne_zero hz)
  have hsum : AnalyticAt ℂ (fun w : ℂ => w + w ^ (-1 : ℤ) - 2) z :=
    (hid.add hpow).sub analyticAt_const
  have harg : AnalyticAt ℂ
      (fun w : ℂ => (D : ℂ) * (w + w ^ (-1 : ℤ) - 2)) z :=
    analyticAt_const.mul hsum
  exact (hid.clog hz).add harg

theorem exp_noisyShiftBranch_eq_target (D : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (noisyShiftBranch D z) = noisyShiftTarget D z := by
  simp [noisyShiftBranch, noisyShiftTarget, Complex.exp_add, Complex.exp_log hz]




end C153.LocalTargetLog
