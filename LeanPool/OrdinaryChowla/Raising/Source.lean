/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Source
public import LeanPool.OrdinaryChowla.Raising.Appendix

/-! # The inverse-length dictionaries of a fixed source -/

@[expose] public section
noncomputable section
open Filter
open Real (log)

namespace Chowla.Direct

theorem SourceBounds.waveNets {s : ℕ} {A : Wave.Source} (h : SourceBounds s A) :
    Raise.WaveNets A.system := by
  obtain ⟨C, hC, hnet⟩ := h.atomNet
  refine ⟨A.relative, 3 * C, by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 1] with n hn hl
  have hm : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le hm
  obtain ⟨D, hD, hd, hw, hcov⟩ := hnet n hn (n : ℝ)⁻¹ (by positivity)
    (inv_le_one_of_one_le₀ hm)
  refine ⟨D, hD, hd.trans ?_, hw, hcov⟩
  rw [size, one_div, inv_inv, Real.log_mul (by norm_num) hp.ne']
  have hl' := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  linarith [mul_le_mul_of_nonneg_left hl hC.le, mul_nonneg hC.le hl']

end Chowla.Direct
