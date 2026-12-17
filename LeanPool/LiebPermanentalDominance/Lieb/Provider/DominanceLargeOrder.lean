/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent

import LeanPool.LiebPermanentalDominance.Lieb.Assembly.CertifiedEngine0431
import LeanPool.LiebPermanentalDominance.Lieb.Assembly.ExplicitDominance
import LeanPool.LiebPermanentalDominance.Lieb.Basic.ImmanantAPI
import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl
import LeanPool.LiebPermanentalDominance.Lieb.Spike.SharpNaruseSpike0431

/-!
# Provider for `Lieb.normImmanant_le_permanent_of_ge_10_132`

Assembles the sharp bounded-box reduction (`ExplicitDominance.exists_sharpBoundedBox_violation`),
the 21-band certified explicit-order engine (`CertifiedEngine0431.no_boundedBox_violation_10_132`),
and the height-parametrized Naruse spike bound (`SharpNaruseSpike0431`) to prove
`Lieb.Provider.normImmanant_le_permanent_of_ge_10_132`, proving
`Lieb/Frozen/DominanceLargeOrder.lean`.
-/

public section

namespace Lieb.Provider

open scoped ComplexOrder

/-- Provider theorem for the frozen explicit large-order anchor
`Lieb.normImmanant_le_permanent_of_ge_10_132`. -/
theorem normImmanant_le_permanent_of_ge_10_132 :
    ∀ n : ℕ, 10 ^ 132 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re := by
  intro n hn A hA p
  have hperim : A.permanent.im = 0 := by
    have h := Lieb.normImmanant_im_eq_zero_of_posSemidef (Nat.Partition.indiscrete n) hA
    rwa [Lieb.normImmanant_indiscrete] at h
  refine ⟨Lieb.normImmanant_im_eq_zero_of_posSemidef p hA, hperim, ?_⟩
  by_cases hz : ∃ i, A i i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Lieb.normImmanant_eq_zero_of_posSemidef_diag_eq_zero p hA hi,
      Lieb.permanent_eq_zero_of_posSemidef_diag_eq_zero hA hi]
  · obtain ⟨B, c, hB, hBdiag, hc, himm, hper⟩ :=
      Lieb.psd_reduction_to_corr hA fun i h => hz ⟨i, h⟩
    rw [himm p, hper, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hn1 : 1 ≤ n := le_trans (by norm_num) hn
    have hn10 : 10 ^ 10 ≤ n := le_trans (by norm_num) hn
    obtain ⟨q, hsq, hrow, hWh, _hW_sqrt, hq_gt⟩ :=
      Lieb.exists_sharpBoundedBox_violation hn1 hB ⟨p, hlt⟩
    have hle := Lieb.no_boundedBox_violation_10_132 hn hB hBdiag q hsq hrow hWh
      (fun Q hQ hQk => Lieb.normImmanant_one_add_spike_le_0431 hn10 q rfl hsq hrow hWh Q hQ hQk)
    exact not_lt.mpr hle hq_gt

end Lieb.Provider
