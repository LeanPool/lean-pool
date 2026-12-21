/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
public import Mathlib.Data.Rat.Floor
import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.BoundaryCoeff
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rescaled Volterra block

The site of `z` is `ubSite r t z = ⌊r²t + rz⌋`. The geometric power `Q^m` without its gauge and
divided by `r^{m−1}` (`ubVolt`) satisfies `0 ≤ ubVolt ≤ e^{c(z − z')}` for `c ≥ 1`, with no loss
from
the rounding, and converges to `∂^{−m}(z, z')` at every pair of points.
-/

public section

open Filter
open scoped Topology

namespace KPZIdentification.RBM.UniformBound

open KPZDirectedLandscape KPZIdentification.RBM.Formula

/-- The lattice site of the rescaled position `z`. -/
@[expose] noncomputable def ubSite (r t z : ℝ) : ℤ := ⌊r ^ 2 * t + r * z⌋

theorem ubSite_le {r : ℝ} (hr : 0 < r) (t z : ℝ) : ((ubSite r t z : ℝ) - r ^ 2 * t) / r ≤ z := by
  rw [div_le_iff₀ hr]
  have := Int.floor_le (r ^ 2 * t + r * z)
  unfold ubSite
  linarith

theorem lt_ubSite {r : ℝ} (hr : 0 < r) (t z : ℝ) :
    z - 1 / r < ((ubSite r t z : ℝ) - r ^ 2 * t) / r := by
  rw [lt_div_iff₀ hr, sub_mul, one_div, inv_mul_cancel₀ hr.ne']
  have := Int.lt_floor_add_one (r ^ 2 * t + r * z)
  unfold ubSite
  linarith

theorem tendsto_ubSite {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (t z : ℝ) :
    Tendsto (fun κ => ((ubSite (r κ) t z : ℝ) - r κ ^ 2 * t) / r κ) atTop (𝓝 z) := by
  have h : Tendsto (fun κ => z - 1 / r κ) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).sub (hr.const_div_atTop 1)
  have hpos := hr.eventually_gt_atTop 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (hpos.mono fun κ hκ => (lt_ubSite hκ t z).le) (hpos.mono fun κ hκ => ubSite_le hκ t z)

/-- The rescaled geometric power. -/
@[expose] noncomputable def ubVolt (r : ℝ) (m : ℕ) (x x' : ℤ) : ℝ :=
  (r ^ (m - 1))⁻¹ * ((2 : ℝ) ^ (x - x') * TASEP.qPower m x x')

private theorem ubVolt_eq {m : ℕ} (hm : 1 ≤ m) (r : ℝ) (x x' : ℤ) :
    ubVolt r m x x' = if (m : ℤ) ≤ x - x' then ubBasis r (m - 1) (x - x' - 1) else 0 := by
  unfold ubVolt TASEP.qPower ubBasis
  rw [ite_eq_right (by omega)]
  split_ifs
  · rw [← mul_assoc ((2 : ℝ) ^ (x - x')), ← zpow_add₀ two_ne_zero, show x - x' + (x' - x) = 0 by
    ring,
      zpow_zero, one_mul]
  · rw [mul_zero, mul_zero]

theorem ubVolt_bound {r c : ℝ} (hr : 0 < r) (hc : 1 ≤ c) {m : ℕ} (hm : 1 ≤ m) (t z z' : ℝ) :
    |ubVolt r m (ubSite r t z) (ubSite r t z')| ≤ Real.exp (c * (z - z')) := by
  rw [ubVolt_eq hm]
  split_ifs with h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ ubSite r t z - ubSite r t z' - 1 by omega)
    have hle : (n : ℝ) / r ≤ z - z' := by
      have h1 := ubSite_le hr t z
      have h2 := lt_ubSite hr t z'
      have hn' : (n : ℝ) = ubSite r t z - ubSite r t z' - 1 := by exact_mod_cast hn.symm
      have h3 : (n : ℝ) / r = (ubSite r t z - r ^ 2 * t) / r - (ubSite r t z' - r ^ 2 * t) / r -
          1 / r := by rw [hn']; ring
      linarith
    have hnn : 0 ≤ (n : ℝ) / r := by positivity
    have hcb := Nat.choose_le_pow_div (α := ℝ) (m - 1) n
    rw [hn, ubBasis, TASEP.polyChoose_natCast, abs_of_nonneg (by positivity)]
    calc (r ^ (m - 1))⁻¹ * (n.choose (m - 1) : ℝ)
        ≤ (r ^ (m - 1))⁻¹ * ((n : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hcb (by positivity)
      _ = ((n : ℝ) / r) ^ (m - 1) / ((m - 1).factorial : ℝ) := by rw [div_pow]; ring
      _ ≤ Real.exp ((n : ℝ) / r) := Real.pow_div_factorial_le_exp _ hnn _
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  · rw [abs_zero]
    exact (Real.exp_pos _).le

theorem tendsto_ubVolt {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {m : ℕ} (hm : 1 ≤ m)
    (t z z' : ℝ) :
    Tendsto (fun κ => ubVolt (r κ) m (ubSite (r κ) t z) (ubSite (r κ) t z')) atTop
      (𝓝 (rbmInvDeriv m z z')) := by
  simp only [ubVolt_eq hm]
  unfold rbmInvDeriv
  split_ifs with h
  · have hx : Tendsto (fun κ => ((ubSite (r κ) t z - ubSite (r κ) t z' - 1 : ℤ) : ℝ) / r κ) atTop
        (𝓝 (z - z')) := by
      have h0 := ((tendsto_ubSite hr t z).sub (tendsto_ubSite hr t z')).sub
        (hr.const_div_atTop 1)
      rw [sub_zero] at h0
      refine h0.congr fun κ => ?_
      push_cast
      ring
    have hb := tendsto_ubBasis hr hx (m - 1)
    rw [inv_mul_eq_div] at hb
    refine hb.congr' ?_
    have hlarge : ∀ᶠ κ in atTop, (m : ℝ) <
        ((ubSite (r κ) t z - ubSite (r κ) t z' - 1 : ℤ) : ℝ) := by
      have h1 := (hx.pos_mul_atTop (sub_pos.mpr h) hr).eventually_gt_atTop (m : ℝ)
      filter_upwards [h1, hr.eventually_gt_atTop 0] with κ hκ h0
      rwa [div_mul_cancel₀ _ h0.ne'] at hκ
    filter_upwards [hlarge] with κ hκ
    rw [ite_eq_left]
    have : (m : ℤ) < ubSite (r κ) t z - ubSite (r κ) t z' - 1 := by exact_mod_cast hκ
    omega
  · refine tendsto_const_nhds.congr' ((hr.eventually_gt_atTop 0).mono fun κ hκ => ?_)
    have hmono : ubSite (r κ) t z ≤ ubSite (r κ) t z' :=
      Int.floor_mono (by nlinarith [not_lt.mp h])
    dsimp only
    rw [ite_eq_right (by omega)]

end KPZIdentification.RBM.UniformBound

end
