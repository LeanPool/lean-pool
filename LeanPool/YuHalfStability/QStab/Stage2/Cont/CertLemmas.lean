/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Scalar

/-!
# Section 10.7: Analytic and algebraic helper lemmas for the continuation certificate

Provides the auxiliary monotone functions, exact algebraic rearrangements, and 1-D / 2-D
Mean Value Theorem enclosure lemmas used by the continuation certificate checker (`C-B5`,
`scratch/b10/ultra_test.py`):

1. **Monotone auxiliary functions `uAux` and `vAux` on `[0, 1)`**:
   * `uAux y = y F'(y) - F(y)` with `uAux 0 = 0`, `uAux' y = y F''(y)`, `uAux_monoOn`,
   `uAux_nonneg`.
   * `vAux y = φ(y) + y φ'(y) - 2 F(y) F'(y)` with `vAux 0 = 0`, `vAux' y = (φ''(y) / F'(y))
   uAux(y)`,
     `vAux_monoOn`, `vAux_nonneg`.
2. **Exact algebraic identities** cancelling correlated terms in interval arithmetic:
   * `Gamma1_eq_vAux`, `Gamma2_eq_uAux`, `pstar_eq_vAux_div_dM`, `dpstar_eq_uAux`
   * `Qw_eq_completed_sq`, `P0_eq_cancel_F_sq`, `XiMinus_eq_completed_sq`, `XiPlus_eq_completed_sq`,
     `XiMinus1_eq_factored`, `XiPlus1_eq_factored`
   * `Gamma2_lower_bound_on_Icc` (`Gxx` leaf check).
3. **1-D and 2-D MVT enclosure lemmas** (`bound_any` midpoint, left-endpoint, and right-endpoint
   enclosures).
-/

@[expose] public section

namespace QStab.Cont

open Set Real

/-! ## Basic derivative and monotonicity helpers -/

private lemma monotoneOn_of_hasDerivAt_nonneg' {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

private lemma abs_lt_one_of_mem_Ico' {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

/-- `F'(x)^2 = φ'(x)` on `(-1, 1)`. -/
theorem dF_sq {x : ℝ} (hx : |x| < 1) : dF x ^ 2 = dphi x :=
  Real.sq_sqrt (dphi_pos hx).le

/-- `2 F''(x) = φ''(x) / F'(x)` on `(-1, 1)`. -/
theorem two_mul_ddF_eq {x : ℝ} (hx : |x| < 1) : 2 * ddF x = ddphi x / dF x := by
  unfold ddF
  have hdF : dF x ≠ 0 := (dF_pos hx).ne'
  field_simp

/-- `F''(x) ≥ 0` on `[0, 1)`. -/
theorem ddF_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ ddF x := by
  unfold ddF
  exact div_nonneg (ddphi_nonneg hx) (mul_nonneg zero_le_two (dF_pos (abs_lt_one_of_mem_Ico'
    hx)).le)

/-- `F` is nondecreasing on `[0, 1)`. -/
theorem F_monoOn : MonotoneOn F (Ico 0 1) := by
  have inclusion : Ico (0 : ℝ) 1 ⊆ Ioo (-1) 1 := fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  exact (F_strictMonoOn.mono inclusion).monotoneOn

/-- `M'(ρ) = 2 F(ρ) F'(ρ) > 0` for `ρ ∈ (0, 1)`. -/
theorem dM_pos_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : 0 < dM ρ := by
  unfold dM
  have hF := F_pos hρ
  have hdF := dF_pos (abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩)
  positivity

/-! ## 1. The two monotone auxiliary functions `uAux` and `vAux` on `[0, 1)` -/

/-- The auxiliary function `u(y) = y F'(y) - F(y)` (`ultra_test.py` l. 90, 170). -/
noncomputable def uAux (y : ℝ) : ℝ := y * dF y - F y

/-- `uAux 0 = 0`. -/
theorem uAux_zero : uAux 0 = 0 := by
  unfold uAux
  rw [zero_mul, F_zero, sub_zero]

/-- `uAux'(y) = y F''(y)` for `|y| < 1`. -/
theorem hasDerivAt_uAux {y : ℝ} (hy : |y| < 1) : HasDerivAt uAux (y * ddF y) y := by
  unfold uAux
  have hd : (1 * dF y + y * ddF y) - dF y = y * ddF y := by ring
  rw [← hd]
  exact ((hasDerivAt_id y).mul (hasDerivAt_dF hy)).sub (hasDerivAt_F hy)

/-- `uAux` is nondecreasing on `[0, 1)` since `uAux'(y) = y F''(y) ≥ 0`. -/
theorem uAux_monoOn : MonotoneOn uAux (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg' (convex_Ico 0 1)
    (fun _ hy => hasDerivAt_uAux (abs_lt_one_of_mem_Ico' hy))
    (fun _ hy => mul_nonneg hy.1 (ddF_nonneg hy))

/-- `uAux(y) ≥ 0` for `y ∈ [0, 1)`. -/
theorem uAux_nonneg {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : 0 ≤ uAux y := by
  rw [← uAux_zero]
  exact uAux_monoOn ⟨le_rfl, zero_lt_one⟩ hy hy.1

/-- The auxiliary function `v(y) = φ(y) + y φ'(y) - 2 F(y) F'(y)` (`ultra_test.py` l. 22–26). -/
noncomputable def vAux (y : ℝ) : ℝ := phi y + y * dphi y - 2 * F y * dF y

/-- `vAux 0 = 0`. -/
theorem vAux_zero : vAux 0 = 0 := by
  unfold vAux
  rw [phi_zero, F_zero]
  ring

/-- `vAux'(y) = (φ''(y) / F'(y)) uAux(y)` for `|y| < 1`, since `2 φ'(y) - 2 F'(y)^2 = 0` and
`2 F''(y) = φ''(y) / F'(y)`. -/
theorem hasDerivAt_vAux {y : ℝ} (hy : |y| < 1) :
    HasDerivAt vAux (ddphi y / dF y * uAux y) y := by
  unfold vAux
  have hdF : dF y ≠ 0 := (dF_pos hy).ne'
  have hsq : dF y ^ 2 = dphi y := dF_sq hy
  have hd : dphi y + (1 * dphi y + y * ddphi y) -
      (2 * dF y * dF y + 2 * F y * ddF y) = ddphi y / dF y * uAux y := by
    unfold ddF uAux
    field_simp
    linear_combination -2 * dF y * hsq
  rw [← hd]
  exact ((hasDerivAt_phi hy).add ((hasDerivAt_id y).mul (hasDerivAt_dphi hy))).sub
    (((hasDerivAt_F hy).const_mul 2).mul (hasDerivAt_dF hy))

/-- `vAux` is nondecreasing on `[0, 1)` since `vAux'(y) = (φ''(y) / F'(y)) uAux(y) ≥ 0`. -/
theorem vAux_monoOn : MonotoneOn vAux (Ico 0 1) :=
  monotoneOn_of_hasDerivAt_nonneg' (convex_Ico 0 1)
    (fun _ hy => hasDerivAt_vAux (abs_lt_one_of_mem_Ico' hy))
    (fun _ hy => mul_nonneg
      (div_nonneg (ddphi_nonneg hy) (dF_pos (abs_lt_one_of_mem_Ico' hy)).le)
      (uAux_nonneg hy))

/-- `vAux(y) ≥ 0` for `y ∈ [0, 1)`. -/
theorem vAux_nonneg {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : 0 ≤ vAux y := by
  rw [← vAux_zero]
  exact vAux_monoOn ⟨le_rfl, zero_lt_one⟩ hy hy.1

/-! ## 2. Exact algebraic identities (`ultra_test.py` l. 88–139, 165–172) -/

/-- `Γ'(ρ, y) = vAux(y) - 2 p_*(ρ) F(y) F'(y)` (`ultra_test.py` l. 125–127). -/
theorem Gamma1_eq_vAux (ρ y : ℝ) :
    Gamma1 ρ y = vAux y - 2 * pstar ρ * F y * dF y := by
  unfold Gamma1 vAux Theta1
  ring

/-- `Γ''(ρ, y) = (φ''(y) / F'(y)) (uAux(y) - p_*(ρ) F(y)) - 2 p_*(ρ) φ'(y)` for `|y| < 1`
(`ultra_test.py` l. 96, 170–171). -/
theorem Gamma2_eq_uAux (ρ : ℝ) {y : ℝ} (hy : |y| < 1) :
    Gamma2 ρ y = (ddphi y / dF y) * (uAux y - pstar ρ * F y) - 2 * pstar ρ * dphi y := by
  unfold Gamma2 Theta2 ddF uAux
  have hdF : dF y ≠ 0 := (dF_pos hy).ne'
  field_simp
  ring

/-- `p_*(ρ) = vAux(ρ) / M'(ρ)` when `M'(ρ) ≠ 0` (`ultra_test.py` l. 95). -/
theorem pstar_eq_vAux_div_dM' {ρ : ℝ} (hdM : dM ρ ≠ 0) :
    pstar ρ = vAux ρ / dM ρ := by
  have h2 : 2 * F ρ * dF ρ = dM ρ := rfl
  unfold pstar vAux
  rw [h2]
  field_simp

/-- `p_*(ρ) = vAux(ρ) / M'(ρ)` for `ρ ∈ (0, 1)` (`ultra_test.py` l. 95). -/
theorem pstar_eq_vAux_div_dM {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    pstar ρ = vAux ρ / dM ρ :=
  pstar_eq_vAux_div_dM' (dM_pos_of_mem_Ioo hρ).ne'

/-- `p_*'(ρ) = Γ''(ρ, ρ) / M'(ρ)`. -/
theorem dpstar_eq_Gamma2_div_dM (ρ : ℝ) :
    dpstar ρ = Gamma2 ρ ρ / dM ρ := by
  unfold dpstar Gamma2 Theta2
  ring

/-- `p_*'(ρ) = ((φ''(ρ) / F'(ρ)) (uAux(ρ) - p_*(ρ) F(ρ)) - 2 p_*(ρ) φ'(ρ)) / M'(ρ)` for `|ρ| < 1`
(`ultra_test.py` l. 96). -/
theorem dpstar_eq_uAux {ρ : ℝ} (hρ : |ρ| < 1) :
    dpstar ρ = ((ddphi ρ / dF ρ) * (uAux ρ - pstar ρ * F ρ) - 2 * pstar ρ * dphi ρ) / dM ρ := by
  rw [dpstar_eq_Gamma2_div_dM, Gamma2_eq_uAux ρ hρ]

/-- Completed-square form of `Q_w`:
`Q_w(ρ, x) = 5/4 - (1/5) (Θ(ρ, x) - 5/2)^2 - w R(ρ, x)^2 + Z(ρ, x)` (`ultra_test.py` l. 114). -/
theorem Qw_eq_completed_sq (w ρ x : ℝ) :
    Qw w ρ x = 5 / 4 - (1 / 5) * (Theta ρ x - 5 / 2) ^ 2 - w * (R ρ x) ^ 2 + Z ρ x := by
  unfold Qw C0
  push_cast
  ring

/-- Exact cancellation of `F(x)^2` in `P_0(ρ, x)`:
`P_0(ρ, x) = (α(ρ) x)(2 F(x) - α(ρ) x) - M(ρ) + Z(ρ, x)` (`ultra_test.py` l. 116–117). -/
theorem P0_eq_cancel_F_sq' (ρ x : ℝ) :
    P0 ρ x = (alpha ρ * x) * (2 * F x - alpha ρ * x) - M ρ + Z ρ x := by
  unfold P0 Theta R
  ring

/-- Exact cancellation of `F(x)^2` in `P_0(ρ, x) - Φ(M(ρ)) / π_0` (`ultra_test.py` l. 116–117). -/
theorem P0_eq_cancel_F_sq (ρ x : ℝ) :
    P0 ρ x - PhiM ρ / (pi0 : ℝ) =
      (alpha ρ * x) * (2 * F x - alpha ρ * x) - M ρ + Z ρ x - PhiM ρ / (pi0 : ℝ) := by
  rw [P0_eq_cancel_F_sq']

/-- Completed-square form of `Ξ_+` (`Xm` in `ultra_test.py` l. 119):
`Ξ_+(ρ, x) = (11/25)(F(x) - 25/22)^2 - 25/44 - (11/25) M(ρ) + α(ρ) x`. -/
theorem XiMinus_eq_completed_sq (ρ x : ℝ) :
    XiMinus ρ x = (11 / 25) * (F x - 25 / 22) ^ 2 - 25 / 44 - (11 / 25) * M ρ + alpha ρ * x := by
  unfold XiMinus Theta R k0
  push_cast
  ring

/-- Completed-square form of `Ξ_-` (`Xp` in `ultra_test.py` l. 121):
`Ξ_-(ρ, x) = (11/25)(F(x) + 25/22)^2 - 25/44 - (11/25) M(ρ) - α(ρ) x`. -/
theorem XiPlus_eq_completed_sq (ρ x : ℝ) :
    XiPlus ρ x = (11 / 25) * (F x + 25 / 22) ^ 2 - 25 / 44 - (11 / 25) * M ρ - alpha ρ * x := by
  unfold XiPlus Theta R k0
  push_cast
  ring

/-- Factored form of `(Ξ_+)'` (`Xmx` in `ultra_test.py` l. 136):
`XiMinus1 ρ x = ((22/25) F(x) - 1) F'(x) + α(ρ)`. -/
theorem XiMinus1_eq_factored (ρ x : ℝ) :
    XiMinus1 ρ x = ((22 / 25) * F x - 1) * dF x + alpha ρ := by
  unfold XiMinus1 Theta1 R1 k0
  push_cast
  ring

/-- Factored form of `(Ξ_-)'` (`Xpx` in `ultra_test.py` l. 138):
`XiPlus1 ρ x = ((22/25) F(x) + 1) F'(x) - α(ρ)`. -/
theorem XiPlus1_eq_factored (ρ x : ℝ) :
    XiPlus1 ρ x = ((22 / 25) * F x + 1) * dF x - alpha ρ := by
  unfold XiPlus1 Theta1 R1 k0
  push_cast
  ring

/-- Monotone leaf lower bound for `Γ''(ρ, y)` on `y ∈ [l, h] ⊆ [0, 1)` (`Gxx` in `ultra_test.py`
l. 165–172): if `0 ≤ p_*(ρ) ≤ ps_hi` and `0 ≤ u_lo ≤ uAux(l) - ps_hi * F(h)`, then
`(φ''(l) / F'(h)) * u_lo - 2 * ps_hi * φ'(h) ≤ Γ''(ρ, y)`. -/
theorem Gamma2_lower_bound_on_Icc {ρ l h y ps_hi u_lo : ℝ}
    (hl : 0 ≤ l) (hh : h < 1) (hy : y ∈ Icc l h)
    (hps0 : 0 ≤ pstar ρ) (hps : pstar ρ ≤ ps_hi)
    (hu0 : 0 ≤ u_lo) (hu : u_lo ≤ uAux l - ps_hi * F h) :
    (ddphi l / dF h) * u_lo - 2 * ps_hi * dphi h ≤ Gamma2 ρ y := by
  have hl_mem : l ∈ Ico (0 : ℝ) 1 := ⟨hl, by linarith [hy.1, hy.2]⟩
  have hh_mem : h ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hy.1, hy.2], hh⟩
  have hy_mem : y ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hy_abs : |y| < 1 := abs_lt_one_of_mem_Ico' hy_mem
  have hh_abs : |h| < 1 := abs_lt_one_of_mem_Ico' hh_mem
  have hu_le : uAux l ≤ uAux y := uAux_monoOn hl_mem hy_mem hy.1
  have hF_le : F y ≤ F h := F_monoOn hy_mem hh_mem hy.2
  have hF_nn : 0 ≤ F y := F_nonneg hy_mem
  have hpsF : pstar ρ * F y ≤ ps_hi * F h :=
    mul_le_mul hps hF_le hF_nn (hps0.trans hps)
  have hu_diff : u_lo ≤ uAux y - pstar ρ * F y := by linarith
  have hddphi_le : ddphi l ≤ ddphi y := ddphi_monoOn hl_mem hy_mem hy.1
  have hddphi_nn : 0 ≤ ddphi l := ddphi_nonneg hl_mem
  have hdF_le : dF y ≤ dF h := dF_monoOn hy_mem hh_mem hy.2
  have hdF_pos : 0 < dF y := dF_pos hy_abs
  have hdiv_le : ddphi l / dF h ≤ ddphi y / dF y :=
    div_le_div₀ (hddphi_nn.trans hddphi_le) hddphi_le hdF_pos hdF_le
  have hdiv_nn : 0 ≤ ddphi l / dF h := div_nonneg hddphi_nn (dF_pos hh_abs).le
  have hmul_le : (ddphi l / dF h) * u_lo ≤ (ddphi y / dF y) * (uAux y - pstar ρ * F y) :=
    mul_le_mul hdiv_le hu_diff hu0 (hdiv_nn.trans hdiv_le)
  have hdphi_le : dphi y ≤ dphi h := dphi_monoOn hy_mem hh_mem hy.2
  have hdphi_nn : 0 ≤ dphi y := (dphi_pos hy_abs).le
  have hps_dphi : pstar ρ * dphi y ≤ ps_hi * dphi h :=
    mul_le_mul hps hdphi_le hdphi_nn (hps0.trans hps)
  rw [Gamma2_eq_uAux ρ hy_abs]
  linarith

/-! ## 3. 1-D and 2-D Mean Value Theorem enclosures (`bound_any` in `ultra_test.py` l. 141–162) -/

/-- Linear MVT bound on `[a, b]`: if `g' ∈ [d_lo, d_hi]` on `[a, b]` with `a ≤ b`, then
`d_lo * (b - a) ≤ g b - g a ≤ d_hi * (b - a)`. -/
theorem mvt_sub_bounds {g g' : ℝ → ℝ} {a b d_lo d_hi : ℝ} (hab : a ≤ b)
    (hd : ∀ z ∈ Icc a b, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc a b, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc a b, g' z ≤ d_hi) :
    d_lo * (b - a) ≤ g b - g a ∧ g b - g a ≤ d_hi * (b - a) := by
  have hm_lo : MonotoneOn (fun z => g z - d_lo * z) (Icc a b) := by
    refine monotoneOn_of_hasDerivAt_nonneg' (f' := fun z => g' z - d_lo * 1)
      (convex_Icc a b) (fun z hz => ?_) (fun z hz => ?_)
    · exact (hd z hz).sub ((hasDerivAt_id z).const_mul d_lo)
    · have := hlo z hz; linarith
  have hm_hi : MonotoneOn (fun z => d_hi * z - g z) (Icc a b) := by
    refine monotoneOn_of_hasDerivAt_nonneg' (f' := fun z => d_hi * 1 - g' z)
      (convex_Icc a b) (fun z hz => ?_) (fun z hz => ?_)
    · exact ((hasDerivAt_id z).const_mul d_hi).sub (hd z hz)
    · have := hhi z hz; linarith
  have h1 := hm_lo ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 := hm_hi ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- General 1-D MVT enclosure on `[l, h]` around any basepoint `c ∈ [l, h]`:
if `g' ∈ [d_lo, d_hi]` on `[l, h]`, then for all `x ∈ [l, h]`,
`g c + min (d_lo * (x - c)) (d_hi * (x - c)) ≤ g x ≤ g c + max (d_lo * (x - c)) (d_hi * (x - c))`.
-/
theorem mvt_on_Icc {g g' : ℝ → ℝ} {l h c x d_lo d_hi : ℝ}
    (hc : c ∈ Icc l h) (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g c + min (d_lo * (x - c)) (d_hi * (x - c)) ≤ g x ∧
      g x ≤ g c + max (d_lo * (x - c)) (d_hi * (x - c)) := by
  rcases le_total c x with hcx | hxc
  · have hsub : Icc c x ⊆ Icc l h := Icc_subset_Icc hc.1 hx.2
    obtain ⟨h1, h2⟩ := mvt_sub_bounds hcx (fun z hz => hd z (hsub hz))
      (fun z hz => hlo z (hsub hz)) (fun z hz => hhi z (hsub hz))
    refine ⟨?_, ?_⟩
    · have : min (d_lo * (x - c)) (d_hi * (x - c)) ≤ d_lo * (x - c) := min_le_left _ _
      linarith
    · have : d_hi * (x - c) ≤ max (d_lo * (x - c)) (d_hi * (x - c)) := le_max_right _ _
      linarith
  · have hsub : Icc x c ⊆ Icc l h := Icc_subset_Icc hx.1 hc.2
    obtain ⟨h1, h2⟩ := mvt_sub_bounds hxc (fun z hz => hd z (hsub hz))
      (fun z hz => hlo z (hsub hz)) (fun z hz => hhi z (hsub hz))
    refine ⟨?_, ?_⟩
    · have : min (d_lo * (x - c)) (d_hi * (x - c)) ≤ d_hi * (x - c) := min_le_right _ _
      linarith
    · have : d_lo * (x - c) ≤ max (d_lo * (x - c)) (d_hi * (x - c)) := le_max_left _ _
      linarith

/-- Symmetric interval multiplication helper: for `x ∈ [l, h]` and `m = (l + h) / 2`,
`-max |d_lo| |d_hi| * ((h - l) / 2) ≤ min (d_lo * (x - m)) (d_hi * (x - m))` and
`max (d_lo * (x - m)) (d_hi * (x - m)) ≤ max |d_lo| |d_hi| * ((h - l) / 2)`. -/
theorem midpoint_shift_bounds {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h) :
    let m := (l + h) / 2;
    -(max |d_lo| |d_hi| * ((h - l) / 2)) ≤ min (d_lo * (x - m)) (d_hi * (x - m)) ∧
      max (d_lo * (x - m)) (d_hi * (x - m)) ≤ max |d_lo| |d_hi| * ((h - l) / 2) := by
  intro m
  have hm_def : m = (l + h) / 2 := rfl
  have hxm : |x - m| ≤ (h - l) / 2 :=
    abs_le.mpr ⟨by linarith [hx.1, hm_def], by linarith [hx.2, hm_def]⟩
  have hM_nn : 0 ≤ max |d_lo| |d_hi| := le_trans (abs_nonneg d_lo) (le_max_left _ _)
  have h1 : |d_lo * (x - m)| ≤ max |d_lo| |d_hi| * ((h - l) / 2) := by
    rw [abs_mul]
    exact mul_le_mul (le_max_left _ _) hxm (abs_nonneg _) hM_nn
  have h2 : |d_hi * (x - m)| ≤ max |d_lo| |d_hi| * ((h - l) / 2) := by
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) hxm (abs_nonneg _) hM_nn
  obtain ⟨h1_lo, h1_hi⟩ := abs_le.mp h1
  obtain ⟨h2_lo, h2_hi⟩ := abs_le.mp h2
  exact ⟨le_min h1_lo h2_lo, max_le h1_hi h2_hi⟩

/-- 1-D Midpoint MVT enclosure (`ultra_test.py` l. 154): for `m = (l + h) / 2` and `x ∈ [l, h]`,
if `g' ∈ [d_lo, d_hi]` on `[l, h]`, then
`g m - max |d_lo| |d_hi| * ((h - l) / 2) ≤ g m + min (d_lo * (x - m)) (d_hi * (x - m)) ≤ g x`
and `g x ≤ g m + max (d_lo * (x - m)) (d_hi * (x - m)) ≤ g m + max |d_lo| |d_hi| * ((h - l) / 2)`.
-/
theorem mvt_midpoint {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    let m := (l + h) / 2;
    (g m - max |d_lo| |d_hi| * ((h - l) / 2) ≤ g m + min (d_lo * (x - m)) (d_hi * (x - m)) ∧
      g m + min (d_lo * (x - m)) (d_hi * (x - m)) ≤ g x) ∧
      (g x ≤ g m + max (d_lo * (x - m)) (d_hi * (x - m)) ∧
        g m + max (d_lo * (x - m)) (d_hi * (x - m)) ≤ g m + max |d_lo| |d_hi| * ((h - l) / 2)) := by
  intro m
  have hm_def : m = (l + h) / 2 := rfl
  have hm : m ∈ Icc l h := ⟨by linarith [hx.1, hx.2, hm_def], by linarith [hx.1, hx.2, hm_def]⟩
  obtain ⟨hmvt_lo, hmvt_hi⟩ := mvt_on_Icc hm hx hd hlo hhi
  obtain ⟨hsh_lo, hsh_hi⟩ := midpoint_shift_bounds (d_lo := d_lo) (d_hi := d_hi) hx
  exact ⟨⟨by linarith, hmvt_lo⟩, ⟨hmvt_hi, by linarith⟩⟩

/-- Direct lower-bound corollary of `mvt_midpoint`. -/
theorem mvt_midpoint_lower {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g ((l + h) / 2) - max |d_lo| |d_hi| * ((h - l) / 2) ≤ g x := by
  have h := mvt_midpoint hx hd hlo hhi
  exact h.1.1.trans h.1.2

/-- Direct upper-bound corollary of `mvt_midpoint`. -/
theorem mvt_midpoint_upper {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g x ≤ g ((l + h) / 2) + max |d_lo| |d_hi| * ((h - l) / 2) := by
  have h := mvt_midpoint hx hd hlo hhi
  exact h.2.1.trans h.2.2

/-- 1-D Left-endpoint MVT enclosure (`mul_nonneg` in `ultra_test.py` l. 14–16, 156–158):
for `x ∈ [l, h]`, if `g' ∈ [d_lo, d_hi]` on `[l, x]`, then
`g l + min 0 (d_lo * (h - l)) ≤ g x ≤ g l + max 0 (d_hi * (h - l))`. -/
theorem mvt_left_endpoint {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g l + min 0 (d_lo * (h - l)) ≤ g x ∧ g x ≤ g l + max 0 (d_hi * (h - l)) := by
  have hsub : Icc l x ⊆ Icc l h := Icc_subset_Icc_right hx.2
  obtain ⟨h1, h2⟩ := mvt_sub_bounds hx.1 (fun z hz => hd z (hsub hz))
    (fun z hz => hlo z (hsub hz)) (fun z hz => hhi z (hsub hz))
  have hxl_nn : 0 ≤ x - l := sub_nonneg.mpr hx.1
  have hxl_le : x - l ≤ h - l := by linarith [hx.2]
  refine ⟨?_, ?_⟩
  · rcases le_total 0 d_lo with hd0 | hd0
    · have : 0 ≤ d_lo * (x - l) := mul_nonneg hd0 hxl_nn
      have : min 0 (d_lo * (h - l)) ≤ 0 := min_le_left _ _
      linarith
    · have : d_lo * (h - l) ≤ d_lo * (x - l) := mul_le_mul_of_nonpos_left hxl_le hd0
      have : min 0 (d_lo * (h - l)) ≤ d_lo * (h - l) := min_le_right _ _
      linarith
  · rcases le_total 0 d_hi with hd0 | hd0
    · have : d_hi * (x - l) ≤ d_hi * (h - l) := mul_le_mul_of_nonneg_left hxl_le hd0
      have : d_hi * (h - l) ≤ max 0 (d_hi * (h - l)) := le_max_right _ _
      linarith
    · have : d_hi * (x - l) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd0 hxl_nn
      have : 0 ≤ max 0 (d_hi * (h - l)) := le_max_left _ _
      linarith

/-- 1-D Right-endpoint MVT enclosure (`mul_nonpos` in `ultra_test.py` l. 18–20, 159–161):
for `x ∈ [l, h]`, if `g' ∈ [d_lo, d_hi]` on `[x, h]`, then
`g h + min 0 (-d_hi * (h - l)) ≤ g x ≤ g h + max 0 (-d_lo * (h - l))`. -/
theorem mvt_right_endpoint {g g' : ℝ → ℝ} {l h x d_lo d_hi : ℝ} (hx : x ∈ Icc l h)
    (hd : ∀ z ∈ Icc l h, HasDerivAt g (g' z) z)
    (hlo : ∀ z ∈ Icc l h, d_lo ≤ g' z) (hhi : ∀ z ∈ Icc l h, g' z ≤ d_hi) :
    g h + min 0 (-d_hi * (h - l)) ≤ g x ∧ g x ≤ g h + max 0 (-d_lo * (h - l)) := by
  have hsub : Icc x h ⊆ Icc l h := Icc_subset_Icc_left hx.1
  obtain ⟨h1, h2⟩ := mvt_sub_bounds hx.2 (fun z hz => hd z (hsub hz))
    (fun z hz => hlo z (hsub hz)) (fun z hz => hhi z (hsub hz))
  have hhx_nn : 0 ≤ h - x := sub_nonneg.mpr hx.2
  have hhx_le : h - x ≤ h - l := by linarith [hx.1]
  refine ⟨?_, ?_⟩
  · rcases le_total 0 (-d_hi) with hd0 | hd0
    · have : 0 ≤ -d_hi * (h - x) := mul_nonneg hd0 hhx_nn
      have : min 0 (-d_hi * (h - l)) ≤ 0 := min_le_left _ _
      linarith
    · have : -d_hi * (h - l) ≤ -d_hi * (h - x) := mul_le_mul_of_nonpos_left hhx_le hd0
      have : min 0 (-d_hi * (h - l)) ≤ -d_hi * (h - l) := min_le_right _ _
      linarith
  · rcases le_total 0 (-d_lo) with hd0 | hd0
    · have : -d_lo * (h - x) ≤ -d_lo * (h - l) := mul_le_mul_of_nonneg_left hhx_le hd0
      have : -d_lo * (h - l) ≤ max 0 (-d_lo * (h - l)) := le_max_right _ _
      linarith
    · have : -d_lo * (h - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd0 hhx_nn
      have : 0 ≤ max 0 (-d_lo * (h - l)) := le_max_left _ _
      linarith

/-- 2-variable `(ρ, x)` Midpoint MVT enclosure (`bound_any` branch 1 in `ultra_test.py` l. 154):
for `ρ ∈ [ρa, ρb]` (with `ρm = (ρa + ρb) / 2`) and `x ∈ [l, h]` (with `xm = (l + h) / 2`),
if `∂_x f(ρm, ·) ∈ [dx_lo, dx_hi]` on `[l, h]` and `∂_ρ f(·, x) ∈ [dr_lo, dr_hi]` on `[ρa, ρb]`,
then
`f ρm xm - max |dx_lo| |dx_hi| * ((h - l) / 2) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x`
and
`f ρ x ≤ f ρm xm + max |dx_lo| |dx_hi| * ((h - l) / 2) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2)`. -/
theorem bound_any_midpoint {f f_x f_ρ : ℝ → ℝ → ℝ}
    {ρa ρb ρ l h x dx_lo dx_hi dr_lo dr_hi : ℝ}
    (hρ : ρ ∈ Icc ρa ρb) (hx : x ∈ Icc l h)
    (hdx : ∀ z ∈ Icc l h, HasDerivAt (f ((ρa + ρb) / 2)) (f_x ((ρa + ρb) / 2) z) z)
    (hdx_lo : ∀ z ∈ Icc l h, dx_lo ≤ f_x ((ρa + ρb) / 2) z)
    (hdx_hi : ∀ z ∈ Icc l h, f_x ((ρa + ρb) / 2) z ≤ dx_hi)
    (hdr : ∀ r ∈ Icc ρa ρb, HasDerivAt (fun r => f r x) (f_ρ r x) r)
    (hdr_lo : ∀ r ∈ Icc ρa ρb, dr_lo ≤ f_ρ r x)
    (hdr_hi : ∀ r ∈ Icc ρa ρb, f_ρ r x ≤ dr_hi) :
    let ρm := (ρa + ρb) / 2
    let xm := (l + h) / 2
    f ρm xm - max |dx_lo| |dx_hi| * ((h - l) / 2) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x ∧
      f ρ x ≤ f ρm xm + max |dx_lo| |dx_hi| * ((h - l) / 2) +
        max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) := by
  intro ρm xm
  have hx_lo := mvt_midpoint_lower hx hdx hdx_lo hdx_hi
  have hx_hi := mvt_midpoint_upper hx hdx hdx_lo hdx_hi
  have hr_lo := mvt_midpoint_lower hρ hdr hdr_lo hdr_hi
  have hr_hi := mvt_midpoint_upper hρ hdr hdr_lo hdr_hi
  exact ⟨by linarith, by linarith⟩

/-- 2-variable `(ρ, x)` Left-endpoint MVT enclosure (`bound_any` branch 2 in `ultra_test.py` l.
157):
for `ρ ∈ [ρa, ρb]` (with `ρm = (ρa + ρb) / 2`) and `x ∈ [l, h]`,
if `∂_x f(ρm, ·) ∈ [dx_lo, dx_hi]` on `[l, h]` and `∂_ρ f(·, x) ∈ [dr_lo, dr_hi]` on `[ρa, ρb]`,
then
`f ρm l + min 0 (dx_lo * (h - l)) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x`
and
`f ρ x ≤ f ρm l + max 0 (dx_hi * (h - l)) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2)`. -/
theorem bound_any_left {f f_x f_ρ : ℝ → ℝ → ℝ}
    {ρa ρb ρ l h x dx_lo dx_hi dr_lo dr_hi : ℝ}
    (hρ : ρ ∈ Icc ρa ρb) (hx : x ∈ Icc l h)
    (hdx : ∀ z ∈ Icc l h, HasDerivAt (f ((ρa + ρb) / 2)) (f_x ((ρa + ρb) / 2) z) z)
    (hdx_lo : ∀ z ∈ Icc l h, dx_lo ≤ f_x ((ρa + ρb) / 2) z)
    (hdx_hi : ∀ z ∈ Icc l h, f_x ((ρa + ρb) / 2) z ≤ dx_hi)
    (hdr : ∀ r ∈ Icc ρa ρb, HasDerivAt (fun r => f r x) (f_ρ r x) r)
    (hdr_lo : ∀ r ∈ Icc ρa ρb, dr_lo ≤ f_ρ r x)
    (hdr_hi : ∀ r ∈ Icc ρa ρb, f_ρ r x ≤ dr_hi) :
    let ρm := (ρa + ρb) / 2
    f ρm l + min 0 (dx_lo * (h - l)) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x ∧
      f ρ x ≤ f ρm l + max 0 (dx_hi * (h - l)) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) := by
  intro ρm
  obtain ⟨hx_lo, hx_hi⟩ := mvt_left_endpoint hx hdx hdx_lo hdx_hi
  have hr_lo := mvt_midpoint_lower hρ hdr hdr_lo hdr_hi
  have hr_hi := mvt_midpoint_upper hρ hdr hdr_lo hdr_hi
  exact ⟨by linarith, by linarith⟩

/-- 2-variable `(ρ, x)` Right-endpoint MVT enclosure (`bound_any` branch 3 in `ultra_test.py` l.
160):
for `ρ ∈ [ρa, ρb]` (with `ρm = (ρa + ρb) / 2`) and `x ∈ [l, h]`,
if `∂_x f(ρm, ·) ∈ [dx_lo, dx_hi]` on `[l, h]` and `∂_ρ f(·, x) ∈ [dr_lo, dr_hi]` on `[ρa, ρb]`,
then
`f ρm h + min 0 (-dx_hi * (h - l)) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x`
and
`f ρ x ≤ f ρm h + max 0 (-dx_lo * (h - l)) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2)`. -/
theorem bound_any_right {f f_x f_ρ : ℝ → ℝ → ℝ}
    {ρa ρb ρ l h x dx_lo dx_hi dr_lo dr_hi : ℝ}
    (hρ : ρ ∈ Icc ρa ρb) (hx : x ∈ Icc l h)
    (hdx : ∀ z ∈ Icc l h, HasDerivAt (f ((ρa + ρb) / 2)) (f_x ((ρa + ρb) / 2) z) z)
    (hdx_lo : ∀ z ∈ Icc l h, dx_lo ≤ f_x ((ρa + ρb) / 2) z)
    (hdx_hi : ∀ z ∈ Icc l h, f_x ((ρa + ρb) / 2) z ≤ dx_hi)
    (hdr : ∀ r ∈ Icc ρa ρb, HasDerivAt (fun r => f r x) (f_ρ r x) r)
    (hdr_lo : ∀ r ∈ Icc ρa ρb, dr_lo ≤ f_ρ r x)
    (hdr_hi : ∀ r ∈ Icc ρa ρb, f_ρ r x ≤ dr_hi) :
    let ρm := (ρa + ρb) / 2
    f ρm h + min 0 (-dx_hi * (h - l)) - max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) ≤ f ρ x ∧
      f ρ x ≤ f ρm h + max 0 (-dx_lo * (h - l)) + max |dr_lo| |dr_hi| * ((ρb - ρa) / 2) := by
  intro ρm
  obtain ⟨hx_lo, hx_hi⟩ := mvt_right_endpoint hx hdx hdx_lo hdx_hi
  have hr_lo := mvt_midpoint_lower hρ hdr hdr_lo hdr_hi
  have hr_hi := mvt_midpoint_upper hρ hdr hdr_lo hdr_hi
  exact ⟨by linarith, by linarith⟩

end QStab.Cont
