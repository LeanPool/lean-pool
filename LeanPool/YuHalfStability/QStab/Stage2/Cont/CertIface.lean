/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.CertDefs
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Assembly

/-!
# Section 10.7 and (C) Lemma `continuationcert`: the certificate interface

The correlation-cell certificate interface for `(C)` Lemma `continuationcert`
(`refs/check/corrections_and_improvements.tex`, l. 498–564; `refs/check/programs/continuation.py`).
The definitions and the cover live in `CertDefs.lean` (statements unchanged):
* `contBreak`, `contBreaks`, `contCells`: the 98 closed correlation cells `[ρ_a, ρ_b]` covering
  `[1/4, 27/50]`.
* `contBreaks_bounds` (proved by `decide`) and `cert_cover` (proved by list induction): every
  `ρ ∈ [1/4, 27/50]` lies in a cell `[ρ_a, ρ_b] ∈ contCells` with `1/4 ≤ ρ_a < ρ_b ≤ 27/50`.
* `CertAt ρ_a ρ_b ρ`: items (i)–(iv) of `(C)` Lemma `continuationcert` (l. 507–516).

This file proves (with zero `sorry`s):
* `continuation_cert` (C-B5): `CertAt` holds on all 98 cells, by the kernel-checked certificate of
  `QStab/Stage2/Cont/Cert/` (`Assembly.lean`: J-table check `jtab_ok`, 98 cell checks `cell_m₁_m₂`,
  soundness `checkCell_sound`).
* `tangent_of_certAt`, `V1_of_certAt`, `V2_of_certAt`, `KA_of_certAt`, `scalarHyp_of_certAt`, and
  `scalarHyp_of_mem`: the complete window-and-tail deductions of `(M)` Lemmas 10.9, 10.12, 10.13 and
  `(C)` Lemma `continuationcert` (l. 556–563), proved here without `sorry` from `Calculus.lean` and
  `Scalar.lean`.
-/

@[expose] public section

namespace QStab.Cont

open Set Real

/-! ## The kernel certificate contract (`(C)` Lemma `continuationcert`, l. 498–555) -/

/-- Kernel certificate contract for `(C)` Lemma `continuationcert` (l. 498–555; C-B5 in `PLAN.md`):
for every cell `(ρ_a, ρ_b) ∈ contCells` and every `ρ ∈ [ρ_a, ρ_b]`, `CertAt ρ_a ρ_b ρ` holds. -/
theorem continuation_cert :
    ∀ c ∈ contCells, ∀ ρ ∈ Icc (c.1 : ℝ) (c.2 : ℝ), CertAt (c.1 : ℝ) (c.2 : ℝ) ρ := by
  exact Cert.continuation_cert_aux

/-! ## Deduction of `ScalarHyp` from `CertAt` (`(M)` Lemmas 10.9, 10.12, 10.13; `(C)` l. 556–564) -/

/-- Deduction of the tangent inequality `Γ(ρ, y) ≥ 0` on `[0, 1)` from `CertAt`
(`(M)` Lemma 10.9, l. 3552–3558; `(C)` l. 556–559). -/
theorem tangent_of_certAt {ρa ρb ρ : ℝ} (hρa : 1 / 4 ≤ ρa) (hρb : ρb ≤ 27 / 50)
    (hρ : ρ ∈ Icc ρa ρb) (hc : CertAt ρa ρb ρ) :
    ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ Gamma ρ y := by
  intro y hy
  set b := ρa - (etaCont : ℝ)
  set y1 := (y1Cont : ℝ)
  have hb_lt_1 : y1 < 1 := by norm_num [y1, y1Cont]
  have hb_nonneg : 0 ≤ b := by
    have : (etaCont : ℝ) = 1 / 50 := by norm_num [etaCont]
    linarith
  have hρ_win : ρ ∈ Icc b y1 := by
    have : (etaCont : ℝ) = 1 / 50 := by norm_num [etaCont]
    have : y1 = 199 / 200 := by norm_num [y1, y1Cont]
    exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  rcases le_total y b with hyb | hby
  · -- Left region `[0, b]`: either `Γ > 0` or `l_M < 0`
    rcases hc.TP_left y ⟨hy.1, hyb⟩ with hG | hl
    · exact hG.le
    · have hPhi := PhiF_nonneg hy
      unfold Gamma lM Theta PhiF at *
      linarith
  · rcases le_total y y1 with hy1 | hy1
    · -- Window `[b, y_1]`: `Γ(ρ) = Γ'(ρ) = 0` and `Γ'' > 0`
      have hρ_oo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hd1 : ∀ z ∈ Icc b y1, HasDerivAt (Gamma ρ) (Gamma1 ρ z) z :=
        fun z hz => hasDerivAt_Gamma ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      have hd2 : ∀ z ∈ Icc b y1, HasDerivAt (Gamma1 ρ) (Gamma2 ρ z) z :=
        fun z hz => hasDerivAt_Gamma1 ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      exact nonneg_of_deriv2_pos hρ_win (Gamma_self ρ) (Gamma1_self hρ_oo) hd1 hd2 hc.TP_curv y
        ⟨hby, hy1⟩
    · -- Tail `[y_1, 1)`: `y φ(y) ≥ y_1 φ(y_1)` and `F(y)^2 ≤ F(1)^2`
      have hy1_mem : y1 ∈ Ico (0 : ℝ) 1 := ⟨by norm_num [y1, y1Cont], hb_lt_1⟩
      have hmul : y1 * phi y1 ≤ y * phi y := mul_phi_monoOn hy1_mem hy hy1
      have hFle : F y ≤ Fsup := F_le_Fsup hy
      have hFnn : 0 ≤ F y := F_nonneg hy
      have hFsq : F y ^ 2 ≤ Fsup ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg hFnn, abs_of_nonneg (hFnn.trans hFle)]
        exact hFle)
      have hps : 0 < 1 + pstar ρ := by linarith [hc.pstar_pos]
      have htail := hc.TP_tail
      unfold Gamma
      nlinarith

/-- Deduction of `(V1)` on `[x_*, 1)` from `CertAt` (`(M)` Lemma 10.12, l. 3652; `(C)` l. 511). -/
theorem V1_of_certAt {ρa ρb ρ : ℝ} (hc : CertAt ρa ρb ρ) :
    ∀ x ∈ Ico (xstar : ℝ) 1, PhiM ρ / (pi0 : ℝ) ≤ P0 ρ x :=
  fun x hx => (hc.V1_tail x hx).le

/-- Deduction of `(V2)` (`Q(ρ, x) > 0` for `x ∈ [0, 1) \ {ρ}`) from `CertAt`
(`(M)` Lemma 10.12, l. 3654–3660; `(C)` l. 559–560). -/
theorem V2_of_certAt {ρa ρb ρ : ℝ} (hρa : 1 / 4 ≤ ρa) (hρb : ρb ≤ 27 / 50)
    (hρ : ρ ∈ Icc ρa ρb) (hc : CertAt ρa ρb ρ) :
    ∀ x ∈ Ico (0 : ℝ) 1, x ≠ ρ → 0 < Q ρ x := by
  intro x hx hne
  set b := ρa - (etaCont : ℝ)
  set c := ρb + (etaCont : ℝ)
  have heta : (etaCont : ℝ) = 1 / 50 := by norm_num [etaCont]
  have hxs : (xstar : ℝ) = 23 / 25 := by norm_num [xstar]
  rcases lt_or_ge x (xstar : ℝ) with hlt | hge
  · -- Main region `[0, x_*)`, where `ϖ(x) = wMain = 7/5`
    have hw : varpi x = (wMain : ℝ) := by
      unfold varpi
      rw [ite_eq_left (by rw [abs_of_nonneg hx.1]; exact hlt)]
    unfold Q
    rw [hw]
    rcases le_total x b with hxb | hbx
    · exact hc.Q_left x ⟨hx.1, hxb⟩
    · rcases le_total x c with hxc | hcx
      · -- Window `[b, c]`: `Q_w(ρ) = Q_w'(ρ) = 0` and `Q_w'' > 0`
        have hρ_win : ρ ∈ Icc b c := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
        have hρ_oo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
        have hd1 : ∀ z ∈ Icc b c, HasDerivAt (Qw (wMain : ℝ) ρ) (Qw1 (wMain : ℝ) ρ z) z :=
          fun z hz => hasDerivAt_Qw (wMain : ℝ) ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith
            [hz.2]⟩)
        have hd2 : ∀ z ∈ Icc b c, HasDerivAt (Qw1 (wMain : ℝ) ρ) (Qw2 (wMain : ℝ) ρ z) z :=
          fun z hz => hasDerivAt_Qw1 (wMain : ℝ) ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith
            [hz.2]⟩)
        exact pos_of_deriv2_pos hρ_win (Qw_self (wMain : ℝ) hρ_oo.1.ne') (Qw1_self (wMain : ℝ)
          hρ_oo)
          hd1 hd2 hc.Q_curv x ⟨hbx, hxc⟩ hne
      · exact hc.Q_mid x ⟨hcx, hlt.le⟩
  · -- Tail region `[x_*, 1)`, where `ϖ(x) = wTail = 21/500`
    have hw : varpi x = (wTail : ℝ) := by
      unfold varpi
      rw [ite_eq_right (by rw [abs_of_nonneg hx.1]; linarith)]
    unfold Q
    rw [hw]
    exact hc.Q_tail x ⟨hge, hx.2⟩

/-- Deduction of `|R(ρ, x)| ≤ k_0 |Θ(ρ, x)|` on `[0, 1)` from `CertAt`
(`(M)` Lemma 10.13, l. 3692–3700; `(C)` l. 561). -/
theorem KA_of_certAt {ρa ρb ρ : ℝ} (hρa : 1 / 4 ≤ ρa) (hρb : ρb ≤ 27 / 50)
    (hρ : ρ ∈ Icc ρa ρb) (hc : CertAt ρa ρb ρ) :
    ∀ x ∈ Ico (0 : ℝ) 1, |R ρ x| ≤ (k0 : ℝ) * |Theta ρ x| := by
  intro x hx
  set b := ρa - (etaCont : ℝ)
  set c := ρb + (etaCont : ℝ)
  have heta : (etaCont : ℝ) = 1 / 50 := by norm_num [etaCont]
  have hk0 : (0 : ℝ) ≤ (k0 : ℝ) := by norm_num [k0]
  have hρ_win : ρ ∈ Icc b c := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hρ_oo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hdM : ∀ z ∈ Icc b c, HasDerivAt (XiMinus ρ) (XiMinus1 ρ z) z :=
    fun z hz => hasDerivAt_XiMinus ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hdP : ∀ z ∈ Icc b c, HasDerivAt (XiPlus ρ) (XiPlus1 ρ z) z :=
    fun z hz => hasDerivAt_XiPlus ρ (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  obtain ⟨hM_lt, hM_gt⟩ := sign_of_deriv_pos hρ_win (XiMinus_self hρ_oo.1.ne') hdM hc.KA_deriv_minus
  obtain ⟨hP_lt, hP_gt⟩ := sign_of_deriv_pos hρ_win (XiPlus_self hρ_oo.1.ne') hdP hc.KA_deriv_plus
  rcases lt_trichotomy x ρ with hlt | rfl | hgt
  · -- `x ∈ [0, ρ)`: both `Ξ_+ < 0` and `Ξ_- < 0`
    have hM : XiMinus ρ x < 0 := by
      rcases le_or_gt x b with hxb | hbx
      · exact hc.KA_left_minus x ⟨hx.1, hxb⟩
      · exact hM_lt x ⟨hbx.le, hlt⟩
    have hP : XiPlus ρ x < 0 := by
      rcases le_or_gt x b with hxb | hbx
      · exact hc.KA_left_plus x ⟨hx.1, hxb⟩
      · exact hP_lt x ⟨hbx.le, hlt⟩
    unfold XiMinus at hM
    unfold XiPlus at hP
    have hR : |R ρ x| ≤ -(k0 : ℝ) * Theta ρ x := abs_le.mpr ⟨by linarith, by linarith⟩
    have hTh : -(k0 : ℝ) * Theta ρ x ≤ (k0 : ℝ) * |Theta ρ x| := by
      have := neg_le_abs (Theta ρ x)
      nlinarith
    exact hR.trans hTh
  · -- `x = ρ`: both sides vanish
    rw [R_self hρ_oo.1.ne', Theta_self, abs_zero, mul_zero]
  · -- `x ∈ (ρ, 1)`: both `Ξ_+ > 0` and `Ξ_- > 0`
    have hM : 0 < XiMinus ρ x := by
      rcases le_or_gt x c with hxc | hcx
      · exact hM_gt x ⟨hgt, hxc⟩
      · exact hc.KA_right_minus x ⟨hcx.le, hx.2⟩
    have hP : 0 < XiPlus ρ x := by
      rcases le_or_gt x c with hxc | hcx
      · exact hP_gt x ⟨hgt, hxc⟩
      · exact hc.KA_right_plus x ⟨hcx.le, hx.2⟩
    unfold XiMinus at hM
    unfold XiPlus at hP
    have hR : |R ρ x| ≤ (k0 : ℝ) * Theta ρ x := abs_le.mpr ⟨by linarith, by linarith⟩
    have hTh : (k0 : ℝ) * Theta ρ x ≤ (k0 : ℝ) * |Theta ρ x| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hk0
    exact hR.trans hTh

/-- Combining the window and tail deductions: `CertAt ρ_a ρ_b ρ` implies `ScalarHyp ρ`. -/
theorem scalarHyp_of_certAt {ρa ρb ρ : ℝ} (hρa : 1 / 4 ≤ ρa) (hρb : ρb ≤ 27 / 50)
    (hρ : ρ ∈ Icc ρa ρb) (hc : CertAt ρa ρb ρ) : ScalarHyp ρ where
  pstar_nonneg := hc.pstar_pos.le
  pstar_lt_one := hc.pstar_lt_one
  PhiM_pos := hc.PhiM_pos
  qlo_pos := hc.qlo_pos
  absorb := hc.absorb
  tangent := tangent_of_certAt hρa hρb hρ hc
  V1 := V1_of_certAt hc
  V2 := V2_of_certAt hρa hρb hρ hc
  KA := KA_of_certAt hρa hρb hρ hc

/-- `(C)` Lemma `continuationcert` (l. 498–501): for every `ρ ∈ [1/4, 27/50]`, all scalar hypotheses
`ScalarHyp ρ` hold. -/
theorem scalarHyp_of_mem {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (27 / 50)) : ScalarHyp ρ := by
  obtain ⟨c, hc_mem, hc1, _, hc3, hρ_cell⟩ := cert_cover hρ
  exact scalarHyp_of_certAt hc1 hc3 hρ_cell (continuation_cert c hc_mem ρ hρ_cell)

end QStab.Cont
