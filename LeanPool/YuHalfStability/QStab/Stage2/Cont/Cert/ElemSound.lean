/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.IvSound
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Defs

/-!
# C-B5 certificate: soundness of the elementary evaluators

Real semantics of the elementary evaluators of `QStab/Stage2/Cont/Cert/Iv.lean` (W4):
`sigM`, `sigP` (`σ_∓`), `rs` (`σ^{-1/2}`), `phiOf`, `dphiOf`, `ddphiOf` (`φ, φ', φ''` from
`σ_∓^{-1/2}`,
`(M)` Lemma 10.2), `DI` (`D`), `eI` (`e`, `(M)` Lemma 10.3(ii)), `sOfI` (`s(x)`), `s0I` (`s₀ =
2^{-1/4}`)
(interface `scratch/cb5/W5_SPEC.lean`). The `rpow` forms of `Defs.lean` are converted to square
roots:
`σ^{-1/2} = (√σ)⁻¹`, `σ^{-k/2} = (σ^{-1/2})^k` (`σ > 0`), `u^{-3/2} = (u √u)⁻¹` (`u > 0`).

This file contains no `sorry`.
-/

@[expose] public section

namespace QStab.Cont.Cert

open Set Real Iv

/-! ## `rpow` conversions -/

theorem rpow_neg_half_eq_inv_sqrt {σ : ℝ} (hσ : 0 ≤ σ) : σ ^ (-(1 / 2 : ℝ)) = (Real.sqrt σ)⁻¹ := by
  rw [Real.rpow_neg hσ, Real.sqrt_eq_rpow]

theorem rpow_neg_half_pow {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    σ ^ (-((k : ℝ) / 2)) = (σ ^ (-(1 / 2 : ℝ))) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hσ]
  congr 1
  ring

theorem rpow_neg_three_halves {u : ℝ} (hu : 0 < u) : u ^ (-(3 / 2 : ℝ)) = (u * Real.sqrt u)⁻¹ := by
  rw [Real.rpow_neg hu.le, Real.sqrt_eq_rpow]
  congr 1
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one]

theorem sigmaM_pos' {x : ℝ} (hx : |x| < 1) : 0 < sigmaM x := by
  unfold sigmaM
  have := (abs_lt.mp hx).2
  linarith

theorem sigmaP_pos' {x : ℝ} (hx : |x| < 1) : 0 < sigmaP x := by
  unfold sigmaP
  have := (abs_lt.mp hx).1
  linarith

/-! ## Evaluators -/

theorem mem_sigM {X : Iv} {x : ℝ} (h : X.mem x) : (sigM X).mem (sigmaM x) := by
  have h2 := Iv.mem_divNat (Iv.mem_sub Iv.mem_one h) (d := 2) (by norm_num)
  unfold sigmaM
  simpa [sigM] using h2

theorem mem_sigP {X : Iv} {x : ℝ} (h : X.mem x) : (sigP X).mem (sigmaP x) := by
  have h2 := Iv.mem_divNat (Iv.mem_add Iv.mem_one h) (d := 2) (by norm_num)
  unfold sigmaP
  simpa [sigP] using h2

theorem mem_rs {A : Iv} {σ : ℝ} (hσ : 0 ≤ σ) (h : A.mem σ) : (rs A).mem (σ ^ (-(1 / 2 : ℝ))) := by
  rw [rpow_neg_half_eq_inv_sqrt hσ]
  exact Iv.mem_inv (Iv.mem_sqrt h)

theorem mem_phiOf {x : ℝ} {A B : Iv} (hA : A.mem (sigmaM x ^ (-(1 / 2 : ℝ))))
    (hB : B.mem (sigmaP x ^ (-(1 / 2 : ℝ)))) : (phiOf A B).mem (phi x) := by
  have h := Iv.mem_divNat (Iv.mem_sub hA hB) (d := 4) (by norm_num)
  unfold phi
  simpa [phiOf] using h

theorem mem_dphiOf {x : ℝ} (hx : |x| < 1) {A B : Iv} (hA : A.mem (sigmaM x ^ (-(1 / 2 : ℝ))))
    (hB : B.mem (sigmaP x ^ (-(1 / 2 : ℝ)))) : (dphiOf A B).mem (dphi x) := by
  have h := Iv.mem_divNat (Iv.mem_add (Iv.mem_cube hA) (Iv.mem_cube hB)) (d := 16) (by norm_num)
  have hM := rpow_neg_half_pow (sigmaM_pos' hx).le 3
  have hP := rpow_neg_half_pow (sigmaP_pos' hx).le 3
  unfold dphi
  rw [show (-(3 / 2 : ℝ)) = -(((3 : ℕ) : ℝ) / 2) by norm_num, hM, hP]
  simpa [dphiOf] using h

theorem mem_ddphiOf {x : ℝ} (hx : |x| < 1) {A B : Iv} (hA : A.mem (sigmaM x ^ (-(1 / 2 : ℝ))))
    (hB : B.mem (sigmaP x ^ (-(1 / 2 : ℝ)))) : (ddphiOf A B).mem (ddphi x) := by
  have h := Iv.mem_divNat (Iv.mem_mulNat (Iv.mem_sub (Iv.mem_pow5 hA) (Iv.mem_pow5 hB)) 3)
    (d := 64) (by norm_num)
  have hM := rpow_neg_half_pow (sigmaM_pos' hx).le 5
  have hP := rpow_neg_half_pow (sigmaP_pos' hx).le 5
  unfold ddphi
  rw [show (-(5 / 2 : ℝ)) = -(((5 : ℕ) : ℝ) / 2) by norm_num, hM, hP]
  have e : ∀ a b : ℝ, (a - b) * ((3 : ℕ) : ℝ) / ((64 : ℕ) : ℝ) = 3 * (a - b) / 64 := by
    intro a b; push_cast; ring
  rw [← e]
  exact h

theorem mem_DI {X : Iv} {x : ℝ} (h : X.mem x) : (DI X).mem (Spec.D x) := by
  unfold DI Spec.D
  exact Iv.mem_sqrt (Iv.mem_add Iv.mem_one (Iv.mem_sqrt (Iv.mem_sub Iv.mem_one (Iv.mem_sq h))))

/-- `s ∈ [0, s₀]` implies `s⁴ ≤ 1/2`. -/
theorem pow_four_le_half {s : ℝ} (hs : s ∈ Icc 0 s0) : s ^ 4 ≤ 1 / 2 := by
  have hs0 : s0 ^ 4 = 1 / 2 := by
    have h1 : s0 ^ 2 = Real.sqrt (1 / 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : s0 ^ 4 = (s0 ^ 2) ^ 2 := by ring
    rw [h2, h1, Real.sq_sqrt (by norm_num)]
  rw [← hs0]
  exact pow_le_pow_left₀ hs.1 hs.2 4

theorem mem_eI {X : Iv} {s : ℝ} (hs : s ∈ Icc 0 s0) (h : X.mem s) : (eI X).mem (eFun s) := by
  have hs2 := Iv.mem_sq h
  have hs4 := Iv.mem_sq hs2
  have hom := Iv.mem_sub Iv.mem_one hs4
  have hinner := Iv.mem_mul (Iv.mem_mul hs4 hs2) (Iv.mem_inv (Iv.mem_mul hom (Iv.mem_sqrt hom)))
  have hfin := Iv.mem_dbl (Iv.mem_sqrt (Iv.mem_add Iv.mem_one hinner))
  have hu : 0 < 1 - s ^ 4 := by linarith [pow_four_le_half hs]
  have he : eFun s = 2 * Real.sqrt (1 + (s ^ 2) ^ 2 * s ^ 2 *
      ((1 - (s ^ 2) ^ 2) * Real.sqrt (1 - (s ^ 2) ^ 2))⁻¹) := by
    unfold eFun
    rw [rpow_neg_three_halves hu, show (s ^ 2) ^ 2 = s ^ 4 by ring,
      show s ^ 4 * s ^ 2 = s ^ 6 by ring]
  rw [he]
  exact hfin

theorem mem_sOfI {X : Iv} {x : ℝ} (h : X.mem x) : (sOfI X).mem (sOf x) := by
  unfold sOfI sOf
  have h1 := mem_sigM h
  unfold sigmaM at h1
  exact Iv.mem_sqrt (Iv.mem_sqrt h1)

theorem mem_s0I : s0I.mem s0 := by
  unfold s0I s0
  have h := Iv.mem_pt 9223372036854775808
  have e : ((9223372036854775808 : ℕ) : ℝ) / (S : ℝ) = 1 / 2 := by
    unfold S; norm_num
  rw [e] at h
  exact Iv.mem_sqrt (Iv.mem_sqrt h)

end QStab.Cont.Cert
