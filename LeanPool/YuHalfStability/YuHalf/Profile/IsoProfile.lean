/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Cert.ProfileEval
public import LeanPool.YuHalfStability.YuHalf.Cert.Ball96Sound
public import LeanPool.YuHalfStability.YuHalf.Profile.IsoHelpers
public import LeanPool.YuHalfStability.YuHalf.Profile.NewtonOk
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

/-!
# `YuHalf.Profile.IsoProfile`: Universal `C^{1,1}` Concave Symmetric Profile `S_iso` (Section 4)

Defines the real Gaussian-collar isoperimetric profile `S_iso : ℝ → ℝ` on `[0, 1]` and proves
soundness of all pure-core evaluators in `YuHalf.Cert.ProfileEval`:
* `erfInt_real e := ∫ t in (0 : ℝ)..e, Real.exp (-t²)` on `[0, 2]`.
* `e_iso c ∈ [0, 2]` on `c ∈ [1/256, 1/2]` solving `erfInt_real (e_iso c) = (√π / 2)(1 - 2c)`
  (defined via IVT on the compact interval `[0, 2]` — zero improper integrals needed because
  `S_iso` uses the linear collar `κ₀ c` on `[0, 1/256]`!).
* `Y_iso c := Real.exp (-(e_iso c)²)` and `Y_iso_deriv c := 2 √π (e_iso c)` on `[1/256, 1/2]`.
* Glued symmetric `C^{1,1}` profile `S_iso`, its continuous first derivative `S_iso_deriv`,
  and its piecewise-continuous second derivative `S_iso_deriv2` on `(0, 1) \ {a₁, a₂, 1-a₂, 1-a₁}`.
* `C^{1,1}` quadratic Taylor lower bound `c11_taylor_lower` across knots (Lemma 4.1(4)).
-/

@[expose] public section

namespace YuHalf.Profile

open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

noncomputable section

/-! ## Finite Error-Integral `∫₀ᵉ exp(-t²) dt` and Compact Inverse `e_iso` on `[1/256, 1/2]` -/

def a1_iso : ℝ := 1 / 256
def a2_iso : ℝ := 1 / 4

noncomputable def erfInt_real (e : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..e, Real.exp (-(t ^ 2))

theorem Bmem_expNeg32 {uB : B} {u : ℝ} (hu : Bmem uB u) :
    Bmem (expNeg32 uB) (Real.exp (-u)) :=
  Bmem_expNeg32_aux hu

theorem Bmem_erfInt32 {eB : B} {e : ℝ} (he : Bmem eB e) :
    Bmem (erfInt32 eB) (erfInt_real e) :=
  Bmem_erfInt32_aux he

open Classical in
/-- Unique root `e ∈ [0, 2]` of `erfInt_real e = (√π / 2)(1 - 2c)` for `c ∈ [1/256, 1/2]`. -/
noncomputable def e_iso (c : ℝ) : ℝ :=
  if h : ∃ e ∈ Set.Icc (0 : ℝ) 2,
      erfInt_real e = (Real.sqrt Real.pi / 2) * (1 - 2 * c)
  then Classical.choose h
  else 0

theorem e_iso_eq_e_ext {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    e_iso c = e_ext c := by
  have hc_lo : 3 / 1024 ≤ c := by unfold a1_iso at hc0; linarith
  have hc_hi : c ≤ 1021 / 1024 := by linarith
  have hspec := e_ext_spec hc_lo hc_hi
  have hnn := e_ext_nonneg hc_lo hc1
  have hex : ∃ e ∈ Set.Icc (0 : ℝ) 2,
      erfInt_real e = (Real.sqrt Real.pi / 2) * (1 - 2 * c) :=
    ⟨e_ext c, ⟨hnn, hspec.1.2⟩, hspec.2⟩
  unfold e_iso
  rw [dite_eq_left hex]
  exact erfInt_strictMono.injective ((Classical.choose_spec hex).2.trans hspec.2.symm)

theorem e_iso_spec {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    e_iso c ∈ Set.Icc (0 : ℝ) 2 ∧
    erfInt_real (e_iso c) = (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
  rw [e_iso_eq_e_ext hc0 hc1]
  have hc_lo : 3 / 1024 ≤ c := by unfold a1_iso at hc0; linarith
  have hspec := e_ext_spec hc_lo (by linarith)
  exact ⟨⟨e_ext_nonneg hc_lo hc1, hspec.1.2⟩, hspec.2⟩

theorem Bmem_erfcinv2c {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (erfcinv2c cB) (e_iso c) := by
  rw [e_iso_eq_e_ext hc0 hc1]
  exact Bmem_erfcinv2c_ext hc (by unfold a1_iso at hc0; linarith) hc1

/-! ## `Y_iso`, Knots `a₁ = 1/256, a₂ = 1/4`, and `S_iso` -/

noncomputable def Y_iso (c : ℝ) : ℝ :=
  Real.exp (-(e_iso c) ^ 2)

noncomputable def Y_iso_deriv (c : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * e_iso c

theorem Y_iso_pos (c : ℝ) : 0 < Y_iso c := by
  unfold Y_iso; positivity

theorem Y_iso_eq_Y_ext {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Y_iso c = Y_ext c := by
  unfold Y_iso Y_ext; rw [e_iso_eq_e_ext hc0 hc1]

theorem Y_iso_deriv_eq_Y_ext_deriv {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Y_iso_deriv c = Y_ext_deriv c := by
  unfold Y_iso_deriv Y_ext_deriv; rw [e_iso_eq_e_ext hc0 hc1]

private theorem e_iso_half : e_iso (1 / 2) = 0 := by
  rw [e_iso_eq_e_ext (by unfold a1_iso; norm_num) le_rfl, e_ext_half]

private theorem Y_iso_half : Y_iso (1 / 2) = 1 := by
  unfold Y_iso; rw [e_iso_half]; norm_num

private theorem Y_iso_deriv_half : Y_iso_deriv (1 / 2) = 0 := by
  unfold Y_iso_deriv; rw [e_iso_half]; ring

theorem Y_iso_hasDerivAt {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    HasDerivWithinAt Y_iso (Y_iso_deriv c) (Set.Icc a1_iso (1 / 2)) c := by
  have hc_lo : 3 / 1024 < c := by unfold a1_iso at hc0; linarith
  have hc_hi : c < 1021 / 1024 := by linarith
  rw [Y_iso_deriv_eq_Y_ext_deriv hc0 hc1]
  exact (Y_ext_hasDerivAt hc_lo hc_hi).hasDerivWithinAt.congr
    (fun x hx => Y_iso_eq_Y_ext hx.1 hx.2) (Y_iso_eq_Y_ext hc0 hc1)

private theorem YValDerivLeft_eq_of_ne_half {cB eB : B}
    (hne : B.exactEq cB B.half = false) (he : erfcinv2c cB = eB) :
    YValDerivLeft cB = (expNeg32 (B.sq eB), B.mul (B.mul B.two B.fastSqrtPi) eB) := by
  subst he
  unfold YValDerivLeft
  generalize erfcinv2c cB = eB
  rw [hne, bsel_false]

private theorem YValDerivLeft_eq_of_half {cB : B}
    (heq : B.exactEq cB B.half = true) :
    YValDerivLeft cB = (B.one, B.zero) := by
  unfold YValDerivLeft
  generalize erfcinv2c cB = eB
  rw [heq, bsel_true]

theorem YValDerivLeft_sound {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    let (yB, ypB) := YValDerivLeft cB
    Bmem yB (Y_iso c) ∧ Bmem ypB (Y_iso_deriv c) := by
  cases heq : B.exactEq cB B.half
  · have he := Bmem_erfcinv2c hc hc0 hc1
    generalize he_def : erfcinv2c cB = eB at he
    rw [YValDerivLeft_eq_of_ne_half heq he_def]
    dsimp only []
    refine ⟨?_, ?_⟩
    · unfold Y_iso
      exact Bmem_expNeg32 (Bmem_sq he)
    · unfold Y_iso_deriv
      rw [B.fastSqrtPi_eq]
      exact Bmem_mul (Bmem_mul Bmem_two Bmem_sqrtPi) he
  · rw [YValDerivLeft_eq_of_half heq]
    dsimp only []
    have hc_eq : c = 1 / 2 := B.exactEq_sound heq hc Bmem_half
    rw [hc_eq, Y_iso_half, Y_iso_deriv_half]
    exact ⟨Bmem_one, Bmem_zero⟩

noncomputable def wY1_real : ℝ := Y_iso a1_iso - a1_iso * Y_iso_deriv a1_iso
noncomputable def wY2_real : ℝ := Y_iso a2_iso - a2_iso * Y_iso_deriv a2_iso
noncomputable def rho_iso_real : ℝ := wY2_real / (wY2_real - wY1_real)
noncomputable def kap0_iso_real : ℝ :=
  Y_iso_deriv a2_iso + rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv a2_iso)

theorem Bmem_cA1 : Bmem cA1 a1_iso := by
  simpa [cA1, a1_iso] using Bmem_ofRat 1 256

theorem Bmem_cA2 : Bmem cA2 a2_iso := by
  simpa [cA2, a2_iso] using Bmem_ofRat 1 4

theorem Bmem_cY1 : Bmem cY1 (Y_iso a1_iso) :=
  (YValDerivLeft_sound Bmem_cA1 le_rfl (by unfold a1_iso; norm_num)).1

theorem Bmem_cY1p : Bmem cY1p (Y_iso_deriv a1_iso) :=
  (YValDerivLeft_sound Bmem_cA1 le_rfl (by unfold a1_iso; norm_num)).2

theorem Bmem_cY2 : Bmem cY2 (Y_iso a2_iso) :=
  (YValDerivLeft_sound Bmem_cA2 (by unfold a1_iso a2_iso; norm_num)
    (by unfold a2_iso; norm_num)).1

theorem Bmem_cY2p : Bmem cY2p (Y_iso_deriv a2_iso) :=
  (YValDerivLeft_sound Bmem_cA2 (by unfold a1_iso a2_iso; norm_num)
    (by unfold a2_iso; norm_num)).2

private theorem Bmem_wY1 : Bmem wY1 wY1_real :=
  Bmem_sub Bmem_cY1 (Bmem_mul Bmem_cA1 Bmem_cY1p)

private theorem Bmem_wY2 : Bmem wY2 wY2_real :=
  Bmem_sub Bmem_cY2 (Bmem_mul Bmem_cA2 Bmem_cY2p)

theorem Bmem_rhoIso : Bmem rhoIso rho_iso_real :=
  Bmem_div Bmem_wY2 (Bmem_sub Bmem_wY2 Bmem_wY1)

theorem Bmem_kap0Iso : Bmem kap0Iso kap0_iso_real :=
  Bmem_add Bmem_cY2p (Bmem_mul Bmem_rhoIso (Bmem_sub Bmem_cY1p Bmem_cY2p))

theorem rho_iso_gt_one_aux : 1 < rho_iso_real := by
  have hlt : B.lt B.one fastRhoIso = true := by decide +kernel
  exact B.lt_sound hlt Bmem_one (fastRhoIso_eq.symm ▸ Bmem_rhoIso)

theorem kap0_iso_pos_aux : 0 < kap0_iso_real := by
  have hpos : B.pos fastKap0Iso = true := by decide +kernel
  exact B.pos_sound hpos (fastKap0Iso_eq.symm ▸ Bmem_kap0Iso)

private theorem wY2_sub_wY1_ne_zero : wY2_real - wY1_real ≠ 0 := by
  intro h0
  have hgt := rho_iso_gt_one_aux
  unfold rho_iso_real at hgt
  rw [h0, div_zero] at hgt
  linarith

/-- Left half `[0, 1/2]` of the universal `C^{1,1}` profile `S_iso`. -/
noncomputable def S_iso_left (c : ℝ) : ℝ :=
  if c ≤ a1_iso then
    kap0_iso_real * c
  else if c ≤ a2_iso then
    kap0_iso_real * c - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (c - a1_iso) - Y_iso c)
  else
    Y_iso c

/-- Universal symmetric `C^{1,1}` profile `S_iso : ℝ → ℝ` on `[0, 1]`. -/
noncomputable def S_iso (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then S_iso_left c else S_iso_left (1 - c)

/-- Continuous first derivative `S_iso'` on `[0, 1]`. -/
noncomputable def S_iso_deriv_left (c : ℝ) : ℝ :=
  if c ≤ a1_iso then
    kap0_iso_real
  else if c ≤ a2_iso then
    kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv c)
  else
    Y_iso_deriv c

noncomputable def S_iso_deriv (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then S_iso_deriv_left c else -S_iso_deriv_left (1 - c)

/-- Piecewise second derivative `S_iso''` on `(0, 1) \ {a₁, a₂, 1-a₂, 1-a₁}`. -/
noncomputable def S_iso_deriv2_left (c : ℝ) : ℝ :=
  if c < a1_iso then 0
  else if c < a2_iso then -(2 * Real.pi * rho_iso_real) / Y_iso c
  else -(2 * Real.pi) / Y_iso c

noncomputable def S_iso_deriv2 (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then S_iso_deriv2_left c else S_iso_deriv2_left (1 - c)

/-! ## Analytical Properties of `S_iso` (Lemma 4.1) & Evaluator Soundness -/

theorem S_iso_symm (c : ℝ) : S_iso (1 - c) = S_iso c := by
  unfold S_iso
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · rw [ite_eq_right (by linarith : ¬ 1 - c ≤ 1 / 2), ite_eq_left hlt.le, sub_sub_cancel]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [ite_eq_left (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 / 2), ite_eq_left le_rfl, h]
  · rw [ite_eq_left (by linarith : 1 - c ≤ 1 / 2), ite_eq_right (by linarith : ¬ c ≤ 1 / 2)]

theorem S_iso_deriv2_symm (c : ℝ) : S_iso_deriv2 (1 - c) = S_iso_deriv2 c := by
  unfold S_iso_deriv2
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · rw [ite_eq_right (by linarith : ¬ 1 - c ≤ 1 / 2), ite_eq_left hlt.le, sub_sub_cancel]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [ite_eq_left (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 / 2), ite_eq_left le_rfl, h]
  · rw [ite_eq_left (by linarith : 1 - c ≤ 1 / 2), ite_eq_right (by linarith : ¬ c ≤ 1 / 2)]

theorem S_iso_deriv_symm (c : ℝ) : S_iso_deriv (1 - c) = -S_iso_deriv c := by
  unfold S_iso_deriv
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · rw [ite_eq_right (by linarith : ¬ 1 - c ≤ 1 / 2), ite_eq_left hlt.le, sub_sub_cancel]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [ite_eq_left (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 / 2), ite_eq_left le_rfl, h]
    unfold S_iso_deriv_left
    rw [ite_eq_right (by unfold a1_iso; norm_num), ite_eq_right (by unfold a2_iso; norm_num),
      Y_iso_deriv_half, neg_zero]
  · rw [ite_eq_left (by linarith : 1 - c ≤ 1 / 2),
      ite_eq_right (by linarith : ¬ c ≤ 1 / 2), neg_neg]

theorem S_iso_zero : S_iso 0 = 0 := by
  unfold S_iso S_iso_left
  rw [ite_eq_left (by norm_num), ite_eq_left (by unfold a1_iso; norm_num), mul_zero]

theorem S_iso_one : S_iso 1 = 0 := by
  rw [← sub_self 1, ← zero_add (1 - 1)]; simpa using (S_iso_symm 0).trans S_iso_zero

theorem S_iso_half : S_iso (1 / 2) = 1 := by
  unfold S_iso S_iso_left
  rw [ite_eq_left le_rfl, ite_eq_right (by unfold a1_iso; norm_num),
    ite_eq_right (by unfold a2_iso; norm_num)]
  exact Y_iso_half

theorem S_iso_linear_collar {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ a1_iso) :
    S_iso c = kap0_iso_real * c := by
  let _ := hc0
  unfold S_iso S_iso_left
  have hhalf : c ≤ 1 / 2 := hc1.trans (by unfold a1_iso; norm_num)
  rw [ite_eq_left hhalf, ite_eq_left hc1]

private noncomputable def sPiece2 (c : ℝ) : ℝ :=
  kap0_iso_real * c - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (c - a1_iso) - Y_ext c)

private noncomputable def sPiece2Deriv (c : ℝ) : ℝ :=
  kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_ext_deriv c)

private theorem knot_a2_val : sPiece2 a2_iso = Y_ext a2_iso := by
  have hY : Y_ext a2_iso = Y_iso a2_iso :=
    (Y_iso_eq_Y_ext (by unfold a1_iso a2_iso; norm_num) (by unfold a2_iso; norm_num)).symm
  rw [hY]
  unfold sPiece2
  rw [hY]
  have hmul : rho_iso_real * (wY2_real - wY1_real) = wY2_real :=
    div_mul_cancel₀ wY2_real wY2_sub_wY1_ne_zero
  calc kap0_iso_real * a2_iso -
        rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (a2_iso - a1_iso) - Y_iso a2_iso)
      = a2_iso * Y_iso_deriv a2_iso + rho_iso_real * (wY2_real - wY1_real) := by
          unfold kap0_iso_real wY1_real wY2_real; ring
    _ = a2_iso * Y_iso_deriv a2_iso + wY2_real := by rw [hmul]
    _ = Y_iso a2_iso := by unfold wY2_real; ring

private theorem knot_a2_deriv : sPiece2Deriv a2_iso = Y_ext_deriv a2_iso := by
  have hYp : Y_ext_deriv a2_iso = Y_iso_deriv a2_iso :=
    (Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso a2_iso; norm_num)
      (by unfold a2_iso; norm_num)).symm
  unfold sPiece2Deriv kap0_iso_real
  rw [hYp]
  ring

private theorem S_iso_eq_sPiece2 {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ a2_iso) :
    S_iso c = sPiece2 c := by
  have hhalf : c ≤ 1 / 2 := hc1.trans (by unfold a2_iso; norm_num)
  unfold S_iso S_iso_left sPiece2
  rw [ite_eq_left hhalf]
  rcases hc0.eq_or_lt with rfl | hlt
  · rw [ite_eq_left le_rfl, ← Y_iso_eq_Y_ext le_rfl hhalf]; ring
  · rw [ite_eq_right (not_le.mpr hlt), ite_eq_left hc1, Y_iso_eq_Y_ext hc0 hhalf]

private theorem S_iso_deriv_eq_sPiece2Deriv {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ a2_iso) :
    S_iso_deriv c = sPiece2Deriv c := by
  have hhalf : c ≤ 1 / 2 := hc1.trans (by unfold a2_iso; norm_num)
  unfold S_iso_deriv S_iso_deriv_left sPiece2Deriv
  rw [ite_eq_left hhalf]
  rcases hc0.eq_or_lt with rfl | hlt
  · rw [ite_eq_left le_rfl, ← Y_iso_deriv_eq_Y_ext_deriv le_rfl hhalf]; ring
  · rw [ite_eq_right (not_le.mpr hlt), ite_eq_left hc1, Y_iso_deriv_eq_Y_ext_deriv hc0 hhalf]

private theorem Y_ext_symm {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    Y_ext (1 - c) = Y_ext c := by
  unfold Y_ext
  rw [e_ext_symm hc0 hc1, neg_sq]

private theorem Y_ext_deriv_symm {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    Y_ext_deriv (1 - c) = -Y_ext_deriv c := by
  unfold Y_ext_deriv
  rw [e_ext_symm hc0 hc1]
  ring

theorem S_iso_eq_Y_ext_mid {c : ℝ} (hc0 : a2_iso ≤ c) (hc1 : c ≤ 3 / 4) :
    S_iso c = Y_ext c := by
  have hknot2 : kap0_iso_real * a2_iso -
      rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (a2_iso - a1_iso) - Y_iso a2_iso) =
      Y_ext a2_iso := by
    have hY := Y_iso_eq_Y_ext (c := a2_iso) (by unfold a1_iso a2_iso; norm_num)
      (by unfold a2_iso; norm_num)
    exact (congrArg (fun y => kap0_iso_real * a2_iso -
      rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (a2_iso - a1_iso) - y)) hY).trans
        knot_a2_val
  unfold S_iso S_iso_left
  by_cases hhalf : c ≤ 1 / 2
  · rw [ite_eq_left hhalf]
    rcases hc0.eq_or_lt with rfl | hlt
    · rw [ite_eq_right (by unfold a1_iso a2_iso; norm_num), ite_eq_left le_rfl]
      exact hknot2
    · rw [ite_eq_right (by unfold a1_iso a2_iso at *; linarith), ite_eq_right (not_le.mpr hlt),
        Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) hhalf]
  · rw [ite_eq_right hhalf]
    have h1mc_hi : 1 - c < 1 / 2 := by linarith
    have h1mc_lo : a2_iso ≤ 1 - c := by unfold a2_iso; linarith
    have hYsym : Y_ext (1 - c) = Y_ext c :=
      Y_ext_symm (by unfold a2_iso at hc0; linarith) (by linarith)
    rw [← hYsym]
    rcases h1mc_lo.eq_or_lt with heq | hlt
    · rw [← heq, ite_eq_right (by unfold a1_iso a2_iso; norm_num), ite_eq_left le_rfl]
      exact hknot2
    · rw [ite_eq_right (by unfold a1_iso a2_iso at *; linarith), ite_eq_right (not_le.mpr hlt),
        Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) h1mc_hi.le]

theorem S_iso_deriv_eq_Y_ext_deriv_mid {c : ℝ} (hc0 : a2_iso ≤ c) (hc1 : c ≤ 3 / 4) :
    S_iso_deriv c = Y_ext_deriv c := by
  have hknot2 : kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv a2_iso) =
      Y_ext_deriv a2_iso := by
    have hYp := Y_iso_deriv_eq_Y_ext_deriv (c := a2_iso) (by unfold a1_iso a2_iso; norm_num) (by
      unfold a2_iso; norm_num)
    exact (congrArg (fun y => kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - y)) hYp).trans
      knot_a2_deriv
  unfold S_iso_deriv S_iso_deriv_left
  by_cases hhalf : c ≤ 1 / 2
  · rw [ite_eq_left hhalf]
    rcases hc0.eq_or_lt with rfl | hlt
    · rw [ite_eq_right (by unfold a1_iso a2_iso; norm_num), ite_eq_left le_rfl]
      exact hknot2
    · rw [ite_eq_right (by unfold a1_iso a2_iso at *; linarith), ite_eq_right (not_le.mpr hlt),
        Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso a2_iso at *; linarith) hhalf]
  · rw [ite_eq_right hhalf]
    have h1mc_hi : 1 - c < 1 / 2 := by linarith
    have h1mc_lo : a2_iso ≤ 1 - c := by unfold a2_iso; linarith
    have hYsym : Y_ext_deriv (1 - c) = -Y_ext_deriv c :=
      Y_ext_deriv_symm (by unfold a2_iso at hc0; linarith) (by linarith)
    have hneg : Y_ext_deriv c = -Y_ext_deriv (1 - c) := by linarith
    rw [hneg]; congr 1
    rcases h1mc_lo.eq_or_lt with heq | hlt
    · rw [← heq, ite_eq_right (by unfold a1_iso a2_iso; norm_num), ite_eq_left le_rfl]
      exact hknot2
    · rw [ite_eq_right (by unfold a1_iso a2_iso at *; linarith), ite_eq_right (not_le.mpr hlt),
        Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso a2_iso at *; linarith) h1mc_hi.le]

private theorem sPiece2_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt sPiece2 (sPiece2Deriv c) c := by
  unfold sPiece2 sPiece2Deriv
  have h1 : HasDerivAt (fun x => kap0_iso_real * x) (kap0_iso_real * 1) c :=
    (hasDerivAt_id c).const_mul kap0_iso_real
  have h2 : HasDerivAt (fun x => Y_iso a1_iso + Y_iso_deriv a1_iso * (x - a1_iso) - Y_ext x)
      (0 + Y_iso_deriv a1_iso * 1 - Y_ext_deriv c) c :=
    ((hasDerivAt_const c (Y_iso a1_iso)).add
      (((hasDerivAt_id c).sub_const a1_iso).const_mul (Y_iso_deriv a1_iso))).sub
      (Y_ext_hasDerivAt hc0 hc1)
  exact (h1.sub (h2.const_mul rho_iso_real)).congr_deriv (by ring)

private theorem hasDerivAt_glue_at {f g1 g2 : ℝ → ℝ} {p d : ℝ} {s1 s2 : Set ℝ}
    (hs1 : s1 ∈ nhds p) (hs2 : s2 ∈ nhds p)
    (hg1 : HasDerivAt g1 d p) (hg2 : HasDerivAt g2 d p)
    (heq1 : ∀ x ∈ s1, x ≤ p → f x = g1 x)
    (heq2 : ∀ x ∈ s2, p ≤ x → f x = g2 x) :
    HasDerivAt f d p := by
  have hw1 : HasDerivWithinAt f d (Set.Iic p) p := by
    have h := hg1.hasDerivWithinAt (s := Set.Iic p)
    rw [← hasDerivWithinAt_inter hs1] at h ⊢
    exact h.congr (fun x hx => heq1 x hx.2 hx.1) (heq1 p (mem_of_mem_nhds hs1) le_rfl)
  have hw2 : HasDerivWithinAt f d (Set.Ici p) p := by
    have h := hg2.hasDerivWithinAt (s := Set.Ici p)
    rw [← hasDerivWithinAt_inter hs2] at h ⊢
    exact h.congr (fun x hx => heq2 x hx.2 hx.1) (heq2 p (mem_of_mem_nhds hs2) le_rfl)
  exact (hw1.union hw2).hasDerivAt (Filter.univ_mem' (fun x => le_total x p))

private theorem S_iso_hasDerivAt_lt_3_4 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 3 / 4) :
    HasDerivAt S_iso (S_iso_deriv c) c := by
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hd : S_iso_deriv c = kap0_iso_real := by
      unfold S_iso_deriv S_iso_deriv_left
      rw [ite_eq_left (by unfold a1_iso at hlt1; linarith), ite_eq_left hlt1.le]
    rw [hd]
    have hlin : HasDerivAt (fun x => kap0_iso_real * x) kap0_iso_real c :=
      ((hasDerivAt_id c).const_mul kap0_iso_real).congr_deriv (by ring)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hc0 hlt1] with x hx
    exact S_iso_linear_collar hx.1.le hx.2.le
  · have hd : S_iso_deriv a1_iso = kap0_iso_real := by
      unfold S_iso_deriv S_iso_deriv_left
      rw [ite_eq_left (by unfold a1_iso; norm_num), ite_eq_left le_rfl]
    rw [hd]
    have hd2 : sPiece2Deriv a1_iso = kap0_iso_real := by
      unfold sPiece2Deriv
      rw [← Y_iso_deriv_eq_Y_ext_deriv le_rfl (by unfold a1_iso; norm_num)]; ring
    exact hasDerivAt_glue_at
      (Ioo_mem_nhds (by unfold a1_iso; norm_num : (0 : ℝ) < a1_iso)
        (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (Ioo_mem_nhds (by unfold a1_iso; norm_num : (3 / 1024 : ℝ) < a1_iso)
        (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (((hasDerivAt_id a1_iso).const_mul kap0_iso_real).congr_deriv (by ring))
      ((sPiece2_hasDerivAt (by unfold a1_iso; norm_num) (by unfold a1_iso; norm_num)).congr_deriv
        hd2)
      (fun x hx hle => S_iso_linear_collar hx.1.le hle)
      (fun x hx hge => S_iso_eq_sPiece2 hge hx.2.le)
  · rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
    · rw [S_iso_deriv_eq_sPiece2Deriv hgt1.le hlt2.le]
      refine (sPiece2_hasDerivAt (by unfold a1_iso at hgt1; linarith)
        (by unfold a2_iso at hlt2; linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact S_iso_eq_sPiece2 hx.1.le hx.2.le
    · rw [S_iso_deriv_eq_Y_ext_deriv_mid le_rfl (by unfold a2_iso; norm_num)]
      exact hasDerivAt_glue_at
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        ((sPiece2_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num)).congr_deriv
          knot_a2_deriv)
        (Y_ext_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num))
        (fun x hx hle => S_iso_eq_sPiece2 hx.1.le hle)
        (fun x hx hge => S_iso_eq_Y_ext_mid hge hx.2.le)
    · rw [S_iso_deriv_eq_Y_ext_deriv_mid hgt2.le hc1.le]
      refine (Y_ext_hasDerivAt (by unfold a2_iso at hgt2; linarith) (by
        linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt2 hc1] with x hx
      exact S_iso_eq_Y_ext_mid hx.1.le hx.2.le

theorem S_iso_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt S_iso (S_iso_deriv c) c := by
  by_cases hc34 : c < 3 / 4
  · exact S_iso_hasDerivAt_lt_3_4 hc0 hc34
  · have h1mc0 : 0 < 1 - c := by linarith
    have h1mc34 : 1 - c < 3 / 4 := by linarith
    have hcomp := (S_iso_hasDerivAt_lt_3_4 h1mc0 h1mc34).comp c
      (((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring : (0 : ℝ) - 1 =
        -1))
    have hfn : (S_iso ∘ fun x => 1 - x) = S_iso := by
      ext x; exact S_iso_symm x
    rw [hfn, S_iso_deriv_symm c] at hcomp
    exact hcomp.congr_deriv (by ring)

theorem S_iso_continuousOn : ContinuousOn S_iso (Set.Icc 0 1) := by
  intro c hc
  rcases hc.1.eq_or_lt with rfl | hc0
  · have hlin : ContinuousWithinAt (fun x => kap0_iso_real * x) (Set.Icc 0 1) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by rw [S_iso_zero, mul_zero])
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by unfold a1_iso; norm_num : (0 : ℝ) < a1_iso)] with x hx hxIcc
    exact S_iso_linear_collar hxIcc.1 (le_of_lt hx)
  · rcases hc.2.eq_or_lt with rfl | hc1
    · have hlin : ContinuousWithinAt (fun x => kap0_iso_real * (1 - x)) (Set.Icc 0 1) 1 :=
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt
      refine hlin.congr_of_eventuallyEq ?_ (by rw [S_iso_one]; ring)
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds (by unfold a1_iso; norm_num : (1 : ℝ) - a1_iso < 1)] with x hx
        hxIcc
      have hx_gt : 1 - a1_iso < x := hx
      have hsym := (S_iso_symm x).symm
      exact hsym.trans (S_iso_linear_collar (by linarith [hxIcc.2]) (by linarith))
    · exact (S_iso_hasDerivAt hc0 hc1).continuousAt.continuousWithinAt

private theorem continuousAt_glue_at {f g1 g2 : ℝ → ℝ} {p : ℝ} {s1 s2 : Set ℝ}
    (hs1 : s1 ∈ nhds p) (hs2 : s2 ∈ nhds p)
    (hg1 : ContinuousAt g1 p) (hg2 : ContinuousAt g2 p)
    (heq1 : ∀ x ∈ s1, x ≤ p → f x = g1 x)
    (heq2 : ∀ x ∈ s2, p ≤ x → f x = g2 x) :
    ContinuousAt f p := by
  rw [Metric.continuousAt_iff] at hg1 hg2 ⊢
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp hs1
  obtain ⟨r2, hr2_pos, hr2⟩ := Metric.mem_nhds_iff.mp hs2
  intro ε hε
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hg1 ε hε
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hg2 ε hε
  refine ⟨min (min r1 r2) (min δ1 δ2),
    lt_min (lt_min hr1_pos hr2_pos) (lt_min hδ1_pos hδ2_pos), ?_⟩
  intro x hx
  have hfp1 : f p = g1 p := heq1 p (mem_of_mem_nhds hs1) le_rfl
  have hfp2 : f p = g2 p := heq2 p (mem_of_mem_nhds hs2) le_rfl
  rcases le_total x p with hle | hge
  · have hx1 : x ∈ s1 := hr1 (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _)))
    rw [heq1 x hx1 hle, hfp1]
    exact hδ1 (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _)))
  · have hx2 : x ∈ s2 := hr2 (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _)))
    rw [heq2 x hx2 hge, hfp2]
    exact hδ2 (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _)))

private theorem sPiece2Deriv_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt sPiece2Deriv (-(2 * Real.pi * rho_iso_real) / Y_ext c) c := by
  unfold sPiece2Deriv
  have h1 := ((hasDerivAt_const c (Y_iso_deriv a1_iso)).sub (Y_ext_deriv_hasDerivAt hc0
    hc1)).const_mul rho_iso_real
  exact ((hasDerivAt_const c kap0_iso_real).sub h1).congr_deriv (by ring)

private theorem S_iso_deriv_continuousAt_lt_3_4 {c : ℝ} (hc1 : c < 3 / 4) :
    ContinuousAt S_iso_deriv c := by
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hc_const : ContinuousAt (fun _ : ℝ => kap0_iso_real) c := continuousAt_const
    refine hc_const.congr ?_
    filter_upwards [Iio_mem_nhds hlt1] with x hx
    have hx_lt : x < a1_iso := hx
    unfold S_iso_deriv S_iso_deriv_left
    rw [ite_eq_left (hx_lt.le.trans (by unfold a1_iso; norm_num)), ite_eq_left hx_lt.le]
  · exact continuousAt_glue_at
      (Iio_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (Ioo_mem_nhds (by unfold a1_iso; norm_num : (3 / 1024 : ℝ) < a1_iso)
        (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (continuousAt_const (y := kap0_iso_real))
      (sPiece2Deriv_hasDerivAt
        (by unfold a1_iso; norm_num) (by unfold a1_iso; norm_num)).continuousAt
      (fun x _ hle => by
        unfold S_iso_deriv S_iso_deriv_left
        rw [ite_eq_left (hle.trans (by unfold a1_iso; norm_num)), ite_eq_left hle])
      (fun x hx hge => S_iso_deriv_eq_sPiece2Deriv hge hx.2.le)
  · rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
    · refine (sPiece2Deriv_hasDerivAt (by unfold a1_iso at hgt1; linarith)
        (by unfold a2_iso at hlt2; linarith)).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact (S_iso_deriv_eq_sPiece2Deriv hx.1.le hx.2.le).symm
    · exact continuousAt_glue_at
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        (sPiece2Deriv_hasDerivAt
          (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num)).continuousAt
        (Y_ext_deriv_hasDerivAt
          (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num)).continuousAt
        (fun x hx hle => S_iso_deriv_eq_sPiece2Deriv hx.1.le hle)
        (fun x hx hge => S_iso_deriv_eq_Y_ext_deriv_mid hge hx.2.le)
    · refine (Y_ext_deriv_hasDerivAt (by unfold a2_iso at hgt2; linarith)
        (by linarith)).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hgt2 hc1] with x hx
      exact (S_iso_deriv_eq_Y_ext_deriv_mid hx.1.le hx.2.le).symm

theorem S_iso_deriv_continuous : Continuous S_iso_deriv := by
  rw [continuous_iff_continuousAt]
  intro c
  by_cases hc34 : c < 3 / 4
  · exact S_iso_deriv_continuousAt_lt_3_4 hc34
  · have h1mc : 1 - c < 3 / 4 := by linarith
    have hcomp : ContinuousAt (fun x => -S_iso_deriv (1 - x)) c :=
      ((S_iso_deriv_continuousAt_lt_3_4 h1mc).comp (continuous_const.sub
        continuous_id).continuousAt).neg
    have hfn : (fun x => -S_iso_deriv (1 - x)) = S_iso_deriv := by
      ext x; rw [S_iso_deriv_symm, neg_neg]
    rwa [hfn] at hcomp

theorem S_iso_deriv_continuousOn : ContinuousOn S_iso_deriv (Set.Icc 0 1) :=
  S_iso_deriv_continuous.continuousOn

private theorem S_iso_deriv_hasDerivAt_lt_3_4 {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 3 / 4) (hne1 : c ≠ a1_iso) (hne2 : c ≠ a2_iso) :
    HasDerivAt S_iso_deriv (S_iso_deriv2 c) c := by
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hd2 : S_iso_deriv2 c = 0 := by
      unfold S_iso_deriv2 S_iso_deriv2_left
      rw [ite_eq_left (by unfold a1_iso at hlt1; linarith), ite_eq_left hlt1]
    rw [hd2]
    refine (hasDerivAt_const c kap0_iso_real).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hc0 hlt1] with x hx
    unfold S_iso_deriv S_iso_deriv_left
    rw [ite_eq_left (by unfold a1_iso at hx; linarith [hx.2]), ite_eq_left hx.2.le]
  · exact absurd rfl hne1
  · rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
    · have hd2 : S_iso_deriv2 c = -(2 * Real.pi * rho_iso_real) / Y_ext c := by
        unfold S_iso_deriv2 S_iso_deriv2_left
        have hhalf : c ≤ 1 / 2 := by unfold a2_iso at hlt2; linarith
        rw [ite_eq_left hhalf, ite_eq_right (not_lt.mpr hgt1.le), ite_eq_left hlt2,
          Y_iso_eq_Y_ext hgt1.le hhalf]
      rw [hd2]
      refine (sPiece2Deriv_hasDerivAt (by unfold a1_iso at hgt1; linarith)
        (by unfold a2_iso at hlt2; linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact S_iso_deriv_eq_sPiece2Deriv hx.1.le hx.2.le
    · exact absurd rfl hne2
    · have hd2 : S_iso_deriv2 c = -(2 * Real.pi) / Y_ext c := by
        unfold S_iso_deriv2 S_iso_deriv2_left
        by_cases hhalf : c ≤ 1 / 2
        · rw [ite_eq_left hhalf, ite_eq_right (by unfold a1_iso a2_iso at *; linarith),
            ite_eq_right (not_lt.mpr hgt2.le),
            Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) hhalf]
        · rw [ite_eq_right hhalf]
          have h1mc_gt2 : a2_iso < 1 - c := by unfold a2_iso; linarith
          have h1mc_half : 1 - c ≤ 1 / 2 := by linarith
          rw [ite_eq_right (by unfold a1_iso a2_iso at *; linarith),
            ite_eq_right (not_lt.mpr h1mc_gt2.le),
            Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) h1mc_half,
            Y_ext_symm (by unfold a2_iso at hgt2; linarith) (by linarith)]
      rw [hd2]
      refine (Y_ext_deriv_hasDerivAt (by unfold a2_iso at hgt2; linarith)
        (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt2 hc1] with x hx
      exact S_iso_deriv_eq_Y_ext_deriv_mid hx.1.le hx.2.le

theorem S_iso_deriv_antitoneOn : AntitoneOn S_iso_deriv (Set.Icc 0 1) := by
  let K : Finset ℝ := {a1_iso, a2_iso, 1 - a2_iso, 1 - a1_iso}
  have hmono : MonotoneOn (-S_iso_deriv) (Set.Icc 0 1) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset K S_iso_deriv_continuousOn.neg ?_
    intro c hc hcK
    simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or] at hcK
    obtain ⟨hne1, hne2, hne3, hne4⟩ := hcK
    have hd : HasDerivAt S_iso_deriv (S_iso_deriv2 c) c := by
      by_cases hc34 : c < 3 / 4
      · exact S_iso_deriv_hasDerivAt_lt_3_4 hc.1 hc34 hne1 hne2
      · have h1mc0 : 0 < 1 - c := by linarith [hc.2]
        have h1mc34 : 1 - c < 3 / 4 := by linarith
        have h1ne1 : 1 - c ≠ a1_iso := fun h => hne4 (by linarith)
        have h1ne2 : 1 - c ≠ a2_iso := fun h => hne3 (by linarith)
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
          ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
        have hcomp := (S_iso_deriv_hasDerivAt_lt_3_4 h1mc0 h1mc34 h1ne1 h1ne2).comp c hsub
        have hfn : (S_iso_deriv ∘ fun x => 1 - x) = -S_iso_deriv := by
          ext x; exact S_iso_deriv_symm x
        rw [hfn, S_iso_deriv2_symm c] at hcomp
        simpa using hcomp.neg
    refine ⟨-S_iso_deriv2 c, hd.neg, ?_⟩
    have hle0 : ∀ w : ℝ, S_iso_deriv2_left w ≤ 0 := by
      intro w
      unfold S_iso_deriv2_left
      split_ifs
      · exact le_rfl
      · have hrho : 0 < rho_iso_real := lt_trans zero_lt_one rho_iso_gt_one_aux
        have hpos : 0 < (2 * Real.pi * rho_iso_real) / Y_iso w := div_pos (by positivity)
          (Y_iso_pos w)
        rw [neg_div]; linarith
      · have hpos : 0 < (2 * Real.pi) / Y_iso w := div_pos (by positivity) (Y_iso_pos w)
        rw [neg_div]; linarith
    unfold S_iso_deriv2
    split_ifs <;> linarith [hle0 c, hle0 (1 - c)]
  intro x hx y hy hxy
  have h := hmono hx hy hxy
  simp only [Pi.neg_apply] at h
  linarith

theorem S_iso_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) S_iso := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) S_iso_continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun c hc => (S_iso_hasDerivAt hc.1 hc.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(S_iso_hasDerivAt hx.1 hx.2).deriv, (S_iso_hasDerivAt hy.1 hy.2).deriv]
    exact S_iso_deriv_antitoneOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

theorem S_iso_strictMonoOn_left : StrictMonoOn S_iso (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (S_iso_continuousOn.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_
  rw [interior_Icc]
  intro c hc
  rw [(S_iso_hasDerivAt hc.1 (by linarith [hc.2])).deriv]
  have hpos_mid : ∀ x : ℝ, a2_iso ≤ x → x < 1 / 2 → 0 < S_iso_deriv x := by
    intro x hx0 hx1
    rw [S_iso_deriv_eq_Y_ext_deriv_mid hx0 (by linarith)]
    unfold Y_ext_deriv
    have he_pos : 0 < e_ext x := by
      rw [← e_ext_half]
      exact e_ext_strictAntiOn ⟨by unfold a2_iso at hx0; linarith, by linarith⟩
        ⟨by norm_num, by norm_num⟩ hx1
    positivity
  by_cases hc2 : a2_iso ≤ c
  · exact hpos_mid c hc2 hc.2
  · exact lt_of_lt_of_le (hpos_mid a2_iso le_rfl (by unfold a2_iso; norm_num))
      (S_iso_deriv_antitoneOn ⟨hc.1.le, by linarith [hc.2]⟩
        ⟨by unfold a2_iso; norm_num, by unfold a2_iso; norm_num⟩ (le_of_not_ge hc2))

theorem S_iso_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ S_iso c := by
  by_cases hhalf : c ≤ 1 / 2
  · rw [← S_iso_zero]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hc0, hhalf⟩ hc0
  · rw [← S_iso_symm c, ← S_iso_zero]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨le_rfl, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by linarith)

theorem S_iso_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < S_iso c := by
  by_cases hhalf : c ≤ 1 / 2
  · rw [← S_iso_zero]
    exact S_iso_strictMonoOn_left ⟨le_rfl, by norm_num⟩ ⟨hc0.le, hhalf⟩ hc0
  · rw [← S_iso_symm c, ← S_iso_zero]
    exact S_iso_strictMonoOn_left ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem S_iso_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : S_iso c ≤ 1 := by
  rw [← S_iso_half]
  by_cases hhalf : c ≤ 1 / 2
  · exact S_iso_strictMonoOn_left.monotoneOn ⟨hc0, hhalf⟩ ⟨by norm_num, le_rfl⟩ hhalf
  · rw [← S_iso_symm c]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by norm_num, le_rfl⟩ (by linarith)

theorem S_iso_antitoneOn_right : AntitoneOn S_iso (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [← S_iso_symm x, ← S_iso_symm y]
  exact S_iso_strictMonoOn_left.monotoneOn
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

theorem S_iso_sub_le_kap0_mul {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    S_iso b - S_iso a ≤ kap0_iso_real * (b - a) := by
  let g : ℝ → ℝ := fun x => kap0_iso_real * x - S_iso x
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).sub
      (S_iso_continuousOn.mono (Set.Icc_subset_Icc ha0 hb1))
  have hd0 : S_iso_deriv 0 = kap0_iso_real := by
    unfold S_iso_deriv S_iso_deriv_left
    rw [ite_eq_left (by norm_num), ite_eq_left (by unfold a1_iso; norm_num)]
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab hg_cont (fun x hx _ => by
    refine ⟨kap0_iso_real - S_iso_deriv x, ?_, ?_⟩
    · exact (((hasDerivAt_id x).const_mul kap0_iso_real).congr_deriv (by ring)).sub
        (S_iso_hasDerivAt (lt_of_le_of_lt ha0 hx.1) (lt_of_lt_of_le hx.2 hb1))
    · rw [← hd0]
      exact sub_nonneg.mpr (S_iso_deriv_antitoneOn ⟨le_rfl, by norm_num⟩
        ⟨(lt_of_le_of_lt ha0 hx.1).le, (lt_of_lt_of_le hx.2 hb1).le⟩
        (lt_of_le_of_lt ha0 hx.1).le))
  dsimp only [g] at hle
  linarith

theorem S_iso_le_kap0_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    S_iso c ≤ kap0_iso_real * c := by
  have h := S_iso_sub_le_kap0_mul le_rfl hc0 hc1
  rw [S_iso_zero] at h
  linarith

/-! ## Evaluator Soundness: `SValDerivPt_sound` & `SD2Encl_sound` -/

private theorem cA1_exact : cA1.ok = true ∧ cA1.R = 0 ∧ cA1.mid = a1_iso := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_cA1 (by decide +kernel))).symm

private theorem cA2_exact : cA2.ok = true ∧ cA2.R = 0 ∧ cA2.mid = a2_iso := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_cA2 (by decide +kernel))).symm

private theorem half_exact_R : B.half.ok = true ∧ B.half.R = 0 ∧ B.half.mid = 1 / 2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_half (by decide +kernel))).symm

private def sResLeft (p : B) (yp : B × B) : B × B :=
  bsel (B.exactEq p B.zero) (B.zero, fastKap0Iso)
    (bsel (B.exactEq p B.half) (B.one, B.zero)
      (bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
        (bsel (B.le cA2 p) yp
          (B.sub (B.mul fastKap0Iso p)
             (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),
           B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))))

private theorem Bmem_fastKap0Iso : Bmem fastKap0Iso kap0_iso_real :=
  fastKap0Iso_eq.symm ▸ Bmem_kap0Iso

private theorem Bmem_fastRhoIso : Bmem fastRhoIso rho_iso_real :=
  fastRhoIso_eq.symm ▸ Bmem_rhoIso

private theorem Bmem_fastCY1 : Bmem fastCY1 (Y_iso a1_iso) :=
  fastCY1_eq.symm ▸ Bmem_cY1

private theorem Bmem_fastCY1p : Bmem fastCY1p (Y_iso_deriv a1_iso) :=
  fastCY1p_eq.symm ▸ Bmem_cY1p

private theorem Bmem_fastPi : Bmem B.fastPi Real.pi :=
  B.fastPi_eq.symm ▸ Bmem_pi

private theorem sResLeft_sound {p : B} {w : ℝ}
    (hp_ok : p.ok = true) (hp_R : p.R = 0) (hp : Bmem p w) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    let res := sResLeft p (YValDerivLeft p)
    Bmem res.1 (S_iso_left w) ∧ Bmem res.2 (S_iso_deriv_left w) := by
  have _ := hw0
  generalize hyp_def : YValDerivLeft p = yp
  unfold sResLeft
  cases heq0 : B.exactEq p B.zero
  · rw [bsel_false]
    cases heqH : B.exactEq p B.half
    · rw [bsel_false]
      cases hle1 : B.le p cA1
      · rw [bsel_false]
        have hw_gt1 : a1_iso < w :=
          le_false_of_rad_zero hp_ok cA1_exact.1 hp_R cA1_exact.2.1 hp Bmem_cA1 hle1
        have hyp_sound := YValDerivLeft_sound hp hw_gt1.le hw1
        rw [hyp_def] at hyp_sound
        cases hle2 : B.le cA2 p
        · rw [bsel_false]
          have hw_lt2 : w < a2_iso :=
            le_false_of_rad_zero cA2_exact.1 hp_ok cA2_exact.2.1 hp_R Bmem_cA2 hp hle2
          have hsv : S_iso_left w =
              kap0_iso_real * w - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (w - a1_iso)
                - Y_iso w) := by
            unfold S_iso_left; rw [ite_eq_right (not_le.mpr hw_gt1), ite_eq_left hw_lt2.le]
          have hsd : S_iso_deriv_left w =
              kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv w) := by
            unfold S_iso_deriv_left; rw [ite_eq_right (not_le.mpr hw_gt1), ite_eq_left hw_lt2.le]
          rw [hsv, hsd]
          exact ⟨Bmem_sub (Bmem_mul Bmem_fastKap0Iso hp)
              (Bmem_mul Bmem_fastRhoIso
                (Bmem_sub (Bmem_add Bmem_fastCY1 (Bmem_mul Bmem_fastCY1p (Bmem_sub hp Bmem_cA1)))
                  hyp_sound.1)),
            Bmem_sub Bmem_fastKap0Iso (Bmem_mul Bmem_fastRhoIso (Bmem_sub Bmem_fastCY1p
              hyp_sound.2))⟩
        · rw [bsel_true]
          have hw_ge2 : a2_iso ≤ w := B.le_sound hle2 Bmem_cA2 hp
          have hsv : S_iso_left w = Y_iso w := by
            have h := S_iso_eq_Y_ext_mid hw_ge2 (by linarith)
            unfold S_iso at h; rw [ite_eq_left hw1] at h
            exact h.trans (Y_iso_eq_Y_ext hw_gt1.le hw1).symm
          have hsd : S_iso_deriv_left w = Y_iso_deriv w := by
            have h := S_iso_deriv_eq_Y_ext_deriv_mid hw_ge2 (by linarith)
            unfold S_iso_deriv at h; rw [ite_eq_left hw1] at h
            exact h.trans (Y_iso_deriv_eq_Y_ext_deriv hw_gt1.le hw1).symm
          rw [hsv, hsd]
          exact hyp_sound
      · rw [bsel_true]
        have hw_le1 : w ≤ a1_iso := B.le_sound hle1 hp Bmem_cA1
        have hsv : S_iso_left w = kap0_iso_real * w := by unfold S_iso_left; rw [ite_eq_left hw_le1]
        have hsd : S_iso_deriv_left w = kap0_iso_real := by unfold S_iso_deriv_left; rw [ite_eq_left
          hw_le1]
        rw [hsv, hsd]
        exact ⟨Bmem_mul Bmem_fastKap0Iso hp, Bmem_fastKap0Iso⟩
    · rw [bsel_true]
      have hw_eq : w = 1 / 2 := B.exactEq_sound heqH hp Bmem_half
      rw [hw_eq]
      have hsv : S_iso_left (1 / 2) = 1 := by
        unfold S_iso_left
        rw [ite_eq_right (by unfold a1_iso; norm_num), ite_eq_right (by unfold a2_iso; norm_num)]
        exact Y_iso_half
      have hsd : S_iso_deriv_left (1 / 2) = 0 := by
        unfold S_iso_deriv_left
        rw [ite_eq_right (by unfold a1_iso; norm_num), ite_eq_right (by unfold a2_iso; norm_num),
          Y_iso_deriv_half]
      rw [hsv, hsd]
      exact ⟨Bmem_one, Bmem_zero⟩
  · rw [bsel_true]
    have hw_eq : w = 0 := B.exactEq_sound heq0 hp Bmem_zero
    rw [hw_eq]
    have hsv : S_iso_left 0 = 0 := by
      unfold S_iso_left; rw [ite_eq_left (by unfold a1_iso; norm_num), mul_zero]
    have hsd : S_iso_deriv_left 0 = kap0_iso_real := by
      unfold S_iso_deriv_left; rw [ite_eq_left (by unfold a1_iso; norm_num)]
    rw [hsv, hsd]
    exact ⟨Bmem_zero, Bmem_fastKap0Iso⟩

private theorem SValDerivExactPt_eq (p0 : B) :
    SValDerivExactPt p0 =
      let okPt := band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one)))
      let isRight := B.lt B.half p0
      let p := bsel isRight (B.sub B.one p0) p0
      let resLeft := sResLeft p (YValDerivLeft p)
      let sv := resLeft.1
      let sdv := bsel isRight (B.neg resLeft.2) resLeft.2
      (⟨sv.M, sv.R, band okPt sv.ok⟩, ⟨sdv.M, sdv.R, band okPt sdv.ok⟩) := rfl

private theorem Bmem_and_ok (b : B) (okPt : Bool) {x : ℝ} (h : okPt = true → Bmem b x) :
    Bmem ⟨b.M, b.R, band okPt b.ok⟩ x := by
  intro hok
  obtain ⟨hokPt, hb_ok⟩ := band_eq_true_iff.mp hok
  exact h hokPt hb_ok

private theorem SValDerivExactPt_sound {p0 : B} {x : ℝ} (hx : Bmem p0 x) :
    let (vB, dB) := SValDerivExactPt p0
    Bmem vB (S_iso x) ∧ Bmem dB (S_iso_deriv x) := by
  rw [SValDerivExactPt_eq]
  dsimp only []
  have hmain : band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one))) = true →
      let isRight := B.lt B.half p0
      let p := bsel isRight (B.sub B.one p0) p0
      let resLeft := sResLeft p (YValDerivLeft p)
      Bmem resLeft.1 (S_iso x) ∧
      Bmem (bsel isRight (B.neg resLeft.2) resLeft.2) (S_iso_deriv x) := by
    intro hokPt
    obtain ⟨hp0_ok, h1⟩ := band_eq_true_iff.mp hokPt
    obtain ⟨hbeqR, h2⟩ := band_eq_true_iff.mp h1
    obtain ⟨hnn, hle1⟩ := band_eq_true_iff.mp h2
    have hp0_R : p0.R = 0 := Nat.eq_of_beq_eq_true hbeqR
    have hx0 : 0 ≤ x := B.nonneg_sound hnn hx
    have hx1 : x ≤ 1 := B.le_sound hle1 hx Bmem_one
    dsimp only []
    cases hisR : B.lt B.half p0
    · simp only [bsel_false]
      have hx_half : x ≤ 1 / 2 :=
        lt_false_of_rad_zero half_exact_R.1 hp0_ok half_exact_R.2.1 hp0_R Bmem_half hx hisR
      have hsv : S_iso x = S_iso_left x := by unfold S_iso; rw [ite_eq_left hx_half]
      have hsd : S_iso_deriv x = S_iso_deriv_left x := by
        unfold S_iso_deriv
        rw [ite_eq_left hx_half]
      rw [hsv, hsd]
      exact sResLeft_sound hp0_ok hp0_R hx hx0 hx_half
    · simp only [bsel_true]
      have hx_gt : 1 / 2 < x := B.lt_sound hisR Bmem_half hx
      obtain ⟨hsub_ok, hsub_R⟩ := sub_one_rad_zero hp0_ok hp0_R hx hx1
      have hres := sResLeft_sound hsub_ok hsub_R (Bmem_sub Bmem_one hx) (by linarith) (by linarith)
      have hsv : S_iso x = S_iso_left (1 - x) := by
        unfold S_iso
        rw [ite_eq_right (not_le.mpr hx_gt)]
      have hsd : S_iso_deriv x = -S_iso_deriv_left (1 - x) := by
        unfold S_iso_deriv; rw [ite_eq_right (not_le.mpr hx_gt)]
      rw [hsv, hsd]
      exact ⟨hres.1, Bmem_neg hres.2⟩
  exact ⟨Bmem_and_ok _ _ (fun h => (hmain h).1), Bmem_and_ok _ _ (fun h => (hmain h).2)⟩

private theorem SValDerivExactPt_ok_false {p0 : B} (h : p0.ok = false) :
    (SValDerivExactPt p0).1.ok = false ∧ (SValDerivExactPt p0).2.ok = false := by
  rw [SValDerivExactPt_eq, h]
  exact ⟨rfl, rfl⟩

private theorem SValDerivPt_eq (cB : B) :
    SValDerivPt cB =
      bsel (B.exactEq cB.lower01 cB.upper01) (SValDerivExactPt cB.lower01)
        (let pl := SValDerivExactPt cB.lower01
         let ph := SValDerivExactPt cB.upper01
         let lo := B.min pl.1 ph.1
         let hi := bsel (band (B.lt cB.lower01 B.half) (B.lt B.half cB.upper01)) B.one (B.max pl.1
           ph.1)
         (B.hull lo hi, B.hull ph.2 pl.2)) := rfl

private theorem band_true_left (b : Bool) : band true b = b := by
  cases b <;> rfl

theorem SValDerivPt_sound {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let (vB, dB) := SValDerivPt cB
    Bmem vB (S_iso c) ∧ Bmem dB (S_iso_deriv c) := by
  dsimp only []
  rw [SValDerivPt_eq]
  cases hc_ok : cB.ok
  · have hcl_ok : cB.lower01.ok = false := hc_ok
    obtain ⟨hpl1, hpl2⟩ := SValDerivExactPt_ok_false hcl_ok
    cases B.exactEq cB.lower01 cB.upper01
    · rw [bsel_false]
      dsimp only []
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : (SValDerivExactPt cB.lower01).1.ok = true :=
          (band_eq_true_iff.mp (band_eq_true_iff.mp h).1).1
        rw [hpl1] at h1; cases h1
      · have h2 : (SValDerivExactPt cB.lower01).2.ok = true :=
          (band_eq_true_iff.mp h).2
        rw [hpl2] at h2; cases h2
    · rw [bsel_true]
      exact ⟨fun h => (by rw [hpl1] at h; cases h), fun h => (by rw [hpl2] at h; cases h)⟩
  · obtain ⟨hcl_ok_eq, hch_ok_eq, _, _, hcl0, hcl_le, hch_ge, hch1⟩ :=
      B.lower01_upper01_spec (hc hc_ok) hc0 hc1
    have hcl_ok : cB.lower01.ok = true := hcl_ok_eq.trans hc_ok
    have hch_ok : cB.upper01.ok = true := hch_ok_eq.trans hc_ok
    have hcl_R : cB.lower01.R = 0 := rfl
    have hch_R : cB.upper01.R = 0 :=
      congrArg B.R (rfl : cB.upper01 = ⟨Nat.add B.cO (B.natMin B.cS (B.hiNat cB)), 0, cB.ok⟩)
    have hpl := SValDerivExactPt_sound (p0 := cB.lower01) Bmem_mid_of_rad_zero
    have hph := SValDerivExactPt_sound (p0 := cB.upper01) Bmem_mid_of_rad_zero
    cases heq : B.exactEq cB.lower01 cB.upper01
    · rw [bsel_false]
      dsimp only []
      have hpl1 : Bmem (SValDerivExactPt cB.lower01).1 (S_iso cB.lower01.mid) := hpl.1
      have hpl2 : Bmem (SValDerivExactPt cB.lower01).2 (S_iso_deriv cB.lower01.mid) := hpl.2
      have hph1 : Bmem (SValDerivExactPt cB.upper01).1 (S_iso cB.upper01.mid) := hph.1
      have hph2 : Bmem (SValDerivExactPt cB.upper01).2 (S_iso_deriv cB.upper01.mid) := hph.2
      refine ⟨?_, ?_⟩
      · have hlo_mem := Bmem_min hpl1 hph1
        have hlo_le : min (S_iso cB.lower01.mid) (S_iso cB.upper01.mid) ≤ S_iso c :=
          S_iso_concaveOn.min_le_of_mem_Icc ⟨hcl0, by linarith⟩ ⟨by linarith, hch1⟩ ⟨hcl_le, hch_ge⟩
        cases hstrad : band (B.lt cB.lower01 B.half) (B.lt B.half cB.upper01)
        · rw [bsel_false]
          have hhi_le : S_iso c ≤ max (S_iso cB.lower01.mid) (S_iso cB.upper01.mid) := by
            cases hlt1 : B.lt cB.lower01 B.half
            · have hge_half : 1 / 2 ≤ cB.lower01.mid :=
                lt_false_of_rad_zero hcl_ok half_exact_R.1 hcl_R half_exact_R.2.1
                  Bmem_mid_of_rad_zero Bmem_half hlt1
              exact (S_iso_antitoneOn_right ⟨hge_half, by linarith⟩ ⟨by linarith, hc1⟩ hcl_le).trans
                (le_max_left _ _)
            · rw [hlt1, band_true_left] at hstrad
              have hle_half : cB.upper01.mid ≤ 1 / 2 :=
                lt_false_of_rad_zero half_exact_R.1 hch_ok half_exact_R.2.1 hch_R
                  Bmem_half Bmem_mid_of_rad_zero hstrad
              exact (S_iso_strictMonoOn_left.monotoneOn ⟨hc0, by linarith⟩ ⟨by linarith, hle_half⟩
                hch_ge).trans
                (le_max_right _ _)
          exact Bmem_hull hlo_mem (Bmem_max hpl1 hph1)
            ⟨(min_le_left _ _).trans hlo_le, hhi_le.trans (le_max_right _ _)⟩
        · rw [bsel_true]
          exact Bmem_hull hlo_mem Bmem_one
            ⟨(min_le_left _ _).trans hlo_le, (S_iso_le_one hc0 hc1).trans (le_max_right _ _)⟩
      · exact Bmem_hull hph2 hpl2
          ⟨(min_le_left _ _).trans (S_iso_deriv_antitoneOn ⟨hc0, hc1⟩ ⟨by linarith, hch1⟩ hch_ge),
           (S_iso_deriv_antitoneOn ⟨hcl0, by linarith⟩ ⟨hc0, hc1⟩ hcl_le).trans (le_max_right _ _)⟩
    · rw [bsel_true]
      have heqm : cB.lower01.mid = cB.upper01.mid :=
        B.exactEq_sound heq Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      have hce : c = cB.lower01.mid := by linarith
      rw [hce]
      exact hpl

theorem Bmem_SValPt {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Bmem (SValPt cB) (S_iso c) :=
  (SValDerivPt_sound hc hc0 hc1).1

theorem Bmem_SDerivPt {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Bmem (SDerivPt cB) (S_iso_deriv c) :=
  (SValDerivPt_sound hc hc0 hc1).2

/-- `SD2Encl` encloses `S_iso_deriv2 u` for every non-knot `u ∈ [uLo, uHi] ⊆ [0, 1]`. -/
def IsIsoKnot (u : ℝ) : Prop :=
  u = a1_iso ∨ u = a2_iso ∨ u = 1 - a2_iso ∨ u = 1 - a1_iso

theorem S_iso_deriv_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hknot : ¬IsIsoKnot c) :
    HasDerivAt S_iso_deriv (S_iso_deriv2 c) c := by
  have hne1 : c ≠ a1_iso := fun h => hknot (Or.inl h)
  have hne2 : c ≠ a2_iso := fun h => hknot (Or.inr (Or.inl h))
  have hne3 : c ≠ 1 - a2_iso := fun h => hknot (Or.inr (Or.inr (Or.inl h)))
  have hne4 : c ≠ 1 - a1_iso := fun h => hknot (Or.inr (Or.inr (Or.inr h)))
  by_cases hc34 : c < 3 / 4
  · exact S_iso_deriv_hasDerivAt_lt_3_4 hc0 hc34 hne1 hne2
  · have h1mc0 : 0 < 1 - c := by linarith
    have h1mc34 : 1 - c < 3 / 4 := by linarith
    have h1ne1 : 1 - c ≠ a1_iso := fun h => hne4 (by linarith)
    have h1ne2 : 1 - c ≠ a2_iso := fun h => hne3 (by linarith)
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
      ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
    have hcomp := (S_iso_deriv_hasDerivAt_lt_3_4 h1mc0 h1mc34 h1ne1 h1ne2).comp c hsub
    have hfn : (S_iso_deriv ∘ fun x => 1 - x) = -S_iso_deriv := by
      ext x; exact S_iso_deriv_symm x
    rw [hfn, S_iso_deriv2_symm c] at hcomp
    simpa using hcomp.neg

private theorem mk_M_raw (M R : Nat) (k : Bool) : (B.mk M R k).M = M := rfl
private theorem mk_R_raw (M R : Nat) (k : Bool) : (B.mk M R k).R = R := rfl
private theorem mk_ok_raw (M R : Nat) (k : Bool) : (B.mk M R k).ok = k := rfl

private theorem lower01_eq_mk (a : B) :
    a.lower01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.loNat a))) 0 a.ok := rfl

private theorem upper01_eq_mk (a : B) :
    a.upper01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.hiNat a))) 0 a.ok := rfl

private theorem lower01_ok (a : B) : (a.lower01).ok = a.ok :=
  (congrArg B.ok (lower01_eq_mk a)).trans (mk_ok_raw _ _ _)

private theorem upper01_ok (a : B) : (a.upper01).ok = a.ok :=
  (congrArg B.ok (upper01_eq_mk a)).trans (mk_ok_raw _ _ _)

private theorem lower01_R (a : B) : (a.lower01).R = 0 :=
  (congrArg B.R (lower01_eq_mk a)).trans (mk_R_raw _ _ _)

private theorem upper01_R (a : B) : (a.upper01).R = 0 :=
  (congrArg B.R (upper01_eq_mk a)).trans (mk_R_raw _ _ _)

private theorem lower01_M_raw (a : B) :
    (a.lower01).M = Nat.add B.cO (B.natMin B.cS (B.loNat a)) :=
  (congrArg B.M (lower01_eq_mk a)).trans (mk_M_raw _ _ _)

private theorem upper01_M_raw (a : B) :
    (a.upper01).M = Nat.add B.cO (B.natMin B.cS (B.hiNat a)) :=
  (congrArg B.M (upper01_eq_mk a)).trans (mk_M_raw _ _ _)

private theorem natMin_eq_right_of_le {x y : ℕ} (h : y ≤ x) : B.natMin x y = y := by
  unfold B.natMin
  cases hb : Nat.blt x y
  · rfl
  · exfalso; exact Nat.not_lt_of_ge h (Eq.mp Nat.blt_eq hb)

private theorem lower01_mid_eq_lbOf {a : B} (h0 : 0 ≤ a.lbOf) (h1 : a.lbOf ≤ 1) :
    (a.lower01).mid = a.lbOf := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hcO : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hcS : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  have hM_raw := lower01_M_raw a
  unfold B.loNat at hM_raw
  generalize B.cO = cO_n at hcO hM_raw
  generalize B.cS = cS_n at hcS hM_raw
  unfold B.lbOf B.mid B.rad at h0 h1 ⊢
  have hge : cO_n + a.R ≤ a.M := by
    have hR : (cO_n : ℝ) + a.R ≤ a.M := by
      rw [hcO]
      linarith [(le_div_iff₀ hS).mp (by linarith : 0 ≤ ((a.M : ℝ) - 2 ^ 192 - a.R) / 2 ^ 96)]
    exact_mod_cast hR
  have hle : a.M - (cO_n + a.R) ≤ cS_n := by
    have hR : ((a.M - (cO_n + a.R) : ℕ) : ℝ) ≤ cS_n := by
      rw [Nat.cast_sub hge, Nat.cast_add, hcO, hcS]
      linarith [(div_le_one hS).mp (by linarith : ((a.M : ℝ) - 2 ^ 192 - a.R) / 2 ^ 96 ≤ 1)]
    exact_mod_cast hR
  simp only [Nat.add_eq, Nat.sub_eq] at hM_raw
  rw [hM_raw, natMin_eq_right_of_le hle, Nat.cast_add, Nat.cast_sub hge, Nat.cast_add, hcO]
  ring

private theorem upper01_mid_eq_ubOf {a : B} (h0 : 0 ≤ a.ubOf) (h1 : a.ubOf ≤ 1) :
    (a.upper01).mid = a.ubOf := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hcO : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hcS : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  have hM_raw := upper01_M_raw a
  unfold B.hiNat at hM_raw
  generalize B.cO = cO_n at hcO hM_raw
  generalize B.cS = cS_n at hcS hM_raw
  unfold B.ubOf B.mid B.rad at h0 h1 ⊢
  have hge : cO_n ≤ a.M + a.R := by
    have hR : (cO_n : ℝ) ≤ (a.M : ℝ) + a.R := by
      rw [hcO]
      linarith [(le_div_iff₀ hS).mp (by linarith : 0 ≤ ((a.M : ℝ) - 2 ^ 192 + a.R) / 2 ^ 96)]
    exact_mod_cast hR
  have hle : (a.M + a.R) - cO_n ≤ cS_n := by
    have hR : (((a.M + a.R) - cO_n : ℕ) : ℝ) ≤ cS_n := by
      rw [Nat.cast_sub hge, Nat.cast_add, hcO, hcS]
      linarith [(div_le_one hS).mp (by linarith : ((a.M : ℝ) - 2 ^ 192 + a.R) / 2 ^ 96 ≤ 1)]
    exact_mod_cast hR
  simp only [Nat.add_eq, Nat.sub_eq] at hM_raw
  rw [hM_raw, natMin_eq_right_of_le hle, Nat.cast_add, Nat.cast_sub hge, Nat.cast_add, hcO]
  ring

private theorem lt_true_of_rad_zero {a b : B}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (ha_R : a.R = 0) (hb_R : b.R = 0) (hlt : a.mid < b.mid) :
    B.lt a b = true := by
  unfold B.mid at hlt
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hM : (a.M : ℝ) < b.M := by linarith [(div_lt_div_iff_of_pos_right hS).mp hlt]
  have hMnat : a.M < b.M := (Nat.cast_lt (α := ℝ)).mp hM
  unfold B.lt
  rw [ha_ok, hb_ok, ha_R, hb_R]
  simp only [band, Nat.add_eq, Nat.add_zero]
  rw [Nat.blt_eq.mpr hMnat]

private theorem sd2_wPair_spec {ul uh : B} {u : ℝ}
    (hul_ok : ul.ok = true) (huh_ok : uh.ok = true)
    (hul_R : ul.R = 0) (huh_R : uh.R = 0)
    (hul0 : 0 ≤ ul.mid) (hul_u : ul.mid ≤ u) (hu_uh : u ≤ uh.mid) (huh1 : uh.mid ≤ 1) :
    let wPair :=
      bsel (B.le uh B.half) (ul, uh)
        (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
          ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
    let w := if u ≤ 1 / 2 then u else 1 - u
    wPair.1.ok = true ∧ wPair.2.ok = true ∧ wPair.1.R = 0 ∧ wPair.2.R = 0 ∧
    0 ≤ wPair.1.mid ∧ wPair.1.mid ≤ w ∧ w ≤ wPair.2.mid ∧ wPair.2.mid ≤ 1 / 2 := by
  dsimp only []
  cases hle1 : B.le uh B.half
  · rw [bsel_false]
    obtain ⟨h1uh_ok, h1uh_R⟩ := sub_one_rad_zero huh_ok huh_R Bmem_mid_of_rad_zero huh1
    have h1uh_mid : (B.sub B.one uh).mid = 1 - uh.mid :=
      (eq_mid_of_Bin_rad_zero h1uh_R ((Bmem_sub Bmem_one Bmem_mid_of_rad_zero) h1uh_ok)).symm
    obtain ⟨h1uh_lo_ok_eq, _, _, _, h1uh_lo0, h1uh_lo_le, _, _⟩ :=
      B.lower01_upper01_spec (Bmem_sub Bmem_one Bmem_mid_of_rad_zero h1uh_ok)
        (by linarith) (by linarith)
    have h1uh_lo_ok : (B.sub B.one uh).lower01.ok = true := h1uh_lo_ok_eq.trans h1uh_ok
    cases hle2 : B.le B.half ul
    · rw [bsel_false]
      have hmin_mem := Bmem_min (a := ul) (b := (B.sub B.one uh).lower01)
        Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      have hmin_ok : (B.min ul (B.sub B.one uh).lower01).ok = true := by
        change band ul.ok (B.sub B.one uh).lower01.ok = true
        rw [hul_ok, h1uh_lo_ok]; rfl
      have hmin_ge0 : 0 ≤ min ul.mid (B.sub B.one uh).lower01.mid := le_min hul0 h1uh_lo0
      have hmin_le_w : min ul.mid (B.sub B.one uh).lower01.mid ≤ (if u ≤ 1 / 2 then u else 1 - u)
        := by
        split_ifs with hu_half
        · exact (min_le_left _ _).trans hul_u
        · exact (min_le_right _ _).trans (h1uh_lo_le.trans (by linarith))
      have hw_le_half : (if u ≤ 1 / 2 then u else 1 - u) ≤ 1 / 2 := by
        split_ifs with hu_half <;> linarith
      obtain ⟨hwLo_ok_eq, _, _, _, hwLo0, hwLo_le, _, _⟩ :=
        B.lower01_upper01_spec (hmin_mem hmin_ok) hmin_ge0 (hmin_le_w.trans (by linarith))
      exact ⟨hwLo_ok_eq.trans hmin_ok, half_exact_R.1, rfl, half_exact_R.2.1,
        hwLo0, hwLo_le.trans hmin_le_w, hw_le_half.trans half_exact_R.2.2.symm.le,
        half_exact_R.2.2.le⟩
    · rw [bsel_true]
      have hul_ge_half : 1 / 2 ≤ ul.mid :=
        B.le_sound hle2 Bmem_half Bmem_mid_of_rad_zero
      obtain ⟨h1ul_ok, h1ul_R⟩ :=
        sub_one_rad_zero hul_ok hul_R Bmem_mid_of_rad_zero (hu_uh.trans huh1 |>.trans' hul_u)
      have h1ul_mid : (B.sub B.one ul).mid = 1 - ul.mid :=
        (eq_mid_of_Bin_rad_zero h1ul_R ((Bmem_sub Bmem_one Bmem_mid_of_rad_zero) h1ul_ok)).symm
      have h1ul_rad : (B.sub B.one ul).rad = 0 := by unfold B.rad; rw [h1ul_R]; simp
      have h1ul_ub : (B.sub B.one ul).ubOf = 1 - ul.mid := by
        unfold B.ubOf; rw [h1ul_mid, h1ul_rad, add_zero]
      have hwHi_mid : (B.sub B.one ul).upper01.mid = 1 - ul.mid := by
        rw [upper01_mid_eq_ubOf (by rw [h1ul_ub]; linarith) (by rw [h1ul_ub]; linarith), h1ul_ub]
      have hw_eq : (if u ≤ 1 / 2 then u else 1 - u) = 1 - u := by
        split_ifs with hu_half <;> linarith
      rw [hw_eq]
      have h1ul_hi_ok : (B.sub B.one ul).upper01.ok = true := (upper01_ok _).trans h1ul_ok
      exact ⟨h1uh_lo_ok, h1ul_hi_ok, lower01_R _, upper01_R _, h1uh_lo0,
        h1uh_lo_le.trans (by linarith), by rw [hwHi_mid]; linarith, by rw [hwHi_mid]; linarith⟩
  · rw [bsel_true]
    have huh_half : uh.mid ≤ 1 / 2 := B.le_sound hle1 Bmem_mid_of_rad_zero Bmem_half
    have hw_eq : (if u ≤ 1 / 2 then u else 1 - u) = u := ite_eq_left (hu_uh.trans huh_half)
    rw [hw_eq]
    exact ⟨hul_ok, huh_ok, hul_R, huh_R, hul0, hul_u, hu_uh, huh_half⟩

private theorem sd2_piece2_bounds {wLo wHi : B}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hw_ord : wLo.mid ≤ wHi.mid)
    (hguard : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
      (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))) = true) :
    let pLo := (B.max wLo cA1).lower01
    let pHi := (B.min wHi cA2).upper01
    pLo.ok = true ∧ pHi.ok = true ∧ pLo.R = 0 ∧ pHi.R = 0 ∧
    pLo.mid = max wLo.mid a1_iso - 2 / 2 ^ 96 ∧
    pHi.mid = min wHi.mid a2_iso + 2 / 2 ^ 96 ∧
    1 / 256 - 2 / 2 ^ 96 ≤ pLo.mid ∧ pLo.mid ≤ 1 / 4 + 2 / 2 ^ 96 ∧
    1 / 256 - 2 / 2 ^ 96 ≤ pHi.mid ∧ pHi.mid ≤ 1 / 4 + 2 / 2 ^ 96 ∧
    (YValLeft pLo).ok = true ∧ B.invV (YValLeft pLo) = true ∧
    (YValLeft pHi).ok = true ∧ B.invV (YValLeft pHi) = true := by
  have _ := hw_ord
  have hw_dom : wLo.mid ≤ a2_iso ∧ a1_iso ≤ wHi.mid := by
    rcases bor_eq_true_iff.mp hguard with h1 | h2
    · obtain ⟨hlt1, hlt2⟩ := band_eq_true_iff.mp h1
      exact ⟨(B.lt_sound hlt1 Bmem_mid_of_rad_zero Bmem_cA2).le,
             (B.lt_sound hlt2 Bmem_cA1 Bmem_mid_of_rad_zero).le⟩
    · obtain ⟨heqW, hborA⟩ := band_eq_true_iff.mp h2
      have heq_mid : wLo.mid = wHi.mid :=
        B.exactEq_sound heqW Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      rcases bor_eq_true_iff.mp hborA with heq1 | heq2
      · have hm : wLo.mid = a1_iso := B.exactEq_sound heq1 Bmem_mid_of_rad_zero Bmem_cA1
        exact ⟨by unfold a1_iso a2_iso at *; linarith, by linarith⟩
      · have hm : wLo.mid = a2_iso := B.exactEq_sound heq2 Bmem_mid_of_rad_zero Bmem_cA2
        exact ⟨by linarith, by unfold a1_iso a2_iso at *; linarith⟩
  obtain ⟨hmax_ok, hmax_R, hmax_mid⟩ := B_max_rad_zero hwLo_R cA1_exact.2.1
  rw [hwLo_ok, cA1_exact.1] at hmax_ok
  rw [cA1_exact.2.2] at hmax_mid
  simp only [band] at hmax_ok
  obtain ⟨hmin_ok, hmin_R, hmin_mid⟩ := B_min_rad_zero hwHi_R cA2_exact.2.1
  rw [hwHi_ok, cA2_exact.1] at hmin_ok
  rw [cA2_exact.2.2] at hmin_mid
  simp only [band] at hmin_ok
  have hmax_rad : (B.max wLo cA1).rad = 2 / 2 ^ 96 := by
    unfold B.rad; rw [hmax_R]; norm_num
  have hmin_rad : (B.min wHi cA2).rad = 2 / 2 ^ 96 := by
    unfold B.rad; rw [hmin_R]; norm_num
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have ha1 : a1_iso = 1 / 256 := rfl
  have ha2 : a2_iso = 1 / 4 := rfl
  have hmax_lo : a1_iso ≤ max wLo.mid a1_iso := le_max_right _ _
  have hmax_hi : max wLo.mid a1_iso ≤ a2_iso := max_le hw_dom.1 (by linarith)
  have hmin_lo : a1_iso ≤ min wHi.mid a2_iso := le_min hw_dom.2 (by linarith)
  have hmin_hi : min wHi.mid a2_iso ≤ a2_iso := min_le_right _ _
  have hpLo_mid : (B.max wLo cA1).lower01.mid = max wLo.mid a1_iso - 2 / 2 ^ 96 := by
    have hlb : (B.max wLo cA1).lbOf = max wLo.mid a1_iso - 2 / 2 ^ 96 := by
      unfold B.lbOf; rw [hmax_mid, hmax_rad]
    rw [lower01_mid_eq_lbOf (by rw [hlb]; linarith) (by rw [hlb]; linarith), hlb]
  have hpHi_mid : (B.min wHi cA2).upper01.mid = min wHi.mid a2_iso + 2 / 2 ^ 96 := by
    have hub : (B.min wHi cA2).ubOf = min wHi.mid a2_iso + 2 / 2 ^ 96 := by
      unfold B.ubOf; rw [hmin_mid, hmin_rad]
    rw [upper01_mid_eq_ubOf (by rw [hub]; linarith) (by rw [hub]; linarith), hub]
  have hpLo_lo : 1 / 256 - 2 / 2 ^ 96 ≤ (B.max wLo cA1).lower01.mid := by
    rw [hpLo_mid]; linarith
  have hpLo_hi : (B.max wLo cA1).lower01.mid ≤ 1 / 4 + 2 / 2 ^ 96 := by
    rw [hpLo_mid]; linarith
  have hpHi_lo : 1 / 256 - 2 / 2 ^ 96 ≤ (B.min wHi cA2).upper01.mid := by
    rw [hpHi_mid]; linarith
  have hpHi_hi : (B.min wHi cA2).upper01.mid ≤ 1 / 4 + 2 / 2 ^ 96 := by
    rw [hpHi_mid]; linarith
  have hpLo_ok : (B.max wLo cA1).lower01.ok = true := (lower01_ok _).trans hmax_ok
  have hpHi_ok : (B.min wHi cA2).upper01.ok = true := (upper01_ok _).trans hmin_ok
  obtain ⟨hyLo_ok, hyLo_inv⟩ :=
    YValLeft_ok_invV_near_collar hpLo_ok (lower01_R _) hpLo_lo hpLo_hi
  obtain ⟨hyHi_ok, hyHi_inv⟩ :=
    YValLeft_ok_invV_near_collar hpHi_ok (upper01_R _) hpHi_lo hpHi_hi
  exact ⟨hpLo_ok, hpHi_ok, lower01_R _, upper01_R _, hpLo_mid, hpHi_mid,
    hpLo_lo, hpLo_hi, hpHi_lo, hpHi_hi, hyLo_ok, hyLo_inv, hyHi_ok, hyHi_inv⟩

private theorem bor_true_left (b : Bool) : bor true b = true := rfl

private theorem B_neg_ok (a : B) : (B.neg a).ok = a.ok := rfl

private theorem B_hull_ok (a b : B) : (B.hull a b).ok = band a.ok b.ok := rfl

private theorem mergeB_ok_of_right {cur nxt : B} (h : nxt.ok = true) :
    (mergeB cur nxt).ok = true := by
  unfold mergeB
  cases hcur : cur.ok
  · exact h
  · rw [bsel_true, B_hull_ok, hcur, h]; rfl

private theorem twoPiRho_ok : (B.mul (B.mul B.two B.fastPi) fastRhoIso).ok = true := by
  decide +kernel

private theorem le_ok_left_right {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true := by
  unfold B.le at h
  exact band_eq_true_iff.mp (band_eq_true_iff.mp h).1

private def sd2Acc1 (wLo wHi : B) : B :=
  bsel (bor (B.lt wLo cA1) (band (B.exactEq wLo wHi) (B.exactEq wLo cA1)))
    (mergeB ⟨0, 0, false⟩ B.zero)
    ⟨0, 0, false⟩

private def sd2Nxt2 (wLo wHi : B) : B :=
  let pLo := (B.max wLo cA1).lower01
  let pHi := (B.min wHi cA2).upper01
  let yLo := YValLeft pLo
  let yHi := bsel (B.exactEq pLo pHi) yLo (YValLeft pHi)
  let twoPiRho := B.mul (B.mul B.two B.fastPi) fastRhoIso
  B.hull (B.neg (B.div twoPiRho yLo)) (B.neg (B.div twoPiRho yHi))

private theorem sd2Nxt2_eq (wLo wHi : B) :
    sd2Nxt2 wLo wHi =
      B.hull
        (B.neg (B.div (B.mul (B.mul B.two B.fastPi) fastRhoIso) (YValLeft (B.max wLo cA1).lower01)))
        (B.neg (B.div (B.mul (B.mul B.two B.fastPi) fastRhoIso)
          (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
            (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01)))) := rfl

private def sd2Acc2 (wLo wHi : B) : B :=
  bsel (bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
            (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))))
    (mergeB (sd2Acc1 wLo wHi) (sd2Nxt2 wLo wHi))
    (sd2Acc1 wLo wHi)

private def sd2Nxt3 (wLo wHi : B) : B :=
  let pLo := (B.max wLo cA2).lower01
  let pHi := wHi.upper01
  let yLo := YValLeft pLo
  let yHi :=
    bsel (B.exactEq pHi B.half) B.one
      (bsel (B.exactEq pLo pHi) yLo (YValLeft pHi))
  let twoPi := B.mul B.two B.fastPi
  B.hull (B.neg (B.div twoPi yLo)) (B.neg (B.div twoPi yHi))

private theorem sd2Nxt3_eq (wLo wHi : B) :
    sd2Nxt3 wLo wHi =
      B.hull
        (B.neg (B.div (B.mul B.two B.fastPi) (YValLeft (B.max wLo cA2).lower01)))
        (B.neg (B.div (B.mul B.two B.fastPi)
          (bsel (B.exactEq wHi.upper01 B.half) B.one
            (bsel (B.exactEq (B.max wLo cA2).lower01 wHi.upper01)
              (YValLeft (B.max wLo cA2).lower01) (YValLeft wHi.upper01))))) := rfl

private def sd2Acc3 (wLo wHi : B) : B :=
  bsel (bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2)))
    (mergeB (sd2Acc2 wLo wHi) (sd2Nxt3 wLo wHi))
    (sd2Acc2 wLo wHi)

private theorem SD2Encl_eq (uLo uHi : B) :
    SD2Encl uLo uHi =
      let ul := uLo.lower01
      let uh := uHi.upper01
      let wPair :=
        bsel (B.le uh B.half) (ul, uh)
          (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
            ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
      let acc3 := sd2Acc3 wPair.1 wPair.2
      ⟨acc3.M, acc3.R, band (B.le ul uh) acc3.ok⟩ := rfl

private theorem sd2Nxt2_ok_of_guard {wLo wHi : B}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hw_ord : wLo.mid ≤ wHi.mid)
    (hg2 : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
      (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))) = true) :
    (sd2Nxt2 wLo wHi).ok = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hyLo_ok, hyLo_inv, hyHi_ok, hyHi_inv⟩ :=
    sd2_piece2_bounds hwLo_ok hwHi_ok hwLo_R hwHi_R hw_ord hg2
  have hyHi'_ok : (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
      (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01)).ok = true ∧
      B.invV (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
      (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01)) = true := by
    cases B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01
    · rw [bsel_false]; exact ⟨hyHi_ok, hyHi_inv⟩
    · rw [bsel_true]; exact ⟨hyLo_ok, hyLo_inv⟩
  rw [sd2Nxt2_eq, B_hull_ok, B_neg_ok, B_neg_ok, B_div_ok, B_div_ok,
    twoPiRho_ok, hyLo_ok, hyLo_inv, hyHi'_ok.1, hyHi'_ok.2]
  rfl

private theorem sd2Acc3_sound_piece2 {wLo wHi : B} {w : ℝ}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hwLo_w : wLo.mid ≤ w) (hw_wHi : w ≤ wHi.mid) (hwHi_half : wHi.mid ≤ 1 / 2)
    (hw_gt1 : a1_iso < w) (hw_lt2 : w < a2_iso) :
    Bmem (sd2Acc3 wLo wHi) (S_iso_deriv2_left w) := by
  have hval : S_iso_deriv2_left w = -(2 * Real.pi * rho_iso_real) / Y_ext w := by
    unfold S_iso_deriv2_left
    rw [ite_eq_right (not_lt.mpr hw_gt1.le), ite_eq_left hw_lt2,
      Y_iso_eq_Y_ext hw_gt1.le (by unfold a2_iso at hw_lt2; linarith)]
  rw [hval]
  have hlt_wLo_cA2 : B.lt wLo cA2 = true :=
    lt_true_of_rad_zero hwLo_ok cA2_exact.1 hwLo_R cA2_exact.2.1
      (hwLo_w.trans_lt (hw_lt2.trans_eq cA2_exact.2.2.symm))
  have hlt_cA1_wHi : B.lt cA1 wHi = true :=
    lt_true_of_rad_zero cA1_exact.1 hwHi_ok cA1_exact.2.1 hwHi_R
      ((cA1_exact.2.2.trans_lt hw_gt1).trans_le hw_wHi)
  have hg2 : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
      (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))) = true := by
    rw [hlt_wLo_cA2, hlt_cA1_wHi]; rfl
  obtain ⟨_, _, _, _, hpLo_mid, hpHi_mid, hpLo_lo, _, _, hpHi_hi, _, _, _, _⟩ :=
    sd2_piece2_bounds hwLo_ok hwHi_ok hwLo_R hwHi_R (hwLo_w.trans hw_wHi) hg2
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hpLo_3 : 3 / 1024 ≤ (B.max wLo cA1).lower01.mid := by linarith
  have hpHi_half : (B.min wHi cA2).upper01.mid ≤ 1 / 2 := by linarith
  have hpLo_le_w : (B.max wLo cA1).lower01.mid ≤ w := by
    rw [hpLo_mid]; have := max_le hwLo_w hw_gt1.le; linarith
  have hw_le_pHi : w ≤ (B.min wHi cA2).upper01.mid := by
    rw [hpHi_mid]; have := le_min hw_wHi hw_lt2.le; linarith
  have hyLo_mem : Bmem (YValLeft (B.max wLo cA1).lower01) (Y_ext (B.max wLo cA1).lower01.mid) :=
    YValLeft_ext_sound Bmem_mid_of_rad_zero hpLo_3 (hpLo_le_w.trans (hw_wHi.trans hwHi_half))
  have hyHi_mem : Bmem (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
      (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01))
      (Y_ext (B.min wHi cA2).upper01.mid) := by
    cases heqP : B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01
    · rw [bsel_false]
      exact YValLeft_ext_sound Bmem_mid_of_rad_zero (hpLo_3.trans (hpLo_le_w.trans hw_le_pHi))
        hpHi_half
    · rw [bsel_true, ← B.exactEq_sound heqP Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero]
      exact hyLo_mem
  have hY_lo : Y_ext (B.max wLo cA1).lower01.mid ≤ Y_ext w :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3, hpLo_le_w.trans (hw_wHi.trans hwHi_half)⟩
      ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩ hpLo_le_w
  have hY_hi : Y_ext w ≤ Y_ext (B.min wHi cA2).upper01.mid :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩
      ⟨hpLo_3.trans (hpLo_le_w.trans hw_le_pHi), hpHi_half⟩ hw_le_pHi
  have hYLo_pos : 0 < Y_ext (B.max wLo cA1).lower01.mid := by unfold Y_ext; positivity
  have hY_pos : 0 < Y_ext w := by unfold Y_ext; positivity
  have hnum_pos : 0 ≤ 2 * Real.pi * rho_iso_real := by have := rho_iso_gt_one_aux; positivity
  have htwoPiRho_mem : Bmem (B.mul (B.mul B.two B.fastPi) fastRhoIso) (2 * Real.pi * rho_iso_real)
    :=
    Bmem_mul (Bmem_mul Bmem_two Bmem_fastPi) Bmem_fastRhoIso
  have hnxt2_mem : Bmem (sd2Nxt2 wLo wHi) (-(2 * Real.pi * rho_iso_real) / Y_ext w) := by
    rw [sd2Nxt2_eq, neg_div]
    refine Bmem_hull (Bmem_neg (Bmem_div htwoPiRho_mem hyLo_mem))
      (Bmem_neg (Bmem_div htwoPiRho_mem hyHi_mem))
      ⟨(min_le_left _ _).trans (neg_le_neg ?_), (neg_le_neg ?_).trans (le_max_right _ _)⟩
    · exact div_le_div_of_nonneg_left hnum_pos hYLo_pos hY_lo
    · exact div_le_div_of_nonneg_left hnum_pos hY_pos hY_hi
  have hacc2_ok : (sd2Acc2 wLo wHi).ok = true := by
    unfold sd2Acc2
    rw [hg2, bsel_true]
    exact mergeB_ok_of_right (sd2Nxt2_ok_of_guard hwLo_ok hwHi_ok hwLo_R hwHi_R (hwLo_w.trans
      hw_wHi) hg2)
  have hacc2_mem : Bmem (sd2Acc2 wLo wHi) (-(2 * Real.pi * rho_iso_real) / Y_ext w) := by
    unfold sd2Acc2
    rw [hg2, bsel_true]
    exact Bmem_mergeB_right hnxt2_mem
  unfold sd2Acc3
  cases bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2))
  · rw [bsel_false]; exact hacc2_mem
  · rw [bsel_true]; exact Bmem_mergeB_left hacc2_ok hacc2_mem

private theorem sd2Acc3_sound_piece3 {wLo wHi : B} {w : ℝ}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hwLo_w : wLo.mid ≤ w) (hw_wHi : w ≤ wHi.mid) (hwHi_half : wHi.mid ≤ 1 / 2)
    (hw_gt2 : a2_iso < w) :
    Bmem (sd2Acc3 wLo wHi) (S_iso_deriv2_left w) := by
  have _ := hwLo_ok
  unfold sd2Acc3
  have hval : S_iso_deriv2_left w = -(2 * Real.pi) / Y_ext w := by
    unfold S_iso_deriv2_left
    rw [ite_eq_right (by unfold a1_iso a2_iso at *; linarith), ite_eq_right (not_lt.mpr hw_gt2.le),
      Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) (hw_wHi.trans hwHi_half)]
  rw [hval]
  have hlt_cA2_wHi : B.lt cA2 wHi = true :=
    lt_true_of_rad_zero cA2_exact.1 hwHi_ok cA2_exact.2.1 hwHi_R
      ((cA2_exact.2.2.trans_lt hw_gt2).trans_le hw_wHi)
  rw [hlt_cA2_wHi, bor_true_left, bsel_true]
  apply Bmem_mergeB_right
  rw [sd2Nxt3_eq]
  obtain ⟨_, hmax_R, hmax_mid⟩ := B_max_rad_zero hwLo_R cA2_exact.2.1
  rw [cA2_exact.2.2] at hmax_mid
  have hmax_rad : (B.max wLo cA2).rad = 2 / 2 ^ 96 := by
    unfold B.rad; rw [hmax_R]; norm_num
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have ha2 : a2_iso = 1 / 4 := rfl
  have hmax_lo : a2_iso ≤ max wLo.mid a2_iso := le_max_right _ _
  have hmax_hi : max wLo.mid a2_iso ≤ w := max_le hwLo_w hw_gt2.le
  have hpLo_mid : (B.max wLo cA2).lower01.mid = max wLo.mid a2_iso - 2 / 2 ^ 96 := by
    have hlb : (B.max wLo cA2).lbOf = max wLo.mid a2_iso - 2 / 2 ^ 96 := by
      unfold B.lbOf; rw [hmax_mid, hmax_rad]
    rw [lower01_mid_eq_lbOf (by rw [hlb]; linarith)
      (by rw [hlb]; linarith [hw_wHi, hwHi_half]), hlb]
  have hpHi_mid : wHi.upper01.mid = wHi.mid := by
    have hub : wHi.ubOf = wHi.mid := by
      unfold B.ubOf B.rad; rw [hwHi_R]; simp
    rw [upper01_mid_eq_ubOf (by rw [hub]; linarith [hw_gt2, hw_wHi])
      (by rw [hub]; linarith), hub]
  have hpLo_3 : 3 / 1024 ≤ (B.max wLo cA2).lower01.mid := by
    rw [hpLo_mid]; linarith
  have hpLo_le_w : (B.max wLo cA2).lower01.mid ≤ w := by rw [hpLo_mid]; linarith
  have hw_le_pHi : w ≤ wHi.upper01.mid := by rw [hpHi_mid]; exact hw_wHi
  have hpHi_half : wHi.upper01.mid ≤ 1 / 2 := by rw [hpHi_mid]; exact hwHi_half
  have hyLo_mem : Bmem (YValLeft (B.max wLo cA2).lower01) (Y_ext (B.max wLo cA2).lower01.mid) :=
    YValLeft_ext_sound Bmem_mid_of_rad_zero hpLo_3 (hpLo_le_w.trans (hw_wHi.trans hwHi_half))
  have hyHi_mem : Bmem
      (bsel (B.exactEq wHi.upper01 B.half) B.one
        (bsel (B.exactEq (B.max wLo cA2).lower01 wHi.upper01)
          (YValLeft (B.max wLo cA2).lower01) (YValLeft wHi.upper01)))
      (Y_ext wHi.upper01.mid) := by
    cases heqH : B.exactEq wHi.upper01 B.half
    · rw [bsel_false]
      cases heqP : B.exactEq (B.max wLo cA2).lower01 wHi.upper01
      · rw [bsel_false]
        exact YValLeft_ext_sound Bmem_mid_of_rad_zero (hpLo_3.trans (hpLo_le_w.trans hw_le_pHi))
          hpHi_half
      · rw [bsel_true, ← B.exactEq_sound heqP Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero]
        exact hyLo_mem
    · rw [bsel_true, B.exactEq_sound heqH Bmem_mid_of_rad_zero Bmem_half]
      have h1 : Y_ext (1 / 2) = 1 := by unfold Y_ext; rw [e_ext_half]; norm_num
      rw [h1]; exact Bmem_one
  have hY_lo : Y_ext (B.max wLo cA2).lower01.mid ≤ Y_ext w :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3, hpLo_le_w.trans (hw_wHi.trans hwHi_half)⟩
      ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩ hpLo_le_w
  have hY_hi : Y_ext w ≤ Y_ext wHi.upper01.mid :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩
      ⟨hpLo_3.trans (hpLo_le_w.trans hw_le_pHi), hpHi_half⟩ hw_le_pHi
  have hYLo_pos : 0 < Y_ext (B.max wLo cA2).lower01.mid := by unfold Y_ext; positivity
  have hY_pos : 0 < Y_ext w := by unfold Y_ext; positivity
  have htwoPi_mem : Bmem (B.mul B.two B.fastPi) (2 * Real.pi) :=
    Bmem_mul Bmem_two Bmem_fastPi
  rw [neg_div]
  refine Bmem_hull (Bmem_neg (Bmem_div htwoPi_mem hyLo_mem))
    (Bmem_neg (Bmem_div htwoPi_mem hyHi_mem))
    ⟨(min_le_left _ _).trans (neg_le_neg ?_), (neg_le_neg ?_).trans (le_max_right _ _)⟩
  · exact div_le_div_of_nonneg_left (by positivity) hYLo_pos hY_lo
  · exact div_le_div_of_nonneg_left (by positivity) hY_pos hY_hi

theorem SD2Encl_sound {uLoB uHiB : B} {uLo uHi u : ℝ}
    (hlo : Bmem uLoB uLo) (hhi : Bmem uHiB uHi)
    (hdom : 0 ≤ uLo ∧ uHi ≤ 1) (hu : uLo ≤ u ∧ u ≤ uHi) (hknot : ¬IsIsoKnot u) :
    Bmem (SD2Encl uLoB uHiB) (S_iso_deriv2 u) := by
  rw [SD2Encl_eq]
  dsimp only []
  apply Bmem_and_ok
  intro hokOrd
  obtain ⟨hul_ok_raw, huh_ok_raw⟩ := le_ok_left_right hokOrd
  have hul_ok_base : uLoB.ok = true := (lower01_ok uLoB).symm.trans hul_ok_raw
  have huh_ok_base : uHiB.ok = true := (upper01_ok uHiB).symm.trans huh_ok_raw
  obtain ⟨_, _, _, _, hul0, hul_le, _, _⟩ :=
    B.lower01_upper01_spec (hlo hul_ok_base) hdom.1 (hu.1.trans (hu.2.trans hdom.2))
  obtain ⟨_, _, _, _, _, _, huh_ge, huh1⟩ :=
    B.lower01_upper01_spec (hhi huh_ok_base) (hdom.1.trans (hu.1.trans hu.2)) hdom.2
  have hwPair := sd2_wPair_spec hul_ok_raw huh_ok_raw (lower01_R uLoB) (upper01_R uHiB) hul0
    (hul_le.trans hu.1) (hu.2.trans huh_ge) huh1
  generalize hwPair_def : bsel (B.le uHiB.upper01 B.half) (uLoB.lower01, uHiB.upper01)
      (bsel (B.le B.half uLoB.lower01)
        ((B.sub B.one uHiB.upper01).lower01, (B.sub B.one uLoB.lower01).upper01)
        ((B.min uLoB.lower01 (B.sub B.one uHiB.upper01).lower01).lower01, B.half)) = wp
    at hwPair ⊢
  clear hwPair_def
  rcases wp with ⟨wLo, wHi⟩
  dsimp only [] at hwPair ⊢
  obtain ⟨hwLo_ok, hwHi_ok, hwLo_R, hwHi_R, _, hwLo_w, hw_wHi, hwHi_half⟩ := hwPair
  let w : ℝ := if u ≤ 1 / 2 then u else 1 - u
  change wLo.mid ≤ w at hwLo_w
  change w ≤ wHi.mid at hw_wHi
  have hsd2_eq : S_iso_deriv2 u = S_iso_deriv2_left w := by
    unfold S_iso_deriv2; dsimp [w]; split_ifs <;> rfl
  rw [hsd2_eq]
  have hne1 : u ≠ a1_iso := fun h => hknot (Or.inl h)
  have hne2 : u ≠ a2_iso := fun h => hknot (Or.inr (Or.inl h))
  have hne3 : u ≠ 1 - a2_iso := fun h => hknot (Or.inr (Or.inr (Or.inl h)))
  have hne4 : u ≠ 1 - a1_iso := fun h => hknot (Or.inr (Or.inr (Or.inr h)))
  have hw_ne1 : w ≠ a1_iso := by
    dsimp [w]; split_ifs with h <;> intro heq
    · exact hne1 heq
    · exact hne4 (by linarith)
  have hw_ne2 : w ≠ a2_iso := by
    dsimp [w]; split_ifs with h <;> intro heq
    · exact hne2 heq
    · exact hne3 (by linarith)
  rcases lt_trichotomy w a1_iso with hw_lt1 | hw_eq1 | hw_gt1
  · have hval : S_iso_deriv2_left w = 0 := by unfold S_iso_deriv2_left; rw [ite_eq_left hw_lt1]
    rw [hval]
    have hlt_wLo_cA1 : B.lt wLo cA1 = true :=
      lt_true_of_rad_zero hwLo_ok cA1_exact.1 hwLo_R cA1_exact.2.1
        (hwLo_w.trans_lt (hw_lt1.trans_eq cA1_exact.2.2.symm))
    have hacc1_ok : (sd2Acc1 wLo wHi).ok = true := by
      unfold sd2Acc1; rw [hlt_wLo_cA1, bor_true_left, bsel_true]; rfl
    have hacc1_mem : Bmem (sd2Acc1 wLo wHi) 0 := by
      unfold sd2Acc1; rw [hlt_wLo_cA1, bor_true_left, bsel_true]
      exact Bmem_mergeB_right Bmem_zero
    have hacc2 : (sd2Acc2 wLo wHi).ok = true ∧ Bmem (sd2Acc2 wLo wHi) 0 := by
      unfold sd2Acc2
      cases hg2 : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
          (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2)))
      · rw [bsel_false]; exact ⟨hacc1_ok, hacc1_mem⟩
      · rw [bsel_true]
        exact ⟨mergeB_ok_of_right (sd2Nxt2_ok_of_guard hwLo_ok hwHi_ok hwLo_R hwHi_R (hwLo_w.trans
          hw_wHi) hg2),
          Bmem_mergeB_left hacc1_ok hacc1_mem⟩
    unfold sd2Acc3
    cases bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2))
    · rw [bsel_false]; exact hacc2.2
    · rw [bsel_true]; exact Bmem_mergeB_left hacc2.1 hacc2.2
  · exact absurd hw_eq1 hw_ne1
  · rcases lt_trichotomy w a2_iso with hw_lt2 | hw_eq2 | hw_gt2
    · exact sd2Acc3_sound_piece2 hwLo_ok hwHi_ok hwLo_R hwHi_R hwLo_w hw_wHi hwHi_half hw_gt1 hw_lt2
    · exact absurd hw_eq2 hw_ne2
    · exact sd2Acc3_sound_piece3 hwLo_ok hwHi_ok hwLo_R hwHi_R hwLo_w hw_wHi hwHi_half hw_gt2

/-- Lemma 4.1(4): `C^{1,1}` quadratic Taylor lower bound across finite knot sets. -/
theorem c11_taylor_lower {H H' H'' : ℝ → ℝ} {K : Finset ℝ} {cA cB L2 : ℝ}
    (hc : cA ≤ cB)
    (hC1 : ∀ x ∈ Set.Icc cA cB, HasDerivWithinAt H (H' x) (Set.Icc cA cB) x)
    (hH'_cont : ContinuousOn H' (Set.Icc cA cB))
    (hC2 : ∀ x ∈ Set.Ioo cA cB, x ∉ K → HasDerivAt H' (H'' x) x ∧ L2 ≤ H'' x) :
    let cM := (cA + cB) / 2
    ∀ c ∈ Set.Icc cA cB,
      H cM + H' cM * (c - cM) + (L2 / 2) * (c - cM) ^ 2 ≤ H c := by
  intro cM c hc_mem
  have hcM_mem : cM ∈ Set.Icc cA cB := ⟨by dsimp [cM]; linarith, by dsimp [cM]; linarith⟩
  have hH_cont : ContinuousOn H (Set.Icc cA cB) :=
    fun x hx => (hC1 x hx).continuousWithinAt
  have hH_deriv : ∀ x ∈ Set.Ioo cA cB, HasDerivAt H (H' x) x :=
    fun x hx => (hC1 x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  let g' : ℝ → ℝ := fun x => H' x - (H' cM + L2 * (x - cM))
  have hg'_cont : ContinuousOn g' (Set.Icc cA cB) :=
    hH'_cont.sub (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub
      continuousOn_const)))
  have hg'_mono : MonotoneOn g' (Set.Icc cA cB) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset K hg'_cont ?_
    intro x hx hxK
    obtain ⟨hd, hL2⟩ := hC2 x hx hxK
    refine ⟨H'' x - L2, ?_, sub_nonneg.mpr hL2⟩
    have hp : HasDerivAt (fun x => H' cM + L2 * (x - cM)) L2 x :=
      ((hasDerivAt_const x (H' cM)).add (((hasDerivAt_id x).sub_const cM).const_mul
        L2)).congr_deriv (by ring)
    exact hd.sub hp
  have hg'_cM : g' cM = 0 := by dsimp [g']; ring
  let g : ℝ → ℝ := fun x => H x - (H cM + H' cM * (x - cM) + (L2 / 2) * (x - cM) ^ 2)
  have hg_cM : g cM = 0 := by dsimp [g]; ring
  have hg_cont : ContinuousOn g (Set.Icc cA cB) :=
    hH_cont.sub
      ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub
        continuousOn_const))).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
  have hg_deriv : ∀ x ∈ Set.Ioo cA cB, HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => y - cM) 1 x := (hasDerivAt_id x).sub_const cM
    have h2 : HasDerivAt (fun y => H cM + H' cM * (y - cM) + (L2 / 2) * (y - cM) ^ 2)
        (H' cM + L2 * (x - cM)) x :=
      (((hasDerivAt_const x (H cM)).add (h1.const_mul (H' cM))).add
        ((h1.pow 2).const_mul (L2 / 2))).congr_deriv (by ring)
    exact (hH_deriv x hx).sub h2
  suffices h0 : 0 ≤ g c by
    dsimp [g] at h0; linarith
  rcases le_total cM c with hle | hle
  · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
      (hg_cont.mono (Set.Icc_subset_Icc hcM_mem.1 hc_mem.2))
      (fun x hx _ => by
        have hxIoo : x ∈ Set.Ioo cA cB := ⟨lt_of_le_of_lt hcM_mem.1 hx.1, lt_of_lt_of_le hx.2
          hc_mem.2⟩
        refine ⟨g' x, hg_deriv x hxIoo, ?_⟩
        rw [← hg'_cM]
        exact hg'_mono hcM_mem ⟨hxIoo.1.le, hxIoo.2.le⟩ hx.1.le)
    linarith
  · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
      (hg_cont.neg.mono (Set.Icc_subset_Icc hc_mem.1 hcM_mem.2))
      (fun x hx _ => by
        have hxIoo : x ∈ Set.Ioo cA cB := ⟨lt_of_le_of_lt hc_mem.1 hx.1, lt_of_lt_of_le hx.2
          hcM_mem.2⟩
        refine ⟨-g' x, (hg_deriv x hxIoo).neg, ?_⟩
        have hle' := hg'_mono ⟨hxIoo.1.le, hxIoo.2.le⟩ hcM_mem hx.2.le
        linarith)
    simp only [Pi.neg_apply] at h
    linarith

end

end YuHalf.Profile
