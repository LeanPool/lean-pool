/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Duality.CSReduction
public import LeanPool.YuHalfStability.YuHalf.Duality.Check4Helpers
public import LeanPool.YuHalfStability.YuHalf.Cert.Check4All

/-!
# `YuHalf.Duality.Check4`: Compact 2D Cauchy–Schwarz Certification & Unified Inductive Step

Connects `YuHalf.Cert.Check4Eval` and `YuHalf.Cert.check4_band_idx` to `ℝ`:
1. Soundness of `evalC4Tree` and `C4Cover` (`0` `sorry`, via `B.midPt_split`),
   `checkC4Leaf`, `quadMinSym`, `evalHLinePairPos`, and `C4BandHolds`.
2. **Proposition 4.22(2) (`check4_band_pos`)**: for every `iB : Fin 19`, `c ∈ [1/512, 1/2]`, and
   `x ∈ [S_iso c / 500, QStab.Sec9.bcap (2c - 1)]`, there exist `t₁, t₂ ∈ [0, 1)` satisfying the
   endpoint
   positivity gates such that `A(s) S_iso(c + x/2) + B(s) S_iso(c - x/2) + C₀ x > S_iso(c)` at both
   `s ∈ {s_lo, s_hi}`.
3. **Unified Inductive Step (`inductive_step_pos`)**: combining Check 1 (`check1_half_collar_band`
and
   `check1_small_x_band`), Check 4 (`check4_band_pos`), and Lemma 4.21 (`cs_gm_pairing_at_s` and
   `cs_gm_pairing_bound`), proves strict inequality `S_iso ((1 + E f) / 2) < √(y_gm d f * z_gm d f)`
   for every monotone Boolean `f` with `(1 + E f)/2 ∈ (0, 1/2]` and splitting coordinate `0 < fc f
   {coord} ≤ bcap (E f)`!
-/

@[expose] public section

namespace YuHalf.Duality

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check4Eval
open YuHalf.Kernel
open YuHalf.Profile

universe u

/-! ## Soundness of 2-Axis Algebraic Tree & Cover (`evalC4Tree` / `C4Cover`) -/

/-- Closed dyadic box membership for the two real coordinates of a Check 4 leaf. -/
def Box2 (cA cB thA thB : B) (c th : ℝ) : Prop :=
  (cA.lbOf ≤ c ∧ c ≤ cB.ubOf) ∧ (thA.lbOf ≤ th ∧ th ≤ thB.ubOf)

theorem evalC4Tree_sound {leafFn : B → B → B → B → Nat → Nat → Bool}
    {P : ℝ → ℝ → Prop}
    {cA cB thA thB : B} {t : C4Tree}
    (hEval : evalC4Tree leafFn cA cB thA thB t = true)
    (hLeaf : ∀ xA xB tA tB u1N u2N c th,
      leafFn xA xB tA tB u1N u2N = true →
      Box2 xA xB tA tB c th → P c th) :
    ∀ c th, Box2 cA cB thA thB c th → P c th := by
  induction t generalizing cA cB thA thB with
  | lf u1N u2N =>
    intro c th hBox
    exact hLeaf cA cB thA thB u1N u2N c th hEval hBox
  | spC l r ihL ihR =>
    simp only [evalC4Tree, band_eq_true_iff] at hEval
    intro c th ⟨⟨hcA, hcB⟩, hth⟩
    rcases B.midPt_split hcA hcB with hm | hm
    · exact ihL hEval.1 c th ⟨hm, hth⟩
    · exact ihR hEval.2 c th ⟨hm, hth⟩
  | spT l r ihL ihR =>
    simp only [evalC4Tree, band_eq_true_iff] at hEval
    intro c th ⟨hc, ⟨htA, htB⟩⟩
    rcases B.midPt_split htA htB with hm | hm
    · exact ihL hEval.1 c th ⟨hc, hm⟩
    · exact ihR hEval.2 c th ⟨hc, hm⟩

theorem C4Cover_sound {leafFn : B → B → B → B → Nat → Nat → Bool}
    {P : ℝ → ℝ → Prop}
    {cA cB thA thB : B}
    (hCov : C4Cover leafFn cA cB thA thB)
    (hLeaf : ∀ xA xB tA tB u1N u2N c th,
      leafFn xA xB tA tB u1N u2N = true →
      Box2 xA xB tA tB c th → P c th) :
    ∀ c th, Box2 cA cB thA thB c th → P c th := by
  induction hCov with
  | tree t hEval => exact evalC4Tree_sound hEval hLeaf
  | spC _ _ ihL ihR =>
    intro c th ⟨⟨hcA, hcB⟩, hth⟩
    rcases B.midPt_split hcA hcB with hm | hm
    · exact ihL c th ⟨hm, hth⟩
    · exact ihR c th ⟨hm, hth⟩
  | spT _ _ ihL ihR =>
    intro c th ⟨hc, ⟨htA, htB⟩⟩
    rcases B.midPt_split htA htB with hm | hm
    · exact ihL c th ⟨hc, hm⟩
    · exact ihR c th ⟨hc, hm⟩

/-! ## Proposition 4.22(2): Compact 2D Cauchy–Schwarz Inequality Across All 19 Bands -/

theorem bcap_piecewise {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
  QStab.Sec9.bcap (2 * c - 1) =
    if c ≤ 1 / 16 then 2 * c
    else if c ≤ 5 / 16 then c + 1 / 16
    else 3 / 8 := by
  let _ := hc0
  unfold QStab.Sec9.bcap
  have habs : |2 * c - 1| = 1 - 2 * c := by rw [abs_of_nonpos (by linarith)]; ring
  rw [habs]
  split_ifs with h1 h2
  · rw [min_eq_right]
    · linarith
    · rw [min_eq_right (by linarith)]; linarith
  · rw [min_eq_left]
    · rw [min_eq_right (by linarith)]; ring
    · rw [min_eq_right (by linarith)]; linarith
  · rw [min_eq_left]
    · exact min_eq_left (by linarith)
    · rw [min_eq_left (by linarith)]; linarith

/-- **Proposition 4.22(2) (`check4_band_pos`)**: Certified strict positivity on `[1/512, 1/2] × [S_iso c /
500, bcap (2c - 1)]`. -/
theorem check4_band_pos (iB : Fin 19) {c x : ℝ}
    (hc0 : 1 / 512 ≤ c) (hc1 : c ≤ 1 / 2)
    (hxLo : SIso c / 500 ≤ x) (hxHi : x ≤ QStab.Sec9.bcap (2 * c - 1)) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let sLo := sReal b.dLoR
    let sHi := sReal b.dHiR
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < csC1 b.alR b.muR b.lamR t1 sHi ∧
      0 < csC1 b.alR b.muR b.lamR t2 sHi ∧
      0 < csC2 b.alR b.muR b.lamR t1 sLo ∧
      0 < csC2 b.alR b.muR b.lamR t2 sLo ∧
      SIso c < csA b t1 t2 sLo * SIso (c + x / 2) + csB b t1 t2 sLo * SIso (c - x / 2) + csBandConstant
        b t1 t2 * x ∧
      SIso c < csA b t1 t2 sHi * SIso (c + x / 2) + csB b t1 t2 sHi * SIso (c - x / 2) + csBandConstant
        b t1 t2 * x := by
  have hbValid : (allBands.get (iB.cast allBands_length.symm)).Valid := band_valid iB
  have hBand : C4BandHolds (allBands.get (iB.cast allBands_length.symm)) := check4_band_idx iB
  rw [bcap_piecewise (by linarith only [hc0]) hc1] at hxHi
  exact Check4Helpers.C4BandHolds_sound hbValid hBand hc0 hc1 hxLo hxHi

/-! ## Unified Inductive Step Across All `(c, x)` (`0 < c ≤ 1/2`, `0 < x ≤ bcap(2c - 1)`) -/

theorem inductive_step_pos {ι : Type u} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ)
    (hb : QStab.IsBoolean f)
    (hmono : Monotone f)
    (hcPos : -1 < QStab.E f)
    (hcLe : QStab.E f ≤ 0)
    (coord : ι)
    (hxPos : 0 < QStab.fc f {coord})
    (hxCap : QStab.fc f {coord} ≤ QStab.Sec9.bcap (QStab.E f))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hSubMinus : SIso ((1 + QStab.E (QStab.Sec9.secMinus coord f)) / 2) ≤
      Real.sqrt (yGm d (QStab.Sec9.secMinus coord f) *
                 zGm d (QStab.Sec9.secMinus coord f)))
    (hSubPlus : SIso ((1 + QStab.E (QStab.Sec9.secPlus coord f)) / 2) ≤
      Real.sqrt (yGm d (QStab.Sec9.secPlus coord f) *
                 zGm d (QStab.Sec9.secPlus coord f))) :
    SIso ((1 + QStab.E f) / 2) < Real.sqrt (yGm d f * zGm d f) := by
  let c := (1 + QStab.E f) / 2
  let x := QStab.fc f {coord}
  have hc_pos : 0 < c := by change 0 < (1 + QStab.E f) / 2; linarith only [hcPos]
  have hc_hi : c ≤ 1 / 2 := by change (1 + QStab.E f) / 2 ≤ 1 / 2; linarith only [hcLe]
  have hEf : QStab.E f = 2 * c - 1 := by dsimp only [c]; ring
  have hxCap' : x ≤ QStab.Sec9.bcap (2 * c - 1) := by rwa [← hEf]
  have hbcap_bounds : QStab.Sec9.bcap (2 * c - 1) ≤ 2 * c ∧
      QStab.Sec9.bcap (2 * c - 1) ≤ 3 / 8 := by
    rw [bcap_piecewise hc_pos.le hc_hi]
    split_ifs with h1 h2
    · exact ⟨le_rfl, by linarith only [h1]⟩
    · exact ⟨by linarith only [h1], by linarith only [h2]⟩
    · exact ⟨by linarith only [h2], le_rfl⟩
  have hx_le_2c : x ≤ 2 * c := hxCap'.trans hbcap_bounds.1
  have hx_le_38 : x ≤ 3 / 8 := hxCap'.trans hbcap_bounds.2
  have hSP_nn : 0 ≤ SIso (c + x / 2) :=
    S_iso_nonneg (by linarith only [hc_pos, hxPos]) (by linarith only [hc_hi, hx_le_38])
  have hSM_nn : 0 ≤ SIso (c - x / 2) :=
    S_iso_nonneg (by linarith only [hx_le_2c]) (by linarith only [hc_hi, hxPos])
  obtain ⟨hEm, hEp⟩ := QStab.Sec9.E_secMinus_and_secPlus coord f
  have hargM : (1 + QStab.E (QStab.Sec9.secMinus coord f)) / 2 = c - x / 2 := by
    rw [hEm]; dsimp only [c, x]; ring
  have hargP : (1 + QStab.E (QStab.Sec9.secPlus coord f)) / 2 = c + x / 2 := by
    rw [hEp]; dsimp only [c, x]; ring
  have huM : SIso (c - x / 2) ≤ Real.sqrt (yGm d (QStab.Sec9.secMinus coord f) *
      zGm d (QStab.Sec9.secMinus coord f)) := by rwa [← hargM]
  have huP : SIso (c + x / 2) ≤ Real.sqrt (yGm d (QStab.Sec9.secPlus coord f) *
      zGm d (QStab.Sec9.secPlus coord f)) := by rwa [← hargP]
  obtain ⟨iB, hdLo, hdHi⟩ := allBands_cover hd0 hd1
  let bSpec := allBands.get (iB.cast allBands_length.symm)
  have hbValid : bSpec.Valid := band_valid iB
  let s := sReal d
  have hs_pos : 0 < s := s_real_pos hd0 (by linarith only [hd1])
  have hs_le_sHi : s ≤ sReal bSpec.dHiR := by
    have hd0' := hbValid.dLo_nonneg
    have hdlt' := hbValid.dLo_lt_dHi
    have hdmax' := hbValid.dHi_le_max
    have hd_mem : d ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hd0.le, by linarith only [hd1]⟩
    have hdHi_mem : bSpec.dHiR ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith only [hd0', hdlt'], by linarith only [hdmax']⟩
    exact s_real_strictMonoOn.monotoneOn hd_mem hdHi_mem hdHi
  have hSymBridge : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      0 < csC1 bSpec.alR bSpec.muR bSpec.lamR t (sReal bSpec.dHiR) →
      0 < csC2 bSpec.alR bSpec.muR bSpec.lamR t 0 →
      SIso c < PhiSymReal bSpec t s c x →
      SIso c < Real.sqrt (yGm d f * zGm d f) := by
    intro t ht hc1_hi hc2_0 hPhi
    have hcL_pos : (0 : ℝ) < 4 * cLReal := by unfold cLReal; norm_num
    have hc0_nn : 0 ≤ csConstant bSpec.muR bSpec.lamR t := by unfold csConstant; positivity
    have hc1_s : 0 < csC1 bSpec.alR bSpec.muR bSpec.lamR t s := by
      have hmul : (s / (4 * cLReal)) * csConstant bSpec.muR bSpec.lamR t ≤
          (sReal bSpec.dHiR / (4 * cLReal)) * csConstant bSpec.muR bSpec.lamR t :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs_le_sHi hcL_pos.le) hc0_nn
      unfold csC1 at hc1_hi ⊢
      linarith only [hc1_hi, hmul]
    have hc2_s : 0 < csC2 bSpec.alR bSpec.muR bSpec.lamR t s := by
      have hmul : 0 ≤ (s / (4 * cLReal)) * csConstant bSpec.muR bSpec.lamR t :=
        mul_nonneg (div_nonneg hs_pos.le hcL_pos.le) hc0_nn
      have h0 : (0 / (4 * cLReal)) * csConstant bSpec.muR bSpec.lamR t = 0 := by ring
      unfold csC2 at hc2_0 ⊢
      linarith only [hc2_0, h0, hmul]
    have hPair := cs_gm_pairing_at_s iB hd0 hd1 hdLo hdHi hb hmono coord
      hSP_nn hSM_nn huP huM ht ht hc1_s hc1_s hc2_s hc2_s
    have hB_eq : csB bSpec t t s = csA bSpec t t s := by
      unfold csA csB; rw [mul_comm]
    have hC0_eq : csBandConstant bSpec t t = csConstant bSpec.muR bSpec.lamR t := by
      unfold csBandConstant; exact Real.sqrt_mul_self hc0_nn
    have hPhi_eq : csA bSpec t t s * SIso (c + x / 2) +
        csB bSpec t t s * SIso (c - x / 2) + csBandConstant bSpec t t * x =
        PhiSymReal bSpec t s c x := by
      rw [hB_eq, hC0_eq]
      unfold PhiSymReal csA
      ring
    exact lt_of_lt_of_le hPhi (by dsimp only at hPair; rwa [← hPhi_eq])
  by_cases hc_col : c < 1 / 512
  · obtain ⟨t, ht, hc1_hi, hc2_0, hPhi⟩ :=
      check1_half_collar_band iB hs_pos.le hs_le_sHi hc_pos hc_col.le hxPos hx_le_2c
    exact hSymBridge t ht hc1_hi hc2_0 hPhi
  · have hc_ge : 1 / 512 ≤ c := le_of_not_gt hc_col
    by_cases hx_sm : x < SIso c / 500
    · obtain ⟨t, ht, hc1_hi, hc2_0, hPhi⟩ :=
        check1_small_x_band iB hs_pos.le hs_le_sHi hc_ge hc_hi hxPos hx_sm.le
      exact hSymBridge t ht hc1_hi hc2_0 hPhi
    · have hx_ge : SIso c / 500 ≤ x := le_of_not_gt hx_sm
      obtain ⟨t1, ht1, t2, ht2, hc1_1, hc1_2, hc2_1, hc2_2, hLo, hHi⟩ :=
        check4_band_pos iB hc_ge hc_hi hx_ge hxCap'
      have hPair := cs_gm_pairing_bound iB hd0 hd1 hdLo hdHi hb hmono coord
        hSP_nn hSM_nn huP huM ht1 ht2 hc1_1 hc1_2 hc2_1 hc2_2
      exact lt_of_lt_of_le (lt_min hLo hHi) hPair

end YuHalf.Duality
