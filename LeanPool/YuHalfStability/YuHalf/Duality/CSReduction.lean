/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Check2.Theorem51
public import LeanPool.YuHalfStability.YuHalf.Duality.GeometricMeans
public import LeanPool.YuHalfStability.YuHalf.Profile.Check1
public import LeanPool.YuHalfStability.QStab.Stage2.Induction

/-!
# Section aggregation and two-line Cauchy–Schwarz duality

Lemma 6.1 bounds the geometric means by combining section estimates from
`theorem51_band` with the two-line Cauchy–Schwarz coefficients. Concavity
reduces the resulting comparison in the noise band to its two endpoints.
-/

@[expose] public section

namespace YuHalf.Duality

open YuHalf.Cert.KernelEval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Check2

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-! ## Lemma 6.1: Section Aggregation, Two-Line CS Pairing, and `s`-Endpoint Reduction -/

private theorem twoPt_linear_lower (iB : Fin 19) {d p0 p1 t : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast allBands_length.symm)).dHiR)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let s := sReal d
    csC1 b.alR b.muR b.lamR t s * (GKern p1 / s) +
      csC2 b.alR b.muR b.lamR t s * (GKern p0 / s) +
      csConstant b.muR b.lamR t * (p1 - p0) ≤
      (GKern (p0 + d * (p1 - p0)) + GKern (p1 - d * (p1 - p0))) / (2 * s) := by
  set b := allBands.get (iB.cast allBands_length.symm)
  set s := sReal d
  have hb : b.Valid := band_valid iB
  have hmu : 0 < b.muR := hb.mu_pos
  have hlam : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
  have hs : 0 < s := s_real_pos hd0 (by linarith)
  have hcL : (0 : ℝ) < 4 * cLReal := by unfold cLReal; norm_num
  obtain ⟨hD0, hineq⟩ := theorem51_band iB hd0 hdLo hdHi hp0 hp01 hp1
  set Dv := DTwoPt p0 p1 d
  set Sv := SpairTwoPt b.alR p0 p1
  set wv := shTwoPt p0 p1
  have hGp0 : 0 ≤ GKern p0 := G_kern_nonneg hp0 (hp01.trans hp1)
  have hGp1 : 0 ≤ GKern p1 := G_kern_nonneg (hp0.trans hp01) hp1
  have hSv0 : 0 ≤ Sv := by
    dsimp only [Sv]
    unfold SpairTwoPt
    have : 0 ≤ b.alR := by linarith [hb.al_gt_half]
    have : 0 ≤ 1 - b.alR := by linarith [hb.al_lt_one]
    positivity
  set u := Real.sqrt (1 - t ^ 2)
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hu2 : t ^ 2 + u ^ 2 = 1 := by
    dsimp [u]; rw [Real.sq_sqrt ht2]; ring
  set rml := Real.sqrt (b.muR / b.lamR)
  have hrml2 : rml ^ 2 = b.muR / b.lamR := Real.sq_sqrt (div_nonneg hmu.le hlam.le)
  set M := 2 * b.lamR * s * rml * wv
  have hM2 : M ^ 2 = 4 * b.lamR * (b.muR * s ^ 2 * wv ^ 2) := by
    dsimp [M]
    calc (2 * b.lamR * s * rml * wv) ^ 2
        = 4 * b.lamR ^ 2 * s ^ 2 * rml ^ 2 * wv ^ 2 := by ring
      _ = 4 * b.lamR ^ 2 * s ^ 2 * (b.muR / b.lamR) * wv ^ 2 := by rw [hrml2]
      _ = 4 * b.lamR * (b.muR * s ^ 2 * wv ^ 2) := by field_simp [hlam.ne']
  have hcs_sq : (t * Sv + u * M) ^ 2 ≤ (Sv + 2 * b.lamR * Dv) ^ 2 := by
    have h1 : (t * Sv + u * M) ^ 2 + (u * Sv - t * M) ^ 2 =
        (t ^ 2 + u ^ 2) * (Sv ^ 2 + M ^ 2) := by ring
    have h2 : 4 * b.lamR * (b.muR * s ^ 2 * wv ^ 2) ≤
        4 * b.lamR * (Dv * (Sv + b.lamR * Dv)) :=
      mul_le_mul_of_nonneg_left hineq (by positivity)
    have h3 : 0 ≤ (u * Sv - t * M) ^ 2 := sq_nonneg _
    rw [hu2, one_mul, hM2] at h1
    nlinarith
  have hRHS_nn : 0 ≤ Sv + 2 * b.lamR * Dv := by positivity
  have hcs : t * Sv + u * M ≤ Sv + 2 * b.lamR * Dv := by nlinarith
  have hpos2ls : 0 < 2 * b.lamR * s := by positivity
  refine le_of_mul_le_mul_right ?_ hpos2ls
  have hident :
      ((GKern (p0 + d * (p1 - p0)) + GKern (p1 - d * (p1 - p0))) / (2 * s)) * (2 * b.lamR * s) -
      (csC1 b.alR b.muR b.lamR t s * (GKern p1 / s) +
        csC2 b.alR b.muR b.lamR t s * (GKern p0 / s) +
        csConstant b.muR b.lamR t * (p1 - p0)) * (2 * b.lamR * s) =
      (Sv + 2 * b.lamR * Dv) - (t * Sv + u * M) := by
    dsimp [Dv, Sv, wv, M, rml, u]
    unfold DTwoPt SpairTwoPt shTwoPt fShReal csC1 csC2 csConstant
    field_simp [hs.ne', hlam.ne', hcL.ne']
    ring
  linarith

private theorem y_gm_linear_lower (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast allBands_length.symm)).dHiR)
    {g : (ι → Bool) → ℝ} (hg : QStab.IsBoolean g) (hm : Monotone g) (coord : ι)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let s := sReal d
    csC1 b.alR b.muR b.lamR t s * yGm d (QStab.Sec9.secPlus coord g) +
      csC2 b.alR b.muR b.lamR t s * yGm d (QStab.Sec9.secMinus coord g) +
      csConstant b.muR b.lamR t * QStab.fc g {coord} ≤ yGm d g := by
  set b := allBands.get (iB.cast allBands_length.symm)
  set s := sReal d
  set ρ := 1 - 2 * d
  set p0 : (ι → Bool) → ℝ := fun z => (1 + QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2
  set p1 : (ι → Bool) → ℝ := fun z => (1 + QStab.T ρ (QStab.Sec9.secPlus coord g) z) / 2
  have hs : 0 < s := s_real_pos hd0 (by linarith)
  have hpt : ∀ z : ι → Bool,
      csC1 b.alR b.muR b.lamR t s * (GKern (p1 z) / s) +
        csC2 b.alR b.muR b.lamR t s * (GKern (p0 z) / s) +
        csConstant b.muR b.lamR t * (p1 z - p0 z) ≤
      (GKern (p0 z + d * (p1 z - p0 z)) + GKern (p1 z - d * (p1 z - p0 z))) / (2 * s) := by
    intro z
    have hp0_mem := noiseProbability_mem hd0 hd1 (QStab.Sec9.isBoolean_secMinus coord hg) z
    have hp1_mem := noiseProbability_mem hd0 hd1 (QStab.Sec9.isBoolean_secPlus coord hg) z
    have hT_le : QStab.T ρ (QStab.Sec9.secMinus coord g) z ≤
        QStab.T ρ (QStab.Sec9.secPlus coord g) z := by
      unfold QStab.T
      refine Finset.sum_le_sum fun w _ => ?_
      refine mul_le_mul_of_nonneg_left (QStab.Sec9.secMinus_le_secPlus coord hm w) ?_
      exact Finset.prod_nonneg fun j _ =>
        QStab.Compression.kfac_nonneg (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith) _ _
    have hp01 : p0 z ≤ p1 z := by dsimp [p0, p1]; linarith
    exact twoPt_linear_lower iB hd0 hd1 hdLo hdHi hp0_mem.1 hp01 hp1_mem.2 ht
  have hE := QStab.E_mono hpt
  have hTS : ∀ z, QStab.T ρ (QStab.secS coord g) z =
      (QStab.T ρ (QStab.Sec9.secPlus coord g) z +
        QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2 := by
    intro z
    have hS : QStab.secS coord g =
        fun w => (1 / 2 : ℝ) * (QStab.Sec9.secPlus coord g w + QStab.Sec9.secMinus coord g w) := by
      funext w; unfold QStab.secS QStab.Sec9.secPlus QStab.Sec9.secMinus; ring
    rw [hS, QStab.T_smul, QStab.T_add]; ring
  have hTD : ∀ z, QStab.T ρ (QStab.secD coord g) z =
      (QStab.T ρ (QStab.Sec9.secPlus coord g) z -
        QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2 := by
    intro z
    have hD : QStab.secD coord g =
        fun w => (1 / 2 : ℝ) * (QStab.Sec9.secPlus coord g w +
          (-1 : ℝ) * QStab.Sec9.secMinus coord g w) := by
      funext w; unfold QStab.secD QStab.Sec9.secPlus QStab.Sec9.secMinus; ring
    rw [hD, QStab.T_smul, QStab.T_add, QStab.T_smul]; ring
  have hrhs_eq : QStab.E (fun z =>
      (GKern (p0 z + d * (p1 z - p0 z)) + GKern (p1 z - d * (p1 z - p0 z))) / (2 * s)) =
      yGm d g := by
    unfold yGm
    have hdecomp := QStab.Compression.E_comp_T_eq (fun u => GKern ((1 + u) / 2)) ρ coord g
    have hfn : (fun z =>
        (GKern (p0 z + d * (p1 z - p0 z)) + GKern (p1 z - d * (p1 z - p0 z))) / (2 * s)) =
        fun z => (1 / s) * ((GKern ((1 + (QStab.T ρ (QStab.secS coord g) z +
          ρ * QStab.T ρ (QStab.secD coord g) z)) / 2) +
          GKern ((1 + (QStab.T ρ (QStab.secS coord g) z -
          ρ * QStab.T ρ (QStab.secD coord g) z)) / 2)) / 2) := by
      funext z
      rw [hTS z, hTD z]
      have harg1 : (1 + ((QStab.T ρ (QStab.Sec9.secPlus coord g) z +
            QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2 +
          ρ * ((QStab.T ρ (QStab.Sec9.secPlus coord g) z -
            QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2))) / 2 =
          p1 z - d * (p1 z - p0 z) := by dsimp [p0, p1, ρ]; ring
      have harg2 : (1 + ((QStab.T ρ (QStab.Sec9.secPlus coord g) z +
            QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2 -
          ρ * ((QStab.T ρ (QStab.Sec9.secPlus coord g) z -
            QStab.T ρ (QStab.Sec9.secMinus coord g) z) / 2))) / 2 =
          p0 z + d * (p1 z - p0 z) := by dsimp [p0, p1, ρ]; ring
      rw [harg1, harg2]
      ring
    rw [hfn, QStab.E_smul, ← hdecomp]
    dsimp [ρ, s]
    ring
  have hlhs_eq : QStab.E (fun z =>
      csC1 b.alR b.muR b.lamR t s * (GKern (p1 z) / s) +
        csC2 b.alR b.muR b.lamR t s * (GKern (p0 z) / s) +
        csConstant b.muR b.lamR t * (p1 z - p0 z)) =
      csC1 b.alR b.muR b.lamR t s * yGm d (QStab.Sec9.secPlus coord g) +
        csC2 b.alR b.muR b.lamR t s * yGm d (QStab.Sec9.secMinus coord g) +
        csConstant b.muR b.lamR t * QStab.fc g {coord} := by
    have hdiff : QStab.E (fun z => p1 z - p0 z) = QStab.fc g {coord} := by
      have he : (fun z => p1 z - p0 z) =
          fun z => (1 / 2 : ℝ) * QStab.T ρ (QStab.Sec9.secPlus coord g) z +
            (-1 / 2 : ℝ) * QStab.T ρ (QStab.Sec9.secMinus coord g) z := by
        funext z; dsimp [p0, p1]; ring
      obtain ⟨hEm, hEp⟩ := QStab.Sec9.E_secMinus_and_secPlus coord g
      rw [he, QStab.E_add, QStab.E_smul, QStab.E_smul, QStab.E_T, QStab.E_T, hEp, hEm]
      ring
    have he2 : (fun z =>
        csC1 b.alR b.muR b.lamR t s * (GKern (p1 z) / s) +
          csC2 b.alR b.muR b.lamR t s * (GKern (p0 z) / s) +
          csConstant b.muR b.lamR t * (p1 z - p0 z)) =
        fun z => (csC1 b.alR b.muR b.lamR t s / s) * GKern (p1 z) +
          (csC2 b.alR b.muR b.lamR t s / s) * GKern (p0 z) +
          csConstant b.muR b.lamR t * (p1 z - p0 z) := by
      funext z; ring
    rw [he2, QStab.E_add, QStab.E_add, QStab.E_smul, QStab.E_smul, QStab.E_smul, hdiff]
    unfold yGm
    dsimp [p0, p1, ρ, s]
    ring
  rwa [hlhs_eq, hrhs_eq] at hE

omit [Fintype ι] in
private theorem secPlus_fDual (coord : ι) (f : (ι → Bool) → ℝ) :
    QStab.Sec9.secPlus coord (fDual f) = fDual (QStab.Sec9.secMinus coord f) := by
  funext z
  unfold QStab.Sec9.secPlus QStab.Sec9.secMinus fDual
  congr 2
  funext j
  by_cases hj : j = coord
  · subst hj; simp
  · simp [hj]

omit [Fintype ι] in
private theorem secMinus_fDual (coord : ι) (f : (ι → Bool) → ℝ) :
    QStab.Sec9.secMinus coord (fDual f) = fDual (QStab.Sec9.secPlus coord f) := by
  funext z
  unfold QStab.Sec9.secPlus QStab.Sec9.secMinus fDual
  congr 2
  funext j
  by_cases hj : j = coord
  · subst hj; simp
  · simp [hj]

private theorem fc_fDual_singleton (coord : ι) (f : (ι → Bool) → ℝ) :
    QStab.fc (fDual f) {coord} = QStab.fc f {coord} := by
  obtain ⟨hEm1, hEp1⟩ := QStab.Sec9.E_secMinus_and_secPlus coord (fDual f)
  obtain ⟨hEm2, hEp2⟩ := QStab.Sec9.E_secMinus_and_secPlus coord f
  rw [secPlus_fDual, E_fDual] at hEp1
  rw [secMinus_fDual, E_fDual] at hEm1
  linarith

private theorem fc_singleton_nonneg {f : (ι → Bool) → ℝ} (hm : Monotone f) (coord : ι) :
    0 ≤ QStab.fc f {coord} := by
  obtain ⟨hEm, hEp⟩ := QStab.Sec9.E_secMinus_and_secPlus coord f
  have hle : QStab.E (QStab.Sec9.secMinus coord f) ≤ QStab.E (QStab.Sec9.secPlus coord f) :=
    QStab.E_mono (QStab.Sec9.secMinus_le_secPlus coord hm)
  linarith

/-- Direct fixed-`s` two-line Cauchy–Schwarz pairing (`s = s_real d`, eq. (22) of Lemma 6.1(3)). -/
theorem cs_gm_pairing_at_s (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast allBands_length.symm)).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (yGm d (QStab.Sec9.secPlus coord f) * zGm d (QStab.Sec9.secPlus
      coord f)))
    (huM : uMinus ≤ Real.sqrt (yGm d (QStab.Sec9.secMinus coord f) * zGm d (QStab.Sec9.secMinus
      coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < csC1 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR t1 (sReal d))
    (hc1_2 : 0 < csC1 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR t2 (sReal d))
    (hc2_1 : 0 < csC2 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR t1 (sReal d))
    (hc2_2 : 0 < csC2 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR t2 (sReal d)) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let x := QStab.fc f {coord}
    let s := sReal d
    csA b t1 t2 s * uPlus + csB b t1 t2 s * uMinus + csBandConstant b t1 t2 * x ≤
      Real.sqrt (yGm d f * zGm d f) := by
  let _ := huP0
  let _ := huM0
  set b := allBands.get (iB.cast allBands_length.symm)
  set x := QStab.fc f {coord}
  set s := sReal d
  have hline1 := y_gm_linear_lower iB hd0 hd1 hdLo hdHi hf hmono coord ht1
  have hline2 := y_gm_linear_lower iB hd0 hd1 hdLo hdHi
    (isBoolean_fDual hf) (monotone_fDual hmono) coord ht2
  dsimp only at hline1 hline2
  rw [secPlus_fDual, y_gm_fDual, secMinus_fDual, y_gm_fDual, fc_fDual_singleton,
    y_gm_fDual] at hline2
  set aP := yGm d (QStab.Sec9.secPlus coord f)
  set aM := yGm d (QStab.Sec9.secMinus coord f)
  set bP := zGm d (QStab.Sec9.secPlus coord f)
  set bM := zGm d (QStab.Sec9.secMinus coord f)
  have haP : 0 ≤ aP := y_gm_nonneg hd0 hd1 (QStab.Sec9.isBoolean_secPlus coord hf)
  have haM : 0 ≤ aM := y_gm_nonneg hd0 hd1 (QStab.Sec9.isBoolean_secMinus coord hf)
  have hbP : 0 ≤ bP := z_gm_nonneg hd0 hd1 (QStab.Sec9.isBoolean_secPlus coord hf)
  have hbM : 0 ≤ bM := z_gm_nonneg hd0 hd1 (QStab.Sec9.isBoolean_secMinus coord hf)
  have hx0 : 0 ≤ x := fc_singleton_nonneg hmono coord
  have hc0_1 : 0 ≤ csConstant b.muR b.lamR t1 := by unfold csConstant; positivity
  have hc0_2 : 0 ≤ csConstant b.muR b.lamR t2 := by unfold csConstant; positivity
  set X1 := Real.sqrt (csC1 b.alR b.muR b.lamR t1 s * aP)
  set X2 := Real.sqrt (csC2 b.alR b.muR b.lamR t1 s * aM)
  set X3 := Real.sqrt (csConstant b.muR b.lamR t1 * x)
  set Y1 := Real.sqrt (csC2 b.alR b.muR b.lamR t2 s * bP)
  set Y2 := Real.sqrt (csC1 b.alR b.muR b.lamR t2 s * bM)
  set Y3 := Real.sqrt (csConstant b.muR b.lamR t2 * x)
  have hX1sq : X1 ^ 2 = csC1 b.alR b.muR b.lamR t1 s * aP := Real.sq_sqrt (by positivity)
  have hX2sq : X2 ^ 2 = csC2 b.alR b.muR b.lamR t1 s * aM := Real.sq_sqrt (by positivity)
  have hX3sq : X3 ^ 2 = csConstant b.muR b.lamR t1 * x := Real.sq_sqrt (by positivity)
  have hY1sq : Y1 ^ 2 = csC2 b.alR b.muR b.lamR t2 s * bP := Real.sq_sqrt (by positivity)
  have hY2sq : Y2 ^ 2 = csC1 b.alR b.muR b.lamR t2 s * bM := Real.sq_sqrt (by positivity)
  have hY3sq : Y3 ^ 2 = csConstant b.muR b.lamR t2 * x := Real.sq_sqrt (by positivity)
  have hcs3 : (X1 * Y1 + X2 * Y2 + X3 * Y3) ^ 2 ≤
      (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) * (Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2) := by
    nlinarith [sq_nonneg (X1 * Y2 - X2 * Y1), sq_nonneg (X1 * Y3 - X3 * Y1),
      sq_nonneg (X2 * Y3 - X3 * Y2)]
  have hsumX : X1 ^ 2 + X2 ^ 2 + X3 ^ 2 ≤ yGm d f := by
    rw [hX1sq, hX2sq, hX3sq]; exact hline1
  have hsumY : Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2 ≤ zGm d f := by
    rw [hY1sq, hY2sq, hY3sq]; linarith
  have hprod_le : (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) * (Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2) ≤
      yGm d f * zGm d f :=
    mul_le_mul hsumX hsumY (by positivity) (y_gm_nonneg hd0 hd1 hf)
  have ht1_eq : X1 * Y1 = csA b t1 t2 s * Real.sqrt (aP * bP) := by
    dsimp [X1, Y1, csA]
    rw [Real.sqrt_mul hc1_1.le, Real.sqrt_mul hc2_2.le, Real.sqrt_mul hc1_1.le, Real.sqrt_mul haP]
    ring
  have ht2_eq : X2 * Y2 = csB b t1 t2 s * Real.sqrt (aM * bM) := by
    dsimp [X2, Y2, csB]
    rw [Real.sqrt_mul hc2_1.le, Real.sqrt_mul hc1_2.le, Real.sqrt_mul hc2_1.le, Real.sqrt_mul haM]
    ring
  have ht3_eq : X3 * Y3 = csBandConstant b t1 t2 * x := by
    dsimp [X3, Y3, csBandConstant]
    rw [Real.sqrt_mul hc0_1, Real.sqrt_mul hc0_2, Real.sqrt_mul hc0_1]
    have hx_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    calc (Real.sqrt (csConstant b.muR b.lamR t1) * Real.sqrt x) *
          (Real.sqrt (csConstant b.muR b.lamR t2) * Real.sqrt x)
        = (Real.sqrt (csConstant b.muR b.lamR t1) * Real.sqrt (csConstant b.muR b.lamR t2)) *
          (Real.sqrt x * Real.sqrt x) := by ring
      _ = (Real.sqrt (csConstant b.muR b.lamR t1) * Real.sqrt (csConstant b.muR b.lamR t2)) * x := by
          rw [hx_sq]
  have hstep1 : csA b t1 t2 s * uPlus + csB b t1 t2 s * uMinus + csBandConstant b t1 t2 * x ≤
      X1 * Y1 + X2 * Y2 + X3 * Y3 := by
    rw [ht1_eq, ht2_eq, ht3_eq]
    have hA0 : 0 ≤ csA b t1 t2 s := Real.sqrt_nonneg _
    have hB0 : 0 ≤ csB b t1 t2 s := Real.sqrt_nonneg _
    linarith [mul_le_mul_of_nonneg_left huP hA0, mul_le_mul_of_nonneg_left huM hB0]
  have hstep2 : X1 * Y1 + X2 * Y2 + X3 * Y3 ≤ Real.sqrt (yGm d f * zGm d f) := by
    rw [Real.le_sqrt (by positivity)
      (mul_nonneg (y_gm_nonneg hd0 hd1 hf) (z_gm_nonneg hd0 hd1 hf))]
    exact hcs3.trans hprod_le
  exact hstep1.trans hstep2

private theorem sqrt_prod_concave_comb {a0 a1 b0 b1 θ : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * Real.sqrt (a0 * b0) + θ * Real.sqrt (a1 * b1) ≤
      Real.sqrt (((1 - θ) * a0 + θ * a1) * ((1 - θ) * b0 + θ * b1)) := by
  have h1mθ : 0 ≤ 1 - θ := by linarith
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hid : ((1 - θ) * a0 + θ * a1) * ((1 - θ) * b0 + θ * b1) -
      ((1 - θ) * Real.sqrt (a0 * b0) + θ * Real.sqrt (a1 * b1)) ^ 2 =
      (1 - θ) * θ * (Real.sqrt (a0 * b1) - Real.sqrt (a1 * b0)) ^ 2 := by
    have hs1 : Real.sqrt (a0 * b0) ^ 2 = a0 * b0 := Real.sq_sqrt (mul_nonneg ha0 hb0)
    have hs2 : Real.sqrt (a1 * b1) ^ 2 = a1 * b1 := Real.sq_sqrt (mul_nonneg ha1 hb1)
    have hs3 : Real.sqrt (a0 * b1) ^ 2 = a0 * b1 := Real.sq_sqrt (mul_nonneg ha0 hb1)
    have hs4 : Real.sqrt (a1 * b0) ^ 2 = a1 * b0 := Real.sq_sqrt (mul_nonneg ha1 hb0)
    have hp : Real.sqrt (a0 * b1) * Real.sqrt (a1 * b0) =
        Real.sqrt (a0 * b0) * Real.sqrt (a1 * b1) := by
      rw [Real.sqrt_mul ha0, Real.sqrt_mul ha1, Real.sqrt_mul ha0, Real.sqrt_mul ha1]
      ring
    have hmul : 2 * Real.sqrt (a0 * b1) * Real.sqrt (a1 * b0) =
        2 * Real.sqrt (a0 * b0) * Real.sqrt (a1 * b1) := by
      rw [mul_assoc, hp, ← mul_assoc]
    rw [sub_sq, add_sq, mul_pow, mul_pow, hs1, hs2, hs3, hs4, hmul]
    ring
  have hnn : 0 ≤ (1 - θ) * θ * (Real.sqrt (a0 * b1) - Real.sqrt (a1 * b0)) ^ 2 := by positivity
  linarith

/-- **Lemma 6.1 (Expectation Aggregation + Two-Line Cauchy–Schwarz + `s`-Concavity Endpoint
Reduction).**
For any monotone Boolean `f : (ι → Bool) → ℝ`, coordinate `i : ι` with `x = fc f {i} ≥ 0`, band `iB
: Fin 19`
containing `d ∈ (0, 1/20]`, and parameters `t₁, t₂ ∈ [0, 1)` satisfying the endpoint positivity
gates
`c₁(t_j, s_hi) > 0` and `c₂(t_j, s_lo) > 0`, if `√(y(f₊) z(f₊)) ≥ u₊ ≥ 0` and `√(y(f₋) z(f₋)) ≥ u₋ ≥
0`, then
`√(y(f) z(f)) ≥ min_{s ∈ {s_lo, s_hi}} (A(s) u₊ + B(s) u₋ + C₀ x)`. -/
theorem cs_gm_pairing_bound (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast allBands_length.symm)).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (yGm d (QStab.Sec9.secPlus coord f) * zGm d (QStab.Sec9.secPlus
      coord f)))
    (huM : uMinus ≤ Real.sqrt (yGm d (QStab.Sec9.secMinus coord f) * zGm d (QStab.Sec9.secMinus
      coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < csC1 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR
                       t1 (sReal (allBands.get (iB.cast allBands_length.symm)).dHiR))
    (hc1_2 : 0 < csC1 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR
                       t2 (sReal (allBands.get (iB.cast allBands_length.symm)).dHiR))
    (hc2_1 : 0 < csC2 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR
                       t1 (sReal (allBands.get (iB.cast allBands_length.symm)).dLoR))
    (hc2_2 : 0 < csC2 (allBands.get (iB.cast allBands_length.symm)).alR
                       (allBands.get (iB.cast allBands_length.symm)).muR
                       (allBands.get (iB.cast allBands_length.symm)).lamR
                       t2 (sReal (allBands.get (iB.cast allBands_length.symm)).dLoR)) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let x := QStab.fc f {coord}
    let sLo := sReal b.dLoR
    let sHi := sReal b.dHiR
    min (csA b t1 t2 sLo * uPlus + csB b t1 t2 sLo * uMinus + csBandConstant b t1 t2 * x)
        (csA b t1 t2 sHi * uPlus + csB b t1 t2 sHi * uMinus + csBandConstant b t1 t2 * x) ≤
      Real.sqrt (yGm d f * zGm d f) := by
  set b := allBands.get (iB.cast allBands_length.symm)
  set x := QStab.fc f {coord}
  set sLo := sReal b.dLoR
  set sHi := sReal b.dHiR
  set s := sReal d
  have hb : b.Valid := band_valid iB
  have hdLo_mem : b.dLoR ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨hb.dLo_nonneg, by linarith [hb.dLo_lt_dHi, hb.dHi_le_max]⟩
  have hd_mem : d ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hd0.le, by linarith⟩
  have hdHi_mem : b.dHiR ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hb.dLo_nonneg, hb.dLo_lt_dHi],
    by linarith [hb.dHi_le_max]⟩
  have hsLo_lt_sHi : sLo < sHi := s_real_strictMonoOn hdLo_mem hdHi_mem hb.dLo_lt_dHi
  have hsLo_le_s : sLo ≤ s := s_real_strictMonoOn.monotoneOn hdLo_mem hd_mem hdLo
  have hs_le_sHi : s ≤ sHi := s_real_strictMonoOn.monotoneOn hd_mem hdHi_mem hdHi
  have hcL : (0 : ℝ) < 4 * cLReal := by unfold cLReal; norm_num
  have hc1_anti : ∀ t u v : ℝ, u ≤ v →
      csC1 b.alR b.muR b.lamR t v ≤ csC1 b.alR b.muR b.lamR t u := by
    intro t u v huv
    unfold csC1
    have hc0_nn : 0 ≤ csConstant b.muR b.lamR t := by unfold csConstant; positivity
    have hmul : (u / (4 * cLReal)) * csConstant b.muR b.lamR t ≤
        (v / (4 * cLReal)) * csConstant b.muR b.lamR t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huv hcL.le) hc0_nn
    linarith
  have hc2_mono : ∀ t u v : ℝ, u ≤ v →
      csC2 b.alR b.muR b.lamR t u ≤ csC2 b.alR b.muR b.lamR t v := by
    intro t u v huv
    unfold csC2
    have hc0_nn : 0 ≤ csConstant b.muR b.lamR t := by unfold csConstant; positivity
    have hmul : (u / (4 * cLReal)) * csConstant b.muR b.lamR t ≤
        (v / (4 * cLReal)) * csConstant b.muR b.lamR t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huv hcL.le) hc0_nn
    linarith
  have hc1_1_s : 0 < csC1 b.alR b.muR b.lamR t1 s := lt_of_lt_of_le hc1_1 (hc1_anti t1 s sHi
    hs_le_sHi)
  have hc1_2_s : 0 < csC1 b.alR b.muR b.lamR t2 s := lt_of_lt_of_le hc1_2 (hc1_anti t2 s sHi
    hs_le_sHi)
  have hc2_1_s : 0 < csC2 b.alR b.muR b.lamR t1 s := lt_of_lt_of_le hc2_1 (hc2_mono t1 sLo s
    hsLo_le_s)
  have hc2_2_s : 0 < csC2 b.alR b.muR b.lamR t2 s := lt_of_lt_of_le hc2_2 (hc2_mono t2 sLo s
    hsLo_le_s)
  have hc1_1_lo : 0 ≤ csC1 b.alR b.muR b.lamR t1 sLo :=
    (lt_of_lt_of_le hc1_1 (hc1_anti t1 sLo sHi hsLo_lt_sHi.le)).le
  have hc1_2_lo : 0 ≤ csC1 b.alR b.muR b.lamR t2 sLo :=
    (lt_of_lt_of_le hc1_2 (hc1_anti t2 sLo sHi hsLo_lt_sHi.le)).le
  have hc2_1_hi : 0 ≤ csC2 b.alR b.muR b.lamR t1 sHi :=
    (lt_of_lt_of_le hc2_1 (hc2_mono t1 sLo sHi hsLo_lt_sHi.le)).le
  have hc2_2_hi : 0 ≤ csC2 b.alR b.muR b.lamR t2 sHi :=
    (lt_of_lt_of_le hc2_2 (hc2_mono t2 sLo sHi hsLo_lt_sHi.le)).le
  have hAtS := cs_gm_pairing_at_s iB hd0 hd1 hdLo hdHi hf hmono coord
    huP0 huM0 huP huM ht1 ht2 hc1_1_s hc1_2_s hc2_1_s hc2_2_s
  dsimp only at hAtS
  set θ := (s - sLo) / (sHi - sLo)
  have hden_pos : 0 < sHi - sLo := sub_pos.mpr hsLo_lt_sHi
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsLo_le_s) hden_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hs_comb : s = (1 - θ) * sLo + θ * sHi := by
    dsimp [θ]; field_simp [hden_pos.ne']; ring
  have hc1_aff : ∀ t : ℝ, csC1 b.alR b.muR b.lamR t s =
      (1 - θ) * csC1 b.alR b.muR b.lamR t sLo + θ * csC1 b.alR b.muR b.lamR t sHi := by
    intro t; rw [hs_comb]; unfold csC1; ring
  have hc2_aff : ∀ t : ℝ, csC2 b.alR b.muR b.lamR t s =
      (1 - θ) * csC2 b.alR b.muR b.lamR t sLo + θ * csC2 b.alR b.muR b.lamR t sHi := by
    intro t; rw [hs_comb]; unfold csC2; ring
  have hA_conc : (1 - θ) * csA b t1 t2 sLo + θ * csA b t1 t2 sHi ≤ csA b t1 t2 s := by
    unfold csA
    rw [hc1_aff t1, hc2_aff t2]
    exact sqrt_prod_concave_comb hc1_1_lo hc1_1.le hc2_2.le hc2_2_hi hθ0 hθ1
  have hB_conc : (1 - θ) * csB b t1 t2 sLo + θ * csB b t1 t2 sHi ≤ csB b t1 t2 s := by
    unfold csB
    rw [hc2_aff t1, hc1_aff t2]
    exact sqrt_prod_concave_comb hc2_1.le hc2_1_hi hc1_2_lo hc1_2.le hθ0 hθ1
  set FLo := csA b t1 t2 sLo * uPlus + csB b t1 t2 sLo * uMinus + csBandConstant b t1 t2 * x
  set FHi := csA b t1 t2 sHi * uPlus + csB b t1 t2 sHi * uMinus + csBandConstant b t1 t2 * x
  set Fs := csA b t1 t2 s   * uPlus + csB b t1 t2 s   * uMinus + csBandConstant b t1 t2 * x
  have hcomb : (1 - θ) * FLo + θ * FHi ≤ Fs := by
    have h1 := mul_le_mul_of_nonneg_right hA_conc huP0
    have h2 := mul_le_mul_of_nonneg_right hB_conc huM0
    dsimp [FLo, FHi, Fs]
    linarith
  have hmin_le : min FLo FHi ≤ (1 - θ) * FLo + θ * FHi := by
    have h1mθ : 0 ≤ 1 - θ := by linarith
    have hm1 := mul_le_mul_of_nonneg_left (min_le_left FLo FHi) h1mθ
    have hm2 := mul_le_mul_of_nonneg_left (min_le_right FLo FHi) hθ0
    linarith
  exact (hmin_le.trans hcomb).trans hAtS

end YuHalf.Duality
