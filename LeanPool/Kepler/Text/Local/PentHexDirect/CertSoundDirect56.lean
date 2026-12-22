/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.CertCore56
public import LeanPool.Kepler.Text.Local.PentHexDirect.CertSoundAnalytic56
public import LeanPool.Kepler.Text.Local.PentHexDirect.CertSoundLeaf56
public import LeanPool.Kepler.Text.Local.PentHexDirect.Lin3DAnalyticSound
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticTetra56Sound

/-!
# Cert Sound Direct56

Kepler.Text.Local.PentHexDirect.CertSoundDirect56 — Soundness for Direct `SJet56` Evaluators.

Proves `checkPhTreeDirect_sound` (plus `checkPhTreeDirect_single_sound`, `disj2_direct56_sound`,
`disj3_direct56_sound`) and `PhDirectSpec` constructors for ALL 4 direct evaluator families:
  1. `evalPhEulerDirect56` (`evPh1AEar*`, `evPh1AMid*`, `evPhEulerMid5`)
  2. `evalPhLagrangeDirect56` (`evPh1BQStd`, `evPh1BQCut`, `evPh1BQCutDiag`, `evPh1BQProCut`)
  3. `evalPhLin3DDirect56` (`evPhEarLin3`, `evPh6T1Mid` — 3D direct `taum`)
  4. `evalPhLinearDirect56` (`evPhLinear` — O(1) linear guards)

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY mk7 boxValidB boxSplitLeft
  boxSplitRight qrVal_le qrVal_lt)
open Kepler.Nli.Engines.OxCompact.Partial2 (partial1 partial2 coord)
open Kepler.Nli.Engines.LpCompact


/-! ## 1. `SI` Algebraic Identities & `phMulAff0/1/2` Equivalence -/

private theorem ph_siAdd_zero_l (I : SI) : siAdd .zero I = I := rfl
private theorem ph_siAdd_zero_r (I : SI) : siAdd I .zero = I := by cases I <;> rfl
private theorem ph_siMul56_zero_l (I : SI) : siMul56 .zero I = .zero := rfl
private theorem ph_siMul56_zero_r (I : SI) : siMul56 I .zero = .zero := by cases I <;> rfl

private theorem ph_max_ite_comm (x y : Nat) :
    (if x ≤ y then y else x) = (if y ≤ x then x else y) := by
  split_ifs <;> omega

private theorem ph_siMul56_comm (I J : SI) : siMul56 I J = siMul56 J I := by
  cases I with
  | zero => exact (ph_siMul56_zero_r J).symm
  | pos a b =>
    cases J with
    | zero => rfl
    | pos c d => simp [siMul56, siMulP56, Nat.mul_comm]
    | neg c d => simp [siMul56, siMulP56, siMulN56, Nat.mul_comm]
    | mix c d => simp [siMul56, siMulP56, siMulM56, Nat.mul_comm]
  | neg a b =>
    cases J with
    | zero => rfl
    | pos c d => simp [siMul56, siMulN56, siMulP56, Nat.mul_comm]
    | neg c d => simp [siMul56, siMulN56, Nat.mul_comm]
    | mix c d => simp [siMul56, siMulN56, siMulM56, Nat.mul_comm]
  | mix a b =>
    cases J with
    | zero => rfl
    | pos c d => simp [siMul56, siMulM56, siMulP56, Nat.mul_comm]
    | neg c d => simp [siMul56, siMulM56, siMulN56, Nat.mul_comm]
    | mix c d =>
      simp only [siMul56, siMulM56]
      rw [Nat.mul_comm a d, Nat.mul_comm b c, Nat.mul_comm a c, Nat.mul_comm b d,
        ph_max_ite_comm (d * a) (c * b), ph_max_ite_comm (c * a) (d * b)]

private theorem phMulAff0_eq (box : SBox56) (av s : SI) (B : SJet56) :
    phMulAff0 box av s B = sMulJetS56 box (.lin av ⟨s, .zero, .zero, .zero, .zero, .zero⟩) B := by
  cases B with
  | const bv =>
    cases bv <;> simp [phMulAff0, sMulJetS56, sMulJetK56, mulKG, ph_siMul56_zero_l]
  | lin bv bg =>
    simp only [phMulAff0, sMulJetS56, sMulG56, sMulLinH, sMulELin56,
      ph_siAdd_zero_r, ph_siMul56_zero_l, ph_siMul56_zero_r]
    simp only [ph_siMul56_comm s bg.p0, ph_siMul56_comm s bg.p1, ph_siMul56_comm s bg.p2,
      ph_siMul56_comm s bg.p3, ph_siMul56_comm s bg.p4, ph_siMul56_comm s bg.p5]
  | full bv bg be =>
    simp only [phMulAff0, sMulJetS56, sMulG56, sMulFullH, sMulE56, sVB56Spec, sPB56_eq, gradSum56,
      wAbs,
      sHessZero, sRow012Zero, sRow3Zero, sRow4Zero, sRow5Zero, Option.getD_none,
      Nat.add_zero, ph_siAdd_zero_l, ph_siAdd_zero_r, ph_siMul56_zero_l, ph_siMul56_zero_r]
    simp only [ph_siMul56_comm s (sPB56Spec box _).p0, ph_siMul56_comm s (sPB56Spec box _).p1,
      ph_siMul56_comm s (sPB56Spec box _).p2, ph_siMul56_comm s (sPB56Spec box _).p3,
      ph_siMul56_comm s (sPB56Spec box _).p4, ph_siMul56_comm s (sPB56Spec box _).p5]

private theorem phMulAff1_eq (box : SBox56) (av s : SI) (B : SJet56) :
    phMulAff1 box av s B = sMulJetS56 box (.lin av ⟨.zero, s, .zero, .zero, .zero, .zero⟩) B := by
  cases B with
  | const bv =>
    cases bv <;> simp [phMulAff1, sMulJetS56, sMulJetK56, mulKG, ph_siMul56_zero_l]
  | lin bv bg =>
    simp only [phMulAff1, sMulJetS56, sMulG56, sMulLinH, sMulELin56,
      ph_siAdd_zero_l, ph_siAdd_zero_r, ph_siMul56_zero_l, ph_siMul56_zero_r]
    simp only [ph_siMul56_comm s bg.p0, ph_siMul56_comm s bg.p1, ph_siMul56_comm s bg.p2,
      ph_siMul56_comm s bg.p3, ph_siMul56_comm s bg.p4, ph_siMul56_comm s bg.p5]
  | full bv bg be =>
    simp only [phMulAff1, sMulJetS56, sMulG56, sMulFullH, sMulE56, sVB56Spec, sPB56_eq, gradSum56,
      wAbs,
      sHessZero, sRow012Zero, sRow3Zero, sRow4Zero, sRow5Zero, Option.getD_none,
      Nat.zero_add, Nat.add_zero, ph_siAdd_zero_l, ph_siAdd_zero_r, ph_siMul56_zero_l,
        ph_siMul56_zero_r]
    simp only [ph_siMul56_comm s (sPB56Spec box _).p0, ph_siMul56_comm s (sPB56Spec box _).p1,
      ph_siMul56_comm s (sPB56Spec box _).p2, ph_siMul56_comm s (sPB56Spec box _).p3,
      ph_siMul56_comm s (sPB56Spec box _).p4, ph_siMul56_comm s (sPB56Spec box _).p5]

private theorem phMulAff2_eq (box : SBox56) (av s : SI) (B : SJet56) :
    phMulAff2 box av s B = sMulJetS56 box (.lin av ⟨.zero, .zero, s, .zero, .zero, .zero⟩) B := by
  cases B with
  | const bv =>
    cases bv <;> simp [phMulAff2, sMulJetS56, sMulJetK56, mulKG, ph_siMul56_zero_l]
  | lin bv bg =>
    simp only [phMulAff2, sMulJetS56, sMulG56, sMulLinH, sMulELin56,
      ph_siAdd_zero_l, ph_siAdd_zero_r, ph_siMul56_zero_l, ph_siMul56_zero_r]
    simp only [ph_siMul56_comm s bg.p0, ph_siMul56_comm s bg.p1, ph_siMul56_comm s bg.p2,
      ph_siMul56_comm s bg.p3, ph_siMul56_comm s bg.p4, ph_siMul56_comm s bg.p5]
  | full bv bg be =>
    simp only [phMulAff2, sMulJetS56, sMulG56, sMulFullH, sMulE56, sVB56Spec, sPB56_eq, gradSum56,
      wAbs,
      sHessZero, sRow012Zero, sRow3Zero, sRow4Zero, sRow5Zero, Option.getD_none,
      Nat.zero_add, Nat.add_zero, ph_siAdd_zero_l, ph_siAdd_zero_r, ph_siMul56_zero_l,
        ph_siMul56_zero_r]
    simp only [ph_siMul56_comm s (sPB56Spec box _).p0, ph_siMul56_comm s (sPB56Spec box _).p1,
      ph_siMul56_comm s (sPB56Spec box _).p2, ph_siMul56_comm s (sPB56Spec box _).p3,
      ph_siMul56_comm s (sPB56Spec box _).p4, ph_siMul56_comm s (sPB56Spec box _).p5]

/-! ## 2. Constant Membership & `SActiveEncl → ActiveEncl` Bridge -/

private theorem ph_siMem_half : V2Sound.siMem phSiHalf (1 / 2) := by
  unfold V2Sound.siMem phSiHalf pSNat56; norm_num

private theorem ph_siMem_two : V2Sound.siMem phSiTwo 2 := by
  unfold V2Sound.siMem phSiTwo pSNat56; norm_num

private theorem ph_siMem_three : V2Sound.siMem phSiThree 3 := by
  unfold V2Sound.siMem phSiThree pSNat56; norm_num

private theorem ph_siMem_four : V2Sound.siMem phSiFour 4 := by
  unfold V2Sound.siMem phSiFour pSNat56; norm_num

private theorem ph_siMem_eight : V2Sound.siMem phSiEight 8 := by
  unfold V2Sound.siMem phSiEight pSNat56; norm_num

private theorem ph_siMem_sixteen : V2Sound.siMem phSiSixteen 16 := by
  unfold V2Sound.siMem phSiSixteen pSNat56; norm_num

theorem ph_siMem_pi2 : V2Sound.siMem phSiPi2 (Real.pi / 2) := by
  obtain ⟨hm1, hm2⟩ := Kepler.Nli.Engines.OxCompact.pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [phSiPi2, pSNat56]; linarith, by norm_num [phSiPi2, pSNat56]; linarith⟩

theorem ph_siMem_pi4 : V2Sound.siMem phSiPi4 (Real.pi / 4) := by
  obtain ⟨hm1, hm2⟩ := Kepler.Nli.Engines.OxCompact.pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [phSiPi4, pSNat56]; linarith, by norm_num [phSiPi4, pSNat56]; linarith⟩

theorem ph_siMem_threePi4 : V2Sound.siMem phSiThreePi4 (3 * (Real.pi / 4)) :=
  V2Sound.siMem_mul56 ph_siMem_three ph_siMem_pi4

theorem ph_siMem_pi : V2Sound.siMem phSiPi Real.pi := by
  obtain ⟨hm1, hm2⟩ := Kepler.Nli.Engines.OxCompact.pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [phSiPi, pSNat56]; linarith, by norm_num [phSiPi, pSNat56]; linarith⟩

theorem ph_siMem_sol0 : V2Sound.siMem phSiSol0 sol0 := by
  obtain ⟨hm1, hm2⟩ := Kepler.Nli.Engines.OxCompact.sol0_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [phSiSol0, pSNat56]; linarith, by norm_num [phSiSol0, pSNat56]; linarith⟩

theorem ph_siMem_piPlusSol0 : V2Sound.siMem phSiPiPlusSol0 (Real.pi + sol0) :=
  V2Sound.siMem_add ph_siMem_pi ph_siMem_sol0

theorem ph_siMem_rhoSlope : V2Sound.siMem phSiRhoSlope ((25 / 13 : ℝ) * const1) := by
  have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
  have hm2 : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
  push_cast at hm1 hm2
  constructor <;> norm_num [phSiRhoSlope, pSNat56] <;> linarith

theorem ph_siMem_halfRhoSlope :
    V2Sound.siMem phSiHalfRhoSlope ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) := by
  have h := ph_siMem_rhoSlope
  unfold V2Sound.siMem phSiRhoSlope pSNat56 at h; dsimp only at h
  unfold V2Sound.siMem phSiHalfRhoSlope pSNat56; dsimp only
  push_cast at h ⊢
  constructor <;> linarith

private theorem ph_arctan_shift_lo {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith)
  rw [Real.arctan_one] at h
  have hdiv : (t + 1) / (1 - t * 1) = (t + 1) * (1 - t)⁻¹ := by rw [mul_one, div_eq_mul_inv]
  rw [hdiv] at h; linarith

private theorem ph_arctan_shift_hi {t : ℝ} (ht : -1 < t) :
    3 * (Real.pi / 4) + Real.arctan ((t - 1) * (t + 1)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one] at h
  have hdiv : (t + -1) / (1 - t * -1) = (t - 1) * (t + 1)⁻¹ := by
    have h1 : t + -1 = t - 1 := by ring
    have h2 : 1 - t * -1 = t + 1 := by ring
    rw [h1, h2, div_eq_mul_inv]
  rw [hdiv] at h; linarith

private theorem ph_qrToQ_le {a b : OxI.QR} (h : a.le b = true) : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  exact_mod_cast (qrVal_le a b).mp h

private theorem ph_qrToQ_lt {a b : OxI.QR} (h : a.lt b = true) : (qrToQ a : ℝ) < (qrToQ b : ℝ) := by
  exact_mod_cast (qrVal_lt a b).mp h

/-! ## 3. Multi-Evaluator Direct Tree Soundness (`PhDirectSpec`, `checkPhTreeDirect_sound`) -/

/-- Soundness contract for a direct `SJet56` evaluator `ev` targeting `F` on `root`. -/
structure PhDirectSpec (root : CBox6) (ev : SBox56 → Nat → List OxI.QR → Option SJet56)
    (F : (Fin 6 → ℝ) → ℝ) : Prop where
  sound : ∀ (cur : CBox6) (tags : Nat) (sqrts : List OxI.QR) (R : SJet56),
    boxValidB cur.lo cur.hi = true →
    (∀ x, (tBox cur).mem x → (tBox root).mem x) →
    ev (mkSBox56 cur) tags sqrts = some R →
    ∃ ff : (Fin 6 → ℝ) → ℝ,
      V2Sound.SActiveEncl (mkSBox56 cur) cur ff R ∧
      (∀ x, (tBox cur).mem x → ff x = F x)

private theorem ph_boxSplitLeft_sub {b : CBox6} {dim : Fin 6} {cut : OxI.QR}
    (hc : cut.le (b.hi dim) = true) :
    ∀ x, (tBox (boxSplitLeft b dim cut)).mem x → (tBox b).mem x := by
  intro x hx i; have hxi := hx i; dsimp only [boxSplitLeft, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = dim
  · subst h; simp only [↓reduceIte] at hxi; exact ⟨hxi.1, le_trans hxi.2 (ph_qrToQ_le hc)⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem ph_boxSplitRight_sub {b : CBox6} {dim : Fin 6} {cut : OxI.QR}
    (hc : (b.lo dim).le cut = true) :
    ∀ x, (tBox (boxSplitRight b dim cut)).mem x → (tBox b).mem x := by
  intro x hx i; have hxi := hx i; dsimp only [boxSplitRight, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = dim
  · subst h; simp only [↓reduceIte] at hxi; exact ⟨le_trans (ph_qrToQ_le hc) hxi.1, hxi.2⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem ph_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox
  by_cases h : i = d
  · subst h; cases toHi <;> (simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact
    ⟨le_rfl, le_rfl⟩)
  · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hx i

private theorem ph_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (d : Fin 6) (toHi : Bool) :
    ∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x := by
  intro x hx i; have hxi := hx i; dsimp only [boxPinFace, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = d
  · subst h
    have hle : (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
      have h1 := hv
      simp only [boxValidB, List.all_eq_true, List.mem_finRange, true_implies] at h1
      exact ph_qrToQ_le (h1 i)
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxi; exact ⟨hxi.1, le_trans hxi.2 hle⟩
    · simp only [↓reduceIte] at hxi; exact ⟨le_trans hle hxi.1, hxi.2⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem ph_symPairs_update_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : v ≤ x d) :
    ∀ p ∈ symPairs.filter (fun p => p.2 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1; rw [Function.update_of_ne hp.2]
  by_cases h1 : p.1 = d
  · subst h1; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h1]; exact hbase

private theorem ph_symPairs_update_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : x d ≤ v) :
    ∀ p ∈ symPairs.filter (fun p => p.1 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1; rw [Function.update_of_ne hp.2]
  by_cases h2 : p.2 = d
  · subst h2; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h2]; exact hbase

private theorem checkPhLeafDirect_sound
    {evs : List (SBox56 → Nat → List OxI.QR → Option SJet56)}
    {Fs : List ((Fin 6 → ℝ) → ℝ)} {root : CBox6}
    (hspec : ∀ (idx : Nat) (ev : SBox56 → Nat → List OxI.QR → Option SJet56),
      evs[idx]? = some ev → ∃ F, Fs[idx]? = some F ∧ PhDirectSpec root ev F)
    {cur : CBox6} (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    {idx : Nat} {leaf : LpTreeL2Plus}
    (hchk : checkPhLeafDirect evs cur idx leaf = true)
    {x : Fin 6 → ℝ} (hx : (tBox cur).mem x) :
    ∃ F ∈ Fs, 0 < F x := by
  cases leaf with
  | k2t tags sqrts =>
    unfold checkPhLeafDirect at hchk; dsimp only at hchk
    cases hv : boxValidB cur.lo cur.hi <;> simp only [hv] at hchk
    · cases hchk
    · cases he : evs[idx]? with
      | none => rw [he] at hchk; cases hchk
      | some ev =>
        rw [he] at hchk; dsimp only at hchk
        cases hr : ev (mkSBox56 cur) tags sqrts with
        | none => rw [hr] at hchk; cases hchk
        | some r =>
          rw [hr] at hchk
          obtain ⟨F, hFi, hsp⟩ := hspec idx ev he
          obtain ⟨ff, hAE, hff⟩ := hsp.sound cur tags sqrts r hv hsub hr
          refine ⟨F, List.mem_of_getElem? hFi, ?_⟩
          rw [← hff x hx]
          exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hv) hAE hchk x hx
  | quad tags sqrts =>
    unfold checkPhLeafDirect at hchk; dsimp only at hchk
    cases hv : boxValidB cur.lo cur.hi <;> simp only [hv] at hchk
    · cases hchk
    · cases he : evs[idx]? with
      | none => rw [he] at hchk; cases hchk
      | some ev =>
        rw [he] at hchk; dsimp only at hchk
        cases hr : ev (mkSBox56 cur) tags sqrts with
        | none => rw [hr] at hchk; cases hchk
        | some r =>
          rw [hr] at hchk
          obtain ⟨F, hFi, hsp⟩ := hspec idx ev he
          obtain ⟨ff, hAE, hff⟩ := hsp.sound cur tags sqrts r hv hsub hr
          refine ⟨F, List.mem_of_getElem? hFi, ?_⟩
          rw [← hff x hx]
          exact sCheckQuadCert56_pos hv hAE hchk x hx
  | dualChol tags sqrts lam =>
    unfold checkPhLeafDirect at hchk; dsimp only at hchk
    cases hv : boxValidB cur.lo cur.hi <;> simp only [hv] at hchk
    · cases hchk
    · cases he : evs[idx]? with
      | none => rw [he] at hchk; cases hchk
      | some ev =>
        rw [he] at hchk; dsimp only at hchk
        cases hr : ev (mkSBox56 cur) tags sqrts with
        | none => rw [hr] at hchk; cases hchk
        | some r =>
          rw [hr] at hchk
          obtain ⟨F, hFi, hsp⟩ := hspec idx ev he
          obtain ⟨ff, hAE, hff⟩ := hsp.sound cur tags sqrts r hv hsub hr
          refine ⟨F, List.mem_of_getElem? hFi, ?_⟩
          rw [← hff x hx]
          exact sCheckDualChol56_pos hv hAE lam hchk x hx
  | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ | disj _ _ |
    guardPrune =>
    simp [checkPhLeafDirect] at hchk

theorem checkPhTreeDirect_sound
    (evs : List (SBox56 → Nat → List OxI.QR → Option SJet56))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (root : CBox6)
    (hlen : Fs.length = evs.length)
    (hspec : ∀ (idx : Nat) (ev : SBox56 → Nat → List OxI.QR → Option SJet56),
      evs[idx]? = some ev → ∃ F, Fs[idx]? = some F ∧ PhDirectSpec root ev F) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkPhTreeDirect evs symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
        ∃ F ∈ Fs, 0 < F x := by
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro _ cur hsub hchk x hx _
    exact checkPhLeafDirect_sound hspec hsub hchk hx
  | quad tags sqrts =>
    intro _ cur hsub hchk x hx _
    exact checkPhLeafDirect_sound hspec hsub hchk hx
  | dualChol tags sqrts lam =>
    intro _ cur hsub hchk x hx _
    exact checkPhLeafDirect_sound hspec hsub hchk hx
  | disj idx leaf _ =>
    intro _ cur hsub hchk x hx _
    exact checkPhLeafDirect_sound hspec hsub hchk hx
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hchk x hx hsym
    simp only [checkPhTreeDirect, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hc1, hc2⟩, hL⟩, hR⟩ := hchk
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := by
        intro i; unfold boxSplitLeft tBox
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihl symPairs _ (fun y hy => hsub y (ph_boxSplitLeft_sub hc2 y hy)) hL x hxL hsym
    · have hxR : (tBox (boxSplitRight cur dim cut)).mem x := by
        intro i; unfold boxSplitRight tBox
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨le_of_not_ge hle, (hx i).2⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihr symPairs _ (fun y hy => hsub y (ph_boxSplitRight_sub hc1 y hy)) hR x hxR hsym
  | monoPin dim toHi tags sqrts child ih =>
    intro symPairs cur hsub hchk x hx hsym
    cases hevs : evs with
    | nil => rw [hevs] at hchk; simp [checkPhTreeDirect] at hchk
    | cons ev rest =>
      cases rest with
      | cons _ _ => rw [hevs] at hchk; simp [checkPhTreeDirect] at hchk
      | nil =>
        rw [hevs] at hchk hlen; unfold checkPhTreeDirect at hchk; dsimp only at hchk
        split at hchk
        · rename_i hstep
          unfold checkPhMonoStepDirect at hstep; dsimp only at hstep
          cases hv : boxValidB cur.lo cur.hi <;> simp only [hv] at hstep
          · cases hstep
          · cases hr : ev (mkSBox56 cur) tags sqrts with
            | none => rw [hr] at hstep; cases hstep
            | some r =>
              rw [hr] at hstep; dsimp only at hstep
              obtain ⟨F0, hF0i, hsp0⟩ := hspec 0 ev (by rw [hevs]; rfl)
              have hFs_eq : Fs = [F0] := by
                cases Fs with
                | nil => simp at hlen
                | cons g gs =>
                  cases gs with
                  | cons _ _ => simp at hlen
                  | nil =>
                    have heq : g = F0 := Option.some.inj hF0i
                    subst F0
                    rfl
              obtain ⟨ff, hAE, hff⟩ := hsp0.sound cur tags sqrts r hv hsub hr
              have hle := sCheckMonoDir56_sound hv hAE dim toHi hstep x hx
              have hqr_eq : ∀ q : OxI.QR, V2Sound.qrToQ q = qrToQ q := fun _ => rfl
              simp only [hqr_eq] at hle
              let xpin := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ
                (cur.lo dim) : ℝ))
              have hxpin : (tBox (boxPinFace cur dim toHi)).mem xpin := ph_boxPinFace_mem hx dim
                toHi
              have hsym' : ∀ p ∈ symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim),
                  xpin p.1 ≤ xpin p.2 := by
                cases toHi
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ph_symPairs_update_lo hsym dim (hx dim).1
                · simp only [↓reduceIte]
                  exact ph_symPairs_update_hi hsym dim (hx dim).2
              have hch' : checkPhTreeDirect evs
                  (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim))
                  (boxPinFace cur dim toHi) child = true := by rw [hevs]; exact hchk
              obtain ⟨F, hFm, hFpos⟩ := ih _ _ (fun y hy => hsub y (ph_boxPinFace_sub hv dim toHi y
                hy)) hch' xpin hxpin hsym'
              rw [hFs_eq] at hFm ⊢
              simp only [List.mem_singleton] at hFm; subst hFm
              have hpin_in : (tBox cur).mem xpin := ph_boxPinFace_sub hv dim toHi xpin hxpin
              refine ⟨F, List.mem_singleton_self F, ?_⟩
              rw [← hff x hx]; rw [← hff xpin hpin_in] at hFpos; linarith
        · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    intro symPairs cur hsub hchk x hx hsym
    cases hevs : evs with
    | nil => rw [hevs] at hchk; simp [checkPhTreeDirect] at hchk
    | cons ev rest =>
      cases rest with
      | cons _ _ => rw [hevs] at hchk; simp [checkPhTreeDirect] at hchk
      | nil =>
        rw [hevs] at hchk hlen; unfold checkPhTreeDirect at hchk; dsimp only at hchk
        split at hchk
        · rename_i hstep
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨hlo, hhi⟩ := hchk
          unfold checkPhConcaveStepDirect at hstep; dsimp only at hstep
          cases hv : boxValidB cur.lo cur.hi <;> simp only [hv] at hstep
          · cases hstep
          · cases hr : ev (mkSBox56 cur) tags sqrts with
            | none => rw [hr] at hstep; cases hstep
            | some r =>
              rw [hr] at hstep; dsimp only at hstep
              obtain ⟨F0, hF0i, hsp0⟩ := hspec 0 ev (by rw [hevs]; rfl)
              have hFs_eq : Fs = [F0] := by
                cases Fs with
                | nil => simp at hlen
                | cons g gs =>
                  cases gs with
                  | cons _ _ => simp at hlen
                  | nil =>
                    have heq : g = F0 := Option.some.inj hF0i
                    subst F0
                    rfl
              obtain ⟨ff, hAE, hff⟩ := hsp0.sound cur tags sqrts r hv hsub hr
              have hmin := V2Sound.sCheckConcave56_sound hAE dim hstep x hx
              let xlo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
              let xhi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
              have hxlo : (tBox (boxPinFace cur dim false)).mem xlo := by
                simpa [xlo] using ph_boxPinFace_mem hx dim false
              have hxhi : (tBox (boxPinFace cur dim true)).mem xhi := by
                simpa [xhi] using ph_boxPinFace_mem hx dim true
              have hlo' : checkPhTreeDirect evs (symPairs.filter (fun p => p.2 != dim))
                  (boxPinFace cur dim false) loChild = true := by rw [hevs]; exact hlo
              have hhi' : checkPhTreeDirect evs (symPairs.filter (fun p => p.1 != dim))
                  (boxPinFace cur dim true) hiChild = true := by rw [hevs]; exact hhi
              obtain ⟨FL, hFLm, hFLpos⟩ := ihLo _ _ (fun y hy => hsub y (ph_boxPinFace_sub hv dim
                false y hy))
                hlo' xlo hxlo (ph_symPairs_update_lo hsym dim (hx dim).1)
              obtain ⟨FH, hFHm, hFHpos⟩ := ihHi _ _ (fun y hy => hsub y (ph_boxPinFace_sub hv dim
                true y hy))
                hhi' xhi hxhi (ph_symPairs_update_hi hsym dim (hx dim).2)
              rw [hFs_eq] at hFLm hFHm ⊢
              simp only [List.mem_singleton] at hFLm hFHm; subst hFLm; subst hFHm
              have hlo_in := ph_boxPinFace_sub hv dim false xlo hxlo
              have hhi_in := ph_boxPinFace_sub hv dim true xhi hxhi
              refine ⟨FH, List.mem_singleton_self FH, ?_⟩
              rw [← hff x hx]
              rw [← hff xlo hlo_in] at hFLpos
              rw [← hff xhi hhi_in] at hFHpos
              exact lt_of_lt_of_le (lt_min hFLpos hFHpos) hmin
        · cases hchk
  | symPrune a b =>
    intro symPairs cur _ hchk x hx hsym
    simp only [checkPhTreeDirect, Bool.and_eq_true] at hchk
    have hmem : (a, b) ∈ symPairs := by
      have := hchk.1
      unfold memSymPair at this
      rw [List.any_eq_true] at this
      obtain ⟨p, hp, hpeq⟩ := this
      simp only [Bool.and_eq_true, beq_iff_eq] at hpeq
      rcases p with ⟨p1, p2⟩; simp only at hpeq; rw [← hpeq.1, ← hpeq.2]; exact hp
    have hab : x a ≤ x b := hsym (a, b) hmem
    have hlt := ph_qrToQ_lt hchk.2
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | guardPrune =>
    intro _ _ _ hchk; simp [checkPhTreeDirect] at hchk

/-- Single-evaluator direct soundness wrapper. -/
theorem checkPhTreeDirect_single_sound
    {root : CBox6} {ev : SBox56 → Nat → List OxI.QR → Option SJet56} {F : (Fin 6 → ℝ) → ℝ}
    (hsp : PhDirectSpec root ev F)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTreeDirect [ev] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F x := by
  intro x hx hsym
  obtain ⟨G, hG, hpos⟩ := checkPhTreeDirect_sound [ev] [F] root rfl
    (fun idx e he => by
      cases idx with
      | zero =>
        have heq : _ = e := Option.some.inj he
        subst e
        exact ⟨F, rfl, hsp⟩
      | succ n => simp at he)
    tree symPairs root (fun _ h => h) hchk x hx hsym
  simp only [List.mem_singleton] at hG; subst hG; exact hpos

/-- 2-branch disjunctive direct soundness wrapper. -/
theorem disj2_direct56_sound
    {root : CBox6}
    {ev0 ev1 : SBox56 → Nat → List OxI.QR → Option SJet56}
    {F0 F1 : (Fin 6 → ℝ) → ℝ}
    (h0 : PhDirectSpec root ev0 F0) (h1 : PhDirectSpec root ev1 F1)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTreeDirect [ev0, ev1] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < F0 x ∨ 0 < F1 x := by
  intro x hx hsym
  obtain ⟨G, hG, hpos⟩ := checkPhTreeDirect_sound [ev0, ev1] [F0, F1] root rfl
    (fun idx e he => by
      match idx with
      | 0 =>
        have heq : _ = e := Option.some.inj he
        subst e
        exact ⟨F0, rfl, h0⟩
      | 1 =>
        have heq : _ = e := Option.some.inj he
        subst e
        exact ⟨F1, rfl, h1⟩
      | _ + 2 => simp at he)
    tree symPairs root (fun _ h => h) hchk x hx hsym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl
  · exact Or.inl hpos
  · exact Or.inr hpos

/-- 3-branch disjunctive direct soundness wrapper. -/
theorem disj3_direct56_sound
    {root : CBox6}
    {ev0 ev1 ev2 : SBox56 → Nat → List OxI.QR → Option SJet56}
    {F0 F1 F2 : (Fin 6 → ℝ) → ℝ}
    (h0 : PhDirectSpec root ev0 F0) (h1 : PhDirectSpec root ev1 F1) (h2 : PhDirectSpec root ev2 F2)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTreeDirect [ev0, ev1, ev2] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < F0 x ∨ 0 < F1 x ∨ 0 < F2 x := by
  intro x hx hsym
  obtain ⟨G, hG, hpos⟩ := checkPhTreeDirect_sound [ev0, ev1, ev2] [F0, F1, F2] root rfl
    (fun idx e he => by
      match idx with
      | 0 =>
        have heq : _ = e := Option.some.inj he
        subst e
        exact ⟨F0, rfl, h0⟩
      | 1 =>
        have heq : _ = e := Option.some.inj he
        subst e
        exact ⟨F1, rfl, h1⟩
      | 2 =>
        have heq : _ = e := Option.some.inj he
        subst e
        exact ⟨F2, rfl, h2⟩
      | _ + 3 => simp at he)
    tree symPairs root (fun _ h => h) hchk x hx hsym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl
  · exact Or.inl hpos
  · exact Or.inr (Or.inl hpos)
  · exact Or.inr (Or.inr hpos)

/-! ## 4. Direct Geometry & Evaluator Soundness Helpers -/

private theorem ph_mulK {box : SBox56} {b : CBox6} (hb : V2Sound.SBoxOk box b)
    {fa : (Fin 6 → ℝ) → ℝ} {A : SJet56} {k : ℝ} {c : SI}
    (hA : V2Sound.SActiveEncl box b fa A) (hc : V2Sound.siMem c k) :
    V2Sound.SActiveEncl box b (fun x => fa x * k) (sMulJetK56 A c) :=
  V2Sound.sActiveEncl_mulK hb hA (V2Sound.sActiveEncl_const k hc)

private theorem ph_mkCoord0_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 0)
      (if (mkSBox56 b).a.a0 then .lin (mkSBox56 b).c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩
       else .const (mkSBox56 b).c.c0) :=
  V2Sound.sActiveEncl_coord hb 0 rfl

private theorem ph_mkCoord1_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 1)
      (if (mkSBox56 b).a.a1 then .lin (mkSBox56 b).c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩
       else .const (mkSBox56 b).c.c1) :=
  V2Sound.sActiveEncl_coord hb 1 rfl

private theorem ph_mkCoord2_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 2)
      (if (mkSBox56 b).a.a2 then .lin (mkSBox56 b).c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩
       else .const (mkSBox56 b).c.c2) :=
  V2Sound.sActiveEncl_coord hb 2 rfl

private theorem ph_mkCoord3_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 3)
      (if (mkSBox56 b).a.a3 then .lin (mkSBox56 b).c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩
       else .const (mkSBox56 b).c.c3) :=
  V2Sound.sActiveEncl_coord hb 3 rfl

private theorem ph_mkCoord4_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 4)
      (if (mkSBox56 b).a.a4 then .lin (mkSBox56 b).c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩
       else .const (mkSBox56 b).c.c4) :=
  V2Sound.sActiveEncl_coord hb 4 rfl

private theorem ph_mkCoord5_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 5)
      (if (mkSBox56 b).a.a5 then .lin (mkSBox56 b).c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩
       else .const (mkSBox56 b).c.c5) :=
  V2Sound.sActiveEncl_coord hb 5 rfl

/-- General affine `SJet56.lin` enclosure for `c0 + c1*x0 + ... + c6*x5`. -/
private theorem ph_affine6_encl {b : CBox6}
    (c0 c1 c2 c3 c4 c5 c6 : ℝ) {vS g0 g1 g2 g3 g4 g5 : SI}
    (hv : V2Sound.siMem vS (c0 + c1 * V2Sound.boxMidV2 b 0 + c2 * V2Sound.boxMidV2 b 1 +
        c3 * V2Sound.boxMidV2 b 2 + c4 * V2Sound.boxMidV2 b 3 + c5 * V2Sound.boxMidV2 b 4 +
        c6 * V2Sound.boxMidV2 b 5))
    (h0 : V2Sound.siMem g0 c1) (h1 : V2Sound.siMem g1 c2) (h2 : V2Sound.siMem g2 c3)
    (h3 : V2Sound.siMem g3 c4) (h4 : V2Sound.siMem g4 c5) (h5 : V2Sound.siMem g5 c6) :
    let box := mkSBox56 b
    V2Sound.SActiveEncl box b
      (fun x => c0 + c1 * x 0 + c2 * x 1 + c3 * x 2 + c4 * x 3 + c5 * x 4 + c6 * x 5)
      (.lin vS ⟨if box.a.a0 then g0 else .zero, if box.a.a1 then g1 else .zero,
                if box.a.a2 then g2 else .zero, if box.a.a3 then g3 else .zero,
                if box.a.a4 then g4 else .zero, if box.a.a5 then g5 else .zero⟩) := by
  let coeff : Fin 6 → ℝ := ![c1, c2, c3, c4, c5, c6]
  let f : (Fin 6 → ℝ) → ℝ := fun x => c0 + c1 * x 0 + c2 * x 1 + c3 * x 2 + c4 * x 3 + c5 * x 4 + c6
    * x 5
  have hL : ∀ x : Fin 6 → ℝ,
      HasFDerivAt f
        (c1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 +
         c2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1 +
         c3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2 +
         c4 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 3 +
         c5 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 4 +
         c6 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 5) x := by
    intro x
    have hp : ∀ k : Fin 6, HasFDerivAt (fun y : Fin 6 → ℝ => y k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) x := fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).hasFDerivAt
    have h0' := ((hp 0).const_mul c1).const_add c0
    have h1' := h0'.add ((hp 1).const_mul c2)
    have h2' := h1'.add ((hp 2).const_mul c3)
    have h3' := h2'.add ((hp 3).const_mul c4)
    have h4' := h3'.add ((hp 4).const_mul c5)
    exact h4'.add ((hp 5).const_mul c6)
  have hp1 : ∀ (i : Fin 6) (x : Fin 6 → ℝ), partial1 i f x = coeff i := by
    intro i x; unfold partial1; rw [(hL x).fderiv]
    fin_cases i <;> simp [coeff, coord]
  have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ), partial2 j i f x = 0 := by
    intro j i x; unfold partial2
    have heq : (fun y => partial1 i f y) = fun _ => coeff i := funext (hp1 i)
    rw [heq]; simp
  refine {
    diff2 := fun x _ => by
      have hc : ∀ k : Fin 6, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y k) x := fun k =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff.contDiffAt
      exact (((((contDiffAt_const.add (contDiffAt_const.mul (hc 0))).add
        (contDiffAt_const.mul (hc 1))).add (contDiffAt_const.mul (hc 2))).add
        (contDiffAt_const.mul (hc 3))).add (contDiffAt_const.mul (hc 4))).add
        (contDiffAt_const.mul (hc 5))
    v_mem := hv
    g_mem := fun i hi => by
      rw [hp1 i]
      fin_cases i <;>
        simp only [SJet56.getG, SVec6.get, SBoxA.get, coeff] at hi ⊢ <;>
        simp only [hi, ↓reduceIte] <;>
        first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    e_mem := fun i j _ _ ξ _ => by
      rw [hp2 j i ξ]; simp [SJet56.getE, V2Sound.siMem]
    const_ok := fun _ h => by cases h
    lin_ok := fun _ _ _ i _ x _ => by rw [hp1 i x, hp1 i (V2Sound.boxMidV2 b)]
    hess_rows := fun _ _ _ h => by cases h }

private theorem ph_linAff0_encl {b : CBox6} (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b 0 - 2) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x 0 - 2) * slope)
      (.lin vS ⟨if (mkSBox56 b).a.a0 then sS else .zero, .zero, .zero, .zero, .zero, .zero⟩) := by
  have h := ph_affine6_encl (b := b) (offset - 2 * slope) slope 0 0 0 0 0
    (by rw [show offset - 2 * slope + slope * V2Sound.boxMidV2 b 0 + 0 * V2Sound.boxMidV2 b 1 +
      0 * V2Sound.boxMidV2 b 2 + 0 * V2Sound.boxMidV2 b 3 + 0 * V2Sound.boxMidV2 b 4 +
      0 * V2Sound.boxMidV2 b 5 = offset + (V2Sound.boxMidV2 b 0 - 2) * slope by ring]; exact hv)
    hs V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero
      V2Sound.siMem_zero
  have hfun : (fun x : Fin 6 → ℝ => offset - 2 * slope + slope * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3 +
    0 * x 4 + 0 * x 5) =
      (fun x => offset + (x 0 - 2) * slope) := by funext x; ring
  have hjet : (SJet56.lin vS ⟨if (mkSBox56 b).a.a0 then sS else .zero,
      if (mkSBox56 b).a.a1 then .zero else .zero, if (mkSBox56 b).a.a2 then .zero else .zero,
      if (mkSBox56 b).a.a3 then .zero else .zero, if (mkSBox56 b).a.a4 then .zero else .zero,
      if (mkSBox56 b).a.a5 then .zero else .zero⟩) =
      .lin vS ⟨if (mkSBox56 b).a.a0 then sS else .zero, .zero, .zero, .zero, .zero, .zero⟩ := by
        simp
  dsimp only at h; rw [hfun, hjet] at h; exact h

private theorem ph_linAff1_encl {b : CBox6} (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b 1 - 2) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x 1 - 2) * slope)
      (.lin vS ⟨.zero, if (mkSBox56 b).a.a1 then sS else .zero, .zero, .zero, .zero, .zero⟩) := by
  have h := ph_affine6_encl (b := b) (offset - 2 * slope) 0 slope 0 0 0 0
    (by rw [show offset - 2 * slope + 0 * V2Sound.boxMidV2 b 0 + slope * V2Sound.boxMidV2 b 1 +
      0 * V2Sound.boxMidV2 b 2 + 0 * V2Sound.boxMidV2 b 3 + 0 * V2Sound.boxMidV2 b 4 +
      0 * V2Sound.boxMidV2 b 5 = offset + (V2Sound.boxMidV2 b 1 - 2) * slope by ring]; exact hv)
    V2Sound.siMem_zero hs V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero
      V2Sound.siMem_zero
  have hfun : (fun x : Fin 6 → ℝ => offset - 2 * slope + 0 * x 0 + slope * x 1 + 0 * x 2 + 0 * x 3 +
    0 * x 4 + 0 * x 5) =
      (fun x => offset + (x 1 - 2) * slope) := by funext x; ring
  have hjet : (SJet56.lin vS ⟨if (mkSBox56 b).a.a0 then .zero else .zero,
      if (mkSBox56 b).a.a1 then sS else .zero, if (mkSBox56 b).a.a2 then .zero else .zero,
      if (mkSBox56 b).a.a3 then .zero else .zero, if (mkSBox56 b).a.a4 then .zero else .zero,
      if (mkSBox56 b).a.a5 then .zero else .zero⟩) =
      .lin vS ⟨.zero, if (mkSBox56 b).a.a1 then sS else .zero, .zero, .zero, .zero, .zero⟩ := by
        simp
  dsimp only at h; rw [hfun, hjet] at h; exact h

private theorem ph_linAff2_encl {b : CBox6} (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b 2 - 2) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x 2 - 2) * slope)
      (.lin vS ⟨.zero, .zero, if (mkSBox56 b).a.a2 then sS else .zero, .zero, .zero, .zero⟩) := by
  have h := ph_affine6_encl (b := b) (offset - 2 * slope) 0 0 slope 0 0 0
    (by rw [show offset - 2 * slope + 0 * V2Sound.boxMidV2 b 0 + 0 * V2Sound.boxMidV2 b 1 +
      slope * V2Sound.boxMidV2 b 2 + 0 * V2Sound.boxMidV2 b 3 + 0 * V2Sound.boxMidV2 b 4 +
      0 * V2Sound.boxMidV2 b 5 = offset + (V2Sound.boxMidV2 b 2 - 2) * slope by ring]; exact hv)
    V2Sound.siMem_zero V2Sound.siMem_zero hs V2Sound.siMem_zero V2Sound.siMem_zero
      V2Sound.siMem_zero
  have hfun : (fun x : Fin 6 → ℝ => offset - 2 * slope + 0 * x 0 + 0 * x 1 + slope * x 2 + 0 * x 3 +
    0 * x 4 + 0 * x 5) =
      (fun x => offset + (x 2 - 2) * slope) := by funext x; ring
  have hjet : (SJet56.lin vS ⟨if (mkSBox56 b).a.a0 then .zero else .zero,
      if (mkSBox56 b).a.a1 then .zero else .zero, if (mkSBox56 b).a.a2 then sS else .zero,
      if (mkSBox56 b).a.a3 then .zero else .zero, if (mkSBox56 b).a.a4 then .zero else .zero,
      if (mkSBox56 b).a.a5 then .zero else .zero⟩) =
      .lin vS ⟨.zero, .zero, if (mkSBox56 b).a.a2 then sS else .zero, .zero, .zero, .zero⟩ := by
        simp
  dsimp only at h; rw [hfun, hjet] at h; exact h

private theorem ph_linCoord0_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 0)
      (.lin (mkSBox56 b).c.c0 ⟨if (mkSBox56 b).a.a0 then siOne56 else .zero, .zero, .zero, .zero,
        .zero, .zero⟩) := by
  have h := ph_linAff0_encl (b := b) 1 2 V2Sound.siMem_one
    (by simpa [sub_add_cancel] using hb.c_mem 0)
  have hfun : (fun x : Fin 6 → ℝ => (2 : ℝ) + (x 0 - 2) * 1) = (fun x => x 0) := by funext x; ring
  rwa [hfun] at h

private theorem ph_linCoord1_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 1)
      (.lin (mkSBox56 b).c.c1 ⟨.zero, if (mkSBox56 b).a.a1 then siOne56 else .zero, .zero, .zero,
        .zero, .zero⟩) := by
  have h := ph_linAff1_encl (b := b) 1 2 V2Sound.siMem_one
    (by simpa [sub_add_cancel] using hb.c_mem 1)
  have hfun : (fun x : Fin 6 → ℝ => (2 : ℝ) + (x 1 - 2) * 1) = (fun x => x 1) := by funext x; ring
  rwa [hfun] at h

private theorem ph_linCoord2_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 2)
      (.lin (mkSBox56 b).c.c2 ⟨.zero, .zero, if (mkSBox56 b).a.a2 then siOne56 else .zero, .zero,
        .zero, .zero⟩) := by
  have h := ph_linAff2_encl (b := b) 1 2 V2Sound.siMem_one
    (by simpa [sub_add_cancel] using hb.c_mem 2)
  have hfun : (fun x : Fin 6 → ℝ => (2 : ℝ) + (x 2 - 2) * 1) = (fun x => x 2) := by funext x; ring
  rwa [hfun] at h

private theorem ph_mulAff0_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {av s : SI} {B : SJet56}
    (hA : V2Sound.SActiveEncl (mkSBox56 b) b fa (.lin av ⟨s, .zero, .zero, .zero, .zero, .zero⟩))
    (hB : V2Sound.SActiveEncl (mkSBox56 b) b fb B) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fa x * fb x) (phMulAff0 (mkSBox56 b) av s B) := by
  rw [phMulAff0_eq]; exact V2Sound.sActiveEncl_mulS hb hA hB

private theorem ph_mulAff1_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {av s : SI} {B : SJet56}
    (hA : V2Sound.SActiveEncl (mkSBox56 b) b fa (.lin av ⟨.zero, s, .zero, .zero, .zero, .zero⟩))
    (hB : V2Sound.SActiveEncl (mkSBox56 b) b fb B) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fa x * fb x) (phMulAff1 (mkSBox56 b) av s B) := by
  rw [phMulAff1_eq]; exact V2Sound.sActiveEncl_mulS hb hA hB

private theorem ph_mulAff2_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {av s : SI} {B : SJet56}
    (hA : V2Sound.SActiveEncl (mkSBox56 b) b fa (.lin av ⟨.zero, .zero, s, .zero, .zero, .zero⟩))
    (hB : V2Sound.SActiveEncl (mkSBox56 b) b fb B) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fa x * fb x) (phMulAff2 (mkSBox56 b) av s B) := by
  rw [phMulAff2_eq]; exact V2Sound.sActiveEncl_mulS hb hA hB

private theorem ph_sqrt_4_mul_sq {y D : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * D) = 2 * y * Real.sqrt D := by
  have h1 : 4 * (y * y) * D = (2 * y) * (2 * y) * D := by ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]

private theorem ph_optAddLin_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa fy : (Fin 6 → ℝ) → ℝ} {acc yJ : SJet56} {cR : ℝ} {cS : SI}
    (hAcc : V2Sound.SActiveEncl (mkSBox56 b) b fa acc)
    (hY : V2Sound.SActiveEncl (mkSBox56 b) b fy yJ)
    (hc : V2Sound.siMem cS cR) :
    ∃ fb : (Fin 6 → ℝ) → ℝ,
      V2Sound.SActiveEncl (mkSBox56 b) b fb (phOptAddLin acc yJ cS) ∧
      (∀ x, fb x = fa x + cR * fy x) := by
  cases cS with
  | zero =>
    have hz : cR = 0 := by simpa [V2Sound.siMem] using hc
    exact ⟨fa, hAcc, fun x => by rw [hz]; ring⟩
  | pos _ _ | neg _ _ | mix _ _ =>
    exact ⟨fun x => fa x + fy x * cR,
      V2Sound.sActiveEncl_add hb hAcc (ph_mulK hb hY hc),
      fun x => by ring⟩

private theorem evalPhDeltaDirect56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fx0 fx1 fx2 fx3 fx4 fx5 : (Fin 6 → ℝ) → ℝ} {x0 x1 x2 x3 x4 x5 : SJet56}
    (hx0 : V2Sound.SActiveEncl (mkSBox56 b) b fx0 x0)
    (hx1 : V2Sound.SActiveEncl (mkSBox56 b) b fx1 x1)
    (hx2 : V2Sound.SActiveEncl (mkSBox56 b) b fx2 x2)
    (hx3 : V2Sound.SActiveEncl (mkSBox56 b) b fx3 x3)
    (hx4 : V2Sound.SActiveEncl (mkSBox56 b) b fx4 x4)
    (hx5 : V2Sound.SActiveEncl (mkSBox56 b) b fx5 x5) :
    let res := evalPhDeltaDirect56 (mkSBox56 b) x0 x1 x2 x3 x4 x5
    ∃ fDel : (Fin 6 → ℝ) → ℝ,
      V2Sound.SActiveEncl (mkSBox56 b) b fDel res.1 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fx1 x + fx2 x - fx3 x) res.2.1 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fx0 x + fx2 x - fx4 x) res.2.2.1 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fx0 x + fx1 x - fx5 x) res.2.2.2 ∧
      (∀ x, fDel x = deltaX (fx0 x) (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x)) := by
  unfold evalPhDeltaDirect56; dsimp only
  have ha1 := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hx1 hx2) hx3
  have ha2 := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hx0 hx2) hx4
  have ha3 := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hx0 hx1) hx5
  have hxa1 := V2Sound.sActiveEncl_mulS hb hx0 (V2Sound.sActiveEncl_sqr hb ha1)
  have hxa2 := V2Sound.sActiveEncl_mulS hb hx1 (V2Sound.sActiveEncl_sqr hb ha2)
  have hxa3 := V2Sound.sActiveEncl_mulS hb hx2 (V2Sound.sActiveEncl_sqr hb ha3)
  have ht4x := V2Sound.sActiveEncl_mulS hb (ph_mulK hb hx0 ph_siMem_four)
    (V2Sound.sActiveEncl_mulS hb hx1 hx2)
  have hta123 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_mulS hb ha1 ha2) ha3
  have hdel := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb ht4x hta123)
    (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hxa1 hxa2) hxa3)
  exact ⟨_, hdel, ha1, ha2, ha3, fun x => by unfold deltaX; ring⟩

private theorem evalPhDihDirect56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (tag : Nat) {fS fDen fx1 fx2 fx3 fx4 fx5 fx6 : (Fin 6 → ℝ) → ℝ}
    {S yTwoSqrtD xk xb xc xd xe xf res : SJet56}
    (hS : V2Sound.SActiveEncl (mkSBox56 b) b fS S)
    (hDen : V2Sound.SActiveEncl (mkSBox56 b) b fDen yTwoSqrtD)
    (hxk : V2Sound.SActiveEncl (mkSBox56 b) b fx1 xk)
    (hxb : V2Sound.SActiveEncl (mkSBox56 b) b fx2 xb)
    (hxc : V2Sound.SActiveEncl (mkSBox56 b) b fx3 xc)
    (hxd : V2Sound.SActiveEncl (mkSBox56 b) b fx4 xd)
    (hxe : V2Sound.SActiveEncl (mkSBox56 b) b fx5 xe)
    (hxf : V2Sound.SActiveEncl (mkSBox56 b) b fx6 xf)
    (hsum : ∀ x, fS x = fx1 x + fx2 x + fx3 x + fx4 x + fx5 x + fx6 x)
    (hev : evalPhDihDirect56 (mkSBox56 b) tag S yTwoSqrtD xk xb xc xd xe xf = some res) :
    ∃ fD : (Fin 6 → ℝ) → ℝ,
      V2Sound.SActiveEncl (mkSBox56 b) b fD res ∧
      (∀ x, (tBox b).mem x →
        fD x = Real.pi / 2 + Real.arctan (-deltaX4 (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x) (fx6 x) *
          (fDen x)⁻¹)) := by
  unfold evalPhDihDirect56 at hev; dsimp only at hev
  have hd4 := V2Sound.sActiveEncl_add hb
    (V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb hxe hxc) (V2Sound.sActiveEncl_sub hb
      hxb hxf))
    (V2Sound.sActiveEncl_mulS hb hxk
      (V2Sound.sActiveEncl_sub hb
        (V2Sound.sActiveEncl_sub hb hS (ph_mulK hb hxk ph_siMem_two))
        (ph_mulK hb hxd ph_siMem_three)))
  have hd4_eq : ∀ x, (fx5 x - fx3 x) * (fx2 x - fx6 x) +
      fx1 x * (fS x - fx1 x * 2 - fx4 x * 3) =
      deltaX4 (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x) (fx6 x) := fun x => by
    rw [hsum x]; unfold deltaX4; ring
  split at hev
  · cases hev
  · rename_i invDen hinvD
    have hinvDen := (V2Sound.sActiveEncl_inv hb hDen hinvD).2
    have ht := V2Sound.sActiveEncl_mulS hb
      (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const 0 V2Sound.siMem_zero) hd4) hinvDen
    cases htag0 : (tag == 0)
    · simp only [htag0, Bool.false_eq_true, ↓reduceIte] at hev
      cases htag1 : (tag == 1)
      · simp only [htag1, Bool.false_eq_true, ↓reduceIte] at hev
        split at hev
        · cases hev
        · rename_i invtp1 hinv2
          have htp1 := V2Sound.sActiveEncl_add hb ht (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one)
          have ⟨hpos2, hinv2E⟩ := V2Sound.sActiveEncl_inv hb htp1 hinv2
          have hu := V2Sound.sActiveEncl_mulS hb
            (V2Sound.sActiveEncl_sub hb ht (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one)) hinv2E
          split at hev
          · cases hev
          · rename_i atT hatT
            injection hev with hres; subst hres
            have hat := V2Sound.sActiveEncl_atan hb hu hatT
            refine ⟨_, V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_const _ ph_siMem_threePi4)
              hat, fun x hx => ?_⟩
            have hgt : -1 < (0 - ((fx5 x - fx3 x) * (fx2 x - fx6 x) +
                fx1 x * (fS x - fx1 x * 2 - fx4 x * 3))) * (fDen x)⁻¹ := by
              have hp := hpos2 rfl x hx; linarith
            rw [ph_arctan_shift_hi hgt]; simp only [zero_sub, hd4_eq x]
      · simp only [htag1, ↓reduceIte] at hev
        split at hev
        · cases hev
        · rename_i inv1mt hinv1
          have h1mt := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one) ht
          have ⟨hpos1, hinv1E⟩ := V2Sound.sActiveEncl_inv hb h1mt hinv1
          have hu := V2Sound.sActiveEncl_mulS hb
            (V2Sound.sActiveEncl_add hb ht (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one)) hinv1E
          split at hev
          · cases hev
          · rename_i atT hatT
            injection hev with hres; subst hres
            have hat := V2Sound.sActiveEncl_atan hb hu hatT
            refine ⟨_, V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_const _ ph_siMem_pi4) hat,
              fun x hx => ?_⟩
            have hlt : (0 - ((fx5 x - fx3 x) * (fx2 x - fx6 x) +
                fx1 x * (fS x - fx1 x * 2 - fx4 x * 3))) * (fDen x)⁻¹ < 1 := by
              have hp := hpos1 rfl x hx; linarith
            rw [ph_arctan_shift_lo hlt]; simp only [zero_sub, hd4_eq x]
    · simp only [htag0, ↓reduceIte] at hev
      split at hev
      · cases hev
      · rename_i atT hatT
        injection hev with hres; subst hres
        have hat := V2Sound.sActiveEncl_atan hb ht hatT
        refine ⟨_, V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_const _ ph_siMem_pi2) hat, fun x
          _ => ?_⟩
        simp only [zero_sub, hd4_eq x]

private theorem phMulAff0K_eq (box : SBox56) (av s : SI) (B : SJet56) :
    phMulAff0K box av s B = phMulAff0 box av s B := by
  cases B with
  | const bv =>
    cases bv <;> simp only [phMulAff0K, phMulAff0, siMul56K_eq]
  | lin bv bg =>
    simp only [phMulAff0K, phMulAff0, bool_casesOn_ite, siMul56K_eq, siAddK_eq]
  | full bv bg be =>
    rcases be with ⟨r012, r3, r4, r5⟩
    simp only [phMulAff0K, phMulAff0, bool_casesOn_ite, wAbsK_eq,
      natCeilShift56K_eq, siInflateK_eq, siMul56K_eq, siAddK_eq]
    cases r3 <;> cases r4 <;> cases r5 <;> rfl

private theorem phMulAff1K_eq (box : SBox56) (av s : SI) (B : SJet56) :
    phMulAff1K box av s B = phMulAff1 box av s B := by
  cases B with
  | const bv =>
    cases bv <;> simp only [phMulAff1K, phMulAff1, siMul56K_eq]
  | lin bv bg =>
    simp only [phMulAff1K, phMulAff1, bool_casesOn_ite, siMul56K_eq, siAddK_eq]
  | full bv bg be =>
    rcases be with ⟨r012, r3, r4, r5⟩
    simp only [phMulAff1K, phMulAff1, bool_casesOn_ite, wAbsK_eq,
      natCeilShift56K_eq, siInflateK_eq, siMul56K_eq, siAddK_eq]
    cases r3 <;> cases r4 <;> cases r5 <;> rfl

private theorem phMulAff2K_eq (box : SBox56) (av s : SI) (B : SJet56) :
    phMulAff2K box av s B = phMulAff2 box av s B := by
  cases B with
  | const bv =>
    cases bv <;> simp only [phMulAff2K, phMulAff2, siMul56K_eq]
  | lin bv bg =>
    simp only [phMulAff2K, phMulAff2, bool_casesOn_ite, siMul56K_eq, siAddK_eq]
  | full bv bg be =>
    rcases be with ⟨r012, r3, r4, r5⟩
    simp only [phMulAff2K, phMulAff2, bool_casesOn_ite, wAbsK_eq,
      natCeilShift56K_eq, siInflateK_eq, siMul56K_eq, siAddK_eq]
    cases r3 <;> cases r4 <;> cases r5 <;> rfl

private theorem evalPhDeltaDirect56K_eq (box : SBox56) (x0 x1 x2 x3 x4 x5 : SJet56) :
    evalPhDeltaDirect56K box x0 x1 x2 x3 x4 x5 = evalPhDeltaDirect56 box x0 x1 x2 x3 x4 x5 := by
  unfold evalPhDeltaDirect56K evalPhDeltaDirect56
  simp only [sSubJet56K_eq, sAddJet56K_eq, sMulJetS56K_eq, sSqrJet56K_eq, sMulJetK56K_eq]

private theorem evalPhDihDirect56K_eq (box : SBox56) (tag : Nat) (S yTwoSqrtD xk xb xc xd xe xf :
  SJet56) :
    evalPhDihDirect56K box tag S yTwoSqrtD xk xb xc xd xe xf =
      evalPhDihDirect56 box tag S yTwoSqrtD xk xb xc xd xe xf := by
  unfold evalPhDihDirect56K evalPhDihDirect56
  simp only [sAddJet56K_eq, sMulJetS56K_eq, sSubJet56K_eq, sMulJetK56K_eq,
    sInvJet56K_eq, bool_casesOn_beq, sAtanJet56K_eq, beq_iff_eq]

theorem evalPhTetraGeom56K_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (hpos : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox b).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox b).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    {tags : Nat} {s0 s1 s2 s3 : OxI.QR} {sol dih0 dih1 dih2 : SJet56}
    (hev : evalPhTetraGeom56K (mkSBox56 b) tags s0 s1 s2 s3 = some (sol, dih0, dih1, dih2)) :
    ∃ (fSol fD0 fD1 fD2 : (Fin 6 → ℝ) → ℝ),
      V2Sound.SActiveEncl (mkSBox56 b) b fSol sol ∧
      V2Sound.SActiveEncl (mkSBox56 b) b fD0 dih0 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b fD1 dih1 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b fD2 dih2 ∧
      (∀ x, (tBox b).mem x → fSol x = solY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) ∧
      (∀ x, (tBox b).mem x → fD0 x = dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) ∧
      (∀ x, (tBox b).mem x → fD1 x = dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) ∧
      (∀ x, (tBox b).mem x → fD2 x = dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) := by
  unfold evalPhTetraGeom56K at hev
  obtain ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hDelPos, hEqS, hEq0, hEq1, hEq2⟩ :=
    AnalyticTetra56Sound.evalTetraGeomAnalytic56K_sound hb ph_siMem_pi2 ph_siMem_pi4
      ph_siMem_threePi4 hev
  have hmem : ∀ x, (tBox b).mem x → V2Sound.boxMemV2 b x := fun x hx => hx
  refine ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxm := hmem x hx
    have hdpx : 0 < deltaXY x := by
      have h := hDelPos x hxm
      simpa only [AnalyticTetra56Sound.tDeltaY, AnalyticTetra56Sound.tDeltaX, deltaXY, deltaX] using
        h
    have hsol_id := solY_eq_two_arctan_eulerA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hpos x hx 0) (hpos x hx 1) (hpos x hx 2) (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) hdpx
    rw [hEqS x hxm, hsol_id]
    unfold AnalyticTetra56Sound.tDeltaY AnalyticTetra56Sound.tDeltaX AnalyticTetra56Sound.tEulerA2Y
      AnalyticTetra56Sound.tTwoEulerAY deltaY deltaX twoEulerAY
    congr 2; congr 1; congr 1; ring
  · intro x hx
    have hxm := hmem x hx
    have hdpx : 0 < deltaXY x := by
      have h := hDelPos x hxm
      simpa only [AnalyticTetra56Sound.tDeltaY, AnalyticTetra56Sound.tDeltaX, deltaXY, deltaX] using
        h
    rw [hEq0 x hxm, Kepler.Text.OxAtanBridge.dihY_eq_atn (hpos x hx 0) hdpx]
    have hsq' : x 0 * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x 0 * x 0) * deltaXY x) := by
      rw [ph_sqrt_4_mul_sq (hpos x hx 0)]; ring
    unfold AnalyticTetra56Sound.tD4At0Y AnalyticTetra56Sound.tDeltaX4 AnalyticTetra56Sound.tDeltaY
      AnalyticTetra56Sound.tDeltaX
    simp only [deltaXY, deltaX, deltaX4] at hsq' ⊢; rw [hsq']
  · intro x hx
    have hxm := hmem x hx
    have hdpx : 0 < deltaXY x := by
      have h := hDelPos x hxm
      simpa only [AnalyticTetra56Sound.tDeltaY, AnalyticTetra56Sound.tDeltaX, deltaXY, deltaX] using
        h
    have hsym : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
      deltaXY x := by
      unfold deltaXY deltaX; ring
    rw [hEq1 x hxm, Kepler.Text.OxAtanBridge.dihY_eq_atn (hpos x hx 1) (by rw [hsym]; exact hdpx),
      hsym]
    have hsq' : x 1 * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x 1 * x 1) * deltaXY x) := by
      rw [ph_sqrt_4_mul_sq (hpos x hx 1)]; ring
    unfold AnalyticTetra56Sound.tD4At1Y AnalyticTetra56Sound.tDeltaX4 AnalyticTetra56Sound.tDeltaY
      AnalyticTetra56Sound.tDeltaX
    simp only [deltaXY, deltaX, deltaX4] at hsq' ⊢; rw [hsq']
  · intro x hx
    have hxm := hmem x hx
    have hdpx : 0 < deltaXY x := by
      have h := hDelPos x hxm
      simpa only [AnalyticTetra56Sound.tDeltaY, AnalyticTetra56Sound.tDeltaX, deltaXY, deltaX] using
        h
    have hsym : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
      deltaXY x := by
      unfold deltaXY deltaX; ring
    rw [hEq2 x hxm, Kepler.Text.OxAtanBridge.dihY_eq_atn (hpos x hx 2) (by rw [hsym]; exact hdpx),
      hsym]
    have hsq' : x 2 * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x 2 * x 2) * deltaXY x) := by
      rw [ph_sqrt_4_mul_sq (hpos x hx 2)]; ring
    unfold AnalyticTetra56Sound.tD4At2Y AnalyticTetra56Sound.tDeltaX4 AnalyticTetra56Sound.tDeltaY
      AnalyticTetra56Sound.tDeltaX
    simp only [deltaXY, deltaX, deltaX4] at hsq' ⊢; rw [hsq']

private theorem phOptAddLinK_eq (acc yJ : SJet56) (cS : SI) :
    phOptAddLinK acc yJ cS = phOptAddLin acc yJ cS := by
  cases cS <;> simp only [phOptAddLinK, phOptAddLin, sAddJet56K_eq, sMulJetK56K_eq]

private theorem phLin3DJet3K_eq (box : SBox56) (d3_0 s3_0 s3_1 : SI) :
    phLin3DJet3K box d3_0 s3_0 s3_1 = phLin3DJet3 box d3_0 s3_0 s3_1 := by
  cases s3_0 <;> cases s3_1 <;>
    simp only [phLin3DJet3K, phLin3DJet3, bool_casesOn_ite, siAddK_eq, siMul56K_eq]

private theorem phLin3DJet4K_eq (box : SBox56) (d4_0 s4 : SI) :
    phLin3DJet4K box d4_0 s4 = phLin3DJet4 box d4_0 s4 := by
  cases s4 <;>
    simp only [phLin3DJet4K, phLin3DJet4, bool_casesOn_ite, siAddK_eq, siMul56K_eq]

private theorem phLin3DJet5K_eq (box : SBox56) (d5_0 s5 : SI) :
    phLin3DJet5K box d5_0 s5 = phLin3DJet5 box d5_0 s5 := by
  cases s5 <;>
    simp only [phLin3DJet5K, phLin3DJet5, bool_casesOn_ite, siAddK_eq, siMul56K_eq]

private theorem evalPhLin3DExact56_eq
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List OxI.QR) :
    evalPhLin3DExact56 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 box tags sqrts =
      evalPhLin3DDirect56Spec d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 box tags sqrts :=
        by
  cases sqrts with
  | nil => rfl
  | cons s0 r1 => cases r1 with
    | nil => rfl
    | cons s1 r2 => cases r2 with
      | nil => rfl
      | cons s2 r3 => cases r3 with
        | nil => rfl
        | cons s3 r4 => cases r4 with
          | cons _ _ => rfl
          | nil =>
            unfold evalPhLin3DExact56 evalPhLin3DDirect56Spec
            dsimp only
            simp only [bool_casesOn_ite, phLin3DJet3K_eq, phLin3DJet4K_eq, phLin3DJet5K_eq,
              sSqrJet56K_eq, evalPhDeltaDirect56K_eq, sSqrtJet56K_eq]
            cases sSqrtJet56 box s0 s1 s2 s3 (evalPhDeltaDirect56 box _ _ _ _ _ _).1 with
            | none => rfl
            | some sqrtD =>
              dsimp only
              simp only [sAddJet56K_eq, sMulJetK56K_eq, evalPhDihDirect56K_eq,
                phMulAff0K_eq, phMulAff1K_eq, phMulAff2K_eq,
                siAddK_eq, siMul56K_eq, siSubK_eq, phOptAddLinK_eq]

private theorem evalPhLinearDirect56_eq (c0 c1 c2 c3 c4 c5 c6 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List OxI.QR) :
    evalPhLinearDirect56 c0 c1 c2 c3 c4 c5 c6 box tags sqrts =
      evalPhLinearDirect56Spec c0 c1 c2 c3 c4 c5 c6 box tags sqrts := by
  unfold evalPhLinearDirect56 evalPhLinearDirect56Spec
  simp only [bool_casesOn_ite, siAddK_eq, siMul56K_eq]

/-! ## 5. `PhDirectSpec` Constructors for All 4 Evaluator Families -/

/-- Family 1: Direct Euler-factored `taum + c0 + sum_i cy_i * y_i` spec (ZERO `LpDeltaCond`
needed!). -/
theorem eulerDirect_spec_ph (c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (c0Eff cy0S cy1S cy2S cy3S cy4S cy5S : SI)
    (hc0 : V2Sound.siMem c0Eff ((qrToQ c0 : ℝ) - sol0))
    (hcy0 : V2Sound.siMem cy0S (qrToQ (cy 0) : ℝ))
    (hcy1 : V2Sound.siMem cy1S (qrToQ (cy 1) : ℝ))
    (hcy2 : V2Sound.siMem cy2S (qrToQ (cy 2) : ℝ))
    (hcy3 : V2Sound.siMem cy3S (qrToQ (cy 3) : ℝ))
    (hcy4 : V2Sound.siMem cy4S (qrToQ (cy 4) : ℝ))
    (hcy5 : V2Sound.siMem cy5S (qrToQ (cy 5) : ℝ))
    (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    PhDirectSpec root
      (evalPhEulerDirect56 c0Eff cy0S cy1S cy2S cy3S cy4S cy5S)
      (eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) := by
  refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  set box := mkSBox56 cur
  unfold evalPhEulerDirect56 at hev
  match sqrts with
  | [s0, s1, s2, s3] =>
    cases hg : evalPhTetraGeom56K box tags s0 s1 s2 s3 with
    | none => simp only [hg] at hev; cases hev
    | some tup =>
      rcases tup with ⟨sol, dih0, dih1, dih2⟩
      simp only [hg, bool_casesOn_ite, siMul56K_eq, siSubK_eq, sAddJet56K_eq,
        phMulAff0K_eq, phMulAff1K_eq, phMulAff2K_eq, phOptAddLinK_eq, Option.some.injEq] at hev
      subst hev
      obtain ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hEqS, hEq0, hEq1, hEq2⟩ :=
        evalPhTetraGeom56K_sound hb (fun y hy => hpos y (hsub y hy))
          (fun y hy => hu1 y (hsub y hy)) (fun y hy => hu2 y (hsub y hy))
          (fun y hy => hu3 y (hsub y hy)) (fun y hy => hea y (hsub y hy)) hg
      have hw0 := ph_linAff0_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
        (by
          simpa [zero_add] using V2Sound.siMem_mul56
            (V2Sound.siMem_sub (hb.c_mem 0) ph_siMem_two) ph_siMem_rhoSlope)
      have hw1 := ph_linAff1_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
        (by
          simpa [zero_add] using V2Sound.siMem_mul56
            (V2Sound.siMem_sub (hb.c_mem 1) ph_siMem_two) ph_siMem_rhoSlope)
      have hw2 := ph_linAff2_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
        (by
          simpa [zero_add] using V2Sound.siMem_mul56
            (V2Sound.siMem_sub (hb.c_mem 2) ph_siMem_two) ph_siMem_rhoSlope)
      have hwd0 := ph_mulAff0_encl hb hw0 hD0
      have hwd1 := ph_mulAff1_encl hb hw1 hD1
      have hwd2 := ph_mulAff2_encl hb hw2 hD2
      have hmain := V2Sound.sActiveEncl_add hb hSol (V2Sound.sActiveEncl_add hb
        (V2Sound.sActiveEncl_add hb hwd0 hwd1) hwd2)
      have hacc := V2Sound.sActiveEncl_add hb hmain (V2Sound.sActiveEncl_const _ hc0)
      obtain ⟨f0, hA0, hE0⟩ := ph_optAddLin_encl hb hacc (ph_mkCoord0_encl hb) hcy0
      obtain ⟨f1, hA1, hE1⟩ := ph_optAddLin_encl hb hA0 (ph_mkCoord1_encl hb) hcy1
      obtain ⟨f2, hA2, hE2⟩ := ph_optAddLin_encl hb hA1 (ph_mkCoord2_encl hb) hcy2
      obtain ⟨f3, hA3, hE3⟩ := ph_optAddLin_encl hb hA2 (ph_mkCoord3_encl hb) hcy3
      obtain ⟨f4, hA4, hE4⟩ := ph_optAddLin_encl hb hA3 (ph_mkCoord4_encl hb) hcy4
      obtain ⟨f5, hA5, hE5⟩ := ph_optAddLin_encl hb hA4 (ph_mkCoord5_encl hb) hcy5
      refine ⟨f5, hA5, fun y hy => ?_⟩
      rw [hE5 y, hE4 y, hE3 y, hE2 y, hE1 y, hE0 y]
      have hsol_def : solY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
          dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
          dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) +
          dihY (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) - Real.pi := by
        unfold solY; ring
      have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
      have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
      have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
      simp only [hEqS y hy, hEq0 y hy, hEq1 y hy, hEq2 y hy, hsol_def, eulerTaumTarget,
        Fin.sum_univ_six, htau, hrho0, hrho1, hrho2]
      ring
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev

/-- Convenience `evPhEulerMid5` spec (works directly for all `5T1_Mid` cases). -/
theorem eulerMid5Direct_spec_ph (c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    PhDirectSpec root (evPhEulerMid5 c0 cy)
      (eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) := by
  unfold evPhEulerMid5
  simp only [siSubK_eq, siPackQR56K_eq]
  exact eulerDirect_spec_ph c0 cy _ _ _ _ _ _ _
    (V2Sound.siMem_sub (V2Sound.siMem_packQR56 c0) ph_siMem_sol0)
    (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    root hpos hu1 hu2 hu3 hea

/-- Convenience zero-`cy` Euler-taum positivity theorem for all 5 `1A` families (`evPh1A*`). -/
theorem euler1ADirect_pos_ph (c0 : OxI.QR) (c0Eff : SI)
    (hc0 : V2Sound.siMem c0Eff ((qrToQ c0 : ℝ) - sol0))
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkPhTreeDirect [evalPhEulerDirect56 c0Eff .zero .zero .zero .zero .zero .zero]
      symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) := by
  have hz : V2Sound.siMem .zero (qrToQ (mkQ 0 1) : ℝ) := by
    have : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    rw [this]; exact V2Sound.siMem_zero
  have hsp := eulerDirect_spec_ph c0 (fun _ => mkQ 0 1) c0Eff .zero .zero .zero .zero .zero .zero
    hc0 hz hz hz hz hz hz root hpos hu1 hu2 hu3 hea
  intro x hx hsym
  have hres := checkPhTreeDirect_single_sound hsp symPairs tree hchk x hx hsym
  have h0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simp only [eulerTaumTarget, h0, zero_mul, add_zero, mul_zero, Finset.sum_const_zero] at hres
  exact hres

/-- Family 2: Direct Lagrange-taum spec (`1B` `cDih = 11/80, r1 = -2/25`). -/
theorem lagrangeDirect_pos_ph (cDih r1 c0 : OxI.QR)
    (cHalfSub cTwoDih cR1 c0Eff : SI)
    (hHalf : V2Sound.siMem cHalfSub ((1 / 2 : ℝ) - (qrToQ cDih : ℝ)))
    (hTwo : V2Sound.siMem cTwoDih (2 * (qrToQ cDih : ℝ)))
    (hR1 : V2Sound.siMem cR1 (qrToQ r1 : ℝ))
    (hc0 : V2Sound.siMem c0Eff (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 :
      ℝ)))
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkPhTreeDirect [evalPhLagrangeDirect56 cHalfSub cTwoDih cR1 c0Eff] symPairs root tree
      = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ
        c0 : ℝ) := by
  have hsp : PhDirectSpec root (evalPhLagrangeDirect56 cHalfSub cTwoDih cR1 c0Eff)
      (fun y => lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
        (qrToQ c0 : ℝ)) := by
    refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
    have hb := V2Sound.mkSBox56_ok hv
    set box := mkSBox56 cur
    unfold evalPhLagrangeDirect56 at hev
    match sqrts with
    | [s0, s1, s2, s3] =>
      cases hg : evalPhTetraGeom56K box tags s0 s1 s2 s3 with
      | none => simp only [hg] at hev; cases hev
      | some tup =>
        rcases tup with ⟨sol, dih0, dih1, dih2⟩
        simp only [hg, bool_casesOn_ite, siAddK_eq, siMul56K_eq, siSubK_eq,
          sAddJet56K_eq, sSubJet56K_eq, sMulJetK56K_eq,
          phMulAff0K_eq, phMulAff1K_eq, phMulAff2K_eq, Option.some.injEq] at hev
        subst hev
        obtain ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hEqS, hEq0, hEq1, hEq2⟩ :=
          evalPhTetraGeom56K_sound hb (fun y hy => hpos y (hsub y hy))
            (fun y hy => hu1 y (hsub y hy)) (fun y hy => hu2 y (hsub y hy))
            (fun y hy => hu3 y (hsub y hy)) (fun y hy => hea y (hsub y hy)) hg
        have hw0 := ph_linAff0_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) (2 * (qrToQ
          cDih : ℝ))
          ph_siMem_halfRhoSlope
          (by rw [add_comm]; exact V2Sound.siMem_add
                (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0) ph_siMem_two)
                  ph_siMem_halfRhoSlope) hTwo)
        have hw1 := ph_linAff1_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) 0
          ph_siMem_halfRhoSlope
          (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1)
            ph_siMem_two) ph_siMem_halfRhoSlope)
        have hw2 := ph_linAff2_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) 0
          ph_siMem_halfRhoSlope
          (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2)
            ph_siMem_two) ph_siMem_halfRhoSlope)
        have hwd0 := ph_mulAff0_encl hb hw0 hD0
        have hwd1 := ph_mulAff1_encl hb hw1 hD1
        have hwd2 := ph_mulAff2_encl hb hw2 hD2
        have hmain := V2Sound.sActiveEncl_add hb (ph_mulK hb hSol hHalf)
          (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hwd0 hwd1) hwd2)
        have hlin := ph_mulK hb
          (V2Sound.sActiveEncl_sub hb
            (ph_mulK hb (ph_mkCoord0_encl hb) ph_siMem_two)
            (V2Sound.sActiveEncl_add hb (ph_mkCoord1_encl hb) (ph_mkCoord2_encl hb))) hR1
        refine ⟨_, V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hmain
          (V2Sound.sActiveEncl_const _ hc0)) hlin,
          fun y hy => ?_⟩
        have hsol_def : solY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
            dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
            dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) +
            dihY (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) - Real.pi := by
          unfold solY; ring
        have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
        have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
        have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
        have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
        simp only [hEqS y hy, hEq0 y hy, hEq1 y hy, hEq2 y hy, hsol_def, lagrangeFGen5,
          htau, hrho0, hrho1, hrho2]
        ring
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev
  exact checkPhTreeDirect_single_sound hsp symPairs tree hchk

/-- Pre-packed `siMem` helpers for unified `1B` Lagrange constants (`cDih = 33/200, r1 = -11/100`).
-/
theorem ph_siMem_halfSubLag : V2Sound.siMem cHalfSubPhLag ((1 / 2 : ℝ) - (qrToQ (mkQ 33 200) : ℝ))
  := by
  have heq : (1 / 2 : ℝ) - (qrToQ (mkQ 33 200) : ℝ) = (qrToQ (mkQ 67 200) : ℝ) := by
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rw [heq]; exact V2Sound.siMem_packQR56 (mkQ 67 200)

theorem ph_siMem_twoDihLag : V2Sound.siMem cTwoDihPhLag (2 * (qrToQ (mkQ 33 200) : ℝ)) := by
  have heq : 2 * (qrToQ (mkQ 33 200) : ℝ) = (qrToQ (mkQ 33 100) : ℝ) := by
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rw [heq]; exact V2Sound.siMem_packQR56 (mkQ 33 100)

theorem ph_siMem_c0EffLagPh (c0 : OxI.QR) :
    V2Sound.siMem (siAdd cLagBasePh (siPackQR56 c0))
      (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ (mkQ 33 200) : ℝ) + (qrToQ c0 : ℝ)) := by
  have hhalf : (V2Sound.qrToQ (mkQ 1 2) : ℝ) = 1 / 2 := by
    norm_num [mkQ, V2Sound.qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have h := V2Sound.siMem_add
    (V2Sound.siMem_sub
      (V2Sound.siMem_sub V2Sound.siMem_zero
        (V2Sound.siMem_mul56 ph_siMem_sol0 (V2Sound.siMem_packQR56 (mkQ 1 2))))
      (V2Sound.siMem_mul56 ph_siMem_pi (V2Sound.siMem_packQR56 (mkQ 33 200))))
    (V2Sound.siMem_packQR56 c0)
  rw [hhalf, zero_sub] at h
  exact h

private theorem ph_lin3Dd3_encl {cur : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 cur) cur)
    (d3_0 s3_0 s3_1 : ℝ) {d3_0S s3_0S s3_1S : SI}
    (hd3_0 : V2Sound.siMem d3_0S d3_0) (hs3_0 : V2Sound.siMem s3_0S s3_0) (hs3_1 : V2Sound.siMem
      s3_1S s3_1) :
    V2Sound.SActiveEncl (mkSBox56 cur) cur (lin3Dd3 d3_0 s3_0 s3_1)
      (phLin3DJet3 (mkSBox56 cur) d3_0S s3_0S s3_1S) := by
  unfold phLin3DJet3
  have hlin : V2Sound.SActiveEncl (mkSBox56 cur) cur (lin3Dd3 d3_0 s3_0 s3_1)
      (.lin (siAdd (siAdd d3_0S (siMul56 s3_0S (mkSBox56 cur).c.c0))
                   (siMul56 s3_1S (siAdd (mkSBox56 cur).c.c1 (mkSBox56 cur).c.c2)))
        ⟨if (mkSBox56 cur).a.a0 then s3_0S else .zero, if (mkSBox56 cur).a.a1 then s3_1S else .zero,
         if (mkSBox56 cur).a.a2 then s3_1S else .zero, .zero, .zero, .zero⟩) := by
    have hv3 := V2Sound.siMem_add
      (V2Sound.siMem_add hd3_0 (V2Sound.siMem_mul56 hs3_0 (hb.c_mem 0)))
      (V2Sound.siMem_mul56 hs3_1 (V2Sound.siMem_add (hb.c_mem 1) (hb.c_mem 2)))
    have h := ph_affine6_encl (b := cur) d3_0 s3_0 s3_1 s3_1 0 0 0
      (by rw [show d3_0 + s3_0 * V2Sound.boxMidV2 cur 0 + s3_1 * V2Sound.boxMidV2 cur 1 +
        s3_1 * V2Sound.boxMidV2 cur 2 + 0 * V2Sound.boxMidV2 cur 3 + 0 * V2Sound.boxMidV2 cur 4 +
        0 * V2Sound.boxMidV2 cur 5 = d3_0 + s3_0 * V2Sound.boxMidV2 cur 0 +
        s3_1 * (V2Sound.boxMidV2 cur 1 + V2Sound.boxMidV2 cur 2) by ring]; exact hv3)
      hs3_0 hs3_1 hs3_1 V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero
    have hfun : (fun x : Fin 6 → ℝ => d3_0 + s3_0 * x 0 + s3_1 * x 1 + s3_1 * x 2 + 0 * x 3 + 0 * x
      4 + 0 * x 5) =
        lin3Dd3 d3_0 s3_0 s3_1 := by funext x; unfold lin3Dd3; ring
    simp only [ite_self] at h
    rw [hfun] at h; exact h
  cases s3_0S <;> cases s3_1S <;> first
    | have hz0 : s3_0 = 0 := by simpa [V2Sound.siMem] using hs3_0
      have hz1 : s3_1 = 0 := by simpa [V2Sound.siMem] using hs3_1
      have hfun : lin3Dd3 d3_0 s3_0 s3_1 = fun _ => d3_0 := by
        funext x
        unfold lin3Dd3
        rw [hz0, hz1]
        ring
      rw [hfun]
      exact V2Sound.sActiveEncl_const d3_0 hd3_0
    | exact hlin

private theorem ph_lin3Dd4_encl {cur : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 cur) cur)
    (d4_0 s4 : ℝ) {d4_0S s4S : SI}
    (hd4_0 : V2Sound.siMem d4_0S d4_0) (hs4 : V2Sound.siMem s4S s4) :
    V2Sound.SActiveEncl (mkSBox56 cur) cur (lin3Dd4 d4_0 s4)
      (phLin3DJet4 (mkSBox56 cur) d4_0S s4S) := by
  unfold phLin3DJet4
  have hlin : V2Sound.SActiveEncl (mkSBox56 cur) cur (lin3Dd4 d4_0 s4)
      (.lin (siAdd d4_0S (siMul56 s4S (siAdd (mkSBox56 cur).c.c0 (mkSBox56 cur).c.c2)))
        ⟨if (mkSBox56 cur).a.a0 then s4S else .zero, .zero,
         if (mkSBox56 cur).a.a2 then s4S else .zero, .zero, .zero, .zero⟩) := by
    have hv4 := V2Sound.siMem_add hd4_0 (V2Sound.siMem_mul56 hs4 (V2Sound.siMem_add (hb.c_mem 0)
      (hb.c_mem 2)))
    have h := ph_affine6_encl (b := cur) d4_0 s4 0 s4 0 0 0
      (by rw [show d4_0 + s4 * V2Sound.boxMidV2 cur 0 + 0 * V2Sound.boxMidV2 cur 1 +
        s4 * V2Sound.boxMidV2 cur 2 + 0 * V2Sound.boxMidV2 cur 3 + 0 * V2Sound.boxMidV2 cur 4 +
        0 * V2Sound.boxMidV2 cur 5 = d4_0 + s4 * (V2Sound.boxMidV2 cur 0 + V2Sound.boxMidV2 cur 2)
          by ring]; exact hv4)
      hs4 V2Sound.siMem_zero hs4 V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero
    have hfun : (fun x : Fin 6 → ℝ => d4_0 + s4 * x 0 + 0 * x 1 + s4 * x 2 + 0 * x 3 + 0 * x 4 + 0 *
      x 5) =
        lin3Dd4 d4_0 s4 := by funext x; unfold lin3Dd4; ring
    simp only [ite_self] at h
    rw [hfun] at h; exact h
  cases s4S <;> first
    | (have hz : s4 = 0 := by simpa [V2Sound.siMem] using hs4
       have hfun : lin3Dd4 d4_0 s4 = fun _ => d4_0 := by funext x; unfold lin3Dd4; rw [hz]; ring
       rw [hfun]; exact V2Sound.sActiveEncl_const d4_0 hd4_0)
    | exact hlin

private theorem ph_lin3Dd5_encl {cur : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 cur) cur)
    (d5_0 s5 : ℝ) {d5_0S s5S : SI}
    (hd5_0 : V2Sound.siMem d5_0S d5_0) (hs5 : V2Sound.siMem s5S s5) :
    V2Sound.SActiveEncl (mkSBox56 cur) cur (lin3Dd5 d5_0 s5)
      (phLin3DJet5 (mkSBox56 cur) d5_0S s5S) := by
  unfold phLin3DJet5
  have hlin : V2Sound.SActiveEncl (mkSBox56 cur) cur (lin3Dd5 d5_0 s5)
      (.lin (siAdd d5_0S (siMul56 s5S (siAdd (mkSBox56 cur).c.c0 (mkSBox56 cur).c.c1)))
        ⟨if (mkSBox56 cur).a.a0 then s5S else .zero, if (mkSBox56 cur).a.a1 then s5S else .zero,
         .zero, .zero, .zero, .zero⟩) := by
    have hv5 := V2Sound.siMem_add hd5_0 (V2Sound.siMem_mul56 hs5 (V2Sound.siMem_add (hb.c_mem 0)
      (hb.c_mem 1)))
    have h := ph_affine6_encl (b := cur) d5_0 s5 s5 0 0 0 0
      (by rw [show d5_0 + s5 * V2Sound.boxMidV2 cur 0 + s5 * V2Sound.boxMidV2 cur 1 +
        0 * V2Sound.boxMidV2 cur 2 + 0 * V2Sound.boxMidV2 cur 3 + 0 * V2Sound.boxMidV2 cur 4 +
        0 * V2Sound.boxMidV2 cur 5 = d5_0 + s5 * (V2Sound.boxMidV2 cur 0 + V2Sound.boxMidV2 cur 1)
          by ring]; exact hv5)
      hs5 hs5 V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero
    have hfun : (fun x : Fin 6 → ℝ => d5_0 + s5 * x 0 + s5 * x 1 + 0 * x 2 + 0 * x 3 + 0 * x 4 + 0 *
      x 5) =
        lin3Dd5 d5_0 s5 := by funext x; unfold lin3Dd5; ring
    simp only [ite_self] at h
    rw [hfun] at h; exact h
  cases s5S <;> first
    | (have hz : s5 = 0 := by simpa [V2Sound.siMem] using hs5
       have hfun : lin3Dd5 d5_0 s5 = fun _ => d5_0 := by funext x; unfold lin3Dd5; rw [hz]; ring
       rw [hfun]; exact V2Sound.sActiveEncl_const d5_0 hd5_0)
    | exact hlin

private theorem ph_lin3DExact_sound_body
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : ℝ)
    (d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S c0Eff cy0S cy1S cy2S c3S : SI)
    (hd3_0 : V2Sound.siMem d3_0S d3_0) (hs3_0 : V2Sound.siMem s3_0S s3_0) (hs3_1 : V2Sound.siMem
      s3_1S s3_1)
    (hd4_0 : V2Sound.siMem d4_0S d4_0) (hs4 : V2Sound.siMem s4S s4)
    (hd5_0 : V2Sound.siMem d5_0S d5_0) (hs5 : V2Sound.siMem s5S s5)
    (hc0 : V2Sound.siMem c0Eff (c0 - (Real.pi + sol0)))
    (hcy0 : V2Sound.siMem cy0S cy0) (hcy1 : V2Sound.siMem cy1S cy1)
    (hcy2 : V2Sound.siMem cy2S cy2) (hc3 : V2Sound.siMem c3S c3)
    {root cur : CBox6} {tags : Nat} {sqrts : List OxI.QR} {R : SJet56}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (hb : V2Sound.SBoxOk (mkSBox56 cur) cur)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hev : evalPhLin3DExact56 d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S c0Eff cy0S cy1S cy2S c3S
      (mkSBox56 cur) tags sqrts = some R) :
    ∃ f, V2Sound.SActiveEncl (mkSBox56 cur) cur f R ∧
      ∀ y, (tBox cur).mem y → f y = lin3DDirectTaumTarget d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1
        cy2 c3 y := by
  rw [evalPhLin3DExact56_eq] at hev; unfold evalPhLin3DDirect56Spec at hev
  match sqrts with
  | [s0, s1, s2, s3] =>
    dsimp only at hev
    have hy0 := ph_mkCoord0_encl hb; have hy1 := ph_mkCoord1_encl hb; have hy2 := ph_mkCoord2_encl
      hb
    have hd3E := ph_lin3Dd3_encl hb d3_0 s3_0 s3_1 hd3_0 hs3_0 hs3_1
    have hd4E := ph_lin3Dd4_encl hb d4_0 s4 hd4_0 hs4
    have hd5E := ph_lin3Dd5_encl hb d5_0 s5 hd5_0 hs5
    have hx0 := V2Sound.sActiveEncl_sqr hb hy0; have hx1 := V2Sound.sActiveEncl_sqr hb hy1
    have hx2 := V2Sound.sActiveEncl_sqr hb hy2; have hx3 := V2Sound.sActiveEncl_sqr hb hd3E
    have hx4 := V2Sound.sActiveEncl_sqr hb hd4E; have hx5 := V2Sound.sActiveEncl_sqr hb hd5E
    obtain ⟨fDel, hDel, _, _, _, hDel_eq⟩ := evalPhDeltaDirect56_sound hb hx0 hx1 hx2 hx3 hx4 hx5
    split at hev
    · cases hev
    · rename_i sqrtD hsq
      have ⟨hDelPos, hSD⟩ := V2Sound.sActiveEncl_sqrt hb hDel hsq
      have hS := V2Sound.sActiveEncl_add hb
        (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hx0 hx1) hx2)
        (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hx3 hx4) hx5)
      have h2SD := ph_mulK hb hSD ph_siMem_two
      have hDen0 := ph_mulAff0_encl hb (ph_linCoord0_encl hb) h2SD
      have hDen1 := ph_mulAff1_encl hb (ph_linCoord1_encl hb) h2SD
      have hDen2 := ph_mulAff2_encl hb (ph_linCoord2_encl hb) h2SD
      split at hev
      · cases hev
      · rename_i dih0 hd0
        split at hev
        · cases hev
        · rename_i dih1 hd1
          split at hev
          · cases hev
          · rename_i dih2 hd2
            injection hev with hR; subst hR
            obtain ⟨fD0, hD0, hD0_eq⟩ := evalPhDihDirect56_sound hb (tags % 4) hS hDen0 hx0 hx1 hx2
              hx3 hx4 hx5 (fun _ => by ring) hd0
            obtain ⟨fD1, hD1, hD1_eq⟩ := evalPhDihDirect56_sound hb ((tags / 4) % 4) hS hDen1 hx1
              hx2 hx0 hx4 hx5 hx3 (fun _ => by ring) hd1
            obtain ⟨fD2, hD2, hD2_eq⟩ := evalPhDihDirect56_sound hb ((tags / 16) % 4) hS hDen2 hx2
              hx0 hx1 hx5 hx3 hx4 (fun _ => by ring) hd2
            have hr0 := ph_linAff0_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
              (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem
                0) ph_siMem_two) ph_siMem_rhoSlope))
            have hr1 := ph_linAff1_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
              (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem
                1) ph_siMem_two) ph_siMem_rhoSlope))
            have hr2 := ph_linAff2_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
              (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem
                2) ph_siMem_two) ph_siMem_rhoSlope))
            have hsumRD := V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb (ph_mulAff0_encl
              hb hr0 hD0) (ph_mulAff1_encl hb hr1 hD1)) (ph_mulAff2_encl hb hr2 hD2)
            have hacc := V2Sound.sActiveEncl_add hb hsumRD (V2Sound.sActiveEncl_const _ hc0)
            obtain ⟨g0, hG0, hE0⟩ := ph_optAddLin_encl hb hacc hy0 hcy0
            obtain ⟨g1, hG1, hE1⟩ := ph_optAddLin_encl hb hG0 hy1 hcy1
            obtain ⟨g2, hG2, hE2⟩ := ph_optAddLin_encl hb hG1 hy2 hcy2
            obtain ⟨g3, hG3, hE3⟩ := ph_optAddLin_encl hb hG2 hd3E hc3
            refine ⟨g3, hG3, ?_⟩
            clear hy0 hy1 hy2 hd3E hd4E hd5E hx0 hx1 hx2 hx3 hx4 hx5 hDel hSD hS h2SD
              hDen0 hDen1 hDen2 hd0 hd1 hd2 hD0 hD1 hD2 hr0 hr1 hr2 hsumRD hacc hG0 hG1 hG2 hG3 hsq
            intro y hy; rw [hE3 y, hE2 y, hE1 y, hE0 y]
            set d3y := lin3Dd3 d3_0 s3_0 s3_1 y; set d4y := lin3Dd4 d4_0 s4 y; set d5y := lin3Dd5
              d5_0 s5 y
            have hy0p : 0 < y 0 := hpos y (hsub y hy) 0
            have hy1p : 0 < y 1 := hpos y (hsub y hy) 1
            have hy2p : 0 < y 2 := hpos y (hsub y hy) 2
            have hDy : 0 < deltaY (y 0) (y 1) (y 2) d3y d4y d5y := by
              have h := hDelPos y hy
              rw [hDel_eq y] at h
              exact h
            have hD0_id : fD0 y = dihY (y 0) (y 1) (y 2) d3y d4y d5y := by
              rw [hD0_eq y hy, hDel_eq y, Kepler.Text.OxAtanBridge.dihY_eq_atn hy0p hDy]
              have hsq' : y 0 * (Real.sqrt (deltaY (y 0) (y 1) (y 2) d3y d4y d5y) * 2) = Real.sqrt
                (4 * (y 0 * y 0) * deltaY (y 0) (y 1) (y 2) d3y d4y d5y) := by
                  rw [ph_sqrt_4_mul_sq hy0p]
                  ring
              simp only [deltaY, d3y, d4y, d5y] at hsq' ⊢; rw [hsq']
            have hD1_id : fD1 y = dihY (y 1) (y 2) (y 0) d4y d5y d3y := by
              rw [hD1_eq y hy, hDel_eq y]
              have hsym : deltaX (y 1 * y 1) (y 2 * y 2) (y 0 * y 0) (d4y * d4y) (d5y * d5y) (d3y *
                d3y) = deltaY (y 0) (y 1) (y 2) d3y d4y d5y := by unfold deltaY deltaX; ring
              have hsq' : y 1 * (Real.sqrt (deltaY (y 0) (y 1) (y 2) d3y d4y d5y) * 2) = Real.sqrt
                (4 * (y 1 * y 1) * deltaY (y 0) (y 1) (y 2) d3y d4y d5y) := by
                  rw [ph_sqrt_4_mul_sq hy1p]
                  ring
              rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy1p (by rw [hsym]; exact hDy), hsym]
              simp only [deltaY, d3y, d4y, d5y] at hsq' ⊢; rw [hsq']
            have hD2_id : fD2 y = dihY (y 2) (y 0) (y 1) d5y d3y d4y := by
              rw [hD2_eq y hy, hDel_eq y]
              have hsym : deltaX (y 2 * y 2) (y 0 * y 0) (y 1 * y 1) (d5y * d5y) (d3y * d3y) (d4y *
                d4y) = deltaY (y 0) (y 1) (y 2) d3y d4y d5y := by unfold deltaY deltaX; ring
              have hsq' : y 2 * (Real.sqrt (deltaY (y 0) (y 1) (y 2) d3y d4y d5y) * 2) = Real.sqrt
                (4 * (y 2 * y 2) * deltaY (y 0) (y 1) (y 2) d3y d4y d5y) := by
                  rw [ph_sqrt_4_mul_sq hy2p]
                  ring
              rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy2p (by rw [hsym]; exact hDy), hsym]
              simp only [deltaY, d3y, d4y, d5y] at hsq' ⊢; rw [hsq']
            have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) d3y d4y d5y
            have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by
              rw [rho_eq]
              ring
            have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by
              rw [rho_eq]
              ring
            have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by
              rw [rho_eq]
              ring
            unfold lin3DDirectTaumTarget; dsimp only; split_ifs with hcond
            · rw [hD0_id, hD1_id, hD2_id, htau, hrho0, hrho1, hrho2]; ring
            · exact absurd hDy hcond
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev

private theorem ph_contDiffAt_coord (k : Fin 6) (x : Fin 6 → ℝ) :
    ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff.contDiffAt

private theorem ph_contDiffAt_tDeltaY (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 AnalyticTetra56Sound.tDeltaY
  x := by
  unfold AnalyticTetra56Sound.tDeltaY AnalyticTetra56Sound.tDeltaX
  have h := fun k : Fin 6 => ph_contDiffAt_coord k x
  fun_prop

private theorem ph_contDiffAt_tD4_0Y (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 AnalyticTetra56Sound.tD4At0Y x
  := by
  unfold AnalyticTetra56Sound.tD4At0Y AnalyticTetra56Sound.tDeltaX4
  have h := fun k : Fin 6 => ph_contDiffAt_coord k x
  fun_prop

private theorem ph_contDiffAt_tD4_1Y (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 AnalyticTetra56Sound.tD4At1Y x
  := by
  unfold AnalyticTetra56Sound.tD4At1Y AnalyticTetra56Sound.tDeltaX4
  have h := fun k : Fin 6 => ph_contDiffAt_coord k x
  fun_prop

private theorem ph_contDiffAt_tD4_2Y (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 AnalyticTetra56Sound.tD4At2Y x
  := by
  unfold AnalyticTetra56Sound.tD4At2Y AnalyticTetra56Sound.tDeltaX4
  have h := fun k : Fin 6 => ph_contDiffAt_coord k x
  fun_prop

private theorem ph_lin3DDirect_sound_body
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : ℝ)
    (d3_0Q s3_0Q s3_1Q d4_0Q s4Q d5_0Q s5Q : OxI.QR)
    (hd3q : d3_0 = qrToQ d3_0Q) (hs30q : s3_0 = qrToQ s3_0Q) (hs31q : s3_1 = qrToQ s3_1Q)
    (hd4q : d4_0 = qrToQ d4_0Q) (hs4q : s4 = qrToQ s4Q) (hd5q : d5_0 = qrToQ d5_0Q) (hs5q : s5 =
      qrToQ s5Q)
    (d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S c0Eff cy0S cy1S cy2S c3S : SI)
    (hd3_0 : V2Sound.siMem d3_0S d3_0) (hs3_0 : V2Sound.siMem s3_0S s3_0) (hs3_1 : V2Sound.siMem
      s3_1S s3_1)
    (hd4_0 : V2Sound.siMem d4_0S d4_0) (hs4 : V2Sound.siMem s4S s4)
    (hd5_0 : V2Sound.siMem d5_0S d5_0) (hs5 : V2Sound.siMem s5S s5)
    (hc0 : V2Sound.siMem c0Eff (c0 - (Real.pi + sol0)))
    (hcy0 : V2Sound.siMem cy0S cy0) (hcy1 : V2Sound.siMem cy1S cy1)
    (hcy2 : V2Sound.siMem cy2S cy2) (hc3 : V2Sound.siMem c3S c3)
    (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩) :
    PhDirectSpec root
      (evalPhLin3DDirect56 d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S c0Eff cy0S cy1S cy2S c3S)
      (lin3DDirectTaumTarget d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3) := by
  subst hd3q hs30q hs31q hd4q hs4q hd5q hs5q
  refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  set box := mkSBox56 cur
  unfold evalPhLin3DDirect56 at hev
  cases hpb : (phIsZeroK s3_0S && phIsZeroK s4S && phIsZeroK s5S)
  · simp only [hpb] at hev
    exact ph_lin3DExact_sound_body _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _
      hd3_0 hs3_0 hs3_1 hd4_0 hs4 hd5_0 hs5 hc0 hcy0 hcy1 hcy2 hc3 hpos hb hsub hev
  · simp only [hpb] at hev
    match sqrts with
  | [s0, s1, s2, s3] =>
    dsimp only at hev
    have hopt_eq : ∀ {α β : Type} (o : Option α) (n : β) (s : α → β),
        Option.casesOn o n s = match o with | none => n | some a => s a := fun o _ _ => by cases o
          <;> rfl
    simp only [hopt_eq, sSqrtJet56K_eq, sMulJetK56K_eq,
      AnalyticTetra56Sound.tetraMulAff0K_eq, AnalyticTetra56Sound.tetraMulAff1K_eq,
      AnalyticTetra56Sound.tetraMulAff2K_eq, bool_casesOn_ite,
      siAddK_eq, siMul56K_eq, siSubK_eq, sAddJet56K_eq, phOptAddLinK_eq] at hev
    obtain ⟨hb6, hmid6, hmem6⟩ := Lin3DSound.phLin3DBox6K_ok hb d3_0Q s3_0Q s3_1Q d4_0Q s4Q d5_0Q
      s5Q
      hd3_0 hs3_0 hs3_1 hd4_0 hs4 hd5_0 hs5
    set box6 := phLin3DBox6K box d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S
    set b6 := Lin3DSound.phLin3DBox6C cur d3_0Q s3_0Q s3_1Q d4_0Q s4Q d5_0Q s5Q
    set pre := mkTetraPre56 box6
    set F := Lin3DSound.phLin3DMap (qrToQ d3_0Q : ℝ) (qrToQ s3_0Q : ℝ) (qrToQ s3_1Q : ℝ)
      (qrToQ d4_0Q : ℝ) (qrToQ s4Q : ℝ) (qrToQ d5_0Q : ℝ) (qrToQ s5Q : ℝ)
    have hDel := Lin3DSound.phLin3DPullbackK_encl hb d3_0Q s3_0Q s3_1Q d4_0Q s4Q d5_0Q s5Q hs3_0
      hs3_1 hs4 hs5
      ph_contDiffAt_tDeltaY hb6 hmid6 hmem6 (AnalyticTetra56Sound.mkTetraPre56_delta_encl hb6)
    have hD40 := Lin3DSound.phLin3DPullbackK_encl hb d3_0Q s3_0Q s3_1Q d4_0Q s4Q d5_0Q s5Q hs3_0
      hs3_1 hs4 hs5
      ph_contDiffAt_tD4_0Y hb6 hmid6 hmem6 (AnalyticTetra56Sound.mkD4Jet0_encl hb6)
    have hD41 := Lin3DSound.phLin3DPullbackK_encl hb d3_0Q s3_0Q s3_1Q d4_0Q s4Q d5_0Q s5Q hs3_0
      hs3_1 hs4 hs5
      ph_contDiffAt_tD4_1Y hb6 hmid6 hmem6 (AnalyticTetra56Sound.mkD4Jet1_encl hb6)
    have hD42 := Lin3DSound.phLin3DPullbackK_encl hb d3_0Q s3_0Q s3_1Q d4_0Q s4Q d5_0Q s5Q hs3_0
      hs3_1 hs4 hs5
      ph_contDiffAt_tD4_2Y hb6 hmid6 hmem6 (AnalyticTetra56Sound.mkD4Jet2_encl hb6)
    split at hev
    · cases hev
    · rename_i sqrtD hsq
      have ⟨hDelPos, hSD⟩ := V2Sound.sActiveEncl_sqrt hb hDel hsq
      have h2SD := ph_mulK hb hSD ph_siMem_two
      have hDen0 := V2Sound.sActiveEncl_mulS hb (ph_linCoord0_encl hb) h2SD
      have hDen1 := V2Sound.sActiveEncl_mulS hb (ph_linCoord1_encl hb) h2SD
      have hDen2 := V2Sound.sActiveEncl_mulS hb (ph_linCoord2_encl hb) h2SD
      split at hev
      · cases hev
      · rename_i dih0 hd0
        split at hev
        · cases hev
        · rename_i dih1 hd1
          split at hev
          · cases hev
          · rename_i dih2 hd2
            injection hev with hR; subst hR
            obtain ⟨fD0, hD0, hD0_eq⟩ := AnalyticTetra56Sound.evalDihAnalytic56_sound hb
              ph_siMem_pi2 ph_siMem_pi4 ph_siMem_threePi4 (tags % 4) hD40 hDen0 hd0
            obtain ⟨fD1, hD1, hD1_eq⟩ := AnalyticTetra56Sound.evalDihAnalytic56_sound hb
              ph_siMem_pi2 ph_siMem_pi4 ph_siMem_threePi4 ((tags / 4) % 4) hD41 hDen1 hd1
            obtain ⟨fD2, hD2, hD2_eq⟩ := AnalyticTetra56Sound.evalDihAnalytic56_sound hb
              ph_siMem_pi2 ph_siMem_pi4 ph_siMem_threePi4 ((tags / 16) % 4) hD42 hDen2 hd2
            have hr0 := ph_linAff0_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
              (V2Sound.siMem_add V2Sound.siMem_one
                (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0) ph_siMem_two)
                  ph_siMem_rhoSlope))
            have hr1 := ph_linAff1_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
              (V2Sound.siMem_add V2Sound.siMem_one
                (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1) ph_siMem_two)
                  ph_siMem_rhoSlope))
            have hr2 := ph_linAff2_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
              (V2Sound.siMem_add V2Sound.siMem_one
                (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2) ph_siMem_two)
                  ph_siMem_rhoSlope))
            have hrd0 := V2Sound.sActiveEncl_mulS hb hr0 hD0
            have hrd1 := V2Sound.sActiveEncl_mulS hb hr1 hD1
            have hrd2 := V2Sound.sActiveEncl_mulS hb hr2 hD2
            have hsumRD := V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hrd0 hrd1) hrd2
            have hacc := V2Sound.sActiveEncl_add hb hsumRD (V2Sound.sActiveEncl_const _ hc0)
            have hy0 := ph_mkCoord0_encl hb; have hy1 := ph_mkCoord1_encl hb; have hy2 :=
              ph_mkCoord2_encl hb
            have hd3E : V2Sound.SActiveEncl box cur (lin3Dd3 (qrToQ d3_0Q : ℝ) (qrToQ s3_0Q : ℝ)
              (qrToQ s3_1Q : ℝ))
                (phLin3DJet3K box d3_0S s3_0S s3_1S) := by
              rw [phLin3DJet3K_eq]; exact ph_lin3Dd3_encl hb _ _ _ hd3_0 hs3_0 hs3_1
            obtain ⟨g0, hG0, hE0⟩ := ph_optAddLin_encl hb hacc hy0 hcy0
            obtain ⟨g1, hG1, hE1⟩ := ph_optAddLin_encl hb hG0 hy1 hcy1
            obtain ⟨g2, hG2, hE2⟩ := ph_optAddLin_encl hb hG1 hy2 hcy2
            obtain ⟨g3, hG3, hE3⟩ := ph_optAddLin_encl hb hG2 hd3E hc3
            refine ⟨g3, hG3, ?_⟩
            clear hDel hD40 hD41 hD42 hSD h2SD hDen0 hDen1 hDen2 hd0 hd1 hd2 hD0 hD1 hD2
              hr0 hr1 hr2 hrd0 hrd1 hrd2 hsumRD hacc hy0 hy1 hy2 hd3E hG0 hG1 hG2 hG3 hsq
            intro y hy
            rw [hE3 y, hE2 y, hE1 y, hE0 y]
            set d3y := lin3Dd3 (qrToQ d3_0Q : ℝ) (qrToQ s3_0Q : ℝ) (qrToQ s3_1Q : ℝ) y
            set d4y := lin3Dd4 (qrToQ d4_0Q : ℝ) (qrToQ s4Q : ℝ) y
            set d5y := lin3Dd5 (qrToQ d5_0Q : ℝ) (qrToQ s5Q : ℝ) y
            have hy0p : 0 < y 0 := hpos y (hsub y hy) 0
            have hy1p : 0 < y 1 := hpos y (hsub y hy) 1
            have hy2p : 0 < y 2 := hpos y (hsub y hy) 2
            have hqr_eq : ∀ q : OxI.QR, V2Sound.qrToQ q = qrToQ q := fun q => rfl
            have hdeq : AnalyticTetra56Sound.tDeltaY (F y) = deltaY (y 0) (y 1) (y 2) d3y d4y d5y :=
              by
              simp only [F, Lin3DSound.phLin3DMap, AnalyticTetra56Sound.tDeltaY,
                AnalyticTetra56Sound.tDeltaX, deltaY, deltaX, d3y, d4y, d5y, lin3Dd3, lin3Dd4,
                  lin3Dd5]
              norm_num
            have hdeq' := hdeq; dsimp only [F] at hdeq'
            have hDy : 0 < deltaY (y 0) (y 1) (y 2) d3y d4y d5y := by
              have h := hDelPos y hy
              simpa only [Function.comp_apply, hqr_eq, hdeq'] using h
            have hD0_id : fD0 y = dihY (y 0) (y 1) (y 2) d3y d4y d5y := by
              rw [hD0_eq y hy, Kepler.Text.OxAtanBridge.dihY_eq_atn hy0p hDy]
              have hd4eq : AnalyticTetra56Sound.tD4At0Y (F y) = deltaX4 (y 0 * y 0) (y 1 * y 1) (y 2
                * y 2) (d3y * d3y) (d4y * d4y) (d5y * d5y) := by
                simp only [F, Lin3DSound.phLin3DMap, AnalyticTetra56Sound.tD4At0Y,
                  AnalyticTetra56Sound.tDeltaX4, deltaX4, d3y, d4y, d5y, lin3Dd3, lin3Dd4, lin3Dd5]
                norm_num
              dsimp only [F] at hd4eq
              have hsq' : y 0 * (Real.sqrt (deltaY (y 0) (y 1) (y 2) d3y d4y d5y) * 2) =
                  Real.sqrt (4 * (y 0 * y 0) * deltaY (y 0) (y 1) (y 2) d3y d4y d5y) := by
                rw [ph_sqrt_4_mul_sq hy0p]; ring
              dsimp only [Function.comp_apply]; simp only [hqr_eq]; rw [hdeq', hd4eq, hsq']; rfl
            have hD1_id : fD1 y = dihY (y 1) (y 2) (y 0) d4y d5y d3y := by
              have hsym : deltaX (y 1 * y 1) (y 2 * y 2) (y 0 * y 0) (d4y * d4y) (d5y * d5y) (d3y *
                d3y) =
                  deltaY (y 0) (y 1) (y 2) d3y d4y d5y := by unfold deltaY deltaX; ring
              rw [hD1_eq y hy, Kepler.Text.OxAtanBridge.dihY_eq_atn hy1p (by rw [hsym]; exact hDy),
                hsym]
              have hd4eq : AnalyticTetra56Sound.tD4At1Y (F y) = deltaX4 (y 1 * y 1) (y 2 * y 2) (y 0
                * y 0) (d4y * d4y) (d5y * d5y) (d3y * d3y) := by
                simp only [F, Lin3DSound.phLin3DMap, AnalyticTetra56Sound.tD4At1Y,
                  AnalyticTetra56Sound.tDeltaX4, deltaX4, d3y, d4y, d5y, lin3Dd3, lin3Dd4, lin3Dd5]
                norm_num
              dsimp only [F] at hd4eq
              have hsq' : y 1 * (Real.sqrt (deltaY (y 0) (y 1) (y 2) d3y d4y d5y) * 2) =
                  Real.sqrt (4 * (y 1 * y 1) * deltaY (y 0) (y 1) (y 2) d3y d4y d5y) := by
                rw [ph_sqrt_4_mul_sq hy1p]; ring
              dsimp only [Function.comp_apply]; simp only [hqr_eq]; rw [hdeq', hd4eq, hsq']
            have hD2_id : fD2 y = dihY (y 2) (y 0) (y 1) d5y d3y d4y := by
              have hsym : deltaX (y 2 * y 2) (y 0 * y 0) (y 1 * y 1) (d5y * d5y) (d3y * d3y) (d4y *
                d4y) =
                  deltaY (y 0) (y 1) (y 2) d3y d4y d5y := by unfold deltaY deltaX; ring
              rw [hD2_eq y hy, Kepler.Text.OxAtanBridge.dihY_eq_atn hy2p (by rw [hsym]; exact hDy),
                hsym]
              have hd4eq : AnalyticTetra56Sound.tD4At2Y (F y) = deltaX4 (y 2 * y 2) (y 0 * y 0) (y 1
                * y 1) (d5y * d5y) (d3y * d3y) (d4y * d4y) := by
                simp only [F, Lin3DSound.phLin3DMap, AnalyticTetra56Sound.tD4At2Y,
                  AnalyticTetra56Sound.tDeltaX4, deltaX4, d3y, d4y, d5y, lin3Dd3, lin3Dd4, lin3Dd5]
                norm_num
              dsimp only [F] at hd4eq
              have hsq' : y 2 * (Real.sqrt (deltaY (y 0) (y 1) (y 2) d3y d4y d5y) * 2) =
                  Real.sqrt (4 * (y 2 * y 2) * deltaY (y 0) (y 1) (y 2) d3y d4y d5y) := by
                rw [ph_sqrt_4_mul_sq hy2p]; ring
              dsimp only [Function.comp_apply]; simp only [hqr_eq]; rw [hdeq', hd4eq, hsq']
            have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) d3y d4y d5y
            have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by
              rw [rho_eq]
              ring
            have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by
              rw [rho_eq]
              ring
            have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by
              rw [rho_eq]
              ring
            unfold lin3DDirectTaumTarget; dsimp only
            split_ifs with hcond
            · rw [hD0_id, hD1_id, hD2_id, htau, hrho0, hrho1, hrho2]; ring
            · exact absurd hDy hcond
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev

/-- Convenience `evPhEarLin3` spec (ONLY needs `0 < x 0, x 1, x 2`!). -/
theorem earLin3Direct_spec_ph
    (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : OxI.QR) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩) :
    PhDirectSpec root (evPhEarLin3 d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3)
      (lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        2 0 2 0 (qrToQ c0 : ℝ) (qrToQ cy0 : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ)) := by
  unfold evPhEarLin3
  simp only [siSubK_eq, siPackQR56K_eq]
  have h2q : (2 : ℝ) = (qrToQ (mkQ 2 1) : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have h0q : (0 : ℝ) = (qrToQ (mkQ 0 1) : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  exact ph_lin3DDirect_sound_body _ _ _ 2 0 2 0 _ _ _ _ _
    d3_0 s3_0 s3_1 (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1)
    rfl rfl rfl h2q h0q h2q h0q
    _ _ _ _ _ _ _ _ _ _ _ _
    (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    ph_siMem_two V2Sound.siMem_zero ph_siMem_two V2Sound.siMem_zero
    (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_piPlusSol0)
    (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    (V2Sound.siMem_packQR56 _) root hpos

/-- Convenience `evPh6T1Mid` positivity theorem for all 35 `6T1_Mid` buckets! -/
theorem mid6T1_pos_direct56 (b0 b1 b2 : Nat) (cGoal : OxI.QR)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (hchk : checkPhTreeDirect [evPh6T1Mid b0 b1 b2 cGoal] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lin3DDirectTaumTarget
        (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ)
        (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ)
        (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ)
        (qrToQ cGoal : ℝ) 0 0 0 0 x := by
  have h0q : (0 : ℝ) = (qrToQ (mkQ 0 1) : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hsp : PhDirectSpec root (evPh6T1Mid b0 b1 b2 cGoal)
      (lin3DDirectTaumTarget
        (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ)
        (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ)
        (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ)
        (qrToQ cGoal : ℝ) 0 0 0 0) :=
    ph_lin3DDirect_sound_body _ 0 _ _ _ _ _ _ 0 0 0 0
      (bk6Spec b0).2.1 (mkQ 0 1) (bk6Spec b0).2.2
      (bk6Spec b1).2.1 (bk6Spec b1).2.2
      (bk6Spec b2).2.1 (bk6Spec b2).2.2
      rfl h0q rfl rfl rfl rfl rfl
      (bk6SpecSI b0).1 .zero (bk6SpecSI b0).2
      (bk6SpecSI b1).1 (bk6SpecSI b1).2
      (bk6SpecSI b2).1 (bk6SpecSI b2).2
      (siSubK (siPackQR56K cGoal) phSiPiPlusSol0) .zero .zero .zero .zero
      (by simp only [bk6SpecSI, siPackQR56K_eq]; exact V2Sound.siMem_packQR56 _)
      V2Sound.siMem_zero
      (by simp only [bk6SpecSI, siPackQR56K_eq]; exact V2Sound.siMem_packQR56 _)
      (by simp only [bk6SpecSI, siPackQR56K_eq]; exact V2Sound.siMem_packQR56 _)
      (by simp only [bk6SpecSI, siPackQR56K_eq]; exact V2Sound.siMem_packQR56 _)
      (by simp only [bk6SpecSI, siPackQR56K_eq]; exact V2Sound.siMem_packQR56 _)
      (by simp only [bk6SpecSI, siPackQR56K_eq]; exact V2Sound.siMem_packQR56 _)
      (by
        simp only [siSubK_eq, siPackQR56K_eq]
        exact V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_piPlusSol0)
      V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero
      root hpos
  exact checkPhTreeDirect_single_sound hsp symPairs tree hchk

/-- Family 4: Direct O(1) linear-guard `evPhLinear` spec. -/
theorem linearDirect_spec_ph (root : CBox6) (c0 c1 c2 c3 c4 c5 c6 : OxI.QR) :
    PhDirectSpec root (evPhLinear c0 c1 c2 c3 c4 c5 c6)
      (linearTarget56 (qrToQ c0 : ℝ) (qrToQ c1 : ℝ) (qrToQ c2 : ℝ)
        (qrToQ c3 : ℝ) (qrToQ c4 : ℝ) (qrToQ c5 : ℝ) (qrToQ c6 : ℝ)) := by
  refine ⟨fun cur _ _ R hv _ hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  unfold evPhLinear at hev
  rw [evalPhLinearDirect56_eq] at hev
  simp only [siPackQR56K_eq] at hev
  unfold evalPhLinearDirect56Spec at hev
  injection hev with hR; subst hR
  have hc0 := V2Sound.siMem_packQR56 c0; have hc1 := V2Sound.siMem_packQR56 c1
  have hc2 := V2Sound.siMem_packQR56 c2; have hc3 := V2Sound.siMem_packQR56 c3
  have hc4 := V2Sound.siMem_packQR56 c4; have hc5 := V2Sound.siMem_packQR56 c5
  have hc6 := V2Sound.siMem_packQR56 c6
  have hvS := V2Sound.siMem_add
    (V2Sound.siMem_add (V2Sound.siMem_add hc0 (V2Sound.siMem_mul56 hc1 (hb.c_mem 0)))
      (V2Sound.siMem_add (V2Sound.siMem_mul56 hc2 (hb.c_mem 1)) (V2Sound.siMem_mul56 hc3 (hb.c_mem
        2))))
    (V2Sound.siMem_add (V2Sound.siMem_add (V2Sound.siMem_mul56 hc4 (hb.c_mem 3))
      (V2Sound.siMem_mul56 hc5 (hb.c_mem 4)))
      (V2Sound.siMem_mul56 hc6 (hb.c_mem 5)))
  have h := ph_affine6_encl (b := cur)
    (qrToQ c0 : ℝ) (qrToQ c1 : ℝ) (qrToQ c2 : ℝ) (qrToQ c3 : ℝ) (qrToQ c4 : ℝ) (qrToQ c5 : ℝ) (qrToQ
      c6 : ℝ)
    (by
      have heq : (qrToQ c0 : ℝ) + (qrToQ c1 : ℝ) * V2Sound.boxMidV2 cur 0 + (qrToQ c2 : ℝ) *
        V2Sound.boxMidV2 cur 1 +
          (qrToQ c3 : ℝ) * V2Sound.boxMidV2 cur 2 + (qrToQ c4 : ℝ) * V2Sound.boxMidV2 cur 3 +
          (qrToQ c5 : ℝ) * V2Sound.boxMidV2 cur 4 + (qrToQ c6 : ℝ) * V2Sound.boxMidV2 cur 5 =
          ((qrToQ c0 : ℝ) + (qrToQ c1 : ℝ) * V2Sound.boxMidV2 cur 0 +
            ((qrToQ c2 : ℝ) * V2Sound.boxMidV2 cur 1 + (qrToQ c3 : ℝ) * V2Sound.boxMidV2 cur 2)) +
          (((qrToQ c4 : ℝ) * V2Sound.boxMidV2 cur 3 + (qrToQ c5 : ℝ) * V2Sound.boxMidV2 cur 4) +
            (qrToQ c6 : ℝ) * V2Sound.boxMidV2 cur 5) := by ring
      rw [heq]; exact hvS) hc1 hc2 hc3 hc4 hc5 hc6
  exact ⟨_, h, fun x _ => by unfold linearTarget56; ring⟩

/-! ## 6. Pure-Polynomial & Rational Direct `SJet56` Soundness (Retiring `Flat56`) -/

private theorem phXrrJetK_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa fb fc : (Fin 6 → ℝ) → ℝ} {ya yb yc r : SJet56}
    (ha : V2Sound.SActiveEncl (mkSBox56 b) b fa ya)
    (hbb : V2Sound.SActiveEncl (mkSBox56 b) b fb yb)
    (hc : V2Sound.SActiveEncl (mkSBox56 b) b fc yc)
    (hev : phXrrJetK (mkSBox56 b) ya yb yc = some r) :
    ∃ f, V2Sound.SActiveEncl (mkSBox56 b) b f r ∧ ∀ x, V2Sound.boxMemV2 b x → f x = xrr (fa x) (fb
      x) (fc x) := by
  unfold phXrrJetK at hev
  simp only [sInvJet56K_eq, sMulJetS56K_eq, sMulJetK56K_eq, sSubJet56K_eq, sSqrJet56K_eq] at hev
  split at hev
  · cases hev
  · rename_i invAB hinv
    injection hev with hr; subst hr
    obtain ⟨hne, hinvE⟩ := V2Sound.sActiveEncl_inv hb (V2Sound.sActiveEncl_mulS hb ha hbb) hinv
    have hnum := ph_mulK hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_sqr hb hc)
      (V2Sound.sActiveEncl_sqr hb (V2Sound.sActiveEncl_sub hb ha hbb))) ph_siMem_four
    refine ⟨_, V2Sound.sActiveEncl_mulS hb hnum hinvE, fun x hx => ?_⟩
    have hne' := ne_of_gt (hne rfl x hx)
    have ha0 : fa x ≠ 0 := left_ne_zero_of_mul hne'
    have hb0 : fb x ≠ 0 := right_ne_zero_of_mul hne'
    unfold xrr; field_simp; ring

private theorem phNum1JetK_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {f1 f2 f3 fu fv fw : (Fin 6 → ℝ) → ℝ} {e1 e2 e3 u v w : SJet56}
    (h1 : V2Sound.SActiveEncl (mkSBox56 b) b f1 e1) (h2 : V2Sound.SActiveEncl (mkSBox56 b) b f2 e2)
    (h3 : V2Sound.SActiveEncl (mkSBox56 b) b f3 e3) (hu : V2Sound.SActiveEncl (mkSBox56 b) b fu u)
    (hv : V2Sound.SActiveEncl (mkSBox56 b) b fv v) (hw : V2Sound.SActiveEncl (mkSBox56 b) b fw w) :
    ∃ f, V2Sound.SActiveEncl (mkSBox56 b) b f (phNum1JetK (mkSBox56 b) e1 e2 e3 u v w) ∧
      ∀ x, f x = num1 (f1 x) (f2 x) (f3 x) (fu x) (fv x) (fw x) := by
  unfold phNum1JetK
  simp only [sMulJetS56K_eq, sSubJet56K_eq, sMulJetK56K_eq]
  have ht1 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const 16
    ph_siMem_sixteen) hu) h1
  have ht2 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const 8
    ph_siMem_eight) hv) h2
  have ht3 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const 8
    ph_siMem_eight) hw) h3
  have hut := V2Sound.sActiveEncl_mulS hb hu (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_sub hb
    ht1 ht2) ht3)
  have hvw := ph_mulK hb (V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb hv hw)
    (V2Sound.sActiveEncl_sub hb h2 h3)) ph_siMem_eight
  exact ⟨_, ph_mulK hb (V2Sound.sActiveEncl_sub hb hut hvw) ph_siMem_four, fun x => by
    unfold num1
    ring⟩

/-- Family 5: Direct clean-slot derivative `num1` positivity (replaces `cleanDeriv_pos_flat56_5`).
-/
theorem cleanDerivDirect_pos_ph (slot : Fin 3) (root : CBox6)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTreeDirect [evPhCleanDeriv slot] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivTarget slot false 0 x := by
  have hsp : PhDirectSpec root (evPhCleanDeriv slot) (cleanDerivTarget slot false 0) := by
    refine ⟨fun cur _ _ R hv _ hev => ?_⟩
    have hb := V2Sound.mkSBox56_ok hv
    unfold evPhCleanDeriv at hev
    simp only [bool_casesOn_ite, siAddK_eq, siMul56K_eq, siSubK_eq] at hev
    have hy0 := ph_mkCoord0_encl hb; have hy1 := ph_mkCoord1_encl hb; have hy2 := ph_mkCoord2_encl
      hb
    have hy3 := ph_mkCoord3_encl hb; have hy4 := ph_mkCoord4_encl hb; have hy5 := ph_mkCoord5_encl
      hb
    have hr0 := ph_linAff0_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
      (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0)
        ph_siMem_two) ph_siMem_rhoSlope))
    have hr1 := ph_linAff1_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
      (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1)
        ph_siMem_two) ph_siMem_rhoSlope))
    have hr2 := ph_linAff2_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
      (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2)
        ph_siMem_two) ph_siMem_rhoSlope))
    have hreq : ∀ t : ℝ, 1 + (t - 2) * ((25 / 13 : ℝ) * const1) = rho t := by
      intro t
      rw [rho_eq]
      ring
    split at hev
    · cases hev
    · rename_i u hu; obtain ⟨fu, hU, hUe⟩ := phXrrJetK_sound hb hy1 hy2 hy3 hu
      split at hev
      · cases hev
      · rename_i v hv'; obtain ⟨fv, hV, hVe⟩ := phXrrJetK_sound hb hy0 hy2 hy4 hv'
        split at hev
        · cases hev
        · rename_i w hw; obtain ⟨fw, hW, hWe⟩ := phXrrJetK_sound hb hy0 hy1 hy5 hw
          split at hev
          · injection hev with hR; subst hR
            obtain ⟨f, hF, hFe⟩ := phNum1JetK_sound hb hr0 hr1 hr2 hU hV hW
            refine ⟨f, hF, fun x hs => ?_⟩
            rw [hFe x, hUe x hs, hVe x hs, hWe x hs, hreq, hreq, hreq]
            unfold cleanDerivTarget; simp [show slot.val = 0 by assumption]
          · injection hev with hR; subst hR
            obtain ⟨f, hF, hFe⟩ := phNum1JetK_sound hb hr1 hr2 hr0 hV hW hU
            refine ⟨f, hF, fun x hs => ?_⟩
            rw [hFe x, hUe x hs, hVe x hs, hWe x hs, hreq, hreq, hreq]
            unfold cleanDerivTarget; simp [show slot.val = 1 by assumption]
          · injection hev with hR; subst hR
            obtain ⟨f, hF, hFe⟩ := phNum1JetK_sound hb hr2 hr0 hr1 hW hU hV
            refine ⟨f, hF, fun x hs => ?_⟩
            rw [hFe x, hUe x hs, hVe x hs, hWe x hs, hreq, hreq, hreq]
            unfold cleanDerivTarget
            have h2 : slot.val = 2 := by
              have hlt := slot.isLt
              have hne0 : slot.val ≠ 0 := by intro h; exact absurd h (by assumption)
              have hne1 : slot.val ≠ 1 := by intro h; exact absurd h (by assumption)
              omega
            simp [h2]
  exact checkPhTreeDirect_single_sound hsp symPairs tree hchk

/-- Family 6: Direct Lagrange `num1` positivity (replaces `lagrangeNum1_pos_flat56_5`). -/
theorem lagNum1Direct_pos_ph (cDih : ℝ) (cS : SI) (hcS : V2Sound.siMem cS cDih)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTreeDirect [evPhLagNum1Of cS] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeNum1Target5 cDih x := by
  have hsp : PhDirectSpec root (evPhLagNum1Of cS) (lagrangeNum1Target5 cDih) := by
    refine ⟨fun cur _ _ R hv _ hev => ?_⟩
    have hb := V2Sound.mkSBox56_ok hv
    unfold evPhLagNum1Of at hev
    simp only [bool_casesOn_ite, siAddK_eq, siMul56K_eq, siSubK_eq] at hev
    have hy0 := ph_mkCoord0_encl hb; have hy1 := ph_mkCoord1_encl hb; have hy2 := ph_mkCoord2_encl
      hb
    have hy3 := ph_mkCoord3_encl hb; have hy4 := ph_mkCoord4_encl hb; have hy5 := ph_mkCoord5_encl
      hb
    have hr := fun i : Fin 6 => V2Sound.siMem_mul56
      (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem i)
        ph_siMem_two) ph_siMem_rhoSlope)) ph_siMem_half
    have he0 := ph_linAff0_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) ((1 / 2 : ℝ) +
      cDih) ph_siMem_halfRhoSlope
      (by rw [show (1 / 2 : ℝ) + cDih + (V2Sound.boxMidV2 cur 0 - 2) * ((1 / 2 : ℝ) * ((25 / 13 : ℝ)
        * const1)) =
            (1 + (V2Sound.boxMidV2 cur 0 - 2) * ((25 / 13 : ℝ) * const1)) * (1 / 2) + cDih by ring];
              exact V2Sound.siMem_add (hr 0) hcS)
    have he1 := ph_linAff1_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) ((1 / 2 : ℝ) -
      cDih) ph_siMem_halfRhoSlope
      (by rw [show (1 / 2 : ℝ) - cDih + (V2Sound.boxMidV2 cur 1 - 2) * ((1 / 2 : ℝ) * ((25 / 13 : ℝ)
        * const1)) =
            (1 + (V2Sound.boxMidV2 cur 1 - 2) * ((25 / 13 : ℝ) * const1)) * (1 / 2) - cDih by ring];
              exact V2Sound.siMem_sub (hr 1) hcS)
    have he2 := ph_linAff2_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) ((1 / 2 : ℝ) -
      cDih) ph_siMem_halfRhoSlope
      (by rw [show (1 / 2 : ℝ) - cDih + (V2Sound.boxMidV2 cur 2 - 2) * ((1 / 2 : ℝ) * ((25 / 13 : ℝ)
        * const1)) =
            (1 + (V2Sound.boxMidV2 cur 2 - 2) * ((25 / 13 : ℝ) * const1)) * (1 / 2) - cDih by ring];
              exact V2Sound.siMem_sub (hr 2) hcS)
    split at hev
    · cases hev
    · rename_i u hu; obtain ⟨fu, hU, hUe⟩ := phXrrJetK_sound hb hy1 hy2 hy3 hu
      split at hev
      · cases hev
      · rename_i v hv'; obtain ⟨fv, hV, hVe⟩ := phXrrJetK_sound hb hy0 hy2 hy4 hv'
        split at hev
        · cases hev
        · rename_i w hw; obtain ⟨fw, hW, hWe⟩ := phXrrJetK_sound hb hy0 hy1 hy5 hw
          injection hev with hR; subst hR
          obtain ⟨f, hF, hFe⟩ := phNum1JetK_sound hb he0 he1 he2 hU hV hW
          exact ⟨f, hF, fun x hs => by
            rw [hFe x, hUe x hs, hVe x hs, hWe x hs]; unfold lagrangeNum1Target5; rw [rho_eq,
              rho_eq, rho_eq]; congr 1 <;> ring⟩
  exact checkPhTreeDirect_single_sound hsp symPairs tree hchk

/-- Direct Lagrange `y5`-derivative `num1` target. -/
noncomputable def lagrangeNum1Y5Target5 (cDih : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  num1 ((1 / 2 : ℝ) * rho (x 1) - cDih) ((1 / 2 : ℝ) * rho (x 2) - cDih)
    ((1 / 2 : ℝ) * rho (x 0) + cDih)
    (xrr (x 0) (x 2) (x 4)) (xrr (x 0) (x 1) (x 5)) (xrr (x 1) (x 2) (x 3))

private lemma phDirectSpec_lagNum1Y5 (cDih : ℝ) (cS : SI) (hcS : V2Sound.siMem cS cDih) (root :
  CBox6) :
    PhDirectSpec root (evPhLagNum1Y5Of cS) (lagrangeNum1Y5Target5 cDih) := by
  refine ⟨fun cur _ _ R hv _ hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  unfold evPhLagNum1Y5Of at hev
  simp only [bool_casesOn_ite, siAddK_eq, siMul56K_eq, siSubK_eq] at hev
  have hy0 := ph_mkCoord0_encl hb; have hy1 := ph_mkCoord1_encl hb; have hy2 := ph_mkCoord2_encl hb
  have hy3 := ph_mkCoord3_encl hb; have hy4 := ph_mkCoord4_encl hb; have hy5 := ph_mkCoord5_encl hb
  have hr := fun i : Fin 6 => V2Sound.siMem_mul56
    (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem i)
      ph_siMem_two) ph_siMem_rhoSlope)) ph_siMem_half
  have he0 := ph_linAff0_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) ((1 / 2 : ℝ) +
    cDih) ph_siMem_halfRhoSlope
    (by rw [show (1 / 2 : ℝ) + cDih + (V2Sound.boxMidV2 cur 0 - 2) * ((1 / 2 : ℝ) * ((25 / 13 : ℝ) *
      const1)) =
          (1 + (V2Sound.boxMidV2 cur 0 - 2) * ((25 / 13 : ℝ) * const1)) * (1 / 2) + cDih by ring];
            exact V2Sound.siMem_add (hr 0) hcS)
  have he1 := ph_linAff1_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) ((1 / 2 : ℝ) -
    cDih) ph_siMem_halfRhoSlope
    (by rw [show (1 / 2 : ℝ) - cDih + (V2Sound.boxMidV2 cur 1 - 2) * ((1 / 2 : ℝ) * ((25 / 13 : ℝ) *
      const1)) =
          (1 + (V2Sound.boxMidV2 cur 1 - 2) * ((25 / 13 : ℝ) * const1)) * (1 / 2) - cDih by ring];
            exact V2Sound.siMem_sub (hr 1) hcS)
  have he2 := ph_linAff2_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) ((1 / 2 : ℝ) -
    cDih) ph_siMem_halfRhoSlope
    (by rw [show (1 / 2 : ℝ) - cDih + (V2Sound.boxMidV2 cur 2 - 2) * ((1 / 2 : ℝ) * ((25 / 13 : ℝ) *
      const1)) =
          (1 + (V2Sound.boxMidV2 cur 2 - 2) * ((25 / 13 : ℝ) * const1)) * (1 / 2) - cDih by ring];
            exact V2Sound.siMem_sub (hr 2) hcS)
  split at hev
  · cases hev
  · rename_i u hu; obtain ⟨fu, hU, hUe⟩ := phXrrJetK_sound hb hy1 hy2 hy3 hu
    split at hev
    · cases hev
    · rename_i v hv'; obtain ⟨fv, hV, hVe⟩ := phXrrJetK_sound hb hy0 hy2 hy4 hv'
      split at hev
      · cases hev
      · rename_i w hw; obtain ⟨fw, hW, hWe⟩ := phXrrJetK_sound hb hy0 hy1 hy5 hw
        injection hev with hR; subst hR
        obtain ⟨f, hF, hFe⟩ := phNum1JetK_sound hb he1 he2 he0 hV hW hU
        exact ⟨f, hF, fun x hs => by
          rw [hFe x, hUe x hs, hVe x hs, hWe x hs]; unfold lagrangeNum1Y5Target5; rw [rho_eq,
            rho_eq, rho_eq]; congr 1 <;> ring⟩

/-- Direct Lagrange `y5`-derivative `num1` positivity. -/
theorem lagNum1Y5Direct_pos_ph (cDih : ℝ) (cS : SI) (hcS : V2Sound.siMem cS cDih)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTreeDirect [evPhLagNum1Y5Of cS] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeNum1Y5Target5 cDih x :=
  checkPhTreeDirect_single_sound (phDirectSpec_lagNum1Y5 cDih cS hcS root) symPairs tree hchk

/-- Direct Lagrange `y5`-derivative `num1` negativity (`-num1 > 0`). -/
theorem lagNum1Y5NegDirect_pos_ph (cDih : ℝ) (cS : SI) (hcS : V2Sound.siMem cS cDih)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTreeDirect [evPhLagNum1Y5NegOf cS] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      lagrangeNum1Y5Target5 cDih x < 0 := by
  have hsp : PhDirectSpec root (evPhLagNum1Y5NegOf cS) (fun x => -lagrangeNum1Y5Target5 cDih x) :=
    by
    refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
    unfold evPhLagNum1Y5NegOf at hev
    cases h0 : evPhLagNum1Y5Of cS (mkSBox56 cur) tags sqrts with
    | none => rw [h0] at hev; cases hev
    | some j =>
      rw [h0] at hev; injection hev with hR; subst hR
      obtain ⟨f, hF, hFe⟩ := (phDirectSpec_lagNum1Y5 cDih cS hcS root).sound cur tags sqrts j hv
        hsub h0
      refine ⟨fun x => (0 : ℝ) - f x, ?_, fun x hx => by dsimp only; rw [hFe x hx]; ring⟩
      rw [sSubJet56K_eq]
      exact V2Sound.sActiveEncl_sub (V2Sound.mkSBox56_ok hv) (V2Sound.sActiveEncl_const 0
        V2Sound.siMem_zero) hF
  intro x hx hsym
  have hpos := checkPhTreeDirect_single_sound hsp symPairs tree hchk x hx hsym
  linarith

/-- Family 7: Direct dihedral-ratio polynomial positivity (replaces `dihRatioPoly_pos_flat56_56`).
-/
theorem dihRatioPolyDirect_pos_ph (rSq : ℝ) (fourRSqS : SI) (h4r : V2Sound.siMem fourRSqS (4 * rSq))
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTreeDirect [evPhDihRatioPolyOf fourRSqS] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < dihRatioPolyTarget56 rSq x := by
  have hsp : PhDirectSpec root (evPhDihRatioPolyOf fourRSqS) (dihRatioPolyTarget56 rSq) := by
    refine ⟨fun cur _ _ R hv _ hev => ?_⟩
    have hb := V2Sound.mkSBox56_ok hv
    unfold evPhDihRatioPolyOf at hev
    simp only [bool_casesOn_ite, evalPhDeltaDirect56K_eq, sSqrJet56K_eq, sAddJet56K_eq,
      sSubJet56K_eq, sMulJetS56K_eq, sMulJetK56K_eq, Option.some.injEq] at hev
    subst hev
    have hx0 := V2Sound.sActiveEncl_sqr hb (ph_mkCoord0_encl hb)
    have hx1 := V2Sound.sActiveEncl_sqr hb (ph_mkCoord1_encl hb)
    have hx2 := V2Sound.sActiveEncl_sqr hb (ph_mkCoord2_encl hb)
    have hx3 := V2Sound.sActiveEncl_sqr hb (ph_mkCoord3_encl hb)
    have hx4 := V2Sound.sActiveEncl_sqr hb (ph_mkCoord4_encl hb)
    have hx5 := V2Sound.sActiveEncl_sqr hb (ph_mkCoord5_encl hb)
    obtain ⟨fDel, hDel, _, _, _, hDel_eq⟩ := evalPhDeltaDirect56_sound hb hx0 hx1 hx2 hx3 hx4 hx5
    have hS := V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb
      hx0 hx1) hx2)
      (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hx3 hx4) hx5)
    have hd4 := V2Sound.sActiveEncl_add hb
      (V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb hx4 hx2) (V2Sound.sActiveEncl_sub hb
        hx1 hx5))
      (V2Sound.sActiveEncl_mulS hb hx0 (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_sub hb hS
        (ph_mulK hb hx0 ph_siMem_two)) (ph_mulK hb hx3 ph_siMem_three)))
    refine ⟨_, V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_sqr hb hd4) (ph_mulK hb
      (V2Sound.sActiveEncl_mulS hb hx0 hDel) h4r), fun x _ => ?_⟩
    rw [hDel_eq x]; unfold dihRatioPolyTarget56 deltaY deltaX4; ring
  exact checkPhTreeDirect_single_sound hsp symPairs tree hchk

/-- Family 8: Direct 3D linear-curve `deltaY` spec (replaces `lin3DDelta_spec_56`). -/
theorem lin3DDeltaDirect_spec_ph (root : CBox6)
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : OxI.QR) (neg : Bool) :
    PhDirectSpec root (evPhLin3DDelta d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg)
      (lin3DDeltaTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) (qrToQ cThr : ℝ) neg) := by
  refine ⟨fun cur _ _ R hv _ hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  unfold evPhLin3DDelta at hev
  simp only [bool_casesOn_ite, phLin3DJet3K_eq, phLin3DJet4K_eq, phLin3DJet5K_eq,
    evalPhDeltaDirect56K_eq, sSqrJet56K_eq, sSubJet56K_eq, siPackQR56K_eq, Option.some.injEq] at hev
  have hx0 := V2Sound.sActiveEncl_sqr hb (ph_mkCoord0_encl hb)
  have hx1 := V2Sound.sActiveEncl_sqr hb (ph_mkCoord1_encl hb)
  have hx2 := V2Sound.sActiveEncl_sqr hb (ph_mkCoord2_encl hb)
  have hx3 := V2Sound.sActiveEncl_sqr hb (ph_lin3Dd3_encl hb _ _ _ (V2Sound.siMem_packQR56 d3_0)
    (V2Sound.siMem_packQR56 s3_0) (V2Sound.siMem_packQR56 s3_1))
  have hx4 := V2Sound.sActiveEncl_sqr hb (ph_lin3Dd4_encl hb _ _ (V2Sound.siMem_packQR56 d4_0)
    (V2Sound.siMem_packQR56 s4))
  have hx5 := V2Sound.sActiveEncl_sqr hb (ph_lin3Dd5_encl hb _ _ (V2Sound.siMem_packQR56 d5_0)
    (V2Sound.siMem_packQR56 s5))
  obtain ⟨fDel, hDel, _, _, _, hDel_eq⟩ := evalPhDeltaDirect56_sound hb hx0 hx1 hx2 hx3 hx4 hx5
  have hc := V2Sound.sActiveEncl_const (box := mkSBox56 cur) (b := cur) (qrToQ cThr : ℝ)
    (V2Sound.siMem_packQR56 cThr)
  have hqr_eq : ∀ q : OxI.QR, V2Sound.qrToQ q = qrToQ q := fun _ => rfl
  cases neg
  · subst hev
    refine ⟨_, V2Sound.sActiveEncl_sub hb hDel hc, fun x _ => ?_⟩
    rw [hDel_eq x]
    unfold lin3DDeltaTarget lin3DDeltaVal deltaY
    simp only [Bool.false_eq_true, ↓reduceIte, hqr_eq]
  · subst hev
    refine ⟨_, V2Sound.sActiveEncl_sub hb hc hDel, fun x _ => ?_⟩
    rw [hDel_eq x]
    unfold lin3DDeltaTarget lin3DDeltaVal deltaY
    simp only [↓reduceIte, hqr_eq]

end Kepler.Text.Local.PentHexDirect
