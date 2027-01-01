/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.FhbM0Core
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0B
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge

/-!
# Fhb M0Sound

Kepler.Nli.RestCompact.FhbM0Sound — Soundness & Combinators for `FhbM0Core`
(`y1`-Pinned `m0` Face Certificates & 0-`atan` `∂γ4/∂y1` Downward Pinning for
`nliRestFHBVYXZv2a` & `nliRestQITNPEA5400790175a`).

Zero edits to `CornerGuardCore.lean`, `Flat56Core.lean`, or `Flat56Sound.lean`:
- Reuses `etaX_sq_mono_1`, `etaX_sq_mono_all`, `eta_y_sq_eq`, `evalEta2DiffQ_toR`,
  `checkCornerGuardB_sound`, `rad2Gt2_downward` directly from `CornerGuardSound`.
- Reuses `restSpec_tree_sound_flat56` directly for every `.leaf` (`k2t`/`quad`/`dualChol`).
- Provides `pin_y1_m0_down`, `eta_y_sq_mono_first`, `eta_y_inner_lt_134`,
  `eval_fhbM0_tree`, and `close_z2_35_4_fhbM0` for `CloseW3.lean`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.FhbM0

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 boxValidB boxSplitLeft boxSplitRight tBox qrToQ
  qrToQ_def
  cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B (BoxOK BoxLmOK)


/-! ## 1. `eta_y^2` Monotonicity & Exact Soundness of `checkEta126LtAt` / `checkInnerSkip` -/

private theorem eta_symm_fhb (a b c : ℝ) : etaAtEdgeLengths a c b ^ 2 =
    etaAtEdgeLengths a b c ^ 2 := by
  unfold etaAtEdgeLengths etaY etaX upsX; ring_nf

/-- Monotonicity of `eta_y y1 y2 y6 ^ 2` in the first argument `y1` on `[2, √8]^3`. -/
theorem eta_y_sq_mono_first {y1 y1Hi y2 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1le : y1 ≤ y1Hi) (h1h : y1Hi ≤ Real.sqrt 8)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ Real.sqrt 8)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ Real.sqrt 8) :
    etaAtEdgeLengths y1 y2 y6 ^ 2 ≤ etaAtEdgeLengths y1Hi y2 y6 ^ 2 := by
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  rw [eta_y_sq_eq h1l (le_trans h1le h1h) h2l h2h h6l h6h,
      eta_y_sq_eq (le_trans h1l h1le) h1h h2l h2h h6l h6h]
  exact etaX_sq_mono_1 (by nlinarith) (by nlinarith) (by nlinarith [Real.sqrt_nonneg 8])
    (by nlinarith) (by nlinarith [Real.sqrt_nonneg 8])
    (by nlinarith) (by nlinarith [Real.sqrt_nonneg 8])

/-- On the inner corner `y1 ≤ 2.605 ∧ y2 ≤ 2.105 ∧ y6 ≤ 2.105`, `eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2`
holds unconditionally (`eta_y 2.605 2.105 2.105 ^ 2 = 1.795013... < 1.7956 = 1.34 ^ 2`). -/
theorem eta_y_inner_lt_134 {y1 y2 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ 521 / 200)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ 421 / 200)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ 421 / 200) :
    etaAtEdgeLengths y1 y2 y6 ^ 2 < 1.34 ^ 2 := by
  have hs8_ge : (2.8284 : ℝ) ≤ Real.sqrt 8 := le_of_lt Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  rw [eta_y_sq_eq h1l (by linarith) h2l (by linarith) h6l (by linarith)]
  have hmono := etaX_sq_mono_all
    (a1 := y1 * y1) (a2 := y2 * y2) (a3 := y6 * y6)
    (b1 := (521 / 200 : ℝ) * (521 / 200))
    (b2 := (421 / 200 : ℝ) * (421 / 200))
    (b3 := (421 / 200 : ℝ) * (421 / 200))
    (by nlinarith) (by nlinarith) (by norm_num)
    (by nlinarith) (by nlinarith) (by norm_num)
    (by nlinarith) (by nlinarith) (by norm_num)
  have hnum : ((521 / 200 : ℝ) * (521 / 200)) * ((421 / 200) * (421 / 200)) *
      ((421 / 200) * (421 / 200)) /
      upsX ((521 / 200) * (521 / 200)) ((421 / 200) * (421 / 200)) ((421 / 200) * (421 / 200)) <
      1.34 ^ 2 := by
    unfold upsX; norm_num
  linarith

/-- Soundness of `checkEta126LtAt`: if `checkEta126LtAt y1Hi cur = true` and `x ∈ tBox cur`,
then `eta_y (qrToQ y1Hi) (x 1) (x 5) ^ 2 < 1.34 ^ 2`. -/
theorem checkEta126LtAt_sound (y1Hi : OxI.QR) (cur : CBox6) (x : Fin 6 → ℝ)
    (hy1l : (2 : ℝ) ≤ (qrToQ y1Hi : ℝ)) (hy1h : (qrToQ y1Hi : ℝ) ≤ Real.sqrt 8)
    (hdom : RestCornerDom x) (hx : (tBox cur).mem x)
    (hchk : checkEta126LtAt y1Hi cur = true) :
    etaAtEdgeLengths (qrToQ y1Hi : ℝ) (x 1) (x 5) ^ 2 < 1.34 ^ 2 := by
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have h2b := hdom.2.2.1 1
  have h6b := hdom.2.2.1 5
  have hx0l : (4 : ℝ) ≤ (qrToQ y1Hi : ℝ) * (qrToQ y1Hi : ℝ) := by nlinarith
  have hx0h : (qrToQ y1Hi : ℝ) * (qrToQ y1Hi : ℝ) ≤ 8 := by nlinarith [Real.sqrt_nonneg 8]
  have hx1l : (4 : ℝ) ≤ x 1 * x 1 := by nlinarith [h2b.1]
  have hx1h : x 1 * x 1 ≤ 8 := by nlinarith [h2b.1, h2b.2, Real.sqrt_nonneg 8]
  have hx5l : (4 : ℝ) ≤ x 5 * x 5 := by nlinarith [h6b.1]
  have hx5h : x 5 * x 5 ≤ 8 := by nlinarith [h6b.1, h6b.2, Real.sqrt_nonneg 8]
  set xa := (QNorm.ofQR y1Hi).sqMin8
  set xb := (QNorm.ofQR (cur.hi 1)).sqMin8
  set xc := (QNorm.ofQR (cur.hi 5)).sqMin8
  have hxa : xa.toR = min 8 ((qrToQ y1Hi : ℝ) * (qrToQ y1Hi : ℝ)) := by
    rw [QNorm.sqMin8_toR, QNorm.ofQR_toR]; rfl
  have hxb : xb.toR = min 8 ((qrToQ (cur.hi 1) : ℝ) * (qrToQ (cur.hi 1) : ℝ)) := by
    rw [QNorm.sqMin8_toR, QNorm.ofQR_toR]; rfl
  have hxc : xc.toR = min 8 ((qrToQ (cur.hi 5) : ℝ) * (qrToQ (cur.hi 5) : ℝ)) := by
    rw [QNorm.sqMin8_toR, QNorm.ofQR_toR]; rfl
  have hle_a : (qrToQ y1Hi : ℝ) * (qrToQ y1Hi : ℝ) ≤ xa.toR := by
    rw [hxa]; exact le_min hx0h le_rfl
  have hx1_hi : x 1 ≤ (qrToQ (cur.hi 1) : ℝ) := (hx 1).2
  have hx5_hi : x 5 ≤ (qrToQ (cur.hi 5) : ℝ) := (hx 5).2
  have hle_b : x 1 * x 1 ≤ xb.toR := by
    rw [hxb]; exact le_min hx1h (by nlinarith [h2b.1, hx1_hi])
  have hle_c : x 5 * x 5 ≤ xc.toR := by
    rw [hxc]; exact le_min hx5h (by nlinarith [h6b.1, hx5_hi])
  have hxa8 : xa.toR ≤ 8 := by rw [hxa]; exact min_le_left _ _
  have hxb8 : xb.toR ≤ 8 := by rw [hxb]; exact min_le_left _ _
  have hxc8 : xc.toR ≤ 8 := by rw [hxc]; exact min_le_left _ _
  have hmono := etaX_sq_mono_all hx0l hle_a hxa8 hx1l hle_b hxb8 hx5l hle_c hxc8
  have hneg : (evalEta2DiffQ xa xb xc qEta134Sq).toR < 0 := QNorm.isNeg_sound hchk
  rw [evalEta2DiffQ_toR] at hneg
  have hq : qEta134Sq.toR = (1.34 : ℝ) ^ 2 := by unfold qEta134Sq QNorm.toR; norm_num
  rw [hq] at hneg
  have hup : 0 < upsX xa.toR xb.toR xc.toR :=
    upsX_pos_4_8 (le_trans hx0l hle_a) hxa8 (le_trans hx1l hle_b) hxb8 (le_trans hx5l hle_c) hxc8
  have hlt : xa.toR * xb.toR * xc.toR / upsX xa.toR xb.toR xc.toR < 1.34 ^ 2 := by
    rw [div_lt_iff₀ hup]; linarith
  rw [eta_y_sq_eq hy1l hy1h h2b.1 h2b.2 h6b.1 h6b.2]
  linarith

/-- Soundness of `checkInnerSkip`: if `checkInnerSkip cut cur = true` and `x ∈ tBox cur`,
then `x 1 ≤ qrToQ cut ∧ x 5 ≤ qrToQ cut`. -/
theorem checkInnerSkip_sound (cut : OxI.QR) (cur : CBox6) (x : Fin 6 → ℝ)
    (hx : (tBox cur).mem x) (hchk : checkInnerSkip cut cur = true) :
    x 1 ≤ (qrToQ cut : ℝ) ∧ x 5 ≤ (qrToQ cut : ℝ) := by
  unfold checkInnerSkip at hchk
  rw [Bool.and_eq_true] at hchk
  have h1 : (qrToQ (cur.hi 1) : ℝ) ≤ (qrToQ cut : ℝ) := by
    exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (hchk.1)
  have h5 : (qrToQ (cur.hi 5) : ℝ) ≤ (qrToQ cut : ℝ) := by
    exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (hchk.2)
  exact ⟨le_trans (hx 1).2 h1, le_trans (hx 5).2 h5⟩

/-! ## 2. Private Box-Split Helpers (Mirroring `Flat56Sound` without Modifying Engine Files) -/

private theorem qrEqB_toR' {a b : OxI.QR} (h : qrEqB a b = true) :
    (qrToQ a : ℝ) = (qrToQ b : ℝ) := by
  unfold qrEqB at h; rw [Bool.and_eq_true] at h
  have h1 : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
    exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (h.1)
  have h2 : (qrToQ b : ℝ) ≤ (qrToQ a : ℝ) := by
    exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (h.2)
  linarith

private theorem boxPermSymB_mem' {p : Fin 6 → Fin 6} {b : CBox6}
    (hsym : boxPermSymB p b = true) {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    (tBox b).mem (permAct p x) := by
  intro i
  have hi := List.all_eq_true.mp hsym i (List.mem_finRange i)
  rw [Bool.and_eq_true] at hi
  have hlo := qrEqB_toR' hi.1
  have hhi := qrEqB_toR' hi.2
  have h1 : (qrToQ (b.lo (p i)) : ℝ) ≤ x (p i) := (hx (p i)).1
  have h2 : x (p i) ≤ (qrToQ (b.hi (p i)) : ℝ) := (hx (p i)).2
  exact ⟨by change (qrToQ (b.lo i) : ℝ) ≤ x (p i); linarith,
         by change x (p i) ≤ (qrToQ (b.hi i) : ℝ); linarith⟩

private theorem boxValidB_le' {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
  exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (List.all_eq_true.mp hv i
    (List.mem_finRange i))

private theorem qrMidRed_toR' (a b : OxI.QR) :
    (qrToQ (qrMidRed a b) : ℝ) = ((qrToQ a : ℝ) + (qrToQ b : ℝ)) / 2 := by
  unfold qrMidRed; dsimp only
  have hd : 0 < 2 * (a.d + 1) * (b.d + 1) := by positivity
  have hmk := QNorm.mkRed_toR (a.n * ((b.d + 1 : Nat) : Int) + b.n * ((a.d + 1 : Nat) : Int))
    (2 * (a.d + 1) * (b.d + 1)) hd
  unfold QNorm.toR at hmk
  have hlhs : (qrToQ ⟨(QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d +
    1))).n,
      (QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d⟩ : ℝ) =
      (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).n : ℝ) /
       (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d + 1 :
         Nat) : ℝ)) := by
    simp only [qrToQ_def]; push_cast; rfl
  rw [hlhs, hmk]; simp only [qrToQ_def]
  have ha : ((a.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  have hb : ((b.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [ha, hb]

private theorem restBoxDom_mono' {b1 b2 : CBox6} (hdom : RestBoxDom b1)
    (hle : ∀ i : Fin 6, (qrToQ (b1.lo i) : ℝ) ≤ (qrToQ (b2.lo i) : ℝ)) :
    RestBoxDom b2 :=
  ⟨le_trans hdom.1 (hle 0), fun i => le_trans (hdom.2 i) (hle i)⟩

private theorem boxSplitPair_sub' {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (mode : Z2SplitMode) (hsym : boxPermSymB mode.perm cur = true) (hiA hiB : Bool) :
    (∀ x, (tBox (boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB)).mem x → (tBox cur).mem x) ∧
    (∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB).lo i)
      : ℝ)) := by
  have hperm_pair : mode.perm mode.pair.1 = mode.pair.2 := by cases mode <;> rfl
  have hi_eq := List.all_eq_true.mp hsym mode.pair.1 (List.mem_finRange _)
  rw [Bool.and_eq_true, hperm_pair] at hi_eq
  have eq_lo : (qrToQ (cur.lo mode.pair.2) : ℝ) = (qrToQ (cur.lo mode.pair.1) : ℝ) := qrEqB_toR'
    hi_eq.1
  have eq_hi : (qrToQ (cur.hi mode.pair.2) : ℝ) = (qrToQ (cur.hi mode.pair.1) : ℝ) := qrEqB_toR'
    hi_eq.2
  have hle_a := boxValidB_le' hv mode.pair.1
  have hm : (qrToQ (cur.lo mode.pair.1) : ℝ) ≤ (qrToQ (qrMidRed (cur.lo mode.pair.1) (cur.hi
    mode.pair.1)) : ℝ) ∧
      (qrToQ (qrMidRed (cur.lo mode.pair.1) (cur.hi mode.pair.1)) : ℝ) ≤ (qrToQ (cur.hi mode.pair.1)
        : ℝ) := by
    rw [qrMidRed_toR']; exact ⟨by linarith, by linarith⟩
  have hlo : ∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA
    hiB).lo i) : ℝ) := by
    intro i; unfold boxSplitPair; dsimp only
    by_cases h1 : i = mode.pair.1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfLo]
      cases hiA <;> [exact le_rfl; exact hm.1]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = mode.pair.2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo]
        cases hiB <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact le_rfl
        · linarith [eq_lo, hm.1]
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  have hhi : ∀ i, (qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB).hi i) : ℝ) ≤ (qrToQ
    (cur.hi i) : ℝ) := by
    intro i; unfold boxSplitPair; dsimp only
    by_cases h1 : i = mode.pair.1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfHi]
      cases hiA <;> [exact hm.2; exact le_rfl]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = mode.pair.2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfHi]
        cases hiB <;> simp only [↓reduceIte, Bool.false_eq_true]
        · linarith [eq_hi, hm.2]
        · exact le_rfl
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  exact ⟨fun x hx i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩, hlo⟩

/-! ## 3. Universal `FhbM0Tree` Soundness & Evaluator -/

/-- Optional circumradius bound on the substituted first length and the two current lengths. -/
def fhbEtaProp (etaY1Hi : Option OxI.QR) (x : Fin 6 → ℝ) : Prop :=
  match etaY1Hi with
  | some q => etaAtEdgeLengths (qrToQ q : ℝ) (x 1) (x 5) ^ 2 < 1.34 ^ 2
  | none => False

/-- Optional upper cutoff on both inner coordinates. -/
def fhbSkipProp (innerCut : Option OxI.QR) (x : Fin 6 → ℝ) : Prop :=
  match innerCut with
  | some c => x 1 ≤ (qrToQ c : ℝ) ∧ x 5 ≤ (qrToQ c : ℝ)
  | none => False

private theorem checkRestLeafAnalytic56_as_tree (sp : RestAnalyticSpec)
    (cur : CBox6) (cert : RestTree) (h : checkRestLeafAnalytic56 sp cur cert = true) :
    checkRestTreeAnalytic56 [sp] [] [] .id cur cert = true ∧ restTreeNoMonoConcave cert = true := by
  cases cert <;> first
    | exact ⟨h, rfl⟩
    | exact False.elim (Bool.noConfusion h)

private def fhbLeafGoal (cfg : RestFormulaCfg) (S : Finset (Fin 6)) (useRad2 : Bool)
    (etaY1Hi innerCut : Option OxI.QR) (z : Fin 6 → ℝ) : Prop :=
  0 < restGamma4F cfg z ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg z) ∨
  (useRad2 = true ∧ yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2) ∨
  fhbEtaProp etaY1Hi z ∨ fhbSkipProp innerCut z

private theorem fhbLeafGoal_perm (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (useRad2 : Bool) (etaY1Hi innerCut : Option OxI.QR)
    (hS_inv : ∀ k ∈ S, cOxIdx3 k ∈ S)
    (hlm_z2 : ∀ i : Fin 6, cfg.lmMask (cOxIdx3 i) = cfg.lmMask i)
    (z : Fin 6 → ℝ)
    (hGp : fhbLeafGoal cfg S useRad2 etaY1Hi innerCut (permAct cOxIdx3 z)) :
    fhbLeafGoal cfg S useRad2 etaY1Hi innerCut z := by
  rcases hGp with hF | ⟨k, hkS, hD⟩ | ⟨hr, hR⟩ | hE | hI
  · exact Or.inl (by rwa [restGamma4F_perm_V4 cfg cOxIdx3 (Or.inr (Or.inr rfl)) z] at hF)
  · exact Or.inr (Or.inl ⟨cOxIdx3 k, hS_inv k hkS, by
      rwa [restDerivTarget_perm_V4_all k cfg cOxIdx3 (Or.inr (Or.inr rfl)) hlm_z2 z] at
        hD⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hr, by rwa [(v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl))
    z).2.1] at hR⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold fhbEtaProp at hE ⊢
    cases hq : etaY1Hi with
    | none => rw [hq] at hE; exact hE
    | some q =>
      rw [hq] at hE
      have heq : etaAtEdgeLengths (qrToQ q : ℝ) (permAct cOxIdx3 z 1) (permAct cOxIdx3 z 5) ^ 2 =
          etaAtEdgeLengths (qrToQ q : ℝ) (z 1) (z 5) ^ 2 := by
        unfold permAct cOxIdx3 vec6; exact eta_symm_fhb _ _ _
      linarith
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    unfold fhbSkipProp at hI ⊢
    cases hc : innerCut with
    | none => rw [hc] at hI; exact hI
    | some c =>
      rw [hc] at hI
      exact ⟨hI.2, hI.1⟩

/-- Universal soundness of `checkFhbM0TreeAnalytic56` reusing
`restSpec_tree_sound_goal_noMC_analytic` on leaves! -/
theorem eval_fhbM0_tree_analytic (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (useRad2 : Bool) (etaY1Hi innerCut : Option OxI.QR)
    (hy1Hi_ok : ∀ q, etaY1Hi = some q → (2 : ℝ) ≤ (qrToQ q : ℝ) ∧ (qrToQ q : ℝ) ≤ Real.sqrt 8)
    (sym : SymGroupKind) (hsym : sym = .id ∨ sym = .z2_15_24)
    (hS_inv : sym = .z2_15_24 → ∀ k ∈ S, cOxIdx3 k ∈ S)
    (hlm_z2 : sym = .z2_15_24 → ∀ i : Fin 6, cfg.lmMask (cOxIdx3 i) = cfg.lmMask i)
    (specs : List RestDagSpec) (root : CBox6) (tree : FhbM0Tree)
    (hok : checkFhbM0TreeAnalytic56 (specs.map RestDagSpec.toAnalytic) useRad2 etaY1Hi innerCut sym
      root tree = true)
    (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb : BoxOK root) (hlm : BoxLmOK cfg root) :
    ∀ x, (tBox root).mem x → RestCornerDom x →
      0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
      (useRad2 = true ∧ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) ∨
      fhbEtaProp etaY1Hi x ∨ fhbSkipProp innerCut x := by
  let Goal := fhbLeafGoal cfg S useRad2 etaY1Hi innerCut
  have hpos_root : ∀ z, (tBox root).mem z → ∀ i : Fin 6, 0 < z i := tBox_pos_of_ge2 hb.2.2.1
  have hdel_root : ∀ z, (tBox root).mem z → 0 < deltaXY z :=
    tBox_del_of_wide8001 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hbdom_root : RestBoxDom root := restBoxDom_of_rat hb.1 hb.2.2.1
  have hGoal_perm : sym = .z2_15_24 → ∀ z, Goal (permAct cOxIdx3 z) → Goal z :=
    fun hsymz => fhbLeafGoal_perm cfg S useRad2 etaY1Hi innerCut (hS_inv hsymz) (hlm_z2 hsymz)
  have hdom_perm : ∀ z, RestCornerDom (permAct cOxIdx3 z) → RestCornerDom z := by
    intro z hdp
    have hinv := v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) z
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hdp.1; unfold permAct cOxIdx3 vec6 at this; exact this
    · have := hdp.2.1; unfold permAct cOxIdx3 vec6 at this; exact this
    · intro i
      have hi := hdp.2.2.1 (cOxIdx3 i)
      have hinv3 : cOxIdx3 (cOxIdx3 i) = i := by fin_cases i <;> rfl
      simpa [permAct, hinv3] using hi
    · rw [← hinv.1]; exact hdp.2.2.2
  suffices hmain : ∀ (t : FhbM0Tree) (cur : CBox6),
      (∀ z, (tBox cur).mem z → (tBox root).mem z) →
      RestBoxDom cur →
      checkFhbM0TreeAnalytic56 (specs.map RestDagSpec.toAnalytic) useRad2 etaY1Hi innerCut sym cur t
        = true →
      ∀ z, (tBox cur).mem z → RestCornerDom z → Goal z by
    exact hmain tree root (fun _ hz => hz) hbdom_root hok
  intro t
  induction t with
  | leaf dagIdx cert =>
    intro cur hsub _ hchk z hz _
    unfold checkFhbM0TreeAnalytic56 at hchk
    cases hmk : (specs.map RestDagSpec.toAnalytic)[dagIdx]? with
    | none => rw [hmk] at hchk; cases hchk
    | some spA =>
      rw [hmk] at hchk
      have hlt : dagIdx < specs.length := by
        by_contra hge
        have : (specs.map RestDagSpec.toAnalytic).length ≤ dagIdx := by simp; omega
        rw [List.getElem?_eq_none this] at hmk; cases hmk
      have hget : (specs.map RestDagSpec.toAnalytic)[dagIdx]? = some (RestDagSpec.toAnalytic
        specs[dagIdx]) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
      rw [hget] at hmk; injection hmk with hmk_eq; subst hmk_eq
      set sp := specs[dagIdx]
      have hsp_mem : sp ∈ specs := List.getElem_mem hlt
      obtain ⟨htree, hnoMC⟩ := checkRestLeafAnalytic56_as_tree (RestDagSpec.toAnalytic sp) cur cert
        hchk
      have hres := restSpec_tree_sound_goal_noMC_analytic [sp] [] [] .id cur cert
        (RestTreeGoal ([sp].map RestDagSpec.target) [] []) htree hnoMC
        (fun h => absurd rfl h) (fun y hy => hpos_root y (hsub y hy))
        (fun y hy => hdel_root y (hsub y hy))
        (fun s hsm => by
          simp only [List.mem_singleton] at hsm; subst hsm
          rcases hs sp hsp_mem with ⟨_, _, hsp_eq⟩ | hsp_eq
          · rw [hsp_eq]; trivial
          · rw [hsp_eq]; exact fun y hy => hlm y (hsub y hy))
        (fun _ _ hg => hg) (by trivial) z hz (fun h => absurd rfl h)
      rcases hres with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF; subst hF
        rcases hs sp hsp_mem with ⟨k, hkS, hsp_eq⟩ | hsp_eq
        · rw [hsp_eq] at hFp; exact Or.inr (Or.inl ⟨k, hkS, hFp⟩)
        · rw [hsp_eq] at hFp; exact Or.inl hFp
      · cases hcg
      · cases ho
  | rad2Gt2 =>
    intro cur _ hbdom hchk z hz hdom
    unfold checkFhbM0TreeAnalytic56 at hchk; simp only [Bool.and_eq_true] at hchk
    exact Or.inr (Or.inr (Or.inl ⟨hchk.1.1, checkCornerGuardB_sound .rad2Gt2 cur z hdom hbdom hz
      hchk.2⟩))
  | eta126LtAt =>
    intro cur _ _ hchk z hz hdom
    unfold checkFhbM0TreeAnalytic56 at hchk
    cases hq : etaY1Hi with
    | none => rw [hq] at hchk; cases hchk
    | some q =>
      rw [hq, Bool.and_eq_true] at hchk
      have hqb := hy1Hi_ok q hq
      refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      unfold fhbEtaProp; rw [hq]
      exact checkEta126LtAt_sound q cur z hqb.1 hqb.2 hdom hz hchk.2
  | innerSkip =>
    intro cur _ _ hchk z hz _
    unfold checkFhbM0TreeAnalytic56 at hchk
    cases hc : innerCut with
    | none => rw [hc] at hchk; cases hchk
    | some c =>
      rw [hc, Bool.and_eq_true] at hchk
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      unfold fhbSkipProp; rw [hc]
      exact checkInnerSkip_sound c cur z hz hchk.2
  | bisect dim cut l r ihl ihr =>
    intro cur hsub hbdom hchk z hz hdom
    unfold checkFhbM0TreeAnalytic56 at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by
      exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (hlo_c)
    have hc_hiR : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (hc_hi)
    by_cases hle : z dim ≤ (qrToQ cut : ℝ)
    · refine ihl (boxSplitLeft cur dim cut) (fun y hy => hsub y (fun i => by
        have hyi := hy i; dsimp only [boxSplitLeft, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hc_hiR⟩
        · simp only [ite_eq_right h] at hyi; exact hyi))
        (restBoxDom_mono' hbdom (fun i => by simp [boxSplitLeft])) hchkL z (fun i => by
          unfold boxSplitLeft tBox; by_cases h : i = dim
          · subst h; simp only [↓reduceIte]; exact ⟨(hz i).1, hle⟩
          · simp only [ite_eq_right h]; exact hz i) hdom
    · have hge : (qrToQ cut : ℝ) ≤ z dim := le_of_lt (lt_of_not_ge hle)
      refine ihr (boxSplitRight cur dim cut) (fun y hy => hsub y (fun i => by
        have hyi := hy i; dsimp only [boxSplitRight, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR hyi.1, hyi.2⟩
        · simp only [ite_eq_right h] at hyi; exact hyi))
        (restBoxDom_mono' hbdom (fun i => by
          unfold boxSplitRight; dsimp only; by_cases h : i = dim
          · subst h; simp only [↓reduceIte]; exact hlo_cR
          · simp only [ite_eq_right h]; exact le_rfl))
        hchkR z (fun i => by
          unfold boxSplitRight tBox; by_cases h : i = dim
          · subst h; simp only [↓reduceIte]; exact ⟨hge, (hz i).2⟩
          · simp only [ite_eq_right h]; exact hz i) hdom
  | z2Split mode t00 t01 t11 ih00 ih01 ih11 =>
    intro cur hsub hbdom hchk z hz hdom
    unfold checkFhbM0TreeAnalytic56 at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨hallow, hv⟩, hpsym⟩, hc00⟩, hc01⟩, hc11⟩ := hchk
    have hsym_z2 : sym = .z2_15_24 := by
      rcases hsym with rfl | rfl
      · cases mode <;> simp [Z2SplitMode.allowedIn] at hallow
      · rfl
    have hmode_perm : mode.perm = cOxIdx3 := by
      rw [hsym_z2] at hallow
      cases mode <;> simp [Z2SplitMode.allowedIn, Z2SplitMode.perm] at hallow ⊢
    have hperm_invol : ∀ y, permAct mode.perm (permAct mode.perm y) = y := by
      intro y; funext i; cases mode <;> (fin_cases i <;> rfl)
    have hperm_a : mode.perm mode.pair.1 = mode.pair.2 := by cases mode <;> rfl
    have hperm_b : mode.perm mode.pair.2 = mode.pair.1 := by cases mode <;> rfl
    set ia := mode.pair.1; set ib := mode.pair.2
    set mR : ℝ := (qrToQ (qrMidRed (cur.lo ia) (cur.hi ia)) : ℝ)
    have runPair : ∀ (hiA hiB : Bool) (tc : FhbM0Tree)
        (ih : ∀ cur', (∀ y, (tBox cur').mem y → (tBox root).mem y) → RestBoxDom cur' →
          checkFhbM0TreeAnalytic56 (specs.map RestDagSpec.toAnalytic) useRad2 etaY1Hi innerCut sym
            cur' tc = true →
          ∀ y, (tBox cur').mem y → RestCornerDom y → Goal y)
        (hc : checkFhbM0TreeAnalytic56 (specs.map RestDagSpec.toAnalytic) useRad2 etaY1Hi innerCut
          sym (boxSplitPair cur ia ib hiA hiB) tc = true)
        (y : Fin 6 → ℝ) (hy_cur : (tBox cur).mem y) (hy_dom : RestCornerDom y)
        (hya : if hiA then mR ≤ y ia else y ia ≤ mR)
        (hyb : if hiB then mR ≤ y ib else y ib ≤ mR), Goal y := by
      intro hiA hiB tc ih hc y hy_cur hy_dom hya hyb
      obtain ⟨hsub', hlo'⟩ := boxSplitPair_sub' hv mode hpsym hiA hiB
      have hy_sub : (tBox (boxSplitPair cur ia ib hiA hiB)).mem y := by
        intro i; unfold boxSplitPair tBox; dsimp only
        by_cases h1 : i = ia
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]
          cases hiA <;> [exact ⟨(hy_cur ia).1, hya⟩; exact ⟨hya, (hy_cur ia).2⟩]
        · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : i = ib
          · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]
            cases hiB <;> [exact ⟨(hy_cur ib).1, hyb⟩; exact ⟨hyb, (hy_cur ib).2⟩]
          · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact hy_cur i
      exact ih (boxSplitPair cur ia ib hiA hiB) (fun w hw => hsub w (hsub' w hw))
        (restBoxDom_mono' hbdom hlo') hc y hy_sub hy_dom
    by_cases ha : z ia ≤ mR <;> by_cases hb' : z ib ≤ mR
    · exact runPair false false t00 ih00 hc00 z hz hdom ha hb'
    · exact runPair false true t01 ih01 hc01 z hz hdom ha (le_of_not_ge hb')
    · have hcur_p : (tBox cur).mem (permAct mode.perm z) := boxPermSymB_mem' hpsym hz
      have hdom_p : RestCornerDom (permAct mode.perm z) := by
        rw [hmode_perm]
        exact hdom_perm (permAct cOxIdx3 z) (by rw [← hmode_perm, hperm_invol]; exact hdom)
      have hpa : permAct mode.perm z ia = z ib := by unfold permAct; rw [hperm_a]
      have hpb : permAct mode.perm z ib = z ia := by unfold permAct; rw [hperm_b]
      have hres := runPair false true t01 ih01 hc01 (permAct mode.perm z) hcur_p hdom_p
        (by rw [hpa]; exact hb') (by rw [hpb]; exact le_of_not_ge ha)
      rw [hmode_perm] at hres
      exact hGoal_perm hsym_z2 z hres
    · exact runPair true true t11 ih11 hc11 z hz hdom (le_of_not_ge ha) (le_of_not_ge hb')


/-! ## 4. `y1` Downward Pinning & `Z2`-Symmetric `y1`-Pinned `3 → 5 → 4` Combinator -/

private theorem restDerivCoef_half (lm : Fin 6 → Bool) (cC1 cC2 : OxI.QR) (k : Fin 6) (x : Fin 6 →
  ℝ) :
    restDerivCoef ⟨⟨1, 1⟩, lm, ⟨0, 0⟩, cC2, false⟩ k x =
      (1 / 2 : ℝ) * restDerivCoef ⟨⟨1, 0⟩, lm, ⟨0, 0⟩, cC1, false⟩ k x := by
  unfold restDerivCoef
  simp only [qrToQ_toR]
  by_cases h0 : k = 0 <;> cases lm k <;> simp [h0] <;> norm_num <;> ring

/-- Exact scaling of `restDerivTarget` when scaling `gQ` by `1/2` (lets `FHB m0` and
`5400M m0_M` SHARE the exact same 0-`atan` 0-`sqrt` `y1`-deriv certificate!). -/
theorem restDerivTarget_half_pos {axis : Fin 6} {lm : Fin 6 → Bool} {cC1 cC2 : OxI.QR} {x : Fin 6 →
  ℝ}
    (hpos : 0 < restDerivTarget axis ⟨⟨1, 0⟩, lm, ⟨0, 0⟩, cC1, false⟩ x) :
    0 < restDerivTarget axis ⟨⟨1, 1⟩, lm, ⟨0, 0⟩, cC2, false⟩ x := by
  have heq : restDerivTarget axis ⟨⟨1, 1⟩, lm, ⟨0, 0⟩, cC2, false⟩ x =
      (1 / 2 : ℝ) * restDerivTarget axis ⟨⟨1, 0⟩, lm, ⟨0, 0⟩, cC1, false⟩ x := by
    unfold restDerivTarget
    dsimp only
    simp only [restDerivCoef_half lm cC1 cC2, qrToQ_toR, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    cases lm axis <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> norm_num <;> ring
  rw [heq]; linarith

/-- Pin `y1 ∈ [y1c, y1]` down to `y1c` (`2.52 ≤ y1c ≤ y1 ≤ 2.6508`) using `∂γ4/∂y1 > 0 ∨ rad2 > 2`.
-/
theorem pin_y1_m0_down (cfg : RestFormulaCfg)
    (hlm0 : cfg.lmMask 0 = false)
    (y1c y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1c_ge : 2 * h0 ≤ y1c) (hy1_ge : y1c ≤ y1) (hy1_le : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hlm_rest : ∀ i : Fin 6, i ≠ 0 →
      if cfg.lmMask i then vec6 y1c y2 y3 y4 y5 y6 i ≤ 2 * h0 else 2 * h0 ≤ vec6 y1c y2 y3 y4 y5 y6
        i)
    (hderiv : ∀ t : ℝ, y1c < t → t ≤ y1 →
      0 < restDerivTarget 0 cfg (vec6 t y2 y3 y4 y5 y6) ∨
      yOfX rad2X t y2 y3 y4 y5 y6 > 2)
    (hface : 0 < restGamma4F cfg (vec6 y1c y2 y3 y4 y5 y6) ∨
      yOfX rad2X y1c y2 y3 y4 y5 y6 > 2 ∨ etaAtEdgeLengths (2 * hplus) y2 y6 ^ 2 < 1.34 ^ 2) :
    0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 < 1.34 ^ 2 := by
  have hdom_t : ∀ t : ℝ, y1c ≤ t → t ≤ y1 → RestCornerDom (vec6 t y2 y3 y4 y5 y6) := by
    intro t htl hth
    exact restCornerDom_of_bounds (by simp [vec6]; linarith [two_h0_rat]) (by simp [vec6]; linarith
      [two_hplus_rat]) (fun i => by
      fin_cases i <;> simp [vec6] <;> constructor <;>
        linarith [two_h0_rat, two_hminus_le_sqrt8, two_hplus_le_sqrt8,
                  Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  rcases hface with hF0 | hR0 | hE0
  · have hEqz : ∀ z : Fin 6 → ℝ,
        (∀ i : Fin 6, vec6 y1c y2 y3 y4 y5 y6 i ≤ z i ∧ z i ≤ vec6 y1 y2 y3 y4 y5 y6 i) →
        z = vec6 (z 0) y2 y3 y4 y5 y6 := fun z hz => by
      funext i; have hzi := hz i
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp only [vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
    have hres := pin_axis_down_left 0 cfg (c_const := 0)
      (a := vec6 y1c y2 y3 y4 y5 y6) (b := vec6 y1 y2 y3 y4 y5 y6)
      (G := fun z => yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2)
      (fun z hz i => by
        rw [hEqz z hz]; linarith [((hdom_t (z 0) (hz 0).1 (hz 0).2).2.2.1 i).1])
      (fun z hz => by rw [hEqz z hz]; exact (hdom_t (z 0) (hz 0).1 (hz 0).2).2.2.2)
      (fun z hz i => by
        rw [hEqz z hz]
        by_cases h0i : i = 0
        · subst h0i; simp [hlm0, vec6]; have hz0 := (hz 0).1; simp [vec6] at hz0; linarith
        · have hi := hlm_rest i h0i
          have heq : vec6 (z 0) y2 y3 y4 y5 y6 i = vec6 y1c y2 y3 y4 y5 y6 i := by
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first
              | exact absurd rfl h0i
              | rfl
          simpa [heq] using hi)
      (fun z hz hlt _ => by have hz0 := (hz 0).1; simp [vec6] at hz0 hlt; linarith)
      (fun y z hzy hyb _ hGz =>
        rad2Gt2_downward
          (by
            rw [hEqz y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩)]
            exact hdom_t (y 0) (le_trans (hzy 0).1 (hzy 0).2) (hyb 0))
          (by
            rw [hEqz z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)]
            exact hdom_t (z 0) (hzy 0).1 (le_trans (hzy 0).2 (hyb 0)))
          (fun i => (hzy i).2) hGz)
      (fun z hz hz0 => by rw [hEqz z hz, hz0]; exact Or.inl (by simpa [vec6] using hF0))
      (fun z hz hlt => by
        rw [hEqz z hz]
        rcases hderiv (z 0) (by simpa [vec6] using hlt) (by simpa [vec6] using (hz 0).2) with hD |
          hR
        · exact Or.inr (Or.inr hD)
        · exact Or.inr (Or.inl hR))
      (vec6 y1 y2 y3 y4 y5 y6) (fun i => by fin_cases i <;> first | exact ⟨hy1_ge, le_rfl⟩ | exact
        ⟨le_rfl, le_rfl⟩)
    rcases hres with hF | hR
    · rw [add_zero] at hF; exact Or.inl hF
    · exact Or.inr (Or.inl hR)
  · refine Or.inr (Or.inl ?_)
    have hR' : yOfX rad2X (vec6 y1 y2 y3 y4 y5 y6 0) (vec6 y1 y2 y3 y4 y5 y6 1)
        (vec6 y1 y2 y3 y4 y5 y6 2) (vec6 y1 y2 y3 y4 y5 y6 3)
        (vec6 y1 y2 y3 y4 y5 y6 4) (vec6 y1 y2 y3 y4 y5 y6 5) > 2 :=
      rad2Gt2_downward (hdom_t y1 hy1_ge le_rfl) (hdom_t y1c le_rfl hy1_ge)
        (fun i => by fin_cases i <;> first | exact hy1_ge | exact le_rfl)
        (by simpa [vec6] using hR0)
    simpa [vec6] using hR'
  · refine Or.inr (Or.inr ?_)
    have hmono := eta_y_sq_mono_first (by linarith [two_h0_rat]) hy1_le two_hplus_le_sqrt8
      h2l (le_trans h2h two_hminus_le_sqrt8) h6l (le_trans h6h two_hminus_le_sqrt8)
    linarith

/-- Single-axis downward pin for `k ∈ {2, 3, 4}` with fixed `y1Hi` in `eta_y y1Hi (z 1) (z 5)^2 <
1.34^2`. -/
theorem pin_axis_fhbM0 (cfg : RestFormulaCfg) (y1Hi : ℝ) (k : Fin 6) (hk : k = 2 ∨ k = 3 ∨ k = 4)
    (a b : Fin 6 → ℝ) (hdom : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → RestCornerDom
      z)
    (hlm : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → ∀ i : Fin 6,
      if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i)
    (hgt : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → a k < z k → cfg.lmMask k = false
      → 2 * h0 < z k)
    (hface : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → z k = a k →
      0 < restGamma4F cfg z ∨ yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2 ∨
        etaAtEdgeLengths y1Hi (z 1) (z 5) ^ 2 < 1.34 ^ 2)
    (hbulk : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → a k < z k →
      0 < restGamma4F cfg z ∨ 0 < restDerivTarget k cfg z ∨
        yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2 ∨
          etaAtEdgeLengths y1Hi (z 1) (z 5) ^ 2 < 1.34 ^ 2)
    (x : Fin 6 → ℝ) (hx : ∀ i : Fin 6, a i ≤ x i ∧ x i ≤ b i) :
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 ∨
      etaAtEdgeLengths y1Hi (x 1) (x 5) ^ 2 < 1.34 ^ 2 := by
  have hk1 : (1 : Fin 6) ≠ k := by rcases hk with rfl | rfl | rfl <;> decide
  have hk5 : (5 : Fin 6) ≠ k := by rcases hk with rfl | rfl | rfl <;> decide
  have hres := pin_axis_down_left k cfg (c_const := 0) (a := a) (b := b)
    (G := fun z => yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2 ∨
      etaAtEdgeLengths y1Hi (z 1) (z 5) ^ 2 <
      1.34 ^ 2)
    (fun z hz i => by linarith [((hdom z hz).2.2.1 i).1])
    (fun z hz => (hdom z hz).2.2.2) hlm hgt
    (fun y z hzy hyb heq hGz => by
      rcases hGz with hR | hE
      · exact Or.inl (rad2Gt2_downward (hdom y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩))
          (hdom z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)) (fun i => (hzy i).2) hR)
      · exact Or.inr (by rw [← heq 1 hk1, ← heq 5 hk5]; exact hE))
    (fun z hz hzk => by simpa only [add_zero] using hface z hz hzk)
    (fun z hz hltk => by
      rcases hbulk z hz hltk with hF | hD | hR | hE
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr hD)
      · exact Or.inr (Or.inl (Or.inl hR))
      · exact Or.inr (Or.inl (Or.inr hE)))
    x hx
  simpa only [add_zero] using hres

/-- Universal `Z2_15_24` 2D `{2, 4}` + `4`-pin closer on a `y1 = y1c` face with fixed `y1Hi` in
`eta_y y1Hi a2 a6 ^ 2 < 1.34 ^ 2` AND a `Z2`-symmetric predicate `P a2 a6` (carrying
`¬ (a2 ≤ 2.105 ∧ a6 ≤ 2.105)` for `OUTER` or `a2 ≤ 2.105 ∧ a6 ≤ 2.105` for `INNER`!). -/
theorem close_z2_35_4_fhbM0 (cfg : RestFormulaCfg) (y1Hi : ℝ) (P : ℝ → ℝ → Prop)
    (hP_sym : ∀ a2 a6, P a2 a6 → P a6 a2)
    (_hlm_z2 : ∀ i : Fin 6, cfg.lmMask (cOxIdx3 i) = cfg.lmMask i)
    (hlm2 : cfg.lmMask 2 = true) (hlm4 : cfg.lmMask 4 = true)
    (y1c y2 y3 y4 y5 y6 lo4 : ℝ)
    (h1l : 2.4635 ≤ y1c) (h1h : y1c ≤ 2.6508)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4lo2 : 2 ≤ lo4) (h4l : lo4 ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hPy : P y2 y6)
    (hlm_pt : ∀ a2 a3 a4 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      lo4 ≤ a4 → a4 ≤ y4 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      ∀ i : Fin 6, if cfg.lmMask i then vec6 y1c a2 a3 a4 a5 a6 i ≤ 2 * h0 else 2 * h0 ≤ vec6 y1c a2
        a3 a4 a5 a6 i)
    (hgt4 : ∀ b4 : ℝ, lo4 < b4 → b4 ≤ y4 → cfg.lmMask 3 = false → 2 * h0 < b4)
    (hface4 : ∀ a2 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus → P a2 a6 →
      0 < restGamma4F cfg (vec6 y1c a2 2 lo4 2 a6) ∨
      yOfX rad2X y1c a2 2 lo4 2 a6 > 2 ∨ etaAtEdgeLengths y1Hi a2 a6 ^ 2 < 1.34 ^ 2)
    (hs3 : ∀ a2 b4 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → lo4 < b4 → b4 ≤ y4 → 2 ≤ a6 → a6 ≤ 2 * hminus
      → P a2 a6 →
      0 < restGamma4F cfg (vec6 y1c a2 2 b4 2 a6) ∨ 0 < restDerivTarget 3 cfg (vec6 y1c a2 2 b4 2
        a6) ∨
      yOfX rad2X y1c a2 2 b4 2 a6 > 2 ∨ etaAtEdgeLengths y1Hi a2 a6 ^ 2 < 1.34 ^ 2)
    (hs2 : ∀ a2 b5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 < b5 → b5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 *
      hminus → P a2 a6 →
      0 < restGamma4F cfg (vec6 y1c a2 2 y4 b5 a6) ∨ 0 < restDerivTarget 4 cfg (vec6 y1c a2 2 y4 b5
        a6) ∨
      yOfX rad2X y1c a2 2 y4 b5 a6 > 2 ∨ etaAtEdgeLengths y1Hi a2 a6 ^ 2 < 1.34 ^ 2)
    (hs1 : ∀ b3 b5 : ℝ, 2 < b3 → b3 ≤ y3 → 2 < b5 → b5 ≤ y5 →
      0 < restGamma4F cfg (vec6 y1c y2 b3 y4 b5 y6) ∨
      (∃ k ∈ ({2, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1c y2 b3 y4 b5 y6)) ∨
      yOfX rad2X y1c y2 b3 y4 b5 y6 > 2 ∨ etaAtEdgeLengths y1Hi y2 y6 ^ 2 < 1.34 ^ 2) :
    0 < restGamma4F cfg (vec6 y1c y2 y3 y4 y5 y6) ∨
      yOfX rad2X y1c y2 y3 y4 y5 y6 > 2 ∨ etaAtEdgeLengths y1Hi y2 y6 ^ 2 < 1.34 ^ 2 := by
  have hdom_mk : ∀ a2 a3 a4 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      lo4 ≤ a4 → a4 ≤ y4 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      RestCornerDom (vec6 y1c a2 a3 a4 a5 a6) := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h
        ha5l ha5h ha6l ha6h =>
    restCornerDom_of_bounds h1l h1h (fun i => by
      fin_cases i <;> simp [vec6] <;> constructor <;>
        linarith [two_hminus_le_sqrt8, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  -- Step A: y3 = 2, y5 = 2 for any (a2, a6) satisfying P a2 a6
  have hA : ∀ a2 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus → P a2 a6 →
      0 < restGamma4F cfg (vec6 y1c a2 2 y4 2 a6) ∨
      yOfX rad2X y1c a2 2 y4 2 a6 > 2 ∨ etaAtEdgeLengths y1Hi a2 a6 ^ 2 < 1.34 ^ 2 := by
    intro a2 a6 ha2l ha2h ha6l ha6h hPa
    have hEqz : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, vec6 y1c a2 2 lo4 2 a6 i ≤ z i ∧ z i ≤ vec6 y1c a2 2
      y4 2 a6 i) →
        z = vec6 y1c a2 2 (z 3) 2 a6 := fun z hz => by
      funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp only [vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
    exact pin_axis_fhbM0 cfg y1Hi 3 (Or.inr (Or.inl rfl))
      (vec6 y1c a2 2 lo4 2 a6) (vec6 y1c a2 2 y4 2 a6)
      (fun z hz => by rw [hEqz z hz]; exact hdom_mk a2 2 (z 3) 2 a6 ha2l ha2h le_rfl (by linarith
        [nb17_two_hminus_bounds.1]) (hz 3).1 (hz 3).2 le_rfl (by linarith
        [nb17_two_hminus_bounds.1]) ha6l ha6h)
      (fun z hz => by rw [hEqz z hz]; exact hlm_pt a2 2 (z 3) 2 a6 ha2l ha2h le_rfl (by linarith
        [nb17_two_hminus_bounds.1]) (hz 3).1 (hz 3).2 le_rfl (by linarith
        [nb17_two_hminus_bounds.1]) ha6l ha6h)
      (fun z hz hlt hlm3 => hgt4 (z 3) hlt (hz 3).2 hlm3)
      (fun z hz hz3 => by rw [hEqz z hz, hz3]; exact hface4 a2 a6 ha2l ha2h ha6l ha6h hPa)
      (fun z hz hlt => by
        rw [hEqz z hz]
        exact hs3 a2 (z 3) a6 ha2l ha2h hlt (hz 3).2 ha6l ha6h hPa)
      (vec6 y1c a2 2 y4 2 a6) (fun i => by fin_cases i <;> simp [vec6, h4l])
  -- Step B: y3 = 2, arbitrary b5 ∈ [2, 2*hminus], any (a2, a6) satisfying P a2 a6
  have hB : ∀ a2 b5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ b5 → b5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 *
    hminus → P a2 a6 →
      0 < restGamma4F cfg (vec6 y1c a2 2 y4 b5 a6) ∨
      yOfX rad2X y1c a2 2 y4 b5 a6 > 2 ∨ etaAtEdgeLengths y1Hi a2 a6 ^ 2 < 1.34 ^ 2 := by
    intro a2 b5 a6 ha2l ha2h hb5l hb5h ha6l ha6h hPa
    have hEqz : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, vec6 y1c a2 2 y4 2 a6 i ≤ z i ∧ z i ≤ vec6 y1c a2 2
      y4 b5 a6 i) →
        z = vec6 y1c a2 2 y4 (z 4) a6 := fun z hz => by
      funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp only [vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
    exact pin_axis_fhbM0 cfg y1Hi 4 (Or.inr (Or.inr rfl))
      (vec6 y1c a2 2 y4 2 a6) (vec6 y1c a2 2 y4 b5 a6)
      (fun z hz => by rw [hEqz z hz]; exact hdom_mk a2 2 y4 (z 4) a6 ha2l ha2h le_rfl (by linarith
        [nb17_two_hminus_bounds.1]) h4l le_rfl (hz 4).1 (le_trans (hz 4).2 hb5h) ha6l ha6h)
      (fun z hz => by rw [hEqz z hz]; exact hlm_pt a2 2 y4 (z 4) a6 ha2l ha2h le_rfl (by linarith
        [nb17_two_hminus_bounds.1]) h4l le_rfl (hz 4).1 (le_trans (hz 4).2 hb5h) ha6l ha6h)
      (fun _ _ _ h => by rw [hlm4] at h; cases h)
      (fun z hz hz4 => by rw [hEqz z hz, hz4]; exact hA a2 a6 ha2l ha2h ha6l ha6h hPa)
      (fun z hz hlt => by
        rw [hEqz z hz]
        exact hs2 a2 (z 4) a6 ha2l ha2h hlt (le_trans (hz 4).2 hb5h) ha6l ha6h hPa)
      (vec6 y1c a2 2 y4 b5 a6) (fun i => by fin_cases i <;> simp [vec6, hb5l])
  -- Step B': y5 = 2, arbitrary b3 ∈ [2, 2*hminus] by cOxIdx3 mirror of hB!
  have hB' : ∀ b3 : ℝ, 2 ≤ b3 → b3 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1c y2 b3 y4 2 y6) ∨
      yOfX rad2X y1c y2 b3 y4 2 y6 > 2 ∨ etaAtEdgeLengths y1Hi y2 y6 ^ 2 < 1.34 ^ 2 := by
    intro b3 hb3l hb3h
    have heq : permAct cOxIdx3 (vec6 y1c y2 b3 y4 2 y6) = vec6 y1c y6 2 y4 b3 y2 := by
      funext i; fin_cases i <;> rfl
    rcases hB y6 b3 y2 h6l h6h hb3l hb3h h2l h2h (hP_sym y2 y6 hPy) with hF | hR | hE
    · rw [← heq, restGamma4F_perm_V4 cfg cOxIdx3 (Or.inr (Or.inr rfl))] at hF; exact Or.inl hF
    · have := (v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1c y2 b3 y4 2 y6)).2.1
      simp only [permAct, cOxIdx3, vec6] at this; exact Or.inr (Or.inl (by linarith))
    · rw [eta_symm_fhb] at hE; exact Or.inr (Or.inr hE)
  -- Step C: 2D downward Fermat on S = {2, 4} over [2, y3] × [2, y5]!
  let lo : Fin 6 → ℝ := vec6 y1c y2 2 y4 2 y6
  let hi : Fin 6 → ℝ := vec6 y1c y2 y3 y4 y5 y6
  have hEqz : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, lo i ≤ z i ∧ z i ≤ hi i) → z = vec6 y1c y2 (z 2) y4 (z
    4) y6 := fun z hz => by
    funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | rfl | (simp only [lo, hi, vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
  exact pos_of_downward_fermat_left (S := {2, 4}) (a := lo) (b := hi)
    (G := fun z => yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2 ∨
      etaAtEdgeLengths y1Hi (z 1) (z 5) ^ 2 <
      1.34 ^ 2)
    (restGamma4F_continuousOn cfg
      (fun z hz i => by
        have hdomz := hdom_mk y2 (z 2) y4 (z 4) y6 h2l h2h (hz 2 (Set.mem_univ 2)).1 (le_trans (hz 2
          (Set.mem_univ 2)).2 h3h)
          h4l le_rfl (hz 4 (Set.mem_univ 4)).1 (le_trans (hz 4 (Set.mem_univ 4)).2 h5h) h6l h6h
        rw [hEqz z (fun j => hz j (Set.mem_univ j))]; linarith [(hdomz.2.2.1 i).1])
      (fun z hz => by
        rw [hEqz z (fun j => hz j (Set.mem_univ j))]
        exact (hdom_mk y2 (z 2) y4 (z 4) y6 h2l h2h (hz 2 (Set.mem_univ 2)).1 (le_trans (hz 2
          (Set.mem_univ 2)).2 h3h)
          h4l le_rfl (hz 4 (Set.mem_univ 4)).1 (le_trans (hz 4 (Set.mem_univ 4)).2 h5h) h6l
            h6h).2.2.2))
    (fun y z hzy hyb heq hGz => by
      have hdom_y := hdom_mk y2 (y 2) y4 (y 4) y6 h2l h2h (le_trans (hzy 2).1 (hzy 2).2) (le_trans
        (hyb 2) h3h)
        h4l le_rfl (le_trans (hzy 4).1 (hzy 4).2) (le_trans (hyb 4) h5h) h6l h6h
      have hdom_z := hdom_mk y2 (z 2) y4 (z 4) y6 h2l h2h (hzy 2).1 (le_trans (le_trans (hzy 2).2
        (hyb 2)) h3h)
        h4l le_rfl (hzy 4).1 (le_trans (le_trans (hzy 4).2 (hyb 4)) h5h) h6l h6h
      have hyeq := hEqz y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩)
      have hzeq := hEqz z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)
      rcases hGz with hR | hE
      · exact Or.inl (rad2Gt2_downward (by rwa [hyeq]) (by rwa [hzeq]) (fun i => (hzy i).2) hR)
      · exact Or.inr (by rw [← heq 1 (by decide), ← heq 5 (by decide)]; exact hE))
    (fun k hk z hz hzk => by
      rw [hEqz z hz]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp only [lo, vec6] at hzk
        rw [hzk]
        exact hB y2 (z 4) y6 h2l h2h (hz 4).1 (le_trans (hz 4).2 h5h) h6l h6h hPy
      · dsimp only [lo, vec6] at hzk
        rw [hzk]
        exact hB' (z 2) (hz 2).1 (le_trans (hz 2).2 h3h))
    (fun z hz hgt => by
      rw [hEqz z hz]
      have hdomz := hdom_mk y2 (z 2) y4 (z 4) y6 h2l h2h (hz 2).1 (le_trans (hz 2).2 h3h)
        h4l le_rfl (hz 4).1 (le_trans (hz 4).2 h5h) h6l h6h
      rcases hs1 (z 2) (z 4) (hgt 2 (by simp)) (hz 2).2 (hgt 4 (by simp)) (hz 4).2 with hF | ⟨k, hk,
        hD⟩ | hR | hE
      · exact Or.inl hF
      · right; right
        have hlmk : cfg.lmMask k = true := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hlm2
          · exact hlm4
        refine ⟨k, hk, restDerivTarget k cfg (vec6 y1c y2 (z 2) y4 (z 4) y6) / Real.sqrt (deltaXY
          (vec6 y1c y2 (z 2) y4 (z 4) y6)), ?_, ?_⟩
        · exact restGamma4F_hasDerivWithinAt_axis k cfg _
            (fun i => by linarith [(hdomz.2.2.1 i).1]) hdomz.2.2.2
            (hlm_pt y2 (z 2) y4 (z 4) y6 h2l h2h (hz 2).1 (le_trans (hz 2).2 h3h)
              h4l le_rfl (hz 4).1 (le_trans (hz 4).2 h5h) h6l h6h)
            (fun h => by rw [hlmk] at h; cases h)
        · exact div_pos hD (Real.sqrt_pos.mpr hdomz.2.2.2)
      · exact Or.inr (Or.inl (Or.inl hR))
      · exact Or.inr (Or.inl (Or.inr hE)))
    (vec6 y1c y2 y3 y4 y5 y6) (fun i => by fin_cases i <;> simp [lo, hi, vec6, h3l, h5l])

end Kepler.Nli.RestCompact.FhbM0
