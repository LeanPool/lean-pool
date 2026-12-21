/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.BoxBase
public import LeanPool.Kepler.Nli.Engines.OxCompact.PJet96Sound
public import LeanPool.Kepler.Nli.Kernels.TextBridges.OxV4Bridge
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks5

/-!
# Core Sound

Kepler.Nli.Engines.OxCompact.CoreSound — Zero-`TaylorSecond` / Zero-`TaylorCert` Soundness
& Root-Box Bridge for `OxCompact.Core` (lane `kepler2-taylor-extinct-w1-w4-w6-w1`).

Directly connects pure-`Init` `OxCompact.Core` (`OxI.*` + `SymK2.*`) to:
1. `OxCompact.BoxBase` (exact `qrVal`, `CBox6.mem`, `FoldI`, `evalOxFun6I`, `oxGenFCfg`, 6 Ox tag-7
bounds).
2. `OxCompact.PJet96Sound` (native `2^-96` SymK2 soundness `pCheckFuseSymK2S_pos_gen`).
3. `OxRootCond` & `oxRootCond_of_checkOxRootB` on `Core.OxDebtCfg` / `Core.CBox6`.

ZERO `TaylorSecond` / ZERO `TaylorCert` / ZERO `OxIsland.{Bridge,Simulate,Fuse}` imports!
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact

open Kepler.Text
open Kepler.Nli.Engines.OxCompact.PJet96


/-! ## 0. Local `atn2` → `arctan` & `dihY` → `arctan` bridge (0 `Taylor*`) -/

private theorem ox_atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · have hBA : 0 < B / A := div_pos hb2 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_pos hBA]; ring
  · have hBA : B / A < 0 := div_neg_of_neg_of_pos hb3 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_neg hBA]; ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb
    rw [hB, abs_zero] at hle; linarith

theorem dihY_eq_atn {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hΔ : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan
        ((-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) *
          (Real.sqrt (4 * (y1 * y1) *
            deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹) := by
  have h1' : 0 < y1 * y1 := mul_self_pos.mpr (ne_of_gt h1)
  have hA : 0 < 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    :=
    mul_pos (by linarith) hΔ
  have hx : 0 < Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
    (y6 * y6)) :=
    Real.sqrt_pos.mpr hA
  change dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = _
  unfold dihXf
  rw [ox_atn2_eq_arctan hx]; simp only [div_eq_mul_inv]

/-! ## 1. Direct `2^-96` SymK2 Positivity on `CBox6` (0 `TaylorCert`) -/

theorem isOxTag_of_le7_or_11 {op : Nat} (h : op ≤ 7 ∨ op = 11) : isOxTag op := by
  unfold isOxTag
  rcases h with h7 | h11
  · omega
  · omega

/-- Direct `2^-96` SymK2 positivity on `CBox6` for `oxLit7P` and `evalOxFun6I`. -/
theorem pCheckFuseSymK2S_pos_ox {lo hi : Fin 6 → OxI.QR} {cert : OxI.NLICert 6}
    {wp : Fin 6 → OxI.PInt} {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB lo hi = true)
    (hcq : ∀ i : Fin 6, cert.cq i = qrMid (lo i) (hi i))
    (hwp : ∀ i : Fin 6, (qrVal (qrRad (lo i) (hi i)) : ℝ) ≤ pintR (wp i))
    (hvocab : ∀ nd ∈ cert.nodes, nd.op ≤ 7 ∨ nd.op = 11)
    (hfoldF : FoldI evalOxFun6I cert.nodes [] = some (ff :: fs))
    (hcheck : SymK2.pCheckFuseSymK2S oxLit7P wp cert = true) :
    ∀ x, (⟨lo, hi⟩ : CBox6).mem x → 0 < ff x := by
  have hle : ∀ i : Fin 6, qrVal (lo i) ≤ qrVal (hi i) := fun i =>
    (qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))
  let c : Fin 6 → ℝ := fun i => (qrVal (qrMid (lo i) (hi i)) : ℝ)
  let wR : Fin 6 → ℝ := fun i => (qrVal (qrRad (lo i) (hi i)) : ℝ)
  have hw0 : ∀ i : Fin 6, 0 ≤ wR i := by
    intro i
    change (0 : ℝ) ≤ (qrVal (qrRad (lo i) (hi i)) : ℝ)
    rw [qrRad_val]; push_cast
    have hR : (qrVal (lo i) : ℝ) ≤ (qrVal (hi i) : ℝ) := by exact_mod_cast hle i
    linarith
  have hpos := pCheckFuseSymK2S_pos_gen (c := c) (wR := wR) (wp := wp)
    hw0 hwp lit7Sound_oxLit7P
    (fun i => by simp only [c, hcq i])
    (fun nd hnd => isOxTag_of_le7_or_11 (hvocab nd hnd))
    hfoldF hcheck
  intro x hx
  refine hpos x fun i => ?_
  have hxi := hx i
  have hlo : (qrVal (lo i) : ℝ) ≤ x i := hxi.1
  have hhi : x i ≤ (qrVal (hi i) : ℝ) := hxi.2
  change |x i - (qrVal (qrMid (lo i) (hi i)) : ℝ)| ≤ (qrVal (qrRad (lo i) (hi i)) : ℝ)
  rw [qrMid_val, qrRad_val]; push_cast
  rw [abs_le]; constructor <;> linarith

/-- Specialization of `pCheckFuseSymK2S_pos_ox` to a `CompactLeaf` with `wpOfLeaf lf`. -/
theorem pCheckFuseSymK2S_pos_leaf {lf : CompactLeaf} {cert : OxI.NLICert 6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB lf.lo lf.hi = true)
    (hcq : ∀ i : Fin 6, cert.cq i = qrMid (lf.lo i) (lf.hi i))
    (hvocab : ∀ nd ∈ cert.nodes, nd.op ≤ 7 ∨ nd.op = 11)
    (hfoldF : FoldI evalOxFun6I cert.nodes [] = some (ff :: fs))
    (hcheck : SymK2.pCheckFuseSymK2S oxLit7P (wpOfLeaf lf) cert = true) :
    ∀ x, (⟨lf.lo, lf.hi⟩ : CBox6).mem x → 0 < ff x :=
  pCheckFuseSymK2S_pos_ox hv hcq (fun i => qrVal_le_packQRup (qrRad (lf.lo i) (lf.hi i)))
    hvocab hfoldF hcheck

/-! ## 2. Generic Root-Box Soundness (`checkOxRootB` on `Core.OxDebtCfg` / `Core.CBox6`) -/

/-- Analytic root-box side-conditions needed by `ShapeBank` for all 6 dihedrals. -/
structure OxRootCond (cfg : OxDebtCfg) (root : CBox6) : Prop where
  delta_ge50 : ∀ x, root.mem x → (50 : ℝ) ≤ deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
    (x 4 * x 4) (x 5 * x 5)
  coord_pos : ∀ x, root.mem x → ∀ i : Fin 6, (0 : ℝ) < x i
  coord_ge2 : ∀ x, root.mem x → ∀ i : Fin 6, (2 : ℝ) ≤ x i
  lm_ok : ∀ x, root.mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
  shift_ok : ∀ x, root.mem x → ∀ k : Nat, k < 6 →
    let (i1, i2, i3, i4, i5, i6) := dihPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    (-(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)))
      *
      (2 * p i1 * Real.sqrt (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5
        * x 5)))⁻¹ < 1

private theorem dX4_fac_real (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 =
      -(x3 - x5) * (x2 - x6) + x1 * (x2 + x3 + x5 + x6 - x1 - 2 * x4) := by
  unfold deltaX4; ring

private theorem dX4LowerQR_sound {root : CBox6}
    (hlo2 : ∀ i : Fin 6, (2 : ℚ) ≤ qrVal (root.lo i))
    (k : Nat) (x : Fin 6 → ℝ) (hx : root.mem x) :
    let (i1, i2, i3, i4, i5, i6) := dihPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    (qrVal (dX4LowerQR root k) : ℝ) ≤
      deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) :=
        by
  have hsq : ∀ j : Nat,
      (0 : ℝ) ≤ (qrVal (if h : j < 6 then (root.lo ⟨j, h⟩).mul (root.lo ⟨j, h⟩) else OxI.dZero) : ℝ)
        ∧
      (qrVal (if h : j < 6 then (root.lo ⟨j, h⟩).mul (root.lo ⟨j, h⟩) else OxI.dZero) : ℝ) ≤
        (if h : j < 6 then x ⟨j, h⟩ else 0) * (if h : j < 6 then x ⟨j, h⟩ else 0) ∧
      (if h : j < 6 then x ⟨j, h⟩ else 0) * (if h : j < 6 then x ⟨j, h⟩ else 0) ≤
        (qrVal (if h : j < 6 then (root.hi ⟨j, h⟩).mul (root.hi ⟨j, h⟩) else OxI.dZero) : ℝ) := by
    intro j
    by_cases h : j < 6
    · simp only [h, ↓reduceDIte, qrVal_mul, Rat.cast_mul]
      have hlo : (qrVal (root.lo ⟨j, h⟩) : ℝ) ≤ x ⟨j, h⟩ := (hx ⟨j, h⟩).1
      have hhi : x ⟨j, h⟩ ≤ (qrVal (root.hi ⟨j, h⟩) : ℝ) := (hx ⟨j, h⟩).2
      have h2 : (2 : ℝ) ≤ (qrVal (root.lo ⟨j, h⟩) : ℝ) := by exact_mod_cast hlo2 ⟨j, h⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · simp only [h, ↓reduceDIte, qrVal_dZero, Rat.cast_zero, mul_zero]
      exact ⟨le_rfl, le_rfl, le_rfl⟩
  dsimp only [dX4LowerQR]
  generalize hp : dihPerm k = tup
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  dsimp only
  rw [dX4_fac_real]
  obtain ⟨h10, h1l, h1h⟩ := hsq i1
  obtain ⟨_, h2l, h2h⟩ := hsq i2
  obtain ⟨_, h3l, h3h⟩ := hsq i3
  obtain ⟨_, h4l, h4h⟩ := hsq i4
  obtain ⟨_, h5l, h5h⟩ := hsq i5
  obtain ⟨_, h6l, h6h⟩ := hsq i6
  set xl1 := if h : i1 < 6 then (root.lo ⟨i1, h⟩).mul (root.lo ⟨i1, h⟩) else OxI.dZero
  set xh1 := if h : i1 < 6 then (root.hi ⟨i1, h⟩).mul (root.hi ⟨i1, h⟩) else OxI.dZero
  set xl2 := if h : i2 < 6 then (root.lo ⟨i2, h⟩).mul (root.lo ⟨i2, h⟩) else OxI.dZero
  set xh2 := if h : i2 < 6 then (root.hi ⟨i2, h⟩).mul (root.hi ⟨i2, h⟩) else OxI.dZero
  set xl3 := if h : i3 < 6 then (root.lo ⟨i3, h⟩).mul (root.lo ⟨i3, h⟩) else OxI.dZero
  set xh3 := if h : i3 < 6 then (root.hi ⟨i3, h⟩).mul (root.hi ⟨i3, h⟩) else OxI.dZero
  set xh4 := if h : i4 < 6 then (root.hi ⟨i4, h⟩).mul (root.hi ⟨i4, h⟩) else OxI.dZero
  set xl5 := if h : i5 < 6 then (root.lo ⟨i5, h⟩).mul (root.lo ⟨i5, h⟩) else OxI.dZero
  set xh5 := if h : i5 < 6 then (root.hi ⟨i5, h⟩).mul (root.hi ⟨i5, h⟩) else OxI.dZero
  set xl6 := if h : i6 < 6 then (root.lo ⟨i6, h⟩).mul (root.lo ⟨i6, h⟩) else OxI.dZero
  set xh6 := if h : i6 < 6 then (root.hi ⟨i6, h⟩).mul (root.hi ⟨i6, h⟩) else OxI.dZero
  set X1 := (if h : i1 < 6 then x ⟨i1, h⟩ else 0) * (if h : i1 < 6 then x ⟨i1, h⟩ else 0)
  set X2 := (if h : i2 < 6 then x ⟨i2, h⟩ else 0) * (if h : i2 < 6 then x ⟨i2, h⟩ else 0)
  set X3 := (if h : i3 < 6 then x ⟨i3, h⟩ else 0) * (if h : i3 < 6 then x ⟨i3, h⟩ else 0)
  set X4 := (if h : i4 < 6 then x ⟨i4, h⟩ else 0) * (if h : i4 < 6 then x ⟨i4, h⟩ else 0)
  set X5 := (if h : i5 < 6 then x ⟨i5, h⟩ else 0) * (if h : i5 < 6 then x ⟨i5, h⟩ else 0)
  set X6 := (if h : i6 < 6 then x ⟨i6, h⟩ else 0) * (if h : i6 < 6 then x ⟨i6, h⟩ else 0)
  set aMax := (xh3.sub xl5).max (xh5.sub xl3)
  set bMax := (xh2.sub xl6).max (xh6.sub xl2)
  set linLo := (((((xl2.add xl3).add xl5).add xl6).sub xh1).sub ((⟨2, 0⟩ : OxI.QR).mul xh4))
  have ha_abs : |X3 - X5| ≤ (qrVal aMax : ℝ) := by
    have ha1 : X3 - X5 ≤ (qrVal (xh3.sub xl5) : ℝ) := by
      simp only [qrVal_sub, Rat.cast_sub]; linarith
    have ha2 : -(X3 - X5) ≤ (qrVal (xh5.sub xl3) : ℝ) := by
      simp only [qrVal_sub, Rat.cast_sub]; linarith
    have hm : (qrVal aMax : ℝ) = max (qrVal (xh3.sub xl5) : ℝ) (qrVal (xh5.sub xl3) : ℝ) := by
      simp only [aMax, qrVal_max]; exact_mod_cast rfl
    rw [hm, abs_le]; constructor
    · linarith [le_max_right (qrVal (xh3.sub xl5) : ℝ) (qrVal (xh5.sub xl3) : ℝ)]
    · exact le_trans ha1 (le_max_left _ _)
  have hb_abs : |X2 - X6| ≤ (qrVal bMax : ℝ) := by
    have hb1 : X2 - X6 ≤ (qrVal (xh2.sub xl6) : ℝ) := by
      simp only [qrVal_sub, Rat.cast_sub]; linarith
    have hb2 : -(X2 - X6) ≤ (qrVal (xh6.sub xl2) : ℝ) := by
      simp only [qrVal_sub, Rat.cast_sub]; linarith
    have hm : (qrVal bMax : ℝ) = max (qrVal (xh2.sub xl6) : ℝ) (qrVal (xh6.sub xl2) : ℝ) := by
      simp only [bMax, qrVal_max]; exact_mod_cast rfl
    rw [hm, abs_le]; constructor
    · linarith [le_max_right (qrVal (xh2.sub xl6) : ℝ) (qrVal (xh6.sub xl2) : ℝ)]
    · exact le_trans hb1 (le_max_left _ _)
  have hprod : -((qrVal aMax : ℝ) * (qrVal bMax : ℝ)) ≤ -(X3 - X5) * (X2 - X6) := by
    have h1 : |(X3 - X5) * (X2 - X6)| ≤ (qrVal aMax : ℝ) * (qrVal bMax : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul ha_abs hb_abs (abs_nonneg _) (le_trans (abs_nonneg _) ha_abs)
    have h2 := (abs_le.mp h1).2
    linarith
  have hlin : (qrVal linLo : ℝ) ≤ X2 + X3 + X5 + X6 - X1 - 2 * X4 := by
    simp only [linLo, qrVal_sub, qrVal_add, qrVal_mul]
    rw [show qrVal (⟨2, 0⟩ : OxI.QR) = 2 by norm_num [qrVal]]
    push_cast; linarith
  have hx1_mul :
      (qrVal (if OxI.dZero.le linLo then xl1.mul linLo else xh1.mul linLo) : ℝ) ≤
        X1 * (X2 + X3 + X5 + X6 - X1 - 2 * X4) := by
    have hX1nn : 0 ≤ X1 := le_trans h10 h1l
    split_ifs with hc
    · simp only [qrVal_mul, Rat.cast_mul]
      have hln : (0 : ℝ) ≤ (qrVal linLo : ℝ) := by
        have h := (qrVal_le _ _).mp hc
        rw [qrVal_dZero] at h; exact_mod_cast h
      nlinarith
    · simp only [qrVal_mul, Rat.cast_mul]
      have hln : (qrVal linLo : ℝ) ≤ 0 := by
        have hf : ¬ (0 : ℚ) ≤ qrVal linLo := fun h =>
          hc ((qrVal_le _ _).mpr (by rwa [qrVal_dZero]))
        exact_mod_cast le_of_lt (lt_of_not_ge hf)
      nlinarith
  simp only [qrVal_add, qrVal_neg, qrVal_mul]
  push_cast
  linarith

theorem oxRootCond_of_checkOxRootB (cfg : OxDebtCfg) (root : CBox6)
    (h : checkOxRootB cfg root = true) : OxRootCond cfg root := by
  unfold checkOxRootB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_hval, h0lo⟩, h0hi⟩, hcoords⟩, hshifts⟩ := h
  have hlo2 : ∀ i : Fin 6, (2 : ℚ) ≤ qrVal (root.lo i) := by
    intro i
    have hq := (qrVal_le _ _).mp (hcoords i (List.mem_finRange i)).1.1
    rwa [show qrVal (⟨2, 0⟩ : OxI.QR) = 2 by norm_num [qrVal]] at hq
  have hhiU : ∀ i : Fin 6, qrVal (root.hi i) ≤ (28284 : ℚ) / 10000 := by
    intro i
    have hq := (qrVal_le _ _).mp (hcoords i (List.mem_finRange i)).1.2
    rwa [show qrVal (⟨28284, 9999⟩ : OxI.QR) = (28284 : ℚ) / 10000 by norm_num [qrVal]] at hq
  have hdelta : ∀ x, root.mem x → (50 : ℝ) ≤ deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
    (x 4 * x 4) (x 5 * x 5) := by
    intro x hx
    have h0l : (2463 / 1000 : ℝ) ≤ x 0 := by
      have hq := (qrVal_le _ _).mp h0lo
      rw [show qrVal (⟨2463, 999⟩ : OxI.QR) = (2463 : ℚ) / 1000 by norm_num [qrVal]] at hq
      have hq' : (((2463 : ℚ) / 1000 : ℚ) : ℝ) ≤ (qrVal (root.lo 0) : ℝ) := by exact_mod_cast hq
      push_cast at hq'; exact le_trans hq' (hx 0).1
    have h0h : x 0 ≤ (26508 / 10000 : ℝ) := by
      have hq := (qrVal_le _ _).mp h0hi
      rw [show qrVal (⟨26508, 9999⟩ : OxI.QR) = (26508 : ℚ) / 10000 by norm_num [qrVal]] at hq
      have hq' : (qrVal (root.hi 0) : ℝ) ≤ (((26508 : ℚ) / 10000 : ℚ) : ℝ) := by exact_mod_cast hq
      push_cast at hq'; exact le_trans (hx 0).2 hq'
    have hsq_b : ∀ i : Fin 6, (4 : ℝ) ≤ x i * x i ∧ x i * x i ≤ (8 : ℝ) := by
      intro i
      have hl : (2 : ℝ) ≤ x i := le_trans (by exact_mod_cast hlo2 i) (hx i).1
      have hhi' : (qrVal (root.hi i) : ℝ) ≤ (((28284 : ℚ) / 10000 : ℚ) : ℝ) := by
        exact_mod_cast hhiU i
      push_cast at hhi'
      have hh : x i ≤ (28284 / 10000 : ℝ) := le_trans (hx i).2 hhi'
      exact ⟨by nlinarith, by nlinarith⟩
    exact Kepler.NliBanks5.dX_box_ge_wide _ _ _ _ _ _
      (by nlinarith) (by nlinarith)
      (hsq_b 1).1 (hsq_b 1).2 (hsq_b 2).1 (hsq_b 2).2
      (hsq_b 3).1 (hsq_b 3).2 (hsq_b 4).1 (hsq_b 4).2
      (hsq_b 5).1 (hsq_b 5).2
  refine ⟨hdelta, ?_, ?_, ?_, ?_⟩
  · intro x hx i
    have hl : (2 : ℝ) ≤ x i := le_trans (by exact_mod_cast hlo2 i) (hx i).1
    linarith
  · intro x hx i
    exact le_trans (by exact_mod_cast hlo2 i) (hx i).1
  · intro x hx i
    have hlm := (hcoords i (List.mem_finRange i)).2
    have h2h0 : (2 * h0 : ℝ) = (qrVal (⟨63, 24⟩ : OxI.QR) : ℝ) := by
      rw [show qrVal (⟨63, 24⟩ : OxI.QR) = (63 : ℚ) / 25 by norm_num [qrVal]]
      unfold h0; norm_num
    rw [h2h0]
    by_cases hm : cfg.lmMask i = true
    · simp only [hm, ite_true] at hlm ⊢
      exact le_trans (hx i).2 (by exact_mod_cast (qrVal_le _ _).mp hlm)
    · simp only [hm, Bool.false_eq_true, ite_false] at hlm ⊢
      exact le_trans (by exact_mod_cast (qrVal_le _ _).mp hlm) (hx i).1
  · intro x hx k hk
    have hsh := hshifts k (List.mem_range.mpr hk)
    unfold checkDihShiftOKB at hsh
    have hd4 := dX4LowerQR_sound hlo2 k x hx
    generalize hperm : dihPerm k = tup at hsh hd4 ⊢
    rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
    dsimp only at hsh hd4 ⊢
    have hi1 : i1 < 6 := by
      have hfirst : (dihPerm k).1 = i1 := congrArg Prod.fst hperm
      rw [← hfirst]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 => decide
      | _ + 6 => omega
    have hD50 := hdelta x hx
    have hp1_ge2 : (2 : ℝ) ≤ x ⟨i1, hi1⟩ := le_trans (by exact_mod_cast hlo2 ⟨i1, hi1⟩) (hx ⟨i1,
      hi1⟩).1
    have hDpos : (0 : ℝ) < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 *
      x 5) := by linarith
    have hden_pos : (0 : ℝ) < 2 * (if h : i1 < 6 then x ⟨i1, h⟩ else 0) *
        Real.sqrt (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))
          := by
      simp only [hi1, ↓reduceDIte]
      exact mul_pos (by linarith) (Real.sqrt_pos.mpr hDpos)
    rw [← div_eq_mul_inv, div_lt_one hden_pos]
    rw [Bool.or_eq_true] at hsh
    rcases hsh with hnn | hsq
    · have h0 : (0 : ℝ) ≤ (qrVal (dX4LowerQR root k) : ℝ) := by
        have hq := (qrVal_le _ _).mp hnn; rw [qrVal_dZero] at hq; exact_mod_cast hq
      linarith
    · have hlt := (qrVal_lt _ _).mp hsq
      rw [qrVal_mul, qrVal_mul, show qrVal (⟨200, 0⟩ : OxI.QR) = 200 by norm_num [qrVal]] at hlt
      simp only [hi1, ↓reduceDIte, qrVal_mul] at hlt
      have hltR : (qrVal (dX4LowerQR root k) : ℝ) * (qrVal (dX4LowerQR root k) : ℝ) <
          200 * ((qrVal (root.lo ⟨i1, hi1⟩) : ℝ) * (qrVal (root.lo ⟨i1, hi1⟩) : ℝ)) := by
        exact_mod_cast hlt
      have hlo_le : (qrVal (root.lo ⟨i1, hi1⟩) : ℝ) ≤ x ⟨i1, hi1⟩ := (hx ⟨i1, hi1⟩).1
      have hlo_nn : (0 : ℝ) ≤ (qrVal (root.lo ⟨i1, hi1⟩) : ℝ) := by
        have := hlo2 ⟨i1, hi1⟩; linarith [show (2 : ℝ) ≤ (qrVal (root.lo ⟨i1, hi1⟩) : ℝ) from by
          exact_mod_cast this]
      have hden_sq :
          (2 * (if h : i1 < 6 then x ⟨i1, h⟩ else 0) *
            Real.sqrt (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x
              5))) ^ 2 =
          4 * (x ⟨i1, hi1⟩ * x ⟨i1, hi1⟩) *
            deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
        simp only [hi1, ↓reduceDIte]
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hDpos)]; ring
      have hsq_lt : (qrVal (dX4LowerQR root k) : ℝ) ^ 2 <
          (2 * (if h : i1 < 6 then x ⟨i1, h⟩ else 0) *
            Real.sqrt (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x
              5))) ^ 2 := by
        rw [hden_sq]
        have hxsq : (qrVal (root.lo ⟨i1, hi1⟩) : ℝ) * (qrVal (root.lo ⟨i1, hi1⟩) : ℝ) ≤
            x ⟨i1, hi1⟩ * x ⟨i1, hi1⟩ := by nlinarith
        nlinarith
      have hneg_lt : -(qrVal (dX4LowerQR root k) : ℝ) <
          2 * (if h : i1 < 6 then x ⟨i1, h⟩ else 0) *
            Real.sqrt (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x
              5)) := by
        nlinarith [hden_pos, hsq_lt]
      linarith

end Kepler.Nli.Engines.OxCompact
