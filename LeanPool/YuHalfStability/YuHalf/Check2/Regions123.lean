/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Kernel.Check0
public import LeanPool.YuHalfStability.YuHalf.Cert.Check2Eval
public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Reg1
public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Reg2
public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Reg3aSmooth
public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Reg3abQuad
public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Reg3c

/-!
# Tree cover and regions 1–3 of Check 2

The region estimates follow the proof of Theorem 4.20 in [Appendix F.3](https://arxiv.org/html/2612.11578v1#A6.SS3).

Proves:
1. Soundness of `YuHalf.Cert.Check2Eval.evalC2Tree` and `C2Cover` (`0` `sorry`, via
`B.midPt_split`).
2. Leaf soundness for Check 2 Regions 1, 2, 3a (both smooth `(s₀, s_v, d)` and quadratic `(p₀, t,
d)`),
   3b, and 3c.
-/

@[expose] public section

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

/-- The pointwise target of Theorem 4.20 at `(p0, p1, d)` with band parameters
`(al, mu, lam)`. -/
def TwoPtIneq (al mu lam p0 p1 d : ℝ) : Prop :=
  0 ≤ DTwoPt p0 p1 d ∧
  mu * (sReal d) ^ 2 * (shTwoPt p0 p1) ^ 2 ≤
    DTwoPt p0 p1 d * (SpairTwoPt al p0 p1 + lam * DTwoPt p0 p1 d)

theorem twoPtIneq_diag (al mu lam p d : ℝ) : TwoPtIneq al mu lam p p d := by
  unfold TwoPtIneq DTwoPt shTwoPt
  simp

/-! ## Soundness of 3-Axis Algebraic Tree & Cover (`evalC2Tree` / `C2Cover`) -/

/-- Three-dimensional box membership for closed dyadic interval endpoints. -/
def Box3 (x0 y0 x1 y1 x2 y2 : B) (u0 u1 u2 : ℝ) : Prop :=
  (x0.lbOf ≤ u0 ∧ u0 ≤ y0.ubOf) ∧
  (x1.lbOf ≤ u1 ∧ u1 ≤ y1.ubOf) ∧
  (x2.lbOf ≤ u2 ∧ u2 ≤ y2.ubOf)

theorem evalC2Tree_sound {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 a2 b2 : B} {t : C2Tree}
    (hEval : evalC2Tree leafFn a0 b0 a1 b1 a2 b2 t = true)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag u0 u1 u2,
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      Box3 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2) :
    ∀ u0 u1 u2, Box3 a0 b0 a1 b1 a2 b2 u0 u1 u2 → P u0 u1 u2 := by
  induction t generalizing a0 b0 a1 b1 a2 b2 with
  | lf tag =>
    intro u0 u1 u2 hBox
    exact hLeaf a0 b0 a1 b1 a2 b2 tag u0 u1 u2 hEval hBox
  | spX l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    intro u0 u1 u2 ⟨⟨h0a, h0b⟩, h1, h2⟩
    rcases B.midPt_split h0a h0b with hm | hm
    · exact ihL hEval.1 u0 u1 u2 ⟨hm, h1, h2⟩
    · exact ihR hEval.2 u0 u1 u2 ⟨hm, h1, h2⟩
  | spY l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    intro u0 u1 u2 ⟨h0, ⟨h1a, h1b⟩, h2⟩
    rcases B.midPt_split h1a h1b with hm | hm
    · exact ihL hEval.1 u0 u1 u2 ⟨h0, hm, h2⟩
    · exact ihR hEval.2 u0 u1 u2 ⟨h0, hm, h2⟩
  | spZ l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    intro u0 u1 u2 ⟨h0, h1, ⟨h2a, h2b⟩⟩
    rcases B.midPt_split h2a h2b with hm | hm
    · exact ihL hEval.1 u0 u1 u2 ⟨h0, h1, hm⟩
    · exact ihR hEval.2 u0 u1 u2 ⟨h0, h1, hm⟩

theorem C2Cover_sound {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 a2 b2 : B}
    (hCov : C2Cover leafFn a0 b0 a1 b1 a2 b2)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag u0 u1 u2,
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      Box3 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2) :
    ∀ u0 u1 u2, Box3 a0 b0 a1 b1 a2 b2 u0 u1 u2 → P u0 u1 u2 := by
  induction hCov with
  | tree t hEval => exact evalC2Tree_sound hEval hLeaf
  | spX _ _ ihL ihR =>
    intro u0 u1 u2 ⟨⟨h0a, h0b⟩, h1, h2⟩
    rcases B.midPt_split h0a h0b with hm | hm
    · exact ihL u0 u1 u2 ⟨hm, h1, h2⟩
    · exact ihR u0 u1 u2 ⟨hm, h1, h2⟩
  | spY _ _ ihL ihR =>
    intro u0 u1 u2 ⟨h0, ⟨h1a, h1b⟩, h2⟩
    rcases B.midPt_split h1a h1b with hm | hm
    · exact ihL u0 u1 u2 ⟨h0, hm, h2⟩
    · exact ihR u0 u1 u2 ⟨h0, hm, h2⟩
  | spZ _ _ ihL ihR =>
    intro u0 u1 u2 ⟨h0, h1, ⟨h2a, h2b⟩⟩
    rcases B.midPt_split h2a h2b with hm | hm
    · exact ihL u0 u1 u2 ⟨h0, h1, hm⟩
    · exact ihR u0 u1 u2 ⟨h0, h1, hm⟩

/-! ## Region 1: Corner `0 ≤ p₀ ≤ p₁ ≤ 1/256` -/

theorem checkReg1_sound {b : BandSpec} (hb : b.Valid)
    (h1 : checkReg1 b.al.toB b.mu.toB = true)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1 / 256) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  exact checkReg1_sound_aux hb h1 hd hp

/-! ## Region 2: Polar Quadrant `63/64 ≤ p₀ ≤ p₁ ≤ 1` -/

theorem reg2_sound {b : BandSpec} (hb : b.Valid)
    (h2 : C2Cover
      (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
        (B.add B.one (B.mul B.two (B.sqrt (B.mul b.al.toB (B.sub B.one b.al.toB))))))
      B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 63 / 64 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  exact reg2_sound_aux hb h2 hd hp

/-! ## Regions 3a & 3b: Top-Left Strip `[0, 1/2] × [255/256, 1]` -/

theorem reg3ab_smooth_sound {b : BandSpec} (hb : b.Valid)
    (hdLo : 5 / 1000 ≤ b.dLoR)
    (h3 : C2Cover (checkReg3aSmoothLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  exact reg3ab_smooth_sound_aux hb hdLo h3 hd hp

theorem reg3ab_quad_sound {b : BandSpec} (hb : b.Valid)
    (h3a : C2Cover (checkReg3aQuadLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero pMid B.zero (B.ofInt 1024) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h3b : C2Cover (fun p0a p0b va vb _ _ tag =>
        checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb b.dLo.toB.lowerBall b.dHi.toB.upperBall
          tag)
      B.zero pMid B.zero delta1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  exact reg3ab_quad_sound_aux hb h3a h3b hd hp

/-! ## Region 3c: Top-Right Strip `[1/2, 63/64] × [255/256, 1]` -/

theorem reg3c_sound {b : BandSpec} (hb : b.Valid)
    (h3c : C2Cover (checkReg3cLeaf b.al.toB b.mu.toB b.lam.toB)
      pMid pQuad (B.sub B.one delta1) B.one b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 1 / 2 ≤ p0 ∧ p0 ≤ 63 / 64 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  exact reg3c_sound_aux hb h3c hd hp

end YuHalf.Check2
