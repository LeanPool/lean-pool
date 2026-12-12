/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.
-- Long proofs were split into smaller lemmas.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Conditions
public import LeanPool.YuHalfStability.QStab.Stage2.RealArithmetic

/-!
# Reduction of the pair inequality (S1) to box positivity ((M) Section 9.7.1, Lemma 9.7)

This file instantiates the generic tuple formulas of `QStab/Stage2/PairExpr.lean` at `ℝ`
(`realArith`), defines
the three closed boxes of (M) Section 9.7.1 (l. 2628-2698) and the box-positivity statement
`PairBoxCert c`
((M) Lemma 9.7 and Remark 9.8, l. 2700-2740), and states:

* `pairInequality_of_pairBoxCert` ((M) Lemma 9.7, l. 2700-2708): if `(Z₁, E₁) > 0` on the Case 1
box,
  `(Z₂, E₂) > 0` on the Case 2 box, and `(Y₃, E₃) > 0` on the Case 3 box, then (S1) (`PairInequality
  c`) holds;
* (the certificate `pairBoxCert_cell`, (M) Remark 9.8, is proved in
`QStab/Cert/Pair/Assembly.lean`):
  `PairBoxCert (cell k)` holds for every `k : Fin 10` (target of certificate task C-B1).

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 2566-2769.
* `refs/check/corrections_and_improvements.tex` lines 452-462.
* `refs/check/programs/induction.py` lines 74-238.
-/

@[expose] public section

namespace QStab.Sec9

/-! ## Real instantiation of `Arith` (`PairExpr.lean`) -/

/-- At scalar `ℝ`, `NMR realArith y` coincides with `Nfun y`, `Mfun y`, `Rfun y` of (M) (9.5)-(9.7)
(l. 2236-2244; `induction.py` l. 128-139). -/
theorem NMR_realArith_eq (y : ℝ) :
    NMR realArith y .N = Nfun y ∧
      NMR realArith y .M = Mfun y ∧
      NMR realArith y .R = Rfun y := by
  have hc : Real.sqrt (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(y * y)) = cy y := by
    unfold cy; congr 1; push_cast; ring
  dsimp [NMR, realArith, Arith.sub, Arith.div, Arith.ofInt, Arith.LG, Arith.UG, Arith.VG,
    Arith.g0, Arith.twoVG, Arith.fourLG, Nfun, Mfun, Rfun, etay, ay, hy, lam, LG, UG, VG, g0]
  rw [hc]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

/-- Case 1 real tuple expressions `(Z₁, E₁)` at `(u, v, δ)` ((M) (9.26), l. 2628-2652;
`induction.py` l. 159-165). -/
noncomputable def pair1R (c : Cell) (u v d : ℝ) : ℝ × ℝ :=
  pair1 realArith (c.alpha : ℝ) (c.Lam : ℝ) (c.mu : ℝ) u v d

/-- Case 2 real tuple expressions `(Z₂, E₂)` at `(u, v, δ)` ((M) (9.27), l. 2654-2670;
`induction.py` l. 166-171). -/
noncomputable def pair2R (c : Cell) (u v d : ℝ) : ℝ × ℝ :=
  pair2 realArith (c.alpha : ℝ) (c.Lam : ℝ) (c.mu : ℝ) u v d

/-- Case 3 real tuple expressions `(Y₃, E₃)` at `(l, u, δ)` ((M) (9.28), l. 2672-2698;
`induction.py` l. 173-185). -/
noncomputable def pair3R (c : Cell) (l u d : ℝ) : ℝ × ℝ :=
  pair3 realArith (c.alpha : ℝ) (c.Lam : ℝ) (c.mu : ℝ) l u d

/-! ## The three closed boxes and `PairBoxCert` ((M) Sec. 9.7.1, l. 2628-2715) -/

/-- The closed box `[0, 1] × [0, 13/16] × [d₀, d₁]` of Cases 1 and 2 ((M) l. 2628, 2654, 2713-2714;
`induction.py` l. 188). -/
def InBox12 (c : Cell) (u v d : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 13 / 16 ∧ (c.d0 : ℝ) ≤ d ∧ d ≤ (c.d1 : ℝ)

/-- The closed box `[0, 19/32]² × [d₀, d₁]` of Case 3 ((M) l. 2672, 2714-2715; `induction.py` l.
189-190). -/
def InBox3 (c : Cell) (l u d : ℝ) : Prop :=
  0 ≤ l ∧ l ≤ 19 / 32 ∧ 0 ≤ u ∧ u ≤ 19 / 32 ∧ (c.d0 : ℝ) ≤ d ∧ d ≤ (c.d1 : ℝ)

/-- Positivity of `(Z₁, E₁)`, `(Z₂, E₂)`, `(Y₃, E₃)` on the three closed boxes of a cell `c`
((M) Lemma 9.7, l. 2700-2703; Remark 9.8(a), l. 2711-2715). -/
def PairBoxCert (c : Cell) : Prop :=
  (∀ u v d : ℝ, InBox12 c u v d → 0 < (pair1R c u v d).1 ∧ 0 < (pair1R c u v d).2) ∧
    (∀ u v d : ℝ, InBox12 c u v d → 0 < (pair2R c u v d).1 ∧ 0 < (pair2R c u v d).2) ∧
    (∀ l u d : ℝ, InBox3 c l u d → 0 < (pair3R c l u d).1 ∧ 0 < (pair3R c l u d).2)

/-! ## Divided-difference tuple invariants ((M) Sec. 9.7.1, l. 2599-2626) -/

/-- Multiplicative divided-difference relation on three nodes `(a0, a1, a2)`.
Written multiplicatively so that it applies uniformly even when `a1 = a2` (as in `idTup2`). -/
private def IsDD (a0 a1 a2 F0 F1 F2 : ℝ) (t : Tup ℝ) : Prop :=
  t.t0 = F0 ∧ t.t1 = F1 ∧ t.t2 = F2 ∧
    t.t01 * (a1 - a0) = F1 - F0 ∧
    t.t02 * (a2 - a0) = F2 - F0 ∧
    t.t12 * (a2 - a1) = F2 - F1 ∧
    t.t012 * (a2 - a0) = t.t12 - t.t01

private lemma IsDD_const (a0 a1 a2 c : ℝ) :
    IsDD a0 a1 a2 c c c (Tup.const realArith c) := by
  dsimp [IsDD, Tup.const, realArith, Arith.ofInt]
  refine ⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring⟩

private lemma IsDD_ofRat_eq (a0 a1 a2 : ℝ) (n : Int) (d : Nat) (c : ℝ)
    (hc : ((n : ℤ) : ℝ) / ((d : ℕ) : ℝ) = c) :
    IsDD a0 a1 a2 c c c ((tupArith realArith).ofRat n d) := by
  rw [← hc]; exact IsDD_const a0 a1 a2 _

private lemma IsDD_ofInt (a0 a1 a2 : ℝ) (n : Int) :
    IsDD a0 a1 a2 (n : ℝ) (n : ℝ) (n : ℝ) ((tupArith realArith).ofInt n) := by
  dsimp [IsDD, tupArith, Tup.const, realArith, Arith.ofInt]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma IsDD_add {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (hs : IsDD a0 a1 a2 G0 G1 G2 s) :
    IsDD a0 a1 a2 (F0 + G0) (F1 + G1) (F2 + G2) ((tupArith realArith).add t s) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  rcases hs with ⟨rfl, rfl, rfl, hs01, hs02, hs12, hs012⟩
  dsimp [IsDD, tupArith, Tup.add, realArith]
  refine ⟨rfl, rfl, rfl,
    by linear_combination ht01 + hs01,
    by linear_combination ht02 + hs02,
    by linear_combination ht12 + hs12,
    by linear_combination ht012 + hs012⟩

private lemma IsDD_neg {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) :
    IsDD a0 a1 a2 (-F0) (-F1) (-F2) ((tupArith realArith).neg t) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  dsimp [IsDD, tupArith, Tup.neg, realArith]
  refine ⟨rfl, rfl, rfl,
    by linear_combination -ht01,
    by linear_combination -ht02,
    by linear_combination -ht12,
    by linear_combination -ht012⟩

private lemma IsDD_sub {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (hs : IsDD a0 a1 a2 G0 G1 G2 s) :
    IsDD a0 a1 a2 (F0 - G0) (F1 - G1) (F2 - G2) ((tupArith realArith).sub t s) := by
  simpa only [sub_eq_add_neg, Arith.sub] using IsDD_add ht (IsDD_neg hs)

private lemma IsDD_mul {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (hs : IsDD a0 a1 a2 G0 G1 G2 s) :
    IsDD a0 a1 a2 (F0 * G0) (F1 * G1) (F2 * G2) ((tupArith realArith).mul t s) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  rcases hs with ⟨rfl, rfl, rfl, hs01, hs02, hs12, hs012⟩
  dsimp [IsDD, tupArith, Tup.mul, realArith]
  refine ⟨rfl, rfl, rfl,
    by linear_combination t.t0 * hs01 + s.t1 * ht01,
    by linear_combination t.t0 * hs02 + s.t2 * ht02,
    by linear_combination t.t1 * hs12 + s.t2 * ht12,
    by linear_combination t.t0 * hs012 + s.t2 * ht012 + t.t01 * hs12 + s.t12 * ht01⟩

private lemma IsDD_inv {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (h0 : F0 ≠ 0) (h1 : F1 ≠ 0) (h2 : F2 ≠ 0) :
    IsDD a0 a1 a2 F0⁻¹ F1⁻¹ F2⁻¹ ((tupArith realArith).inv t) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  dsimp [IsDD, tupArith, Tup.inv, realArith]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination -ht01
  · field_simp; linear_combination -ht02
  · field_simp; linear_combination -ht12
  · field_simp; linear_combination -t.t1 * ht012 + t.t01 * ht12 + t.t12 * ht01

private lemma IsDD_div {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (hs : IsDD a0 a1 a2 G0 G1 G2 s)
    (h0 : G0 ≠ 0) (h1 : G1 ≠ 0) (h2 : G2 ≠ 0) :
    IsDD a0 a1 a2 (F0 / G0) (F1 / G1) (F2 / G2) ((tupArith realArith).div t s) := by
  simpa only [div_eq_mul_inv, Arith.div] using IsDD_mul ht (IsDD_inv hs h0 h1 h2)

private lemma IsDD_sqrt {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t)
    (h0 : 0 ≤ F0) (h1 : 0 ≤ F1) (h2 : 0 ≤ F2)
    (h01 : 0 < Real.sqrt F0 + Real.sqrt F1)
    (h02 : 0 < Real.sqrt F0 + Real.sqrt F2)
    (h12 : 0 < Real.sqrt F1 + Real.sqrt F2) :
    IsDD a0 a1 a2 (Real.sqrt F0) (Real.sqrt F1) (Real.sqrt F2) ((tupArith realArith).sqrt t) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  have hs0 := Real.sq_sqrt h0
  have hs1 := Real.sq_sqrt h1
  have hs2 := Real.sq_sqrt h2
  have ne01 : Real.sqrt t.t0 + Real.sqrt t.t1 ≠ 0 := h01.ne'
  have ne02 : Real.sqrt t.t0 + Real.sqrt t.t2 ≠ 0 := h02.ne'
  have ne12 : Real.sqrt t.t1 + Real.sqrt t.t2 ≠ 0 := h12.ne'
  have hv01 : t.t01 * (Real.sqrt t.t0 + Real.sqrt t.t1)⁻¹ * (a1 - a0) =
      Real.sqrt t.t1 - Real.sqrt t.t0 := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne01]
    linear_combination ht01 - hs1 + hs0
  have hv02 : t.t02 * (Real.sqrt t.t0 + Real.sqrt t.t2)⁻¹ * (a2 - a0) =
      Real.sqrt t.t2 - Real.sqrt t.t0 := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne02]
    linear_combination ht02 - hs2 + hs0
  have hv12 : t.t12 * (Real.sqrt t.t1 + Real.sqrt t.t2)⁻¹ * (a2 - a1) =
      Real.sqrt t.t2 - Real.sqrt t.t1 := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne12]
    linear_combination ht12 - hs2 + hs1
  have hm01 : t.t01 * (Real.sqrt t.t0 + Real.sqrt t.t1)⁻¹ *
      (Real.sqrt t.t0 + Real.sqrt t.t1) = t.t01 := inv_mul_cancel_right₀ ne01 t.t01
  have hm12 : t.t12 * (Real.sqrt t.t1 + Real.sqrt t.t2)⁻¹ *
      (Real.sqrt t.t1 + Real.sqrt t.t2) = t.t12 := inv_mul_cancel_right₀ ne12 t.t12
  dsimp [IsDD, tupArith, Tup.sqrt, realArith, Arith.div, Arith.sub]
  refine ⟨rfl, rfl, rfl, hv01, hv02, hv12, ?_⟩
  rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne02]
  linear_combination ht012 + hm01 - hm12 -
    (t.t01 * (Real.sqrt t.t0 + Real.sqrt t.t1)⁻¹) * hv12 -
    (t.t12 * (Real.sqrt t.t1 + Real.sqrt t.t2)⁻¹) * hv01

private lemma IsDD_NMR {a0 a1 a2 y0 y1 y2 : ℝ} {y : Tup ℝ} (hty : IsDD a0 a1 a2 y0 y1 y2 y)
    (hy00 : 0 ≤ y0) (hy01 : y0 < 1)
    (hy10 : 0 ≤ y1) (hy11 : y1 < 1)
    (hy20 : 0 ≤ y2) (hy21 : y2 ≤ 1) :
    IsDD a0 a1 a2 (Nfun y0) (Nfun y1) (Nfun y2) (NMR (tupArith realArith) y .N) ∧
      IsDD a0 a1 a2 (Mfun y0) (Mfun y1) (Mfun y2) (NMR (tupArith realArith) y .M) ∧
      IsDD a0 a1 a2 (Rfun y0) (Rfun y1) (Rfun y2) (NMR (tupArith realArith) y .R) := by
  have hone : IsDD a0 a1 a2 1 1 1 ((tupArith realArith).ofInt 1) := by
    simpa using IsDD_ofInt a0 a1 a2 1
  have htwo : IsDD a0 a1 a2 2 2 2 ((tupArith realArith).ofInt 2) := by
    simpa using IsDD_ofInt a0 a1 a2 2
  have hfour : IsDD a0 a1 a2 4 4 4 ((tupArith realArith).ofInt 4) := by
    simpa using IsDD_ofInt a0 a1 a2 4
  have hmtwo : IsDD a0 a1 a2 (-2 : ℤ) (-2 : ℤ) (-2 : ℤ) ((tupArith realArith).ofInt (-2)) :=
    IsDD_ofInt a0 a1 a2 (-2)
  have hLG : IsDD a0 a1 a2 (LG : ℝ) (LG : ℝ) (LG : ℝ) (tupArith realArith).LG :=
    IsDD_ofRat_eq a0 a1 a2 327 500 (LG : ℝ) (by unfold LG; push_cast; ring)
  have hUG : IsDD a0 a1 a2 (UG : ℝ) (UG : ℝ) (UG : ℝ) (tupArith realArith).UG :=
    IsDD_ofRat_eq a0 a1 a2 (-6) 25 (UG : ℝ) (by unfold UG; push_cast; ring)
  have hVG : IsDD a0 a1 a2 (VG : ℝ) (VG : ℝ) (VG : ℝ) (tupArith realArith).VG :=
    IsDD_ofRat_eq a0 a1 a2 113 1000 (VG : ℝ) (by unfold VG; push_cast; ring)
  have hg0 : IsDD a0 a1 a2 (g0 : ℝ) (g0 : ℝ) (g0 : ℝ) (tupArith realArith).g0 :=
    IsDD_ofRat_eq a0 a1 a2 327 250 (g0 : ℝ) (by unfold g0; push_cast; ring)
  have htwoVG : IsDD a0 a1 a2 (2 * (VG : ℝ)) (2 * (VG : ℝ)) (2 * (VG : ℝ))
      (tupArith realArith).twoVG :=
    IsDD_ofRat_eq a0 a1 a2 113 500 (2 * (VG : ℝ)) (by unfold VG; push_cast; ring)
  have hfourLG : IsDD a0 a1 a2 (4 * (LG : ℝ)) (4 * (LG : ℝ)) (4 * (LG : ℝ))
      (tupArith realArith).fourLG :=
    IsDD_ofRat_eq a0 a1 a2 327 125 (4 * (LG : ℝ)) (by unfold LG; push_cast; ring)
  have hc0_pos : 0 < Real.sqrt (1 - y0 * y0) := Real.sqrt_pos.mpr (by nlinarith)
  have hc1_pos : 0 < Real.sqrt (1 - y1 * y1) := Real.sqrt_pos.mpr (by nlinarith)
  have hc2_nn : 0 ≤ Real.sqrt (1 - y2 * y2) := Real.sqrt_nonneg _
  have hc : IsDD a0 a1 a2 (cy y0) (cy y1) (cy y2)
      ((tupArith realArith).sqrt ((tupArith realArith).sub ((tupArith realArith).ofInt 1)
        ((tupArith realArith).mul y y))) := by
    have hsub := IsDD_sub hone (IsDD_mul hty hty)
    have hsqrt := IsDD_sqrt hsub (by nlinarith) (by nlinarith) (by nlinarith)
      (by linarith) (by linarith) (by linarith)
    have e0 : Real.sqrt (1 - y0 * y0) = cy y0 := by unfold cy; congr 1; ring
    have e1 : Real.sqrt (1 - y1 * y1) = cy y1 := by unfold cy; congr 1; ring
    have e2 : Real.sqrt (1 - y2 * y2) = cy y2 := by unfold cy; congr 1; ring
    rwa [e0, e1, e2] at hsqrt
  have hh : IsDD a0 a1 a2 (hy y0) (hy y1) (hy y2)
      ((tupArith realArith).mul ((tupArith realArith).mul ((tupArith realArith).ofInt 2) y)
        ((tupArith realArith).sqrt ((tupArith realArith).sub ((tupArith realArith).ofInt 1)
          ((tupArith realArith).mul y y)))) :=
    IsDD_mul (IsDD_mul htwo hty) hc
  have hla := IsDD_add (IsDD_add hLG (IsDD_mul hUG hh)) (IsDD_mul (IsDD_mul hVG hh) hh)
  have hla_eq : ∀ z : ℝ, (LG : ℝ) + (UG : ℝ) * hy z + (VG : ℝ) * hy z * hy z = lam (hy z) := by
    intro z; unfold lam; ring
  rw [hla_eq y0, hla_eq y1, hla_eq y2] at hla
  have hd0 := denom_ge_one hy00 hy01.le
  have hd1 := denom_ge_one hy10 hy11.le
  have hd2 := denom_ge_one hy20 hy21
  have heta := IsDD_inv (IsDD_add hone (IsDD_mul hh hla))
    (by linarith [hd0.2]) (by linarith [hd1.2]) (by linarith [hd2.2])
  have h1c0 : 1 + cy y0 ≠ 0 := by linarith [hd0.1]
  have h1c1 : 1 + cy y1 ≠ 0 := by linarith [hd1.1]
  have h1c2 : 1 + cy y2 ≠ 0 := by linarith [hd2.1]
  have ha := IsDD_sub hone (IsDD_div hty (IsDD_add hone hc) h1c0 h1c1 h1c2)
  have hN := IsDD_mul (IsDD_mul (IsDD_mul htwo ha) (IsDD_add hty (IsDD_mul hc hla))) heta
  have hR := IsDD_mul (IsDD_mul (IsDD_mul (IsDD_mul htwo hc) ha)
    (IsDD_add hc (IsDD_mul hty hla))) heta
  have hM := IsDD_mul heta
    (IsDD_add
      (IsDD_add
        (IsDD_sub
          (IsDD_add hmtwo (IsDD_div (IsDD_mul hg0 hty) (IsDD_add hone hc) h1c0 h1c1 h1c2))
          (IsDD_mul (IsDD_mul (IsDD_mul hfour hc) hc)
            (IsDD_add hUG (IsDD_mul (IsDD_mul htwoVG hty) hc))))
        (IsDD_div (IsDD_mul htwo (IsDD_add hty (IsDD_mul hc hla))) (IsDD_add hone hc) h1c0 h1c1
          h1c2))
      (IsDD_mul (IsDD_mul hfourLG hc) hla))
  have eN : ∀ z : ℝ, 2 * (1 - z / (1 + cy z)) * (z + cy z * lam (hy z)) *
      (1 + hy z * lam (hy z))⁻¹ = Nfun z := by
    intro z; unfold Nfun ay etay; ring
  have eR : ∀ z : ℝ, 2 * cy z * (1 - z / (1 + cy z)) * (cy z + z * lam (hy z)) *
      (1 + hy z * lam (hy z))⁻¹ = Rfun z := by
    intro z; unfold Rfun ay etay; ring
  have eM : ∀ z : ℝ, (1 + hy z * lam (hy z))⁻¹ *
      ((((-2 : ℤ) : ℝ) + (g0 : ℝ) * z / (1 + cy z) -
        4 * cy z * cy z * ((UG : ℝ) + 2 * (VG : ℝ) * z * cy z) +
        2 * (z + cy z * lam (hy z)) / (1 + cy z)) +
        4 * (LG : ℝ) * cy z * lam (hy z)) = Mfun z := by
    intro z; unfold Mfun etay g0 LG; push_cast; ring
  rw [eN y0, eN y1, eN y2] at hN
  rw [eR y0, eR y1, eR y2] at hR
  rw [eM y0, eM y1, eM y2] at hM
  exact ⟨hN, hM, hR⟩

private lemma IsDD_idTup (u w : ℝ) :
    IsDD (u * u) (w * w) 1 (u * u) (w * w) (1 * 1) (idTup realArith u w) := by
  dsimp [IsDD, idTup, realArith, Arith.ofInt]
  refine ⟨rfl, rfl, by ring, by ring, by ring, by ring, by ring⟩

private lemma IsDD_sqrtTup {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : 0 < u + w) :
    IsDD (u * u) (w * w) 1 u w 1 (sqrtTup realArith u w) := by
  have h1u : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + u ≠ 0 := by push_cast; linarith
  have h1w : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + w ≠ 0 := by push_cast; linarith
  have huw' : u + w ≠ 0 := huw.ne'
  dsimp [IsDD, sqrtTup, realArith, Arith.ofInt, Arith.div]
  refine ⟨rfl, rfl, by ring, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

private lemma IsDD_idTup2 (y0 y1 : ℝ) :
    IsDD y0 y1 y1 y0 y1 y1 (idTup2 realArith y0 y1) := by
  dsimp [IsDD, idTup2, realArith, Arith.ofInt]
  refine ⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring⟩

private lemma IsDD_second_conv {u w τ F0 Fw F1 : ℝ} {t : Tup ℝ}
    (ht : IsDD (u * u) (w * w) 1 F0 Fw F1 t)
    (hw : w * w = u * u + τ * (1 - u * u)) :
    t.t012 * τ * (1 - τ) * (1 - u * u) ^ 2 = (1 - τ) * F0 + τ * F1 - Fw := by
  rcases ht with ⟨_, _, _, ht01, _, ht12, ht012⟩
  linear_combination
    τ * (1 - τ) * (1 - u * u) * ht012 - (1 - τ) * ht01 + τ * ht12 +
    (τ * t.t12 + (1 - τ) * t.t01) * hw

private noncomputable def phiTupR (u v w : ℝ) : Tup ℝ :=
  let TA := tupArith realArith
  TA.mul (TA.mul (idTup realArith u w) (sqrtTup realArith u w))
    (NMR TA (TA.mul (sqrtTup realArith u w) (Tup.const realArith v)) .M)

private noncomputable def chiTupR (u v w : ℝ) : Tup ℝ :=
  let TA := tupArith realArith
  TA.mul (sqrtTup realArith u w)
    (NMR TA (TA.mul (sqrtTup realArith u w) (Tup.const realArith v)) .R)

private noncomputable def nmrNTup2R (l lp : ℝ) : Tup ℝ :=
  NMR (tupArith realArith) (idTup2 realArith l lp) .N

private noncomputable def nmrRTup2R (u up : ℝ) : Tup ℝ :=
  NMR (tupArith realArith) (idTup2 realArith u up) .R

private lemma IsDD_phiTupR {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    IsDD (u * u) (w * w) 1
      (u * u * u * Mfun (u * v)) (w * w * w * Mfun (w * v)) (1 * 1 * 1 * Mfun (1 * v))
      (phiTupR u v w) := by
  have hsq := IsDD_sqrtTup hu0 hw0.le (by linarith only [hu0, hw0])
  have hnmr := (IsDD_NMR (IsDD_mul hsq (IsDD_const _ _ _ v))
    (by positivity) (by nlinarith only [hu0, hu1, hv0, hv1])
    (by positivity) (by nlinarith only [hw0, hw1, hv0, hv1])
    (by positivity) (by linarith only [hv1])).2.1
  exact IsDD_mul (IsDD_mul (IsDD_idTup u w) hsq) hnmr

private lemma IsDD_chiTupR {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    IsDD (u * u) (w * w) 1
      (u * Rfun (u * v)) (w * Rfun (w * v)) (1 * Rfun (1 * v))
      (chiTupR u v w) := by
  have hsq := IsDD_sqrtTup hu0 hw0.le (by linarith only [hu0, hw0])
  have hnmr := (IsDD_NMR (IsDD_mul hsq (IsDD_const _ _ _ v))
    (by positivity) (by nlinarith only [hu0, hu1, hv0, hv1])
    (by positivity) (by nlinarith only [hw0, hw1, hv0, hv1])
    (by positivity) (by linarith only [hv1])).2.2
  exact IsDD_mul hsq hnmr

private lemma pair1R_eq (c : Cell) (u v d : ℝ) :
    let va := phiTupR u v (wstar realArith u d)
    let vb := phiTupR u v (tstar realArith u d)
    let Z := (va.t012 + vb.t012) / 8
    let Fv := va.t02
    let sig := (c.alpha : ℝ) * ((g0 : ℝ) - v * Mfun v) +
      (1 - (c.alpha : ℝ)) * u * u * ((g0 : ℝ) - v * u * Mfun (v * u))
    (pair1R c u v d).1 = Z ∧
      (pair1R c u v d).2 =
        Z * sig + (c.Lam : ℝ) * (4 * d * (1 - d)) * v * (1 - u * u) ^ 2 * Z ^ 2 -
          (c.mu : ℝ) * v * Fv ^ 2 / (g0 : ℝ) ^ 2 := by
  have hMv := (NMR_realArith_eq v).2.1
  have hMvu := (NMR_realArith_eq (v * u)).2.1
  change ((phiTupR u v (wstar realArith u d)).t012 + (phiTupR u v (tstar realArith u d)).t012) *
      (((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))⁻¹ = _ ∧
    (let Z := ((phiTupR u v (wstar realArith u d)).t012 + (phiTupR u v (tstar realArith u d)).t012)
      *
        (((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))⁻¹
     let Fv := (phiTupR u v (wstar realArith u d)).t02
     let sig := (c.alpha : ℝ) * (((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ) + -(v * NMR realArith v .M)) +
       (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(c.alpha : ℝ)) * u * u *
         (((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ) + -(v * u * NMR realArith (v * u) .M))
     Z * sig + (c.Lam : ℝ) * ((((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * d) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -d)) * v *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) * Z * Z +
       -((c.mu : ℝ) * v * Fv * Fv * (((106929 : ℤ) : ℝ) / ((62500 : ℕ) : ℝ))⁻¹)) = _
  rw [hMv, hMvu]
  unfold g0
  push_cast
  exact ⟨by ring, by ring⟩

private lemma pair2R_eq (c : Cell) (u v d : ℝ) :
    let va := chiTupR u v (wstar realArith u d)
    let vb := chiTupR u v (tstar realArith u d)
    let Z := -(va.t012 + vb.t012) / 8
    let Fv := va.t02
    let sig := (c.alpha : ℝ) * u * Rfun (v * u) + (1 - (c.alpha : ℝ)) * Rfun v
    (pair2R c u v d).1 = Z ∧
      (pair2R c u v d).2 =
        Z * (sig + (c.Lam : ℝ) * (4 * d * (1 - d)) * (1 - u * u) ^ 2 * Z) -
          (c.mu : ℝ) * (v + Fv / (g0 : ℝ)) ^ 2 := by
  have hRv := (NMR_realArith_eq v).2.2
  have hRvu := (NMR_realArith_eq (v * u)).2.2
  change -((chiTupR u v (wstar realArith u d)).t012 + (chiTupR u v (tstar realArith u d)).t012) *
      (((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))⁻¹ = _ ∧
    (let Z := -((chiTupR u v (wstar realArith u d)).t012 + (chiTupR u v (tstar realArith u
      d)).t012) *
        (((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))⁻¹
     let Fv := (chiTupR u v (wstar realArith u d)).t02
     let sig := (c.alpha : ℝ) * u * NMR realArith (v * u) .R +
       (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(c.alpha : ℝ)) * NMR realArith v .R
     Z * (sig + (c.Lam : ℝ) * ((((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * d) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -d)) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) * Z) +
       -((c.mu : ℝ) * ((v + Fv * (((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ))⁻¹) *
         (v + Fv * (((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ))⁻¹)))) = _
  rw [hRv, hRvu]
  unfold g0
  push_cast
  exact ⟨by ring, by ring⟩

private lemma pair3R_eq (c : Cell) (l u d : ℝ) :
    let z := 1 - l * l - u * u
    let lp := Real.sqrt (l * l + d * z)
    let up := Real.sqrt (u * u + d * z)
    let nt := nmrNTup2R l lp
    let rt := nmrRTup2R u up
    let P := nt.t1 + l * l * nt.t01 / (l + lp)
    let QQ := rt.t1 + u * rt.t01
    let Y := P + QQ / (u + up)
    let K := (pair3R c l u d).1 / (8 * (1 - d) * z)
    let theta := 1 - (u * rt.t0 - l * l * nt.t0) / ((g0 : ℝ) * z)
    let S := (c.alpha : ℝ) * u * rt.t0 + (1 - (c.alpha : ℝ)) * l * l * nt.t0
    (pair3R c l u d).1 = Y ∧
      (pair3R c l u d).2 =
        K * (S + (c.Lam : ℝ) * (4 * d * (1 - d)) * z ^ 2 * K) - (c.mu : ℝ) * theta ^ 2 := by
  have hz : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(l * l) + -(u * u) = 1 - l * l - u * u := by
    push_cast; ring
  change (let z := ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(l * l) + -(u * u)
    let lp := Real.sqrt (l * l + d * z)
    let up := Real.sqrt (u * u + d * z)
    let nt := nmrNTup2R l lp
    let rt := nmrRTup2R u up
    let P := nt.t1 + l * l * nt.t01 * (l + lp)⁻¹
    let QQ := rt.t1 + u * rt.t01
    let Y := P + QQ * (u + up)⁻¹
    let K := Y * ((((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -d)) * z)⁻¹
    let theta := ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
      -((u * rt.t0 + -(l * l * nt.t0)) * ((((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ)) * z)⁻¹)
    let S := (c.alpha : ℝ) * u * rt.t0 +
      (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(c.alpha : ℝ)) * l * l * nt.t0
    Y = _ ∧
      K * (S + (c.Lam : ℝ) * ((((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * d) *
          (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -d)) * z * z * K) +
        -((c.mu : ℝ) * theta * theta) =
      (Y / (8 * (1 - d) * (1 - l * l - u * u))) *
        (((c.alpha : ℝ) * u * (nmrRTup2R u (Real.sqrt (u * u + d * (1 - l * l - u * u)))).t0 +
            (1 - (c.alpha : ℝ)) * l * l * (nmrNTup2R l (Real.sqrt (l * l + d * (1 - l * l - u *
              u)))).t0) +
          (c.Lam : ℝ) * (4 * d * (1 - d)) * (1 - l * l - u * u) ^ 2 *
            (Y / (8 * (1 - d) * (1 - l * l - u * u)))) -
        (c.mu : ℝ) * (1 - (u * (nmrRTup2R u (Real.sqrt (u * u + d * (1 - l * l - u * u)))).t0 -
          l * l * (nmrNTup2R l (Real.sqrt (l * l + d * (1 - l * l - u * u)))).t0) /
          ((g0 : ℝ) * (1 - l * l - u * u))) ^ 2)
  dsimp only []
  rw [hz]
  unfold g0
  push_cast
  exact ⟨by ring, by ring⟩

/-! ## (M) Lemma 9.7 and the pair certificate interface -/

private theorem pairInequalityLowerEndpoint {c : Cell} (hcert : PairBoxCert c) {δ p0 p1 : ℝ}
    (hd0 : (c.d0 : ℝ) ≤ δ) (hd1 : δ ≤ (c.d1 : ℝ))
    (hp0 : 0 ≤ p0) (hp01 : p0 < p1)
    (hd_pos : 0 < δ) (hd_half : δ < 1 / 2)
    (hp1_case1 : p1 ≤ (13 / 16) ^ 2) :
    0 < pairD δ p0 p1 ∧
      4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 <
        pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1) := by
  have h1d_pos : 0 < 1 - δ := by linarith only [hd_half]
  have hs2_pos : 0 < 4 * δ * (1 - δ) := by positivity
  have hg0_pos : (0 : ℝ) < (g0 : ℝ) := by unfold g0; norm_num
  have hg0_ne : (g0 : ℝ) ≠ 0 := hg0_pos.ne'
  have hp1_pos : 0 < p1 := lt_of_le_of_lt hp0 hp01
  set v := Real.sqrt p1
  set u := Real.sqrt (p0 / p1)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hp1_pos
  have hv_le : v ≤ 13 / 16 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 16)]
    exact Real.sqrt_le_sqrt hp1_case1
  have hv_lt1 : v < 1 := by linarith only [hv_le]
  have hv2 : v ^ 2 = p1 := Real.sq_sqrt hp1_pos.le
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = p0 / p1 := Real.sq_sqrt (div_nonneg hp0 hp1_pos.le)
  have hu2_lt1 : u ^ 2 < 1 := by rw [hu2, div_lt_one hp1_pos]; exact hp01
  have hu_lt1 : u < 1 := by nlinarith only [hu_nn, hu2_lt1]
  have hom_pos : 0 < 1 - u * u := by nlinarith only [hu_nn, hu2_lt1]
  have hvu2 : (v * u) ^ 2 = p0 := by
    calc (v * u) ^ 2 = v ^ 2 * u ^ 2 := by ring
      _ = p1 * (p0 / p1) := by rw [hv2, hu2]
      _ = p0 := mul_div_cancel₀ p0 hp1_pos.ne'
  have hbox : InBox12 c u v δ := ⟨hu_nn, hu_lt1.le, hv_pos.le, hv_le, hd0, hd1⟩
  obtain ⟨hZ_pos, hE_pos⟩ := hcert.1 u v δ hbox
  set wa := wstar realArith u δ
  set wb := tstar realArith u δ
  have hwa_arg : u * u + δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) =
      u * u + δ * (1 - u * u) := by push_cast; ring
  have hwb_arg : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
      -(δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u))) =
      u * u + (1 - δ) * (1 - u * u) := by push_cast; ring
  have hwa_eq : wa = Real.sqrt (u * u + δ * (1 - u * u)) := by
    change Real.sqrt (u * u + δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u))) = _
    rw [hwa_arg]
  have hwb_eq : wb = Real.sqrt (u * u + (1 - δ) * (1 - u * u)) := by
    change Real.sqrt (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
      -(δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)))) = _
    rw [hwb_arg]
  have hwa_pos : 0 < wa := by rw [hwa_eq]; positivity
  have hwb_pos : 0 < wb := by rw [hwb_eq]; positivity
  have hwa2 : wa * wa = u * u + δ * (1 - u * u) := by
    rw [hwa_eq, ← sq, Real.sq_sqrt (by positivity)]
  have hwb2 : wb * wb = u * u + (1 - δ) * (1 - u * u) := by
    rw [hwb_eq, ← sq, Real.sq_sqrt (by positivity)]
  have hwa_lt1 : wa < 1 := by nlinarith only [hwa_pos, hwa2, hd_half, hom_pos]
  have hwb_lt1 : wb < 1 := by nlinarith only [hwb_pos, hwb2, hd_pos, hom_pos]
  have hphi_a := IsDD_phiTupR hu_nn hu_lt1 hv_pos.le hv_lt1 hwa_pos hwa_lt1
  have hphi_b := IsDD_phiTupR hu_nn hu_lt1 hv_pos.le hv_lt1 hwb_pos hwb_lt1
  have hca := IsDD_second_conv hphi_a hwa2
  have hcb := IsDD_second_conv hphi_b hwb2
  have hF := hphi_a.2.2.2.2.1
  have hGp0 : G p0 = (g0 : ℝ) * (v * u) ^ 2 - (v * u) ^ 3 * Mfun (v * u) := by
    rw [← hvu2]; exact G_sq_eq_M (by positivity) (by nlinarith only [hv_pos, hv_lt1, hu_nn,
      hu_lt1])
  have hGp1 : G p1 = (g0 : ℝ) * v ^ 2 - v ^ 3 * Mfun v := by
    rw [← hv2]; exact G_sq_eq_M hv_pos.le hv_lt1.le
  have hpd_eq : p0 + δ * (p1 - p0) = (v * wa) ^ 2 := by
    linear_combination -hvu2 - δ * hv2 + δ * hvu2 - v ^ 2 * hwa2
  have hpt_eq : p0 + (1 - δ) * (p1 - p0) = (v * wb) ^ 2 := by
    linear_combination -hvu2 - (1 - δ) * hv2 + (1 - δ) * hvu2 - v ^ 2 * hwb2
  have hGpd : G (p0 + δ * (p1 - p0)) =
      (g0 : ℝ) * (v * wa) ^ 2 - (v * wa) ^ 3 * Mfun (v * wa) := by
    rw [hpd_eq]; exact G_sq_eq_M (by positivity) (by nlinarith only [hv_pos, hv_lt1, hwa_pos,
      hwa_lt1])
  have hGpt : G (p0 + (1 - δ) * (p1 - p0)) =
      (g0 : ℝ) * (v * wb) ^ 2 - (v * wb) ^ 3 * Mfun (v * wb) := by
    rw [hpt_eq]; exact G_sq_eq_M (by positivity) (by nlinarith only [hv_pos, hv_lt1, hwb_pos,
      hwb_lt1])
  have hcomm_u : u * v = v * u := mul_comm u v
  have hcomm_a : wa * v = v * wa := mul_comm wa v
  have hcomm_b : wb * v = v * wb := mul_comm wb v
  have h1v : 1 * v = v := one_mul v
  rw [hcomm_u, hcomm_a, h1v] at hca
  rw [hcomm_u, hcomm_b, h1v] at hcb
  rw [hcomm_u, h1v] at hF
  obtain ⟨hp1_1, hp1_2⟩ := pair1R_eq c u v δ
  have hD_eq : pairD δ p0 p1 =
      4 * δ * (1 - δ) * v ^ 3 * (1 - u * u) ^ 2 * (pair1R c u v δ).1 := by
    unfold pairD
    rw [hp1_1, hGp0, hGp1, hGpd, hGpt]
    linear_combination -(v ^ 3 / 2) * (hca + hcb) + ((g0 : ℝ) * v ^ 2 / 2) * (hwa2 + hwb2)
  have hS_eq : pairS (c.alpha : ℝ) p0 p1 =
      v ^ 2 * ((c.alpha : ℝ) * ((g0 : ℝ) - v * Mfun v) +
        (1 - (c.alpha : ℝ)) * u * u * ((g0 : ℝ) - v * u * Mfun (v * u))) := by
    unfold pairS; rw [hGp0, hGp1]; ring
  have hW_eq : pairW p0 p1 =
      v ^ 3 * (1 - u * u) * (phiTupR u v wa).t02 / (g0 : ℝ) := by
    unfold pairW
    rw [hGp0, hGp1, ← hv2, ← hvu2]
    field_simp [hg0_ne]
    linear_combination -v * hF
  have hE_eq : pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1) -
      4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 =
      4 * δ * (1 - δ) * v ^ 5 * (1 - u * u) ^ 2 * (pair1R c u v δ).2 := by
    rw [hD_eq, hS_eq, hW_eq, hp1_1, hp1_2]
    ring
  refine ⟨by rw [hD_eq]; positivity, ?_⟩
  linarith only [hE_eq, show 0 < 4 * δ * (1 - δ) * v ^ 5 * (1 - u * u) ^ 2 * (pair1R c u v δ).2
    by positivity]

private theorem pairInequalityUpperEndpoint {c : Cell} (hcert : PairBoxCert c) {δ p0 p1 : ℝ}
    (hd0 : (c.d0 : ℝ) ≤ δ) (hd1 : δ ≤ (c.d1 : ℝ))
    (hp01 : p0 < p1) (hp1 : p1 ≤ 1)
    (hd_pos : 0 < δ) (hd_half : δ < 1 / 2)
    (hp0_case2 : 1 - (13 / 16) ^ 2 ≤ p0) :
    0 < pairD δ p0 p1 ∧
      4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 <
        pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1) := by
  have h1d_pos : 0 < 1 - δ := by linarith only [hd_half]
  have hs2_pos : 0 < 4 * δ * (1 - δ) := by positivity
  have hg0_pos : (0 : ℝ) < (g0 : ℝ) := by unfold g0; norm_num
  have hg0_ne : (g0 : ℝ) ≠ 0 := hg0_pos.ne'
  have h1p0_pos : 0 < 1 - p0 := by linarith only [hp01, hp1]
  set v := Real.sqrt (1 - p0)
  set u := Real.sqrt ((1 - p1) / (1 - p0))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr h1p0_pos
  have hv_le : v ≤ 13 / 16 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 16)]
    exact Real.sqrt_le_sqrt (by linarith only [hp0_case2])
  have hv_lt1 : v < 1 := by linarith only [hv_le]
  have hv2 : v ^ 2 = 1 - p0 := Real.sq_sqrt h1p0_pos.le
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = (1 - p1) / (1 - p0) :=
    Real.sq_sqrt (div_nonneg (by linarith only [hp1]) h1p0_pos.le)
  have hu2_lt1 : u ^ 2 < 1 := by rw [hu2, div_lt_one h1p0_pos]; linarith only [hp01]
  have hu_lt1 : u < 1 := by nlinarith only [hu_nn, hu2_lt1]
  have hom_pos : 0 < 1 - u * u := by nlinarith only [hu_nn, hu2_lt1]
  have hvu2 : (v * u) ^ 2 = 1 - p1 := by
    calc (v * u) ^ 2 = v ^ 2 * u ^ 2 := by ring
      _ = (1 - p0) * ((1 - p1) / (1 - p0)) := by rw [hv2, hu2]
      _ = 1 - p1 := mul_div_cancel₀ (1 - p1) h1p0_pos.ne'
  have hbox : InBox12 c u v δ := ⟨hu_nn, hu_lt1.le, hv_pos.le, hv_le, hd0, hd1⟩
  obtain ⟨hZ_pos, hE_pos⟩ := hcert.2.1 u v δ hbox
  set wa := wstar realArith u δ
  set wb := tstar realArith u δ
  have hwa_arg : u * u + δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) =
      u * u + δ * (1 - u * u) := by push_cast; ring
  have hwb_arg : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
      -(δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u))) =
      u * u + (1 - δ) * (1 - u * u) := by push_cast; ring
  have hwa_eq : wa = Real.sqrt (u * u + δ * (1 - u * u)) := by
    change Real.sqrt (u * u + δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u))) = _
    rw [hwa_arg]
  have hwb_eq : wb = Real.sqrt (u * u + (1 - δ) * (1 - u * u)) := by
    change Real.sqrt (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
      -(δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)))) = _
    rw [hwb_arg]
  have hwa_pos : 0 < wa := by rw [hwa_eq]; positivity
  have hwb_pos : 0 < wb := by rw [hwb_eq]; positivity
  have hwa2 : wa * wa = u * u + δ * (1 - u * u) := by
    rw [hwa_eq, ← sq, Real.sq_sqrt (by positivity)]
  have hwb2 : wb * wb = u * u + (1 - δ) * (1 - u * u) := by
    rw [hwb_eq, ← sq, Real.sq_sqrt (by positivity)]
  have hwa_lt1 : wa < 1 := by nlinarith only [hwa_pos, hwa2, hd_half, hom_pos]
  have hwb_lt1 : wb < 1 := by nlinarith only [hwb_pos, hwb2, hd_pos, hom_pos]
  have hchi_a := IsDD_chiTupR hu_nn hu_lt1 hv_pos.le hv_lt1 hwa_pos hwa_lt1
  have hchi_b := IsDD_chiTupR hu_nn hu_lt1 hv_pos.le hv_lt1 hwb_pos hwb_lt1
  have hca := IsDD_second_conv hchi_a hwa2
  have hcb := IsDD_second_conv hchi_b hwb2
  have hF := hchi_a.2.2.2.2.1
  have hp0_eq : p0 = 1 - v ^ 2 := by linarith only [hv2]
  have hp1_eq : p1 = 1 - (v * u) ^ 2 := by linarith only [hvu2]
  have hpd_eq : p0 + δ * (p1 - p0) = 1 - (v * wb) ^ 2 := by
    linear_combination (1 - δ) * hv2 + δ * hvu2 + v ^ 2 * hwb2
  have hpt_eq : p0 + (1 - δ) * (p1 - p0) = 1 - (v * wa) ^ 2 := by
    linear_combination δ * hv2 + (1 - δ) * hvu2 + v ^ 2 * hwa2
  have hGp0 : G p0 = v * Rfun v := by
    rw [hp0_eq]; exact G_one_sub_sq_eq_R hv_pos.le hv_lt1.le
  have hGp1 : G p1 = v * u * Rfun (v * u) := by
    rw [hp1_eq]; exact G_one_sub_sq_eq_R (by positivity) (by nlinarith only [hv_pos, hv_lt1,
      hu_nn, hu_lt1])
  have hGpd : G (p0 + δ * (p1 - p0)) = v * wb * Rfun (v * wb) := by
    rw [hpd_eq]; exact G_one_sub_sq_eq_R (by positivity) (by nlinarith only [hv_pos, hv_lt1,
      hwb_pos, hwb_lt1])
  have hGpt : G (p0 + (1 - δ) * (p1 - p0)) = v * wa * Rfun (v * wa) := by
    rw [hpt_eq]; exact G_one_sub_sq_eq_R (by positivity) (by nlinarith only [hv_pos, hv_lt1,
      hwa_pos, hwa_lt1])
  have hcomm_u : u * v = v * u := mul_comm u v
  have hcomm_a : wa * v = v * wa := mul_comm wa v
  have hcomm_b : wb * v = v * wb := mul_comm wb v
  have h1v : 1 * v = v := one_mul v
  rw [hcomm_u, hcomm_a, h1v] at hca
  rw [hcomm_u, hcomm_b, h1v] at hcb
  rw [hcomm_u, h1v] at hF
  obtain ⟨hp2_1, hp2_2⟩ := pair2R_eq c u v δ
  have hD_eq : pairD δ p0 p1 =
      4 * δ * (1 - δ) * v * (1 - u * u) ^ 2 * (pair2R c u v δ).1 := by
    unfold pairD
    rw [hp2_1, hGp0, hGp1, hGpd, hGpt]
    linear_combination (v / 2) * (hca + hcb)
  have hS_eq : pairS (c.alpha : ℝ) p0 p1 =
      v * ((c.alpha : ℝ) * u * Rfun (v * u) + (1 - (c.alpha : ℝ)) * Rfun v) := by
    unfold pairS; rw [hGp0, hGp1]; ring
  have hW_eq : pairW p0 p1 =
      v * (1 - u * u) * (v + (chiTupR u v wa).t02 / (g0 : ℝ)) := by
    unfold pairW
    rw [hGp0, hGp1, hp0_eq, hp1_eq]
    field_simp [hg0_ne]
    linear_combination -v * hF
  have hE_eq : pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1) -
      4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 =
      4 * δ * (1 - δ) * v ^ 2 * (1 - u * u) ^ 2 * (pair2R c u v δ).2 := by
    rw [hD_eq, hS_eq, hW_eq, hp2_1, hp2_2]
    ring
  refine ⟨by rw [hD_eq]; positivity, ?_⟩
  linarith only [hE_eq, show 0 < 4 * δ * (1 - δ) * v ^ 2 * (1 - u * u) ^ 2 * (pair2R c u v δ).2
    by positivity]

private theorem pairInequalityAcrossInterior {c : Cell} (hcert : PairBoxCert c) {δ p0 p1 : ℝ}
    (hd0 : (c.d0 : ℝ) ≤ δ) (hd1 : δ ≤ (c.d1 : ℝ))
    (hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 1)
    (hd_pos : 0 < δ) (hd_half : δ < 1 / 2)
    (hp0_case2 : p0 < 1 - (13 / 16) ^ 2) (hp1_case1 : (13 / 16) ^ 2 < p1) :
    0 < pairD δ p0 p1 ∧
      4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 <
        pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1) := by
  have h1d_pos : 0 < 1 - δ := by linarith only [hd_half]
  have hs2_pos : 0 < 4 * δ * (1 - δ) := by positivity
  set l := Real.sqrt p0
  set u := Real.sqrt (1 - p1)
  have hl_nn : 0 ≤ l := Real.sqrt_nonneg _
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hl2 : l ^ 2 = p0 := Real.sq_sqrt hp0
  have hu2 : u ^ 2 = 1 - p1 := Real.sq_sqrt (by linarith only [hp1])
  have hl_le : l ≤ 19 / 32 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 32)]
    exact Real.sqrt_le_sqrt (by linarith only [hp0_case2])
  have hu_le : u ≤ 19 / 32 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 32)]
    exact Real.sqrt_le_sqrt (by linarith only [hp1_case1])
  have hbox : InBox3 c l u δ := ⟨hl_nn, hl_le, hu_nn, hu_le, hd0, hd1⟩
  obtain ⟨hY_pos, hE_pos⟩ := hcert.2.2 l u δ hbox
  set z := 1 - l * l - u * u
  have hz_eq : z = p1 - p0 := by
    change 1 - l * l - u * u = p1 - p0
    linear_combination -hl2 - hu2
  have hz_pos : 0 < z := by linarith only [hz_eq, hp01]
  set lp := Real.sqrt (l * l + δ * z)
  set up := Real.sqrt (u * u + δ * z)
  have hlp_pos : 0 < lp := Real.sqrt_pos.mpr (by positivity)
  have hup_pos : 0 < up := Real.sqrt_pos.mpr (by positivity)
  have hlp2 : lp ^ 2 = l * l + δ * z := Real.sq_sqrt (by positivity)
  have hup2 : up ^ 2 = u * u + δ * z := Real.sq_sqrt (by positivity)
  have hlp2_lt1 : lp ^ 2 < 1 := by
    rw [hlp2, hz_eq]; nlinarith only [hl2, hp0, hp01, hp1, hd_half]
  have hup2_lt1 : up ^ 2 < 1 := by
    rw [hup2, hz_eq]; nlinarith only [hu2, hp0, hp01, hp1, hd_half]
  have hlp_lt1 : lp < 1 := by nlinarith only [hlp_pos, hlp2_lt1]
  have hup_lt1 : up < 1 := by nlinarith only [hup_pos, hup2_lt1]
  have hllp_pos : 0 < l + lp := by linarith only [hl_nn, hlp_pos]
  have huup_pos : 0 < u + up := by linarith only [hu_nn, hup_pos]
  have hnt : IsDD l lp lp (Nfun l) (Nfun lp) (Nfun lp) (nmrNTup2R l lp) :=
    (IsDD_NMR (IsDD_idTup2 l lp) hl_nn (by linarith only [hl_le])
      hlp_pos.le hlp_lt1 hlp_pos.le hlp_lt1.le).1
  have hrt : IsDD u up up (Rfun u) (Rfun up) (Rfun up) (nmrRTup2R u up) :=
    (IsDD_NMR (IsDD_idTup2 u up) hu_nn (by linarith only [hu_le])
      hup_pos.le hup_lt1 hup_pos.le hup_lt1.le).2.2
  rcases hnt with ⟨hnt0, hnt1, _, hnt01, _, _, _⟩
  rcases hrt with ⟨hrt0, hrt1, _, hrt01, _, _, _⟩
  have hGp0 : G p0 = l ^ 2 * Nfun l := by
    rw [← hl2]; exact G_sq_eq_N hl_nn (by linarith only [hl_le])
  have hGp1 : G p1 = u * Rfun u := by
    have hp1_eq : p1 = 1 - u ^ 2 := by linarith only [hu2]
    rw [hp1_eq]; exact G_one_sub_sq_eq_R hu_nn (by linarith only [hu_le])
  have hpd_eq : p0 + δ * (p1 - p0) = lp ^ 2 := by
    linear_combination -hl2 - δ * hz_eq - hlp2
  have hpt_eq : p0 + (1 - δ) * (p1 - p0) = 1 - up ^ 2 := by
    linear_combination hu2 + δ * hz_eq + hup2
  have hGpd : G (p0 + δ * (p1 - p0)) = lp ^ 2 * Nfun lp := by
    rw [hpd_eq]; exact G_sq_eq_N hlp_pos.le hlp_lt1.le
  have hGpt : G (p0 + (1 - δ) * (p1 - p0)) = up * Rfun up := by
    rw [hpt_eq]; exact G_one_sub_sq_eq_R hup_pos.le hup_lt1.le
  obtain ⟨hp3_1, hp3_2⟩ := pair3R_eq c l u δ
  change (pair3R c l u δ).1 =
    (nmrNTup2R l lp).t1 + l * l * (nmrNTup2R l lp).t01 / (l + lp) +
      ((nmrRTup2R u up).t1 + u * (nmrRTup2R u up).t01) / (u + up) at hp3_1
  change (pair3R c l u δ).2 =
    ((pair3R c l u δ).1 / (8 * (1 - δ) * z)) *
      (((c.alpha : ℝ) * u * (nmrRTup2R u up).t0 +
          (1 - (c.alpha : ℝ)) * l * l * (nmrNTup2R l lp).t0) +
        (c.Lam : ℝ) * (4 * δ * (1 - δ)) * z ^ 2 *
          ((pair3R c l u δ).1 / (8 * (1 - δ) * z))) -
      (c.mu : ℝ) *
        (1 - (u * (nmrRTup2R u up).t0 - l * l * (nmrNTup2R l lp).t0) /
          ((g0 : ℝ) * z)) ^ 2 at hp3_2
  have h_lp_sub : δ * z / (l + lp) = lp - l := by
    rw [div_eq_iff hllp_pos.ne']
    linear_combination -hlp2
  have h_up_sub : δ * z / (u + up) = up - u := by
    rw [div_eq_iff huup_pos.ne']
    linear_combination -hup2
  have hY_eq : pairD δ p0 p1 = δ * z / 2 * (pair3R c l u δ).1 := by
    have hY_step : δ * z / 2 * (pair3R c l u δ).1 =
        (δ * z * (nmrNTup2R l lp).t1 +
          l * l * (nmrNTup2R l lp).t01 * (δ * z / (l + lp)) +
          ((nmrRTup2R u up).t1 + u * (nmrRTup2R u up).t01) * (δ * z / (u + up))) / 2 := by
      rw [hp3_1]; ring
    rw [hY_step, h_lp_sub, h_up_sub]
    unfold pairD
    rw [hGp0, hGp1, hGpd, hGpt, hnt1, hrt1]
    linear_combination
      (Nfun lp / 2) * hlp2 -
      (l ^ 2 / 2) * hnt01 -
      (u / 2) * hrt01
  have hS_eq : pairS (c.alpha : ℝ) p0 p1 =
      (c.alpha : ℝ) * u * (nmrRTup2R u up).t0 +
        (1 - (c.alpha : ℝ)) * l * l * (nmrNTup2R l lp).t0 := by
    unfold pairS
    rw [hGp0, hGp1, ← hnt0, ← hrt0]
    ring
  have hth_eq : pairW p0 p1 =
      z * (1 - (u * (nmrRTup2R u up).t0 - l * l * (nmrNTup2R l lp).t0) / ((g0 : ℝ) * z)) := by
    have hdiv : z * ((u * (nmrRTup2R u up).t0 - l * l * (nmrNTup2R l lp).t0) / ((g0 : ℝ) * z)) =
        (u * (nmrRTup2R u up).t0 - l * l * (nmrNTup2R l lp).t0) / (g0 : ℝ) := by
      rw [← mul_div_assoc, mul_comm (g0 : ℝ) z, ← div_div, mul_div_cancel_left₀ _ hz_pos.ne']
    rw [mul_sub, mul_one, hdiv]
    unfold pairW
    rw [hGp0, hGp1, ← hz_eq, ← hnt0, ← hrt0]
    ring
  have hK_eq : 4 * δ * (1 - δ) * z ^ 2 * ((pair3R c l u δ).1 / (8 * (1 - δ) * z)) =
      pairD δ p0 p1 := by
    rw [hY_eq]
    have h8 : 8 * (1 - δ) * z ≠ 0 := by positivity
    rw [← mul_div_assoc, div_eq_iff h8]
    ring
  have hE_eq : pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1) -
      4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 =
      4 * δ * (1 - δ) * z ^ 2 * (pair3R c l u δ).2 := by
    rw [hp3_2, ← hS_eq, hth_eq, ← hK_eq]
    ring
  refine ⟨by rw [hY_eq]; positivity, ?_⟩
  linarith only [hE_eq, show 0 < 4 * δ * (1 - δ) * z ^ 2 * (pair3R c l u δ).2 by positivity]

/-- (M) Lemma 9.7 (l. 2700-2708): if `(Z₁, E₁) > 0` on the Case 1 box, `(Z₂, E₂) > 0` on the Case 2
box, and
`(Y₃, E₃) > 0` on the Case 3 box, then the pair inequality (S1) (`PairInequality c`) holds for the
cell `c`. -/
theorem pairInequality_of_pairBoxCert {c : Cell} (hs : CellSane c) (hcert : PairBoxCert c) :
    PairInequality c := by
  intro δ p0 p1 hd0 hd1 hp0 hp01 hp1
  rcases hs with ⟨_, _, _, _, _, _, _, hd0_pos, _, hd1_half⟩
  have hd_pos : 0 < δ := lt_of_lt_of_le (by exact_mod_cast hd0_pos) hd0
  have hd_half : δ < 1 / 2 := by
    have : (c.d1 : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hd1_half
    norm_num at this
    linarith
  by_cases hp1_case1 : p1 ≤ (13 / 16) ^ 2
  · exact pairInequalityLowerEndpoint hcert hd0 hd1 hp0 hp01 hd_pos hd_half hp1_case1
  · by_cases hp0_case2 : 1 - (13 / 16) ^ 2 ≤ p0
    · exact pairInequalityUpperEndpoint hcert hd0 hd1 hp01 hp1 hd_pos hd_half hp0_case2
    · exact pairInequalityAcrossInterior hcert hd0 hd1 hp0 hp01 hp1 hd_pos hd_half
        (lt_of_not_ge hp0_case2) (lt_of_not_ge hp1_case1)

end QStab.Sec9
