/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Trig.SphereKit

/-!
# C549Bridge

Kepler.Text.TaylorSecond.NLI6.C549StmtBridge — lane `c549-stmt-bridge-w1`
(C549 G5 prerequisite: the A1/A2/A3 statement bridge; zero-landing).

Connects the G4 leaf theorem `∀ x, xBoxMem x → 0 < F549 x` (x-space,
`[4, 6.3504]^6` = `[2, 2.52]^6` squared) to the `lpIneqStatement_089` y-box
statement `∀ y ∈ [2, 2.52]^6, dihY y < 1893/1000` (`Kepler.Assembly.
LpIneqProps`, HOL `lp_ineqs` `5490182221`).  Prerequisites:

* **A1** `dihY y1..y6 = dihXf (y1*y1)..(y6*y6)` — definitional
  (`Kepler.Text.SphereKit`, sphere.hl `dih_y`);
* **A2** `atn2 A B = arctan (B/A)` for `0 < A` — the `circle` branch of HOL
  `atn2` (`p25w_atn2_eq_arctan`, Part02.lean:721), re-proved verbatim as
  `c549sb_atn2_eq_arctan` (the 4.32 pool has no `Part02` olean);
* **A3** `delta_x ≥ 128` on `[4, 6.3504]^6` — HOL
  `reference/flyspeck/text_formalization/tame/Inequalities.hl:157`
  (`delta_x_pos`): per-slot concave-quadratic corner descent (HOL `lemma`,
  `lemma1..6`, `main_lemma`), witnesses verbatim, symbolically verified
  against `SphereKit.deltaX` by `gen/gen_bridge.py` before emission; the
  64-corner minimum is exactly `128` (HOL's bound is tight).  Only explicit
  `(x - x0) * (a * x0 + a * x + b)` factorizations and exact rational
  `norm_num` corner evaluations — no `nlinarith` in the descent.

`dihAtn`/`F549` are verbatim copies of `C549Align.dihAtn`/`C549Align.F549`
(`C549W1/C549F549.lean`); the agreement is `rfl` (audit probe on 4.36, where
the island carries the `C549W1` oleans).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no proof-escaping
`set_option` (the single `autoImplicit false` is a tightening, same as the
sibling lane products); default `maxRecDepth`; imports only
`Kepler.Text.SphereKit`.
-/

@[expose] public section


namespace Kepler.Nli.Slim.C549Bridge

open Kepler.Text

/-- The `lpIneqStatement_089` y-box: `[2, 2.52]^6`.  The lower bound is the
decimal literal `2.0` verbatim from `lpIneqStatement_089` (in current Mathlib
`(2 : ℝ)` and `(2.0 : ℝ)` are *not* defeq, so the box predicate must carry the
same literal form as the statement it feeds). -/
def yBoxMem (y : Fin 6 → ℝ) : Prop := ∀ i : Fin 6, 2.0 ≤ y i ∧ y i ≤ 2.52

/-- The x-box: square image of `yBoxMem`, i.e. `[4, 6.3504]^6`
(`6.3504 = 2.52 * 2.52` exactly). -/
def xBoxMem (x : Fin 6 → ℝ) : Prop := ∀ i : Fin 6, 4 ≤ x i ∧ x i ≤ 6.3504

theorem xBoxMem_sq {y : Fin 6 → ℝ} (hy : yBoxMem y) :
    xBoxMem (fun i => y i * y i) := by
  intro i
  obtain ⟨hlo, hhi⟩ := hy i
  refine ⟨?_, ?_⟩
  · have h2 : (0 : ℝ) ≤ y i - 2 := by linarith
    have hp : (y i - 2) * (y i - 2) ≥ 0 := mul_nonneg h2 h2
    nlinarith [hp]
  · have h1 : (0 : ℝ) ≤ y i := by linarith
    have hp : y i * (2.52 - y i) ≥ 0 := mul_nonneg h1 (by linarith)
    nlinarith [hp]

/-! ## A2. `atn2` right-half-plane branch resolution -/

/-- `atn2` circle branch: with `0 < A` the first `if` fires and `atn2 A B =
arctan (B/A)`.  Verbatim logic of `p25w_atn2_eq_arctan`
(PackingAuto25/Part02.lean:721); renamed here because the 4.32 pool does not
carry a `Part02` olean. -/
theorem c549sb_atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · have hBA : 0 < B / A := div_pos hb2 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_pos hBA]
    ring
  · have hBA : B / A < 0 := div_neg_of_neg_of_pos hb3 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_neg hBA]
    ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb
    rw [hB, abs_zero] at hle
    linarith

/-! ## A3. `delta_x ≥ 128` on `[4, 6.3504]^6` (HOL `delta_x_pos`) -/

/-- HOL Inequalities.hl `lemma`/`lemma'`: a strictly concave quadratic on
`[x0, x1]` is at least its value at one of the endpoints. -/
theorem quadMin2 {a b c x x0 x1 : ℝ} (ha : a < 0) (h0 : x0 ≤ x) (h1 : x ≤ x1) :
    a * x0 * x0 + b * x0 + c ≤ a * x * x + b * x + c ∨
      a * x1 * x1 + b * x1 + c ≤ a * x * x + b * x + c := by
  by_cases hsign : 0 ≤ a * x0 + a * x + b
  · left
    have e : a * x * x + b * x + c =
        a * x0 * x0 + b * x0 + c + (x - x0) * (a * x0 + a * x + b) := by ring
    have hp : 0 ≤ (x - x0) * (a * x0 + a * x + b) :=
      mul_nonneg (by linarith) hsign
    rw [e]
    linarith
  · right
    have hx01 : x0 ≤ x1 := h0.trans h1
    have hmono : a * x1 ≤ a * x0 := by nlinarith
    have hneg : a * x1 + a * x + b ≤ 0 := by linarith
    have e : a * x * x + b * x + c =
        a * x1 * x1 + b * x1 + c + (x1 - x) * (-(a * x1 + a * x + b)) := by ring
    have hp : 0 ≤ (x1 - x) * (-(a * x1 + a * x + b)) :=
      mul_nonneg (by linarith) (by linarith)
    rw [e]
    linarith

/-- HOL `lemma1` witness: `delta_x` as a concave quadratic in slot 1
(`a = -x4`). -/
theorem deltaX_quad_1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 =
      -x4 * x1 * x1 + (x2*x5 - x2*x6 - x3*x5 + x3*x6 + x4*(x2 + x3 - x4 + x5 + x6)) * x1 +
        (-x2*x3*x4 + x2*x5*(-x2 + x3 + x4 - x5 + x6) + x3*x6*(x2 - x3 + x4 + x5 - x6) - x4*x5*x6) :=
          by
  simp only [deltaX]
  ring

/-- HOL `lemma2` witness: `delta_x` as a concave quadratic in slot 2
(`a = -x5`). -/
theorem deltaX_quad_2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 =
      -x5 * x2 * x2 + (x1*x4 - x1*x6 - x3*x4 + x3*x6 + x5*(x1 + x3 + x4 - x5 + x6)) * x2 +
        (-x1*x3*x5 + x1*x4*(-x1 + x3 - x4 + x5 + x6) + x3*x6*(x1 - x3 + x4 + x5 - x6) - x4*x5*x6) :=
          by
  simp only [deltaX]
  ring

/-- HOL `lemma3` witness: `delta_x` as a concave quadratic in slot 3
(`a = -x6`). -/
theorem deltaX_quad_3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 =
      -x6 * x3 * x3 + (x1*x4 - x1*x5 - x2*x4 + x2*x5 + x6*(x1 + x2 + x4 + x5 - x6)) * x3 +
        (-x1*x2*x6 + x1*x4*(-x1 + x2 - x4 + x5 + x6) + x2*x5*(x1 - x2 + x4 - x5 + x6) - x4*x5*x6) :=
          by
  simp only [deltaX]
  ring

/-- HOL `lemma4` witness: `delta_x` as a concave quadratic in slot 4
(`a = -x1`). -/
theorem deltaX_quad_4 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 =
      -x1 * x4 * x4 + (x1*(-x1 + x2 + x3 + x5 + x6) - x2*x3 + x2*x5 + x3*x6 - x5*x6) * x4 +
        (-x1*x2*x6 - x1*x3*x5 + x2*x5*(x1 - x2 + x3 - x5 + x6) + x3*x6*(x1 + x2 - x3 + x5 - x6)) :=
          by
  simp only [deltaX]
  ring

/-- HOL `lemma5` witness: `delta_x` as a concave quadratic in slot 5
(`a = -x2`). -/
theorem deltaX_quad_5 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 =
      -x2 * x5 * x5 + (-x1*x3 + x1*x4 + x2*(x1 - x2 + x3 + x4 + x6) + x3*x6 - x4*x6) * x5 +
        (-x1*x2*x6 + x1*x4*(-x1 + x2 + x3 - x4 + x6) - x2*x3*x4 + x3*x6*(x1 + x2 - x3 + x4 - x6)) :=
          by
  simp only [deltaX]
  ring

/-- HOL `lemma6` witness: `delta_x` as a concave quadratic in slot 6
(`a = -x3`). -/
theorem deltaX_quad_6 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 =
      -x3 * x6 * x6 + (-x1*x2 + x1*x4 + x2*x5 + x3*(x1 + x2 - x3 + x4 + x5) - x4*x5) * x6 +
        (-x1*x3*x5 + x1*x4*(-x1 + x2 + x3 - x4 + x5) - x2*x3*x4 + x2*x5*(x1 - x2 + x3 + x4 - x5)) :=
          by
  simp only [deltaX]
  ring

/-- HOL `lemma1`: slot-1 corner reduction (partner slot 4). -/
theorem slot1 (x1 x2 x3 x4 x5 x6 : ℝ) (hlo : (4 : ℝ) ≤ x1) (hhi : x1 ≤ 6.3504)
    (hp : (4 : ℝ) ≤ x4) :
    deltaX 4 x2 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
      deltaX 6.3504 x2 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  rw [deltaX_quad_1 x1 x2 x3 x4 x5 x6, deltaX_quad_1 4 x2 x3 x4 x5 x6,
    deltaX_quad_1 6.3504 x2 x3 x4 x5 x6]
  exact quadMin2 (a := -x4) (by linarith) hlo hhi

/-- HOL `lemma2`: slot-2 corner reduction (partner slot 5). -/
theorem slot2 (x1 x2 x3 x4 x5 x6 : ℝ) (hlo : (4 : ℝ) ≤ x2) (hhi : x2 ≤ 6.3504)
    (hp : (4 : ℝ) ≤ x5) :
    deltaX x1 4 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
      deltaX x1 6.3504 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  rw [deltaX_quad_2 x1 x2 x3 x4 x5 x6, deltaX_quad_2 x1 4 x3 x4 x5 x6,
    deltaX_quad_2 x1 6.3504 x3 x4 x5 x6]
  exact quadMin2 (a := -x5) (by linarith) hlo hhi

/-- HOL `lemma3`: slot-3 corner reduction (partner slot 6). -/
theorem slot3 (x1 x2 x3 x4 x5 x6 : ℝ) (hlo : (4 : ℝ) ≤ x3) (hhi : x3 ≤ 6.3504)
    (hp : (4 : ℝ) ≤ x6) :
    deltaX x1 x2 4 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
      deltaX x1 x2 6.3504 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  rw [deltaX_quad_3 x1 x2 x3 x4 x5 x6, deltaX_quad_3 x1 x2 4 x4 x5 x6,
    deltaX_quad_3 x1 x2 6.3504 x4 x5 x6]
  exact quadMin2 (a := -x6) (by linarith) hlo hhi

/-- HOL `lemma4`: slot-4 corner reduction (partner slot 1). -/
theorem slot4 (x1 x2 x3 x4 x5 x6 : ℝ) (hlo : (4 : ℝ) ≤ x4) (hhi : x4 ≤ 6.3504)
    (hp : (4 : ℝ) ≤ x1) :
    deltaX x1 x2 x3 4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
      deltaX x1 x2 x3 6.3504 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  rw [deltaX_quad_4 x1 x2 x3 x4 x5 x6, deltaX_quad_4 x1 x2 x3 4 x5 x6,
    deltaX_quad_4 x1 x2 x3 6.3504 x5 x6]
  exact quadMin2 (a := -x1) (by linarith) hlo hhi

/-- HOL `lemma5`: slot-5 corner reduction (partner slot 2). -/
theorem slot5 (x1 x2 x3 x4 x5 x6 : ℝ) (hlo : (4 : ℝ) ≤ x5) (hhi : x5 ≤ 6.3504)
    (hp : (4 : ℝ) ≤ x2) :
    deltaX x1 x2 x3 x4 4 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
      deltaX x1 x2 x3 x4 6.3504 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  rw [deltaX_quad_5 x1 x2 x3 x4 x5 x6, deltaX_quad_5 x1 x2 x3 x4 4 x6,
    deltaX_quad_5 x1 x2 x3 x4 6.3504 x6]
  exact quadMin2 (a := -x2) (by linarith) hlo hhi

/-- HOL `lemma6`: slot-6 corner reduction (partner slot 3). -/
theorem slot6 (x1 x2 x3 x4 x5 x6 : ℝ) (hlo : (4 : ℝ) ≤ x6) (hhi : x6 ≤ 6.3504)
    (hp : (4 : ℝ) ≤ x3) :
    deltaX x1 x2 x3 x4 x5 4 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
      deltaX x1 x2 x3 x4 x5 6.3504 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  rw [deltaX_quad_6 x1 x2 x3 x4 x5 x6, deltaX_quad_6 x1 x2 x3 x4 x5 4,
    deltaX_quad_6 x1 x2 x3 x4 x5 6.3504]
  exact quadMin2 (a := -x3) (by linarith) hlo hhi

/-- HOL `delta_x_pos` final stage: all 64 corners give `delta_x ≥ 128`
(exact `norm_num`; corner minimum 128 = 128.0000). -/
theorem corner128 (v1 v2 v3 v4 v5 v6 : ℝ)
    (h1 : v1 = 4 ∨ v1 = 6.3504) (h2 : v2 = 4 ∨ v2 = 6.3504)
    (h3 : v3 = 4 ∨ v3 = 6.3504) (h4 : v4 = 4 ∨ v4 = 6.3504)
    (h5 : v5 = 4 ∨ v5 = 6.3504) (h6 : v6 = 4 ∨ v6 = 6.3504) :
    128 ≤ deltaX v1 v2 v3 v4 v5 v6 := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;>
    simp only [h1, h2, h3, h4, h5, h6, deltaX] <;> norm_num
/-- HOL `delta_x_pos` (Inequalities.hl:157): nested corner descent with HOL
`main_lemma` inlined into the `.trans` chains at the 64 leaves. -/
theorem deltaX_ge_128 (x1 x2 x3 x4 x5 x6 : ℝ)
    (b1 : (4 : ℝ) ≤ x1) (t1 : x1 ≤ 6.3504) (b2 : (4 : ℝ) ≤ x2) (t2 : x2 ≤ 6.3504)
    (b3 : (4 : ℝ) ≤ x3) (t3 : x3 ≤ 6.3504) (b4 : (4 : ℝ) ≤ x4) (t4 : x4 ≤ 6.3504)
    (b5 : (4 : ℝ) ≤ x5) (t5 : x5 ≤ 6.3504) (b6 : (4 : ℝ) ≤ x6) (t6 : x6 ≤ 6.3504) :
    128 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  rcases slot1 x1 x2 x3 x4 x5 x6 b1 t1 b4 with h1 | h1
  · rcases slot2 4 x2 x3 x4 x5 x6 b2 t2 b5 with h2 | h2
    · rcases slot3 4 4 x3 x4 x5 x6 b3 t3 b6 with h3 | h3
      · rcases slot4 4 4 4 x4 x5 x6 b4 t4 (by norm_num) with h4 | h4
        · rcases slot5 4 4 4 4 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 4 4 4 4 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 4 4 4 4 4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans
              h1)))))
            · exact (corner128 4 4 4 4 4 6.3504 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans
              h1)))))
          · rcases slot6 4 4 4 4 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 4 4 4 6.3504 4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans
              h1)))))
            · exact (corner128 4 4 4 4 6.3504 6.3504 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl
              rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
        · rcases slot5 4 4 4 6.3504 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 4 4 4 6.3504 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 4 4 6.3504 4 4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans
              h1)))))
            · exact (corner128 4 4 4 6.3504 4 6.3504 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr
              rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 4 4 4 6.3504 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 4 4 6.3504 6.3504 4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr
              rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 4 4 6.3504 6.3504 6.3504 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
      · rcases slot4 4 4 6.3504 x4 x5 x6 b4 t4 (by norm_num) with h4 | h4
        · rcases slot5 4 4 6.3504 4 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 4 4 6.3504 4 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 4 6.3504 4 4 4 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
              (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans
              h1)))))
            · exact (corner128 4 4 6.3504 4 4 6.3504 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl
              rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 4 4 6.3504 4 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 4 6.3504 4 6.3504 4 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl
              rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 4 6.3504 4 6.3504 6.3504 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
        · rcases slot5 4 4 6.3504 6.3504 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 4 4 6.3504 6.3504 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 4 6.3504 6.3504 4 4 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr
              rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 4 6.3504 6.3504 4 6.3504 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
              (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 4 4 6.3504 6.3504 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 4 6.3504 6.3504 6.3504 4 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
              (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 4 6.3504 6.3504 6.3504 6.3504 (Or.inl rfl) (Or.inl rfl) (Or.inr
              rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
    · rcases slot3 4 6.3504 x3 x4 x5 x6 b3 t3 b6 with h3 | h3
      · rcases slot4 4 6.3504 4 x4 x5 x6 b4 t4 (by norm_num) with h4 | h4
        · rcases slot5 4 6.3504 4 4 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 4 6.3504 4 4 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 6.3504 4 4 4 4 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans
              h1)))))
            · exact (corner128 4 6.3504 4 4 4 6.3504 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl
              rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 4 6.3504 4 4 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 6.3504 4 4 6.3504 4 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl
              rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 6.3504 4 4 6.3504 6.3504 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
              (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
        · rcases slot5 4 6.3504 4 6.3504 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 4 6.3504 4 6.3504 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 6.3504 4 6.3504 4 4 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr
              rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 6.3504 4 6.3504 4 6.3504 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 4 6.3504 4 6.3504 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 6.3504 4 6.3504 6.3504 4 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 6.3504 4 6.3504 6.3504 6.3504 (Or.inl rfl) (Or.inr rfl) (Or.inl
              rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
      · rcases slot4 4 6.3504 6.3504 x4 x5 x6 b4 t4 (by norm_num) with h4 | h4
        · rcases slot5 4 6.3504 6.3504 4 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 4 6.3504 6.3504 4 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 6.3504 6.3504 4 4 4 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl
              rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 6.3504 6.3504 4 4 6.3504 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 4 6.3504 6.3504 4 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 6.3504 6.3504 4 6.3504 4 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 6.3504 6.3504 4 6.3504 6.3504 (Or.inl rfl) (Or.inr rfl) (Or.inr
              rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
        · rcases slot5 4 6.3504 6.3504 6.3504 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 4 6.3504 6.3504 6.3504 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 6.3504 6.3504 6.3504 4 4 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
              (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 4 6.3504 6.3504 6.3504 4 6.3504 (Or.inl rfl) (Or.inr rfl) (Or.inr
              rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
          · rcases slot6 4 6.3504 6.3504 6.3504 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 4 6.3504 6.3504 6.3504 6.3504 4 (Or.inl rfl) (Or.inr rfl) (Or.inr
              rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
            · exact (corner128 4 6.3504 6.3504 6.3504 6.3504 6.3504 (Or.inl rfl) (Or.inr rfl)
              (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans
              (h4.trans (h3.trans (h2.trans h1)))))
  · rcases slot2 6.3504 x2 x3 x4 x5 x6 b2 t2 b5 with h2 | h2
    · rcases slot3 6.3504 4 x3 x4 x5 x6 b3 t3 b6 with h3 | h3
      · rcases slot4 6.3504 4 4 x4 x5 x6 b4 t4 (by norm_num) with h4 | h4
        · rcases slot5 6.3504 4 4 4 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 6.3504 4 4 4 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 4 4 4 4 4 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans
              h1)))))
            · exact (corner128 6.3504 4 4 4 4 6.3504 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl
              rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 6.3504 4 4 4 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 4 4 4 6.3504 4 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl
              rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 4 4 4 6.3504 6.3504 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
        · rcases slot5 6.3504 4 4 6.3504 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 6.3504 4 4 6.3504 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 4 4 6.3504 4 4 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr
              rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 4 4 6.3504 4 6.3504 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 6.3504 4 4 6.3504 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 4 4 6.3504 6.3504 4 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 4 4 6.3504 6.3504 6.3504 (Or.inr rfl) (Or.inl rfl) (Or.inl
              rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
      · rcases slot4 6.3504 4 6.3504 x4 x5 x6 b4 t4 (by norm_num) with h4 | h4
        · rcases slot5 6.3504 4 6.3504 4 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 6.3504 4 6.3504 4 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 4 6.3504 4 4 4 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl
              rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 4 6.3504 4 4 6.3504 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 6.3504 4 6.3504 4 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 4 6.3504 4 6.3504 4 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 4 6.3504 4 6.3504 6.3504 (Or.inr rfl) (Or.inl rfl) (Or.inr
              rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
        · rcases slot5 6.3504 4 6.3504 6.3504 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 6.3504 4 6.3504 6.3504 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 4 6.3504 6.3504 4 4 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
              (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 4 6.3504 6.3504 4 6.3504 (Or.inr rfl) (Or.inl rfl) (Or.inr
              rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
          · rcases slot6 6.3504 4 6.3504 6.3504 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 4 6.3504 6.3504 6.3504 4 (Or.inr rfl) (Or.inl rfl) (Or.inr
              rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
            · exact (corner128 6.3504 4 6.3504 6.3504 6.3504 6.3504 (Or.inr rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans
              (h4.trans (h3.trans (h2.trans h1)))))
    · rcases slot3 6.3504 6.3504 x3 x4 x5 x6 b3 t3 b6 with h3 | h3
      · rcases slot4 6.3504 6.3504 4 x4 x5 x6 b4 t4 (by norm_num) with h4 | h4
        · rcases slot5 6.3504 6.3504 4 4 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 6.3504 6.3504 4 4 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 6.3504 4 4 4 4 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl
              rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 6.3504 4 4 4 6.3504 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
              (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
          · rcases slot6 6.3504 6.3504 4 4 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 6.3504 4 4 6.3504 4 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
              (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 6.3504 4 4 6.3504 6.3504 (Or.inr rfl) (Or.inr rfl) (Or.inl
              rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
        · rcases slot5 6.3504 6.3504 4 6.3504 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 6.3504 6.3504 4 6.3504 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 6.3504 4 6.3504 4 4 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 6.3504 4 6.3504 4 6.3504 (Or.inr rfl) (Or.inr rfl) (Or.inl
              rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
          · rcases slot6 6.3504 6.3504 4 6.3504 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 6.3504 4 6.3504 6.3504 4 (Or.inr rfl) (Or.inr rfl) (Or.inl
              rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
            · exact (corner128 6.3504 6.3504 4 6.3504 6.3504 6.3504 (Or.inr rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans
              (h4.trans (h3.trans (h2.trans h1)))))
      · rcases slot4 6.3504 6.3504 6.3504 x4 x5 x6 b4 t4 (by norm_num) with h4 | h4
        · rcases slot5 6.3504 6.3504 6.3504 4 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 6.3504 6.3504 6.3504 4 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 6.3504 6.3504 4 4 4 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans (h3.trans
              (h2.trans h1)))))
            · exact (corner128 6.3504 6.3504 6.3504 4 4 6.3504 (Or.inr rfl) (Or.inr rfl) (Or.inr
              rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
          · rcases slot6 6.3504 6.3504 6.3504 4 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 6.3504 6.3504 4 6.3504 4 (Or.inr rfl) (Or.inr rfl) (Or.inr
              rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
            · exact (corner128 6.3504 6.3504 6.3504 4 6.3504 6.3504 (Or.inr rfl) (Or.inr rfl)
              (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans
              (h4.trans (h3.trans (h2.trans h1)))))
        · rcases slot5 6.3504 6.3504 6.3504 6.3504 x5 x6 b5 t5 (by norm_num) with h5 | h5
          · rcases slot6 6.3504 6.3504 6.3504 6.3504 4 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 6.3504 6.3504 6.3504 4 4 (Or.inr rfl) (Or.inr rfl) (Or.inr
              rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)).trans (h6.trans (h5.trans (h4.trans
              (h3.trans (h2.trans h1)))))
            · exact (corner128 6.3504 6.3504 6.3504 6.3504 4 6.3504 (Or.inr rfl) (Or.inr rfl)
              (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)).trans (h6.trans (h5.trans
              (h4.trans (h3.trans (h2.trans h1)))))
          · rcases slot6 6.3504 6.3504 6.3504 6.3504 6.3504 x6 b6 t6 (by norm_num) with h6 | h6
            · exact (corner128 6.3504 6.3504 6.3504 6.3504 6.3504 4 (Or.inr rfl) (Or.inr rfl)
              (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)).trans (h6.trans (h5.trans
              (h4.trans (h3.trans (h2.trans h1)))))
            · exact (corner128 6.3504 6.3504 6.3504 6.3504 6.3504 6.3504 (Or.inr rfl) (Or.inr rfl)
              (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).trans (h6.trans (h5.trans
              (h4.trans (h3.trans (h2.trans h1)))))

/-- A3 in the shape the G5 bridge consumes. -/
theorem deltaX_ge_128_fun (x : Fin 6 → ℝ) (hx : xBoxMem x) :
    128 ≤ deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
      0 < Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  have hd : 128 ≤ deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
    deltaX_ge_128 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hx 0).1 (hx 0).2 (hx 1).1 (hx 1).2 (hx 2).1 (hx 2).2
      (hx 3).1 (hx 3).2 (hx 4).1 (hx 4).2 (hx 5).1 (hx 5).2
  refine ⟨hd, ?_⟩
  have hp : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by linarith
  have hx0 : 0 < x 0 := by linarith [(hx 0).1]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hx0) hp)

/-! ## Statement functions, the A1+A2 bridge, the bank -/

/-- `dihatn_x` in x-space; verbatim = `C549Align.dihAtn` (`C549W1/C549F549.lean`). -/
noncomputable def dihAtn (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) /
    Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

/-- `1.893 - dih_x`; verbatim = `C549Align.F549`. -/
noncomputable def F549 (x : Fin 6 → ℝ) : ℝ := (1893 : ℝ) / 1000 - dihAtn x

/-- A1+A2+A3: `dihAtn` at the square image is exactly `dihY`. -/
theorem dihAtn_sq_eq_dihY (y : Fin 6 → ℝ) (hy : yBoxMem y) :
    dihAtn (fun i => y i * y i) = dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) := by
  have hA3 := deltaX_ge_128_fun (fun i => y i * y i) (xBoxMem_sq hy)
  have hA : 0 < Real.sqrt (4 * (y 0 * y 0) *
      deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4)
        (y 5 * y 5)) := hA3.2
  have h2 := c549sb_atn2_eq_arctan
    (A := Real.sqrt (4 * (y 0 * y 0) * deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
      (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)))
    (B := -(deltaX4 (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4)
      (y 5 * y 5))) hA
  simp only [dihAtn, dihY, dihXf, h2]

/-- G5 bridge: G4 leaf positivity implies `lp_ineqs` #89 on the y-box. -/
theorem c549_bank_bridge (hleaf : ∀ x, xBoxMem x → 0 < F549 x)
    (y : Fin 6 → ℝ) (hy : yBoxMem y) :
    dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) < (1893 : ℝ) / 1000 := by
  have hpos := hleaf (fun i => y i * y i) (xBoxMem_sq hy)
  rw [F549, dihAtn_sq_eq_dihY y hy] at hpos
  exact sub_pos.mp hpos

/-- `lpIneqStatement_089`-shaped discharge: the body matches
`Kepler.Assembly.LpIneqProps.lpIneqStatement_089` verbatim (that bank module
is deliberately not imported here to keep the Text-layer import face clean;
G5's bank wiring instantiates this theorem at the def). -/
theorem c549_bank_bridge_089 (hleaf : ∀ x, xBoxMem x → 0 < F549 x) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2.0 : ℝ) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y2 ∧ y2 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y4 ∧ y4 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y5 ∧ y5 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y6 ∧ y6 ≤ (2.52 : ℝ)) →
      ((dihY y1 y2 y3 y4 y5 y6) < (1.893 : ℝ)) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have e : (1.893 : ℝ) = (1893 : ℝ) / 1000 := by norm_num
  rw [e]
  refine c549_bank_bridge hleaf ![y1, y2, y3, y4, y5, y6] ?_
  unfold yBoxMem
  intro i
  fin_cases i <;> assumption

end Kepler.Nli.Slim.C549Bridge
