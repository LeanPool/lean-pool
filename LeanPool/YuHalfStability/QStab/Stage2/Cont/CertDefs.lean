/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Scalar

/-!
# Section 10.7 and (C) Lemma `continuationcert`: certificate definitions

The correlation-cell certificate conditions and the cover of `[1/4, 27/50]` for `(C)` Lemma
`continuationcert` (`refs/check/corrections_and_improvements.tex`, l. 498–564;
`refs/check/programs/continuation.py`), split out of `CertIface.lean` (statements unchanged) so that
the
kernel certificate files `QStab/Stage2/Cont/Cert/*.lean` can import them and be imported by
`CertIface.lean`:
* `CertAt ρ_a ρ_b ρ`: items (i)–(iv) of `(C)` Lemma `continuationcert` (l. 507–516).
* `contBreak`, `contBreaks`, `contCells`: the 98 closed correlation cells `[ρ_a, ρ_b]` covering
  `[1/4, 27/50]`.
* `contBreaks_bounds` (proved by `decide`) and `cert_cover` (proved by list induction): every
  `ρ ∈ [1/4, 27/50]` lies in a cell `[ρ_a, ρ_b] ∈ contCells` with `1/4 ≤ ρ_a < ρ_b ≤ 27/50`.
-/

@[expose] public section

namespace QStab.Cont

open Set Real

/-! ## Certificate conditions on a correlation cell (`(C)` Lemma `continuationcert`, l. 503–516) -/

/-- The certificate conditions (i)–(iv) of `(C)` Lemma `continuationcert` (l. 507–516) at a
correlation `ρ` inside a cell `[ρ_a, ρ_b]`, with window endpoints `b = ρ_a - 1/50`,
`c = ρ_b + 1/50`, and tail cutoff `y_1 = 199/200` (`continuation.py` l. 230–277). -/
structure CertAt (ρa ρb ρ : ℝ) : Prop where
  /-- Item (i): `0 < p_*(ρ)` (`(C)` l. 508; `continuation.py` l. 235). -/
  pstar_pos : 0 < pstar ρ
  /-- Item (i): `p_*(ρ) < 1` (`(C)` l. 508; `continuation.py` l. 235). -/
  pstar_lt_one : pstar ρ < 1
  /-- Item (i): `Φ(M(ρ)) > 0` (`(C)` l. 508; `continuation.py` l. 235). -/
  PhiM_pos : 0 < PhiM ρ
  /-- Item (i): `q_{\rm lo}(ρ) > 0` (`(C)` l. 508; `continuation.py` l. 238). -/
  qlo_pos : 0 < qlo ρ
  /-- Item (i): `t_1(ρ) + t_2(ρ) < 2` (`(C)` l. 508; `continuation.py` l. 245). -/
  absorb : t1 ρ + t2 ρ < 2
  /-- Item (ii): `Γ''(ρ, y) > 0` on `[b, y_1]` (`(C)` l. 509; `continuation.py` l. 251). -/
  TP_curv : ∀ y ∈ Icc (ρa - (etaCont : ℝ)) (y1Cont : ℝ), 0 < Gamma2 ρ y
  /-- Item (ii): on `[0, b]`, either `Γ(ρ, y) > 0` or `l_M(ρ, y) < 0` (`(C)` l. 509–510;
  `continuation.py` l. 253). -/
  TP_left : ∀ y ∈ Icc (0 : ℝ) (ρa - (etaCont : ℝ)), 0 < Gamma ρ y ∨ lM ρ y < 0
  /-- Item (ii): the tail inequality at `y_1 = 199/200` (`(M)` Lemma 10.9(d), l. 3548; `(C)` l. 510;
  `continuation.py` l. 255–257). -/
  TP_tail : 0 < (y1Cont : ℝ) * phi (y1Cont : ℝ) - (1 + pstar ρ) * Fsup ^ 2 - PhiM ρ + pstar ρ * M ρ
  /-- Item (iii): `(V1)` on `[x_*, 1)` (`(C)` l. 511; `continuation.py` l. 259). -/
  V1_tail : ∀ x ∈ Ico (xstar : ℝ) 1, PhiM ρ / (pi0 : ℝ) < P0 ρ x
  /-- Item (iii): `Q_w''(ρ, x) > 0` on `[b, c]` with `w = 7/5` (`(C)` l. 511; `continuation.py` l.
  262). -/
  Q_curv : ∀ x ∈ Icc (ρa - (etaCont : ℝ)) (ρb + (etaCont : ℝ)), 0 < Qw2 (wMain : ℝ) ρ x
  /-- Item (iii): `Q_w(ρ, x) > 0` on `[0, b]` with `w = 7/5` (`(C)` l. 511–512; `continuation.py` l.
  264). -/
  Q_left : ∀ x ∈ Icc (0 : ℝ) (ρa - (etaCont : ℝ)), 0 < Qw (wMain : ℝ) ρ x
  /-- Item (iii): `Q_w(ρ, x) > 0` on `[c, x_*]` with `w = 7/5` (`(C)` l. 511–512; `continuation.py`
  l. 266). -/
  Q_mid : ∀ x ∈ Icc (ρb + (etaCont : ℝ)) (xstar : ℝ), 0 < Qw (wMain : ℝ) ρ x
  /-- Item (iii): `Q_w(ρ, x) > 0` on `[x_*, 1)` with `w = 21/500` (`(C)` l. 512–513;
  `continuation.py` l. 268). -/
  Q_tail : ∀ x ∈ Ico (xstar : ℝ) 1, 0 < Qw (wTail : ℝ) ρ x
  /-- Item (iv): `(Ξ_+)'(ρ, x) > 0` on `[b, c]` (`(C)` l. 514; `continuation.py` l. 270). -/
  KA_deriv_minus : ∀ x ∈ Icc (ρa - (etaCont : ℝ)) (ρb + (etaCont : ℝ)), 0 < XiMinus1 ρ x
  /-- Item (iv): `(Ξ_-)'(ρ, x) > 0` on `[b, c]` (`(C)` l. 514; `continuation.py` l. 270). -/
  KA_deriv_plus : ∀ x ∈ Icc (ρa - (etaCont : ℝ)) (ρb + (etaCont : ℝ)), 0 < XiPlus1 ρ x
  /-- Item (iv): `Ξ_+(ρ, x) < 0` on `[0, b]` (`(C)` l. 514; `continuation.py` l. 272). -/
  KA_left_minus : ∀ x ∈ Icc (0 : ℝ) (ρa - (etaCont : ℝ)), XiMinus ρ x < 0
  /-- Item (iv): `Ξ_-(ρ, x) < 0` on `[0, b]` (`(C)` l. 514; `continuation.py` l. 272). -/
  KA_left_plus : ∀ x ∈ Icc (0 : ℝ) (ρa - (etaCont : ℝ)), XiPlus ρ x < 0
  /-- Item (iv): `Ξ_+(ρ, x) > 0` on `[c, 1)` (`(C)` l. 515; `continuation.py` l. 274). -/
  KA_right_minus : ∀ x ∈ Ico (ρb + (etaCont : ℝ)) 1, 0 < XiMinus ρ x
  /-- Item (iv): `Ξ_-(ρ, x) > 0` on `[c, 1)` (`(C)` l. 515; `continuation.py` l. 274). -/
  KA_right_plus : ∀ x ∈ Ico (ρb + (etaCont : ℝ)) 1, 0 < XiPlus ρ x

/-! ## The 98 correlation cells covering `[1/4, 27/50]` (`continuation.py` l. 279–304) -/

/-- Breakpoint formula `1/4 + 29 m / 25600` for `m ∈ [0, 256]`. -/
def contBreak (m : ℕ) : ℚ := 1 / 4 + 29 * (m : ℚ) / 25600

/-- The 99 breakpoint indices `m` produced by adaptive bisection in `continuation.py`:
step `1` on `[0, 10]` (10 cells), step `2` on `[10, 116]` (53 cells), step `4` on `[116, 256]` (35
cells). -/
def contBreaks : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
   12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50,
   52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90,
   92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116,
   120, 124, 128, 132, 136, 140, 144, 148, 152, 156, 160, 164, 168, 172, 176, 180,
   184, 188, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228, 232, 236, 240, 244,
   248, 252, 256]

/-- The 98 correlation cells `(ρ_a, ρ_b)` covering `[1/4, 27/50]`. -/
def contCells : List (ℚ × ℚ) :=
  (contBreaks.zip contBreaks.tail).map (fun p => (contBreak p.1, contBreak p.2))

/-- Every consecutive pair `(m_1, m_2)` of breakpoint indices satisfies `m_1 < m_2 ≤ 256`. -/
theorem contBreaks_bounds :
    ∀ p ∈ contBreaks.zip contBreaks.tail, p.1 < p.2 ∧ p.2 ≤ 256 := by
  decide

private lemma chain_cover {α : Type*} (g : α → ℝ) :
    ∀ (a b : α) (l : List α) {x : ℝ},
      g a ≤ x → x ≤ g ((b :: l).getLast (List.cons_ne_nil b l)) →
      ∃ p ∈ List.zip (a :: b :: l) (b :: l), g p.1 ≤ x ∧ x ≤ g p.2
  | a, b, [], _, hax, hxb => ⟨(a, b), List.mem_cons_self, hax, hxb⟩
  | a, b, c :: l, x, hax, hlast => by
    rcases le_total x (g b) with hxb | hbx
    · exact ⟨(a, b), List.mem_cons_self, hax, hxb⟩
    · obtain ⟨p, hp, hp1, hp2⟩ := chain_cover g b c l hbx hlast
      exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩

/-- Coverage of `[1/4, 27/50]` by the 98 cells `contCells` (`(C)` l. 503–504; `continuation.py` l.
298–300). -/
theorem cert_cover {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (27 / 50)) :
    ∃ c ∈ contCells,
      (1 / 4 : ℝ) ≤ (c.1 : ℝ) ∧ (c.1 : ℝ) < (c.2 : ℝ) ∧ (c.2 : ℝ) ≤ 27 / 50 ∧
        ρ ∈ Icc (c.1 : ℝ) (c.2 : ℝ) := by
  have h0 : (contBreak 0 : ℝ) ≤ ρ := by
    have : (contBreak 0 : ℝ) = 1 / 4 := by norm_num [contBreak]
    linarith [hρ.1]
  have h256 : ρ ≤ (contBreak 256 : ℝ) := by
    have : (contBreak 256 : ℝ) = 27 / 50 := by norm_num [contBreak]
    linarith [hρ.2]
  obtain ⟨p, hp, hp1, hp2⟩ :=
    chain_cover (fun m : ℕ => (contBreak m : ℝ)) 0 1 (contBreaks.tail.tail) h0 h256
  have hmem : (contBreak p.1, contBreak p.2) ∈ contCells :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨hplt, hple⟩ := contBreaks_bounds p hp
  have hp1_lt : (p.1 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hplt
  have hp2_le : (p.2 : ℝ) ≤ 256 := by exact_mod_cast hple
  have hp1_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
  refine ⟨(contBreak p.1, contBreak p.2), hmem, ?_, ?_, ?_, hp1, hp2⟩
  · dsimp only; unfold contBreak; push_cast; linarith
  · dsimp only; unfold contBreak; push_cast; linarith
  · dsimp only; unfold contBreak; push_cast; linarith

end QStab.Cont
