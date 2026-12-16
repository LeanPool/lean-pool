/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Conditions

/-!
# Certificate for rational conditions (S5) and (S6) ((M) Section 9.7.4, Lemma 9.13, Remark 9.14)

Proves parameter sanity (`CellSane`), root monotonicity (S5) (`RootMono`), `δ`-range linkage (S6)
(`LinkageCell`), contiguity of the ten cells, and coverage of `13/25 ≤ ρ ≤ R_old` (`cells_cover`) by
exact
rational comparisons, following (M) Lemma 9.13 (l. 3152-3160), (C) Proposition `induction` (l.
444-450, 484-485),
and `refs/check/programs/induction.py` (`linkage`, l. 381-395).

This file contains no `sorry`.
-/

@[expose] public section

namespace QStab.Sec9

/-! ## Exact rational checks on `ROWS` (`induction.py` l. 381-395) -/

/-- Parameter sanity (`CellSane`) holds for all ten cells (`induction.py` l. 384, 388). -/
theorem cellSane_cell (k : Fin 10) : CellSane (cell k) := by
  fin_cases k <;>
    norm_num [CellSane, cell, cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- Exact rational inequality for (S5) ((M) Lemma 9.13, l. 3153-3154; `induction.py` l. 385-387):
with `a = 1 - max(α, 1 - α)/Λ` and `s₁ = r₁² - 1`, `a > 0` and `s₁² μ < a² L_G² Λ`. -/
theorem rootMono_rat_cell (k : Fin 10) :
    let c := cell k
    let a := 1 - max c.alpha (1 - c.alpha) / c.Lam
    let s1 := c.r1 ^ 2 - 1
    0 < a ∧ s1 ^ 2 * c.mu < a ^ 2 * LG ^ 2 * c.Lam := by
  fin_cases k <;>
    norm_num [LG, cell, cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- Exact rational inequality for (S6) ((M) Lemma 9.13, l. 3155-3156; `induction.py` l. 389-390):
`4 d₀ (1 - d₀) ≤ (r₀² - 1)²` and `(r₁² - 1)² ≤ 4 d₁ (1 - d₁)`. -/
theorem linkage_rat_cell (k : Fin 10) :
    let c := cell k
    4 * c.d0 * (1 - c.d0) ≤ (c.r0 ^ 2 - 1) ^ 2 ∧
      (c.r1 ^ 2 - 1) ^ 2 ≤ 4 * c.d1 * (1 - c.d1) := by
  fin_cases k <;>
    norm_num [cell, cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- Contiguity of the ten cells (`induction.py` l. 391-392): `(cell k).r1 = (cell (k+1)).r0`. -/
theorem cells_contiguous (k : Fin 9) : (cell k.castSucc).r1 = (cell k.succ).r0 := by
  fin_cases k <;> rfl

/-! ## Proof of (S5) (`RootMono`) for all ten cells ((M) Lemma 9.13, l. 3152-3154) -/

/-- **(S5) Root monotonicity** holds for all ten cells ((M) Lemma 9.5 (S5), l. 2409-2413; Lemma
9.13,
l. 3152-3154). -/
theorem rootMono_cell (k : Fin 10) : RootMono (cell k) := by
  intro s hs0 hs1
  have hsane := cellSane_cell k
  obtain ⟨hr0, hr01, _, _, _, hLam, hmu, _, _, _⟩ := hsane
  have hrat := rootMono_rat_cell k
  dsimp only at hrat
  set c := cell k
  set a : ℚ := 1 - max c.alpha (1 - c.alpha) / c.Lam
  set s1 : ℚ := c.r1 ^ 2 - 1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hrat.1
  have hineq : ((s1 : ℝ) ^ 2 * (c.mu : ℝ)) < (a : ℝ) ^ 2 * (LG : ℝ) ^ 2 * (c.Lam : ℝ) := by
    exact_mod_cast hrat.2
  have hLamR : (0 : ℝ) < (c.Lam : ℝ) := by exact_mod_cast hLam
  have hmuR : (0 : ℝ) < (c.mu : ℝ) := by exact_mod_cast hmu
  have hLGR : (0 : ℝ) < (LG : ℝ) := by unfold LG; norm_num
  have ha_eq : (a : ℝ) = 1 - max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) / (c.Lam : ℝ) := by
    dsimp [a]
    push_cast
    rfl
  have hs1_eq : (s1 : ℝ) = (c.r1 : ℝ) ^ 2 - 1 := by
    dsimp [s1]
    push_cast
    rfl
  rw [← ha_eq]
  have hle : (s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) ≤
      ((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right (hs1.trans_eq hs1_eq.symm) hLGR.le
  have hlt : ((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) < (a : ℝ) := by
    have hsq_eq : (((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) ^ 2 =
        ((s1 : ℝ) ^ 2 * (c.mu : ℝ)) / ((LG : ℝ) ^ 2 * (c.Lam : ℝ)) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), div_mul_div_comm]
    have hsq_lt : (((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) ^ 2 < (a : ℝ) ^ 2
      := by
      rw [hsq_eq, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 ha_pos.le hsq_lt
  linarith

/-! ## Proof of (S6) (`LinkageCell` and `cells_cover`) ((M) Lemma 9.13, l. 3155-3160) -/

/-- Monotonicity of `t ↦ 4 t (1 - t)` on `[0, 1/2]`: if `a, b ≤ 1/2` and `4 a (1 - a) ≤ 4 b (1 -
b)`,
then `a ≤ b`. -/
private lemma le_of_four_mul_one_sub_le {a b : ℝ} (ha : a ≤ 1 / 2) (hb : b ≤ 1 / 2)
    (h : 4 * a * (1 - a) ≤ 4 * b * (1 - b)) : a ≤ b := by
  have hdiff : 0 ≤ 4 * (b - a) * (1 - a - b) := by
    calc 0 ≤ 4 * b * (1 - b) - 4 * a * (1 - a) := sub_nonneg.mpr h
      _ = 4 * (b - a) * (1 - a - b) := by ring
  have hsum : 0 < 1 - a - b ∨ a = b := by
    rcases ( show a + b ≤ 1 by linarith ).lt_or_eq with hlt | heq
    · left; linarith
    · right; linarith
  rcases hsum with hpos | rfl
  · nlinarith
  · exact le_refl a

/-- **(S6) Cell linkage** holds for all ten cells ((M) Lemma 9.5 (S6), l. 2415-2416; Lemma 9.13, l.
3155-3156). -/
theorem linkageCell_cell (k : Fin 10) : LinkageCell (cell k) := by
  intro ρ ⟨hρ0, hρ1, hr0, hr1⟩
  have hsane := cellSane_cell k
  obtain ⟨hc_r0, _, _, _, _, _, _, hd0, hd01, hd1⟩ := hsane
  have hrat := linkage_rat_cell k
  dsimp only at hrat
  set c := cell k
  have h1r0 : (1 : ℝ) < (c.r0 : ℝ) := by exact_mod_cast hc_r0
  have hd01R : (c.d0 : ℝ) < (c.d1 : ℝ) := by exact_mod_cast hd01
  have hd1_le : (c.d1 : ℝ) ≤ 1 / 2 := by
    have : (c.d1 : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hd1
    push_cast at this
    exact this.le
  have hd0_le : (c.d0 : ℝ) ≤ 1 / 2 := hd01R.le.trans hd1_le
  have hδ_le : (1 - ρ) / 2 ≤ 1 / 2 := by linarith
  have hs_eq : (Spec.D ρ ^ 2 - 1) ^ 2 = 1 - ρ ^ 2 := by
    rw [sq_D_sub_one, Real.sq_sqrt (by nlinarith)]
  have hs_lo : ((c.r0 : ℝ) ^ 2 - 1) ^ 2 ≤ (Spec.D ρ ^ 2 - 1) ^ 2 := by
    apply pow_le_pow_left₀ (by nlinarith)
    nlinarith
  have hs_hi : (Spec.D ρ ^ 2 - 1) ^ 2 ≤ ((c.r1 : ℝ) ^ 2 - 1) ^ 2 := by
    have : 0 ≤ Spec.D ρ ^ 2 - 1 := by nlinarith
    apply pow_le_pow_left₀ this
    nlinarith [D_nonneg ρ]
  have hrat1 : 4 * (c.d0 : ℝ) * (1 - (c.d0 : ℝ)) ≤ ((c.r0 : ℝ) ^ 2 - 1) ^ 2 := by
    exact_mod_cast hrat.1
  have hrat2 : ((c.r1 : ℝ) ^ 2 - 1) ^ 2 ≤ 4 * (c.d1 : ℝ) * (1 - (c.d1 : ℝ)) := by
    exact_mod_cast hrat.2
  have hδ4 : 4 * ((1 - ρ) / 2) * (1 - (1 - ρ) / 2) = 1 - ρ ^ 2 := four_delta_mul_one_sub ρ
  constructor
  · apply le_of_four_mul_one_sub_le hd0_le hδ_le
    linarith
  · apply le_of_four_mul_one_sub_le hδ_le hd1_le
    linarith

/-- `D(R_old) = 11139 / 10000 = (cell 0).r0` ((C) Prop. `induction`, l. 444; `Spec.R_old`). -/
theorem D_R_old : Spec.D Spec.ROld = (cell0.r0 : ℝ) := by
  unfold Spec.D Spec.ROld cell0
  push_cast
  have h1 : 0 ≤ 1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 := by norm_num
  have h2 : 0 ≤ (11139 / 10000 : ℝ) ^ 2 - 1 := by norm_num
  rw [Real.sq_sqrt h1, show 1 - (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2) =
    ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 by ring, Real.sqrt_sq h2,
    show 1 + ((11139 / 10000 : ℝ) ^ 2 - 1) = (11139 / 10000 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]

/-- `D(13 / 25) ≤ 13635 / 10000 = (cell 9).r1` ((M) Table 2, l. 2376; Lemma 9.13, l. 3157-3160). -/
theorem D_13_25_le : Spec.D (13 / 25) ≤ (cell9.r1 : ℝ) := by
  unfold Spec.D cell9
  push_cast
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have : Real.sqrt (1 - (13 / 25 : ℝ) ^ 2) ≤ (13635 / 10000 : ℝ) ^ 2 - 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  linarith

/-- Any `r ∈ [(cell 0).r0, (cell 9).r1]` belongs to `[(cell k).r0, (cell k).r1]` for some `k : Fin
10`. -/
private lemma exists_cell_of_r_mem {r : ℝ} (hlo : (cell0.r0 : ℝ) ≤ r) (hhi : r ≤ (cell9.r1 : ℝ)) :
    ∃ k : Fin 10, ((cell k).r0 : ℝ) ≤ r ∧ r ≤ ((cell k).r1 : ℝ) := by
  by_cases h0 : r ≤ (cell0.r1 : ℝ)
  · exact ⟨0, hlo, h0⟩
  by_cases h1 : r ≤ (cell1.r1 : ℝ)
  · exact ⟨1, le_of_not_ge h0, h1⟩
  by_cases h2 : r ≤ (cell2.r1 : ℝ)
  · exact ⟨2, le_of_not_ge h1, h2⟩
  by_cases h3 : r ≤ (cell3.r1 : ℝ)
  · exact ⟨3, le_of_not_ge h2, h3⟩
  by_cases h4 : r ≤ (cell4.r1 : ℝ)
  · exact ⟨4, le_of_not_ge h3, h4⟩
  by_cases h5 : r ≤ (cell5.r1 : ℝ)
  · exact ⟨5, le_of_not_ge h4, h5⟩
  by_cases h6 : r ≤ (cell6.r1 : ℝ)
  · exact ⟨6, le_of_not_ge h5, h6⟩
  by_cases h7 : r ≤ (cell7.r1 : ℝ)
  · exact ⟨7, le_of_not_ge h6, h7⟩
  by_cases h8 : r ≤ (cell8.r1 : ℝ)
  · exact ⟨8, le_of_not_ge h7, h8⟩
  exact ⟨9, le_of_not_ge h8, hhi⟩

/-- **(S6) Coverage** ((M) Lemma 9.5 (S6), l. 2416-2419; Lemma 9.13, l. 3156-3160; (C) Prop.
`induction`,
l. 444-450): every `ρ ∈ [13/25, R_old]` belongs to one of the ten cells. -/
theorem cells_cover {ρ : ℝ} (hlo : 13 / 25 ≤ ρ) (hhi : ρ ≤ Spec.ROld) :
    ∃ k : Fin 10, InCell (cell k) ρ := by
  have hR_lt_one : Spec.ROld < 1 := by
    unfold Spec.ROld
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := hhi.trans_lt hR_lt_one
  have hDr_lo : (cell0.r0 : ℝ) ≤ Spec.D ρ := by
    rw [← D_R_old]
    exact D_antitoneOn ⟨hρ0.le, hρ1.le⟩ ⟨by linarith, hR_lt_one.le⟩ hhi
  have hDr_hi : Spec.D ρ ≤ (cell9.r1 : ℝ) := by
    refine (D_antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hρ0.le, hρ1.le⟩ hlo).trans D_13_25_le
  obtain ⟨k, hk0, hk1⟩ := exists_cell_of_r_mem hDr_lo hDr_hi
  exact ⟨k, hρ0, hρ1, hk0, hk1⟩

end QStab.Sec9
