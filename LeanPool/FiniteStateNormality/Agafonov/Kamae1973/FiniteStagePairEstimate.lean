/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.PaintedInternalPairLaw

/-!
# Finite-stage pair-law estimate

Internal windows of the selected painted blocks inherit the selected block-law
estimate by contraction and stationarity. The starts outside those windows
have total relative mass at most the sum of the macroblock, tail, and internal
edge budgets. This is the pair-law estimate in the finite painting argument
for Kamae (1973), Theorem 3, p. 139, finite painting lemma 15.
-/

@[expose] public section



namespace Agafonov.Kamae1973
open scoped BigOperators
noncomputable section

private theorem selectedInternalLaw_eq_rescaled_internalWindow {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ)
    (hH : 0 < H) (hL : 0 < L) (hQ : 2 ≤ Q)
    (_hr : 1 ≤ r) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    selectedInternalLaw t a L Q H r hrL offset label =
      fun w =>
        (L : ℝ) / ((L + 1 - r : ℕ) : ℝ) *
          internalWindowLaw L r
            (selectedPairLaw t a L Q H offset label) w := by
  classical
  let : Nonempty (SelectedBlock H Q) :=
    ⟨⟨⟨0, hH⟩, ⟨0, by omega⟩⟩⟩
  have hblock : (Fintype.card (SelectedBlock H Q) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hLreal : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hwindowNat : 0 < L + 1 - r := by omega
  have hwindow : ((L + 1 - r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hwindowNat)
  funext w
  have hmap := internalWindowLaw_selectedPair_eq
    t a L Q H r hrL offset label w
  unfold selectedInternalLaw
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hmap]
  field_simp [hblock, hLreal, hwindow]

private theorem finiteLOne_const_mul {D : Type*} [Fintype D]
    (c : ℝ) (hc : 0 ≤ c) (p q : D → ℝ) :
    finiteLOne (fun d => c * p d) (fun d => c * q d) =
      c * finiteLOne p q := by
  classical
  unfold finiteLOne
  calc
    (∑ d : D, |c * p d - c * q d|) =
      ∑ d : D, c * |p d - q d| := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ = c * ∑ d : D, |p d - q d| := by
      rw [Finset.mul_sum]

private theorem law_eq_rescaled_internalWindow {C : Type*}
    [Fintype C] [DecidableEq C]
    (ν : BlockFamily C) (L r : ℕ)
    (hL : 0 < L) (hr : 1 ≤ r) (hrL : r ≤ L) :
    ν.law r =
      fun w => (L : ℝ) / ((L + 1 - r : ℕ) : ℝ) *
        internalWindowLaw L r (ν.law L) w := by
  have hwindowNat : 0 < L + 1 - r := by omega
  have hwindow : ((L + 1 - r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hwindowNat)
  have hLreal : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  funext w
  have hstat := congrFun
    (stationary_internalWindow_average ν L r hL hr hrL) w
  rw [hstat]
  field_simp [hwindow, hLreal]

private theorem selectedInternalDomain_card_le_stage {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength) :
    Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) ≤ T := by
  calc
    Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) =
      data.macroblocks * (param.blocksPerMacro - 1) *
        (param.blockLength + 1 - r) :=
      selectedInternalDomain_card _ _ _ _
    _ ≤ data.macroblocks * (param.blocksPerMacro - 1) *
        param.blockLength := by
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ data.macroblocks * param.blocksPerMacro * param.blockLength := by
      exact Nat.mul_le_mul_right param.blockLength
        (Nat.mul_le_mul_left data.macroblocks (by omega))
    _ = data.macroblocks * param.macroLength := by
      rw [param.macro_eq]
      ring
    _ ≤ T := by
      rw [data.macroblocks_eq]
      exact Nat.div_mul_le_self T param.macroLength

private theorem selectedBlockCells_card_le_stage {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param) :
    Fintype.card (SelectedBlock data.macroblocks param.blocksPerMacro) *
        param.blockLength ≤ T := by
  calc
    Fintype.card (SelectedBlock data.macroblocks param.blocksPerMacro) *
        param.blockLength =
      data.macroblocks * (param.blocksPerMacro - 1) *
        param.blockLength := by rw [selectedBlock_card]
    _ ≤ data.macroblocks * param.blocksPerMacro * param.blockLength := by
      exact Nat.mul_le_mul_right param.blockLength
        (Nat.mul_le_mul_left data.macroblocks (by omega))
    _ = data.macroblocks * param.macroLength := by
      rw [param.macro_eq]
      ring
    _ ≤ T := by
      rw [data.macroblocks_eq]
      exact Nat.div_mul_le_self T param.macroLength

private theorem StageAssignmentData.scaled_internal_error_le {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (hT : 0 < T) (hH : 0 < data.macroblocks)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength) :
    (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) *
      finiteLOne
        (selectedInternalLaw t a param.blockLength param.blocksPerMacro
          data.macroblocks r hrL data.offsets data.labels)
        (ν.law r) ≤
      9 * β := by
  let c : ℝ :=
    (param.blockLength : ℝ) /
      ((param.blockLength + 1 - r : ℕ) : ℝ)
  let d : ℝ :=
    (Fintype.card
      (SelectedBlock data.macroblocks param.blocksPerMacro ×
        Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ)
  let lam := selectedPairLaw t a param.blockLength param.blocksPerMacro
    data.macroblocks data.offsets data.labels
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hwindowNat : 0 < param.blockLength + 1 - r := by omega
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hselected :
      selectedInternalLaw t a param.blockLength param.blocksPerMacro
          data.macroblocks r hrL data.offsets data.labels =
        fun w => c * internalWindowLaw param.blockLength r lam w := by
    dsimp [c, lam]
    exact selectedInternalLaw_eq_rescaled_internalWindow
      t a param.blockLength param.blocksPerMacro data.macroblocks r
      hH hL param.two_le_blocksPerMacro hr hrL data.offsets data.labels
  have htarget :
      ν.law r =
        fun w => c * internalWindowLaw param.blockLength r
          (ν.law param.blockLength) w := by
    dsimp [c]
    exact law_eq_rescaled_internalWindow ν param.blockLength r hL hr hrL
  have hscaled :
      finiteLOne
        (selectedInternalLaw t a param.blockLength param.blocksPerMacro
          data.macroblocks r hrL data.offsets data.labels)
        (ν.law r) =
      c * finiteLOne
        (internalWindowLaw param.blockLength r lam)
        (internalWindowLaw param.blockLength r
          (ν.law param.blockLength)) := by
    rw [hselected, htarget]
    exact finiteLOne_const_mul c hc _ _
  have hcontract :=
    internalWindowMap_lOne_contraction param.blockLength r hL hr hrL
      lam (ν.law param.blockLength)
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hwindow :
      ((param.blockLength + 1 - r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hwindowNat)
  have hdc :
      d * c =
        ((Fintype.card
          (SelectedBlock data.macroblocks param.blocksPerMacro) *
            param.blockLength : ℕ) : ℝ) / (T : ℝ) := by
    dsimp [d, c]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp [hwindow, ne_of_gt hTreal]
  have hdc_le : d * c ≤ 1 := by
    rw [hdc]
    apply (div_le_one hTreal).2
    exact_mod_cast selectedBlockCells_card_le_stage data
  calc
    d * finiteLOne
        (selectedInternalLaw t a param.blockLength param.blocksPerMacro
          data.macroblocks r hrL data.offsets data.labels)
        (ν.law r) =
      (d * c) * finiteLOne
        (internalWindowLaw param.blockLength r lam)
        (internalWindowLaw param.blockLength r
          (ν.law param.blockLength)) := by
      rw [hscaled]
      ring
    _ ≤ finiteLOne
        (internalWindowLaw param.blockLength r lam)
        (internalWindowLaw param.blockLength r
          (ν.law param.blockLength)) := by
      have hnonneg := finiteLOne_nonneg
        (internalWindowLaw param.blockLength r lam)
        (internalWindowLaw param.blockLength r
          (ν.law param.blockLength))
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hdc_le hnonneg
    _ ≤ finiteLOne lam (ν.law param.blockLength) := hcontract
    _ ≤ 9 * β := data.selected_pair_close

private theorem coreDeletionFraction_le
    (T L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hT : 0 < T) (hfloor : H = T / (Q * L)) :
    ((T - H * ((Q - 1) * L) : ℕ) : ℝ) / (T : ℝ) ≤
      (1 : ℝ) / Q + ((Q * L : ℕ) : ℝ) / T := by
  let M := Q * L
  let C := (Q - 1) * L
  have hM : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (by omega) hL
  have hMsplit : M = C + L := by
    dsimp [M, C]
    nth_rewrite 1 [show Q = (Q - 1) + 1 by omega]
    rw [Nat.add_mul, one_mul]
  have hlower : H * M ≤ T := by
    rw [hfloor]
    exact Nat.div_mul_le_self T M
  have hdecomp : T = T % M + H * M := by
    calc
      T = T % M + M * (T / M) := (Nat.mod_add_div T M).symm
      _ = T % M + H * M := by rw [← hfloor, Nat.mul_comm]
  have hmod : T % M < M := Nat.mod_lt T hM
  have hupper : T ≤ H * M + M := by omega
  have hsplit : H * M = H * C + H * L := by
    rw [hMsplit, Nat.mul_add]
  have hsmall : H * C ≤ T := by omega
  have hdeleted : T - H * C ≤ H * L + M := by omega
  have hdeletedReal :
      ((T - H * C : ℕ) : ℝ) ≤
        ((H * L : ℕ) : ℝ) + (M : ℝ) := by
    exact_mod_cast hdeleted
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hQreal : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcrossNat : Q * (H * L) ≤ T := by
    calc
      Q * (H * L) = H * M := by
        dsimp [M]
        ring
      _ ≤ T := hlower
  have hcrossReal :
      (Q : ℝ) * ((H * L : ℕ) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hcrossNat
  have hHLratio :
      ((H * L : ℕ) : ℝ) / (T : ℝ) ≤ (1 : ℝ) / (Q : ℝ) := by
    have hdiv :
        ((H * L : ℕ) : ℝ) ≤ (T : ℝ) / (Q : ℝ) := by
      apply (le_div_iff₀ hQreal).2
      simpa [mul_comm] using hcrossReal
    apply (div_le_iff₀ hTreal).2
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  change ((T - H * C : ℕ) : ℝ) / (T : ℝ) ≤
    (1 : ℝ) / Q + (M : ℝ) / T
  calc
    ((T - H * C : ℕ) : ℝ) / (T : ℝ) ≤
        (((H * L : ℕ) : ℝ) + (M : ℝ)) / (T : ℝ) :=
      (div_le_div_iff_of_pos_right hTreal).2 hdeletedReal
    _ = ((H * L : ℕ) : ℝ) / (T : ℝ) + (M : ℝ) / (T : ℝ) := by
      rw [add_div]
    _ ≤ (1 : ℝ) / (Q : ℝ) + (M : ℝ) / (T : ℝ) :=
      add_le_add_left hHLratio _

private theorem StageAssignmentData.uncovered_weight_le {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (hT : 0 < T)
    (hmacro : (param.macroLength : ℝ) / (T : ℝ) ≤ β)
    (r : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) :
    1 -
      (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) ≤
      3 * β := by
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hrL : r ≤ param.blockLength := hrR.trans param.resolution_le
  have hdomain := selectedInternalDomain_card_le_stage data r hr hrL
  have hcells := selectedBlockCells_card_le_stage data
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdomainCast :
      (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hdomain
  have honeSub :
      1 -
        (Fintype.card
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) =
        ((T - Fintype.card
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r)) : ℕ) : ℝ) / (T : ℝ) := by
    rw [Nat.cast_sub hdomain]
    field_simp [ne_of_gt hTreal]
  have hwindowSplit :
      param.blockLength + 1 - r + (r - 1) = param.blockLength := by
    omega
  have hmissingNat :
      T - data.macroblocks * (param.blocksPerMacro - 1) *
          (param.blockLength + 1 - r) =
        (T - data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength)) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) := by
    have hbaseEdge :
        data.macroblocks * (param.blocksPerMacro - 1) *
            (param.blockLength + 1 - r) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) =
        data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength) := by
      calc
        data.macroblocks * (param.blocksPerMacro - 1) *
              (param.blockLength + 1 - r) +
            data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) =
          (data.macroblocks * (param.blocksPerMacro - 1)) *
            ((param.blockLength + 1 - r) + (r - 1)) := by
              rw [Nat.mul_add]
        _ = (data.macroblocks * (param.blocksPerMacro - 1)) *
            param.blockLength := by rw [hwindowSplit]
        _ = data.macroblocks * ((param.blocksPerMacro - 1) *
            param.blockLength) := by rw [Nat.mul_assoc]
    have hcore :
        data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength) ≤ T := by
      simpa [selectedBlock_card, Nat.mul_assoc] using hcells
    have hsum :
        data.macroblocks * (param.blocksPerMacro - 1) *
              (param.blockLength + 1 - r) +
            data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) ≤ T := by
      rw [hbaseEdge]
      exact hcore
    have hedgeLe :
        data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) ≤
          T - data.macroblocks * (param.blocksPerMacro - 1) *
            (param.blockLength + 1 - r) := by
      apply Nat.le_sub_of_add_le
      simpa [Nat.add_comm] using hsum
    calc
      T - data.macroblocks * (param.blocksPerMacro - 1) *
          (param.blockLength + 1 - r) =
        (T - data.macroblocks * (param.blocksPerMacro - 1) *
            (param.blockLength + 1 - r) -
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1)) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) :=
        (Nat.sub_add_cancel hedgeLe).symm
      _ = (T -
          (data.macroblocks * (param.blocksPerMacro - 1) *
              (param.blockLength + 1 - r) +
            data.macroblocks * (param.blocksPerMacro - 1) * (r - 1))) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) := by
        rw [Nat.sub_sub]
      _ = (T - data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength)) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) := by
        rw [hbaseEdge]
  have hfloor :
      data.macroblocks =
        T / (param.blocksPerMacro * param.blockLength) := by
    calc
      data.macroblocks = T / param.macroLength := data.macroblocks_eq
      _ = T / (param.blocksPerMacro * param.blockLength) := by
        rw [param.macro_eq]
  have hcoreFraction :=
    coreDeletionFraction_le T param.blockLength param.blocksPerMacro
      data.macroblocks hL param.two_le_blocksPerMacro hT hfloor
  have hedgeRatio :
      ((data.macroblocks * (param.blocksPerMacro - 1) *
          (r - 1) : ℕ) : ℝ) / (T : ℝ) ≤
        ((r - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) := by
    have hcells' :
        data.macroblocks * (param.blocksPerMacro - 1) *
          param.blockLength ≤ T := by
      simpa [selectedBlock_card] using hcells
    have hmul := Nat.mul_le_mul_right (r - 1) hcells'
    have hmul' :
        data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) *
            param.blockLength ≤
          (r - 1) * T := by
      calc
        data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) *
            param.blockLength =
          (data.macroblocks * (param.blocksPerMacro - 1) *
            param.blockLength) * (r - 1) := by ring
        _ ≤ T * (r - 1) := hmul
        _ = (r - 1) * T := by rw [Nat.mul_comm]
    apply (div_le_div_iff₀ hTreal (Nat.cast_pos.mpr hL)).2
    exact_mod_cast hmul'
  have hedgeParam :
      ((r - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) ≤ β := by
    have hcast : ((r - 1 : ℕ) : ℝ) ≤ ((R - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hinv : 0 ≤ ((param.blockLength : ℝ)⁻¹) :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hratio :
        ((r - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) ≤
          ((R - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hcast hinv
    exact hratio.trans param.edge_le
  rw [honeSub, selectedInternalDomain_card, hmissingNat, Nat.cast_add, add_div]
  have hmacroRewritten :
      (((param.blocksPerMacro * param.blockLength : ℕ) : ℝ) / (T : ℝ)) ≤ β := by
    rw [← param.macro_eq]
    exact hmacro
  calc
    ((T - data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength) : ℕ) : ℝ) / (T : ℝ) +
        ((data.macroblocks * (param.blocksPerMacro - 1) *
          (r - 1) : ℕ) : ℝ) / (T : ℝ) ≤
      ((1 : ℝ) / param.blocksPerMacro +
        (((param.blocksPerMacro * param.blockLength : ℕ) : ℝ) / (T : ℝ))) +
        ((r - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) :=
      add_le_add hcoreFraction hedgeRatio
    _ ≤ β + β + β := by
      exact add_le_add
        (add_le_add param.reciprocal_blocks_le hmacroRewritten)
        hedgeParam
    _ = 3 * β := by ring

private theorem finiteLOne_le_scaled_restriction
    {D : Type*} [Fintype D]
    (p q s : D → ℝ) (d : ℝ)
    (_hp0 : ∀ z, 0 ≤ p z) (hq0 : ∀ z, 0 ≤ q z)
    (hp1 : ∑ z, p z = 1) (hq1 : ∑ z, q z = 1)
    (hs1 : ∑ z, s z = 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hsub : ∀ z, d * s z ≤ p z) :
    finiteLOne p q ≤ d * finiteLOne s q + 2 * (1 - d) := by
  classical
  have hpoint (z : D) :
      |p z - q z| ≤
        d * |s z - q z| + (p z - d * s z) + (1 - d) * q z := by
    have hres : 0 ≤ p z - d * s z := sub_nonneg.mpr (hsub z)
    have htail : 0 ≤ (1 - d) * q z :=
      mul_nonneg (sub_nonneg.mpr hd1) (hq0 z)
    have hid :
        p z - q z =
          d * (s z - q z) + ((p z - d * s z) - (1 - d) * q z) := by
      ring
    rw [hid]
    calc
      |d * (s z - q z) + ((p z - d * s z) - (1 - d) * q z)| ≤
          |d * (s z - q z)| +
            |(p z - d * s z) - (1 - d) * q z| := abs_add_le _ _
      _ ≤ |d * (s z - q z)| +
          (|p z - d * s z| + |(1 - d) * q z|) := by
        gcongr
        exact abs_sub _ _
      _ = d * |s z - q z| + (p z - d * s z) +
          (1 - d) * q z := by
        rw [abs_mul, abs_of_nonneg hd0, abs_of_nonneg hres,
          abs_of_nonneg htail]
        ring
  unfold finiteLOne
  calc
    (∑ z : D, |p z - q z|) ≤
      ∑ z : D,
        (d * |s z - q z| + (p z - d * s z) + (1 - d) * q z) :=
      Finset.sum_le_sum (fun z _ => hpoint z)
    _ = (∑ z : D, d * |s z - q z|) +
        ((∑ z : D, p z) - ∑ z : D, d * s z) +
        ∑ z : D, (1 - d) * q z := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    _ = d * (∑ z : D, |s z - q z|) +
        ((∑ z : D, p z) - d * (∑ z : D, s z)) +
        (1 - d) * (∑ z : D, q z) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = d * (∑ z : D, |s z - q z|) + 2 * (1 - d) := by
      rw [hp1, hs1, hq1]
      ring

/-- The finite word painted on a valid stage has pair empirical laws within
`15β` of the prescribed joining at every resolution up to `R`. This is the
pair-law conclusion of the finite stage-painting lemma in Kamae (1973),
Theorem 3, p. 139, finite painting lemma 15. -/
theorem StageAssignmentData.pair_lOne_le {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (hT : 0 < T)
    (hmacro : (param.macroLength : ℝ) / (T : ℝ) ≤ β)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (r : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) :
    finiteLOne
        (intervalEmpiricalLaw (fun i => (x i, t i)) a T r)
        (ν.law r) ≤
      15 * β := by
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hrL : r ≤ param.blockLength := hrR.trans param.resolution_le
  by_cases hH : 0 < data.macroblocks
  · let d : ℝ :=
      (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ)
    let s : (Fin r → Fin b × Bool) → ℝ :=
      selectedInternalLaw t a param.blockLength param.blocksPerMacro
        data.macroblocks r hrL data.offsets data.labels
    have hp0 : ∀ w, 0 ≤
        intervalEmpiricalLaw (fun i => (x i, t i)) a T r w :=
      fun w => intervalEmpiricalLaw_nonneg _ _ _ _ _
    have hq0 : ∀ w, 0 ≤ ν.law r w := ν.nonneg r
    have hp1 :
        ∑ w, intervalEmpiricalLaw (fun i => (x i, t i)) a T r w = 1 :=
      intervalEmpiricalLaw_sum_eq_one _ a hT r
    have hq1 : ∑ w, ν.law r w = 1 := ν.normalized r
    have hs1 : ∑ w, s w = 1 := by
      dsimp [s]
      exact selectedInternalLaw_sum_eq_one t a param.blockLength
        param.blocksPerMacro data.macroblocks r hH
        param.two_le_blocksPerMacro hr hrL data.offsets data.labels
    have hd0 : 0 ≤ d := by
      dsimp [d]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hd1 : d ≤ 1 := by
      dsimp [d]
      apply (div_le_one (Nat.cast_pos.mpr hT)).2
      exact_mod_cast selectedInternalDomain_card_le_stage data r hr hrL
    have hsub : ∀ w, d * s w ≤
        intervalEmpiricalLaw (fun i => (x i, t i)) a T r w := by
      intro w
      dsimp [d, s]
      exact selectedInternalLaw_scaled_le_interval
        data hT hH filler x hx r hr hrL w
    have hbase := finiteLOne_le_scaled_restriction
      (intervalEmpiricalLaw (fun i => (x i, t i)) a T r)
      (ν.law r) s d hp0 hq0 hp1 hq1 hs1 hd0 hd1 hsub
    have hcontrolled : d * finiteLOne s (ν.law r) ≤ 9 * β := by
      dsimp [d, s]
      exact data.scaled_internal_error_le hT hH r hr hrL
    have huncovered := data.uncovered_weight_le hT hmacro r hr hrR
    calc
      finiteLOne
          (intervalEmpiricalLaw (fun i => (x i, t i)) a T r)
          (ν.law r) ≤
        d * finiteLOne s (ν.law r) + 2 * (1 - d) := hbase
      _ ≤ 9 * β + 2 * (3 * β) :=
        add_le_add hcontrolled
          (mul_le_mul_of_nonneg_left huncovered (by norm_num))
      _ = 15 * β := by ring
  · have hHzero : data.macroblocks = 0 := Nat.eq_zero_of_not_pos hH
    have hM : 0 < param.macroLength := by
      rw [param.macro_eq]
      have hQ : 0 < param.blocksPerMacro :=
        lt_of_lt_of_le (by norm_num) param.two_le_blocksPerMacro
      exact Nat.mul_pos hQ hL
    have hfloor : T / param.macroLength = 0 := by
      rw [← data.macroblocks_eq, hHzero]
    have hdecomp : T = T % param.macroLength := by
      calc
        T = T % param.macroLength +
            param.macroLength * (T / param.macroLength) :=
          (Nat.mod_add_div T param.macroLength).symm
        _ = T % param.macroLength := by rw [hfloor]; simp
    have hTltM : T < param.macroLength := by
      rw [hdecomp]
      exact Nat.mod_lt T hM
    have hcast : (T : ℝ) < (param.macroLength : ℝ) := by
      exact_mod_cast hTltM
    have hratio :
        (1 : ℝ) < (param.macroLength : ℝ) / (T : ℝ) := by
      apply (lt_div_iff₀ (Nat.cast_pos.mpr hT)).2
      simpa using hcast
    have hβlarge : 1 < β := lt_of_lt_of_le hratio hmacro
    have htwo := finiteLOne_le_two_of_probability
      (intervalEmpiricalLaw (fun i => (x i, t i)) a T r)
      (ν.law r)
      (fun w => intervalEmpiricalLaw_nonneg _ _ _ _ _)
      (ν.nonneg r)
      (intervalEmpiricalLaw_sum_eq_one _ a hT r)
      (ν.normalized r)
    exact htwo.trans (by linarith)

end

end Agafonov.Kamae1973
