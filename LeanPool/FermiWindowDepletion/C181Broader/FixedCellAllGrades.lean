/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellMonicLogNorm
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellMonicLogNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell All Grades -/

@[expose] public section
noncomputable section

open Set
open scoped Pointwise

namespace C181Broader

private theorem fixedCell_hardSup_nonneg {d : ℕ} {E : Set (UnitAddTorus (Fin d))}
    (hE : IsCompact E) (p : LaurentCoeffs d) : 0 ≤ fixedCellHardSup E p := by
  by_cases he : E.Nonempty
  · obtain ⟨x, hx⟩ := he
    exact (norm_nonneg _).trans (le_csSup
      (hE.image (fixedCellLaurentAt_continuous p).norm).bddAbove ⟨x, hx, rfl⟩)
  · simp [fixedCellHardSup, Set.not_nonempty_iff_eq_empty.mp he]

private theorem fixedCell_monic_power_hard_sup {d n : ℕ} {F : Set (Fin d → ℝ)}
    (cF : Convex ℝ F) {E : Set (UnitAddTorus (Fin d))} (hE : IsCompact E) (ne : E.Nonempty)
    {k : LaurentModes d} {p : LaurentCoeffs d} (hp : fixedCellMonic F n k p)
    (m : ℕ) (hm : 0 < m) :
    fixedCellMonic F (m * n) (m • k) (p^m) ∧
      fixedCellHardSup E (p^m) ≤ fixedCellHardSup E p ^ m := by
  induction m with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl|hm'
    · simpa only [Nat.zero_add, Nat.succ_eq_add_one, one_mul, one_nsmul, pow_one] using
        (show fixedCellMonic F n k p ∧ fixedCellHardSup E p ≤ fixedCellHardSup E p from
          ⟨hp, le_rfl⟩)
    obtain ⟨mMon, mSup⟩ := ih hm'
    obtain ⟨hMon, hSup⟩ := fixedCell_monic_mul_hard_sup cF hE ne mMon hp
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    refine ⟨hMon, ?_⟩
    calc
      _ ≤ fixedCellHardSup E (p^m) * fixedCellHardSup E p := hSup
      _ ≤ fixedCellHardSup E p ^ m * fixedCellHardSup E p :=
        mul_le_mul_of_nonneg_right mSup (fixedCell_hardSup_nonneg hE p)
      _ = fixedCellHardSup E p ^ (m + 1) := (pow_succ _ _).symm

-- Use the ordinary default heartbeat budget.
/-- The actual same-E monic norm bound at large integer grades implies
the same bound at every positive grade, by raising each actual monic
competitor to a sufficiently large integer power. No smaller-grade
measured spectrum or positivity premise is used. -/
theorem fixedCell_all_positive_grade_floor_of_large {d N : ℕ}
    {F : Set (Fin d → ℝ)} (cF : Convex ℝ F)
    {E : Set (UnitAddTorus (Fin d))} (hE : IsCompact E) (ne : E.Nonempty)
    {C : ℝ} (hLarge : ∀ n ≥ N, ∀ k ∈ fixedCellLaurentGrade F n,
      0 < sInf (fixedCellMonicSupValues F E n k) ∧
        -C * (n : ℝ) ≤ fixedCellPrintedT F E n k) :
    ∀ n > 0, ∀ k ∈ fixedCellLaurentGrade F n,
      0 < sInf (fixedCellMonicSupValues F E n k) ∧
      -C * (n : ℝ) ≤ fixedCellPrintedT F E n k ∧ fixedCellPrintedT F E n k ≤ 0 := by
  classical
  intro n hn k hk
  let m := max N 1
  have hm : 0 < m := (zero_lt_one : 0 < (1 : ℕ)).trans_le (le_max_right _ _)
  have high : N ≤ m * n := (le_max_left _ _).trans (Nat.le_mul_of_pos_right m hn)
  have bdd (a : ℕ) (j : LaurentModes d) : BddBelow (fixedCellMonicSupValues F E a j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact fixedCell_hardSup_nonneg hE p
  have lifted (p : LaurentCoeffs d) (hp : fixedCellMonic F n k p) :
      Real.exp (-C * (n : ℝ)) ≤ fixedCellHardSup E p := by
    obtain ⟨hMon, hPow⟩ := fixedCell_monic_power_hard_sup cF hE ne hp m hm
    have hms : m • k ∈ (p^m).coeff.support := Finsupp.mem_support_iff.mpr (by rw [hMon.1]; exact
      one_ne_zero)
    obtain ⟨pos, low⟩ := hLarge (m * n) high (m • k) (hMon.2 _ hms).1
    have hi := (csInf_le (bdd (m * n) (m • k)) ⟨p^m, hMon, rfl⟩).trans hPow
    have lo := (Real.le_log_iff_exp_le pos).mp low
    have join := lo.trans hi
    have e : Real.exp (-C * ((m * n : ℕ) : ℝ)) = (Real.exp (-C * (n : ℝ)))^m := by
      rw [← Real.exp_natCast_mul, Nat.cast_mul]
      congr 1
      ring
    rw [e] at join
    exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (fixedCell_hardSup_nonneg hE p) hm.ne').mp join
  have lim : Real.exp (-C * (n : ℝ)) ≤ sInf (fixedCellMonicSupValues F E n k) := by
    apply le_csInf (fixedCell_monic_sup_mem_nonempty hk)
    rintro _ ⟨p, hp, rfl⟩
    exact lifted p hp
  have pos := (Real.exp_pos _).trans_le lim
  have hi : sInf (fixedCellMonicSupValues F E n k) ≤ 1 :=
    (csInf_le (bdd n k) ⟨_, fixedCell_monic_single hk, rfl⟩).trans
      (fixedCell_monic_sup_one ne k)
  exact ⟨pos, (Real.le_log_iff_exp_le pos).mpr lim, Real.log_nonpos pos.le hi⟩

/-- For the literal physical scaling L=2πn, H=snA, the angular mouth
has exactly the same points in every positive grade. -/
theorem fixedCell_printed_same_angular_window {d n : ℕ} (hn : 0 < n) (s : ℝ)
    (A : Set (PhysicalSpace d)) (hL : 0 < 2 * Real.pi * (n : ℝ))
    (inside : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)) :
    fixedCellAngularWindow (inv_pos.mpr hL) ((s * (n : ℝ)) • A) =
      (fun x : PhysicalSpace d => fun i => ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle))
        '' A
        := by
  rw [fixedCellAngularWindow_eq_image _ _ inside]
  let Q := fun x : PhysicalSpace d => fun i =>
    ((((2 * Real.pi * (n : ℝ))⁻¹) * x.ofLp i : ℝ) : UnitAddCircle)
  let P := fun x : PhysicalSpace d => fun i =>
    ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)
  have eq (x : PhysicalSpace d) : Q ((s * (n : ℝ)) • x) = P x := by
    funext i
    have nr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    change (↑((2 * Real.pi * (n : ℝ))⁻¹ * ((s * (n : ℝ)) • x).ofLp i) : UnitAddCircle) =
      ↑(s / (2 * Real.pi) * x.ofLp i)
    congr 1
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [Real.pi_ne_zero, nr.ne']
  change Q '' ((s * (n : ℝ)) • A) = P '' A
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    exact ⟨y, hy, (eq y).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Set.mem_smul_set.mpr ⟨x, hx, rfl⟩, eq x⟩

-- Use the ordinary default heartbeat budget.
/-- The true fixed-physical exterior has the positive monic infima and
uniform log-linear lower bound at every positive grade, with the
manuscript's literal scaling. The explicit N only seeds the existing
large-grade estimate; the result has no N cutoff. -/
theorem fixedCell_printed_physical_all_grade_floor {d N : ℕ} (hd : 0 < d)
    (F : Set (Fin d → ℝ)) (cF : Convex ℝ F) (inF : (0 : Fin d → ℝ) ∈ F)
    (A : Set (PhysicalSpace d)) (hAc : IsCompact A) (hAv : Convex ℝ A)
    {s κ M Amax Mdeg : ℝ} (hs : 0 < s) (hk : 0 < κ)
    (hM : 1 ≤ M) (hAmax : 0 ≤ Amax)
    (body : ∀ x ∈ A, ‖x‖ ≤ Amax) (small : s * Amax ≤ Real.pi / 4)
    (Nr : 1 ≤ s * (N : ℝ))
    (Nd : 1 ≤ (κ * s) * (2 * Real.pi * (N : ℝ)) / 64)
    (rate : C182LargeR.shiftRate M Amax + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2)
      ≤ (Real.pi * Real.log 4) * κ / 16)
    (B : Set (PhysicalSpace d)) (hB : MeasurableSet B)
    (pad : ∀ u ∈ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' F,
      ∀ x : PhysicalSpace d, (∀ i, |x.ofLp i| ≤ κ * s) → u + x ∈ B)
    (freq : ∀ x ∈ eq10CycleBand B, ‖x‖ ≤ M)
    (box : ∀ u ∈ F, ∀ i, |u i| ≤ Mdeg) :
    let E := (interior ((fun x : PhysicalSpace d => fun i =>
      ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) '' A))ᶜ
    let C := (C182LargeR.shiftRate M Amax * s + Real.log 8) / 2
    0 ≤ C ∧ E.Nonempty ∧
      ∀ n > 0, ∀ k ∈ fixedCellLaurentGrade F n,
        0 < sInf (fixedCellMonicSupValues F E n k) ∧
        -C * (n : ℝ) ≤ fixedCellPrintedT F E n k ∧ fixedCellPrintedT F E n k ≤ 0 := by
  classical
  dsimp only
  let E := (interior ((fun x : PhysicalSpace d => fun i =>
    ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) '' A))ᶜ
  let C := (C182LargeR.shiftRate M Amax * s + Real.log 8) / 2
  have cpos : 0 ≤ C := div_nonneg (add_nonneg
    (mul_nonneg (C182LargeR.shiftRate_pos hM hAmax).le hs.le)
    (Real.log_nonneg (by norm_num))) (by norm_num)
  have hE : IsCompact E := isOpen_interior.isClosed_compl.isCompact
  have high (n : ℕ) (hn : 0 < n) (hnN : N ≤ n) (k : LaurentModes d)
      (hkg : k ∈ fixedCellLaurentGrade F n) :
      0 < sInf (fixedCellMonicSupValues F E n k) ∧ -C * (n : ℝ) ≤ fixedCellPrintedT F E n k := by
    let L := 2 * Real.pi * (n : ℝ)
    let R := s * (n : ℝ)
    let H := R • A
    have nn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have nN : (N : ℝ) ≤ n := Nat.cast_le.mpr hnN
    have hL : 0 < L := mul_pos (mul_pos (by norm_num) Real.pi_pos) nn
    have hR : 1 ≤ R := Nr.trans (mul_le_mul_of_nonneg_left nN hs.le)
    have hδ : 1 ≤ (κ * s) * L / 64 := by
      apply Nd.trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left nN (mul_nonneg (by norm_num) Real.pi_pos.le))
        (mul_nonneg hk.le hs.le)) (by norm_num)
    have hBound (x : PhysicalSpace d) (hx : x ∈ H) : ‖x‖ ≤ Amax * R := by
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hR), mul_comm Amax]
      exact mul_le_mul_of_nonneg_left (body y hy) (zero_le_one.trans hR)
    have hSmall (x : PhysicalSpace d) (hx : x ∈ H) (i : Fin d) : |x.ofLp i| ≤ L / 8 := by
      have c : |x.ofLp i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have b := mul_le_mul_of_nonneg_right small nn.le
      exact c.trans ((hBound x hx).trans (by dsimp only [L, R]; nlinarith only [b]))
    have inside : H ⊆ centralSpatialCell (inv_pos.mpr hL) := by
      intro x hx
      apply (centralSpatialCell_inv_iff hL x).mpr
      intro i
      obtain ⟨lo, hi⟩ := abs_le.mp (hSmall x hx i)
      exact ⟨by linarith only [lo, hL], by linarith only [hi, hL]⟩
    have scale : (κ * s) * L = 2 * Real.pi * κ * R := by dsimp only [L, R]; ring
    have same := fixedCell_printed_same_angular_window hn s A hL inside
    have out := fixedCell_printed_t_norm_summary hd hn F k hkg hL rfl hR hδ hM hAmax
      scale rate H (hAc.smul R).isClosed.measurableSet (hAv.smul R) hBound hSmall inside B hB pad
        freq box
    rw [same] at out
    change 0 < sInf (fixedCellMonicSupValues F E n k) ∧ _ at out
    refine ⟨out.1, ?_⟩
    apply le_trans _ out.2.2.1
    have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have l := mul_le_mul_of_nonneg_left n1 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8))
    dsimp only [C, R]
    nlinarith only [l]
  let j := max N 1
  have jpos : 0 < j := (zero_lt_one : 0 < (1 : ℕ)).trans_le (le_max_right _ _)
  have zG : (0 : LaurentModes d) ∈ fixedCellLaurentGrade F j :=
    Set.mem_smul_set.mpr ⟨0, inF, by funext i; simp⟩
  have ne : E.Nonempty := by
    by_contra h
    have h0 := (high j jpos (le_max_left _ _) 0 zG).1
    have b : BddBelow (fixedCellMonicSupValues F E j 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨p, _, rfl⟩
      exact fixedCell_hardSup_nonneg hE p
    have z := csInf_le b ⟨_, fixedCell_monic_single zG, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp h] at h0 z
    simp only [fixedCellHardSup, Set.image_empty, Real.sSup_empty] at z
    exact (not_le_of_gt h0) z
  refine ⟨cpos, ne, fixedCell_all_positive_grade_floor_of_large (N := max N 1) cF hE ne ?_⟩
  intro n hn k hkg
  exact high n ((zero_lt_one : 0 < (1 : ℕ)).trans_le ((le_max_right _ _).trans hn))
    ((le_max_left _ _).trans hn) k hkg

end C181Broader
