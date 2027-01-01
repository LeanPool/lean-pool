/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Assemble
public import LeanPool.SevenCosines.Exact
public import LeanPool.SevenCosines.Count

/-!
Seven rational-angle cosines on an affine line.
All cardinalities below are extended natural numbers, including for infinite input sets.
-/

@[expose] public section

namespace Sept
noncomputable section

theorem gold_real {t : ℝ} (h : Golden t) : |t|= phi ∨ |t|= phi⁻¹ := by
  have hp := phi_gt
  have hp2 : phi ^ 2 = phi + 1 := by
    unfold phi; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have he : (|t|^2 - 1) ^ 2 =|t|^2 := by rw [sq_abs]; exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · left
    apply mul_right_cancel₀ (show |t|+ phi - 1 ≠ 0 by linarith [abs_nonneg t])
    linear_combination he - hp2
  · right
    rw [phi_inv]
    apply mul_right_cancel₀ (show |t|+ phi ≠ 0 by linarith [abs_nonneg t])
    linear_combination he - hp2

theorem transport {a b : ℝ} {A B : Qbar} (hA : (A : ℂ) = 2 * (a : ℂ)) (hB : (B : ℂ) = (b : ℂ))
    (h : OrderedGold A B) : Special a b := by
  have h1 (z : Qbar) (t : ℝ) (hz : (z : ℂ) = (t : ℂ)) (he : z ^ 2 = 1) : |t|= 1 := by
    have H : t ^ 2 = 1 := by
      apply Complex.ofReal_injective
      push_cast
      rw [← hz, ← IntermediateField.coe_pow, he, IntermediateField.coe_one]
    rcases sq_eq_one_iff.mp H with H|H <;> simp [H]
  have h2 (z : Qbar) (t : ℝ) (hz : (z : ℂ) = (t : ℂ)) (he : Golden z) :
      |t|= phi ∨ |t|= phi⁻¹ := by
    apply gold_real
    unfold Golden at *
    apply Complex.ofReal_injective
    push_cast
    rw [← hz]
    simpa using congrArg (fun w : Qbar ↦ (w : ℂ)) he
  have hX : ((-A / B : Qbar) : ℂ) = ((-2 * (a / b) : ℝ) : ℂ) := by
    simp [hA, hB]; ring
  have hY : (A : ℂ) = ((2 * a : ℝ) : ℂ) := by simpa using hA
  unfold Special
  have ha : |2 * a|= 2 *|a| := by simp
  have hb : |-2 * (a / b)|= 2 *|a / b| := by simp
  rw [← ha, ← hb]
  rcases h with ⟨H, G⟩|⟨H, G⟩
  · rw [h1 _ _ hY H]
    rcases h2 _ _ hX G with e|e <;> rw [e] <;> simp
  · rw [h1 _ _ hX H, Set.pair_comm (|2 * a|) 1]
    rcases h2 _ _ hY G with e|e <;> rw [e] <;> simp

/-- Necessity from any seven distinct abscissae, including on an infinite set. -/
theorem rigidity {a b : ℝ} (hab : a * b ≠ 0) (h : 7 ≤ (solutions a b).encard) :
    Special a b := by
  classical
  obtain ⟨s, hs, hc⟩ := Set.exists_subset_encard_eq (k := ↑(7 : ℕ)) h
  let := (Set.finite_of_encard_eq_coe hc).fintype
  rw [Set.encard, ENat.card_eq_coe_fintype_card] at hc
  have hs7 : Fintype.card s = 7 := by exact_mod_cast hc
  have : Nontrivial s := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, z, A, B, n, hA, hB, L, hn, hw, hz, -⟩ := pack hab hs
  have : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ
  exact transport hA hB (generalSeven L hs7 w z n hn hw hz (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- Uniform sharp bound, with no restriction on orders. -/
theorem seven {a b : ℝ} (hab : a * b ≠ 0) : (solutions a b).encard ≤ 7 := by
  by_contra! h
  exact h.ne (special_exact hab (rigidity hab h.le)).symm

theorem seven_iff {a b : ℝ} (hab : a * b ≠ 0) :
    (solutions a b).encard = 7 ↔ Special a b :=
  ⟨fun h ↦ rigidity hab h.ge, special_exact hab⟩

theorem extremal_lines :
    {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ (solutions p.1 p.2).encard = 7}.encard = 16 := by
  convert sixteen using 2
  ext p
  exact and_congr_right (fun h ↦ seven_iff h)

theorem other_pairs {a b : ℝ} (hab : a * b ≠ 0) (h : ¬Special a b) :
    (pairs a b).encard ≤ 24 := by
  have H := lt_of_not_ge (mt (rigidity hab) h)
  have hc : (solutions a b).encard ≤ 6 := by
    generalize (solutions a b).encard = n at *
    cases n with
    | top => exact (not_top_lt H).elim
    | coe n =>
      have : n < 7 := by exact_mod_cast H
      exact_mod_cast (show n ≤ 6 by omega)
  calc
    _ ≤ 4 * (solutions a b).encard := pairs_upper hab
    _ ≤ 4 * (6 : ℕ∞) := by gcongr
    _ = 24 := by norm_num

theorem twenty_six {a b : ℝ} (hab : a * b ≠ 0) : (pairs a b).encard ≤ 26 := by
  by_cases h : Special a b
  · exact (special_pairs_exact hab h).le
  · exact (other_pairs hab h).trans (by norm_num)

theorem twenty_six_iff {a b : ℝ} (hab : a * b ≠ 0) :
    (pairs a b).encard = 26 ↔ Special a b := by
  refine ⟨fun H ↦ ?_, special_pairs_exact hab⟩
  by_contra h
  have h24 := other_pairs hab h
  rw [H] at h24
  norm_num at h24

theorem attained :
    ∃ a b : ℝ, a * b ≠ 0 ∧ (solutions a b).encard = 7 ∧ (pairs a b).encard = 26 := by
  let v : Tags := ((false, false), false, false)
  have h := line_ne v
  have hs := ((special_iff_range (line v).1 (line v).2).mpr ⟨v, rfl⟩).2
  exact ⟨_, _, h, special_exact h hs, special_pairs_exact h hs⟩

end
end Sept
