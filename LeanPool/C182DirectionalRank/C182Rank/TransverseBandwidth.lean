/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseHilbert

/-! Choose the integer packet count directly from a real bandwidth B. -/

@[expose] public section
noncomputable section
namespace C182Rank
open MeasureTheory Set FourierTransform
open scoped FourierTransform ENNReal
theorem transverse_span_at_bandwidth {a B : ℝ} (ha : 0 < a) (hB : 20 * a ≤ B) :
    ∃ M : ℕ, B/(10*a) ≤ (M:ℝ)+1 ∧ 5*a*((M:ℝ)+1) ≤ B ∧
      ∀ v : transverseSpan ha M (M+1),
      transverseEnergy (v.val : ℝ → ℂ) (transverseTail a) ≤
        (16*a*transverseMass a) * Real.exp (-(Real.log 2/(20*a))*B) * ‖v.val‖^2 := by
  let x := B/(5*a)
  let N := ⌊x⌋₊
  have hx : 4 ≤ x := by
    dsimp [x]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hU : (N:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hL : x < (N:ℝ)+1 := Nat.lt_floor_add_one x
  have hN : 0 < N := by
    by_contra! h
    have he : N=0 := Nat.eq_zero_of_le_zero h
    rw [he,Nat.cast_zero] at hL
    linarith
  obtain ⟨M,hM⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hc : (N:ℝ) = (M:ℝ)+1 := by exact_mod_cast hM
  rw [hc] at hU hL
  have hxlo : B/(10*a) ≤ (M:ℝ)+1 := by
    have hxx : B/(10*a) = x/2 := by dsimp [x]; field_simp; ring
    linarith
  have hb : 5*a*((M:ℝ)+1) ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 5*a)).mp hU
  refine ⟨M,hxlo,hb,?_⟩
  intro v
  have hm : B/(20*a) ≤ (M:ℝ) := by
    have hxx : B/(20*a) = x/4 := by dsimp [x]; field_simp; ring
    linarith
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpow : (1/2:ℝ)^M ≤ Real.exp (-(Real.log 2/(20*a))*B) := by
    have he : (1/2:ℝ) = Real.exp (- Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [he,← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(B/(20*a))* Real.log 2 := by nlinarith [mul_le_mul_of_nonneg_right hm hl]
      _ = _ := by ring
  have hmass : 0 ≤ transverseMass a := integral_nonneg fun _ => sq_nonneg _
  exact (transverse_span_leakage ha M v).trans (by gcongr)

end C182Rank
