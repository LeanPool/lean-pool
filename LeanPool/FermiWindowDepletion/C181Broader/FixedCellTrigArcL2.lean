/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellChebyshevL2
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellChebyshevL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Trig Arc L2 -/

@[expose] public section
noncomputable section

open Set MeasureTheory Real Finset Polynomial Polynomial.Chebyshev

namespace C181Broader

private theorem fixedCell_polynomial_l2_Icc {n : ℕ} (p : ℝ[X])
    (hn : p.natDegree ≤ n) {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    (p.eval x)^2 ≤ (32 * (n + 1 : ℕ)^2 / (π * (b-a))) * ∫ t in a..b, (p.eval t)^2 := by
  let c := (b-a) / 2
  let d := (b + a) / 2
  have hc : 0 < c := div_pos (sub_pos.mpr hab) (by norm_num)
  let J : ℝ[X] := C c * X + C d
  let q := p.comp J
  have Jdeg : J.natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · rw [Polynomial.natDegree_C_mul_X _ hc.ne']
    · simp
  have qdeg : q.natDegree ≤ n := Polynomial.natDegree_comp_le.trans
    (by simpa only [mul_one] using Nat.mul_le_mul hn Jdeg)
  have ev (t : ℝ) : q.eval t = p.eval (c * t + d) := by simp [q, J, eval_comp]
  let y := (x-d) / c
  have hy : y ∈ Icc (-1 : ℝ) 1 := by
    exact ⟨(le_div_iff₀ hc).2 (by dsimp [d, c]; linarith only [hx.1]),
      (div_le_iff₀ hc).2 (by dsimp [d, c]; linarith only [hx.2])⟩
  have ey : c * y + d=x := by dsimp [y]; field_simp [hc.ne']; ring
  have h := fixedCell_polynomial_unweighted_l2_eval q qdeg y hy
  rw [ev, ey] at h
  simp_rw [ev] at h
  have leftE : c * (-1) + d = a := by dsimp [c, d]; ring
  have rightE : c * 1 + d = b := by dsimp [c, d]; ring
  rw [intervalIntegral.integral_comp_mul_add (fun t => (p.eval t)^2) hc.ne',
    leftE, rightE, smul_eq_mul] at h
  convert h using 1
  dsimp [c]
  field_simp [Real.pi_ne_zero, sub_ne_zero.mpr hab.ne']
  ring

private def fixedCellRealTrig (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  (∑ j ∈ range (n + 1), a j * cos ((j : ℝ) * t)) +
    ∑ j ∈ range n, b j * sin (((j + 1 : ℕ) : ℝ) * t)

/-- Squared endpoint evaluation cost on the fixed arc `[-l,l]`.
The full L² integral uses both halves of that same arc. -/
def fixedCellTrigArcFactor (n : ℕ) (l : ℝ) : ℝ :=
  (32 * (n + 1 : ℕ)^2 / (π * (cos (l / 2)-cos l))) / sin (l / 2)^2

private theorem fixedCell_real_trig_arc_endpoints {l : ℝ} (hl : 0 < l) (hp : l < π / 2)
    (n : ℕ) (a b : ℕ → ℝ) :
    let f := fixedCellRealTrig n a b
    ∀ t : ℝ, t = -l ∨ t = l →
      (f t)^2 ≤ fixedCellTrigArcFactor n l * ∫ x in (-l)..l, (f x)^2 := by
  classical
  dsimp only
  let f := fixedCellRealTrig n a b
  let P : ℝ[X] := ∑ j ∈ range (n + 1), C (a j) * T ℝ (j : ℤ)
  let Q : ℝ[X] := ∑ j ∈ range n, C (b j) * U ℝ (j : ℤ)
  have Pdeg : P.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by
      simpa only [natDegree_T, Int.natAbs_natCast] using Nat.le_of_lt_succ (Finset.mem_range.mp
        hj))
  have Qdeg : Q.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by
      simpa only [natDegree_U_natCast] using (Finset.mem_range.mp hj).le)
  have pe (t : ℝ) : P.eval (cos t) = ∑ j ∈ range (n + 1), a j * cos ((j : ℝ) * t) := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, T_real_cos, Int.cast_natCast]
  have po (t : ℝ) :
      Q.eval (cos t) * sin t = ∑ j ∈ range n, b j * sin (((j + 1 : ℕ) : ℝ) * t) := by
    simp only [Q, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, mul_assoc, U_real_cos,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  have rep (t : ℝ) : f t = P.eval (cos t) + Q.eval (cos t) * sin t := by
    rw [pe, po]
    rfl
  have repNeg (t : ℝ) : f (-t) = P.eval (cos t) - Q.eval (cos t) * sin t := by
    rw [rep, Real.cos_neg, Real.sin_neg, mul_neg, sub_eq_add_neg]
  have fc : Continuous f := by
    have e : f = fun t => P.eval (cos t) + Q.eval (cos t) * sin t := funext rep
    rw [e]
    exact (P.continuous.comp Real.continuous_cos).add
      ((Q.continuous.comp Real.continuous_cos).mul Real.continuous_sin)
  let r := l / 2
  let s := sin r
  let x0 := cos l
  let x1 := cos r
  have hr : 0 < r := by dsimp [r]; positivity
  have hrL : r < l := by dsimp [r]; linarith
  have hlPi : l < π := by linarith [Real.pi_pos]
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hr (hrL.trans hlPi)
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hspan : x0 < x1 := Real.cos_lt_cos_of_nonneg_of_le_pi hr.le hlPi.le hrL
  let K := 32 * (n + 1 : ℕ)^2 / (π * (x1-x0))
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  let EP := ∫ x in x0..x1, (P.eval x)^2
  let EQ := ∫ x in x0..x1, (Q.eval x)^2
  let ft := fun t => (f t)^2
  let A := ∫ t in (-l)..l, ft t
  have ftc : Continuous ft := fc.pow 2
  have infl : (-l : ℝ) ≤ l := by linarith
  have cP : Continuous (fun t => (P.eval (cos t))^2) :=
    (P.continuous.comp Real.continuous_cos).pow 2
  have cQ : Continuous (fun t => (Q.eval (cos t))^2) :=
    (Q.continuous.comp Real.continuous_cos).pow 2
  have css : ∀ t ∈ Icc r l, s ≤ sin t := fun t ht =>
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (ht.2.trans hp.le) ht.1
  have cs1 : s^2 ≤ 1 := by nlinarith only [hs.le, hs1, mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have EPsub :
      EP = ∫ t in r..l, (P.eval (cos t))^2 * sin t := by
    exact (fixedCell_cos_change (fun x => (P.eval x)^2) (P.continuous.pow 2) r l).symm
  have EQsub :
      EQ = ∫ t in r..l, (Q.eval (cos t))^2 * sin t := by
    exact (fixedCell_cos_change (fun x => (Q.eval x)^2) (Q.continuous.pow 2) r l).symm
  have energy :
      s^2 * (EP + EQ) ≤ ∫ t in r..l,
        ((P.eval (cos t))^2 + (Q.eval (cos t) * sin t)^2) := by
    have iP : IntervalIntegrable (fun t => (P.eval (cos t))^2 * sin t) volume r l :=
      (cP.mul Real.continuous_sin).intervalIntegrable r l
    have iQ : IntervalIntegrable (fun t => (Q.eval (cos t))^2 * sin t) volume r l :=
      (cQ.mul Real.continuous_sin).intervalIntegrable r l
    rw [EPsub, EQsub, ← intervalIntegral.integral_add iP iQ, ← intervalIntegral.integral_const_mul]
    have c1 := (show Continuous (fun _ : ℝ => s^2) from continuous_const).mul
      ((cP.mul Real.continuous_sin).add (cQ.mul Real.continuous_sin))
    have c2 := cP.add (((Q.continuous.comp Real.continuous_cos).mul Real.continuous_sin).pow 2)
    refine intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hrL.le
      (c1.intervalIntegrable r l)
      (c2.intervalIntegrable r l) ?_
    intro t ht
    have sin0 := hs.le.trans (css t ht)
    have sin1 := Real.sin_le_one t
    have bP : s^2 * sin t ≤ 1 := by
      exact (mul_le_mul_of_nonneg_right cs1 sin0).trans (by simpa only [one_mul] using sin1)
    have bQ : s^2 * sin t ≤ (sin t)^2 := by
      have k := pow_le_pow_left₀ hs.le (css t ht) 2
      exact (mul_le_mul_of_nonneg_left sin1 (sq_nonneg s)).trans (by simpa only [mul_one] using k)
    have T₁ := mul_le_mul_of_nonneg_right bP (sq_nonneg (P.eval (cos t)))
    have T₂ := mul_le_mul_of_nonneg_right bQ (sq_nonneg (Q.eval (cos t)))
    nlinarith only [T₁, T₂]
  have mirrored :
      (∫ t in r..l, ((P.eval (cos t))^2 + (Q.eval (cos t) * sin t)^2)) =
        ((∫ t in r..l, ft t) + (∫ t in (-l)..(-r), ft t)) / 2 := by
    have point (t : ℝ) :
        (P.eval (cos t))^2 + (Q.eval (cos t) * sin t)^2 = (ft t + ft (-t)) / 2 := by
      dsimp only [ft]
      rw [rep, repNeg]
      ring
    calc
      _ = (2 : ℝ)⁻¹ * ∫ t in r..l, (ft t + ft (-t)) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t ht
        change (P.eval (cos t))^2 + (Q.eval (cos t) * sin t)^2 = 2⁻¹ * (ft t + ft (-t))
        rw [point t]
        ring
      _ = _ := by
        have i0 : IntervalIntegrable ft volume r l := ftc.intervalIntegrable r l
        have i1 : IntervalIntegrable (fun t => ft (-t)) volume r l :=
          (ftc.comp continuous_neg).intervalIntegrable r l
        rw [intervalIntegral.integral_add i0 i1, intervalIntegral.integral_comp_neg]
        ring
  have keep : (∫ t in r..l, ft t) + (∫ t in (-l)..(-r), ft t) ≤ A := by
    have middle : 0 ≤ ∫ t in (-r)..r, ft t :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => sq_nonneg _)
    have leftMid := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
      (ftc.intervalIntegrable (-l) (-r)) (ftc.intervalIntegrable (-r) r)
    have all := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
      (ftc.intervalIntegrable (-l) r) (ftc.intervalIntegrable r l)
    dsimp [A]
    linarith only [middle, leftMid, all]
  have cap : s^2 * (EP + EQ) ≤ A / 2 := by
    rw [mirrored] at energy
    linarith only [energy, keep]
  have pbound : (P.eval x0)^2 ≤ K * EP :=
    fixedCell_polynomial_l2_Icc P Pdeg hspan ⟨le_rfl, hspan.le⟩
  have qbound : (Q.eval x0)^2 ≤ K * EQ :=
    fixedCell_polynomial_l2_Icc Q Qdeg hspan ⟨le_rfl, hspan.le⟩
  intro t ht
  have sn : (sin l)^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one l) 2
    simpa only [sq_abs, one_pow] using h
  have fpoint : (f t)^2 ≤ 2 * ((P.eval x0)^2 + (Q.eval x0)^2) := by
    have he := mul_le_mul_of_nonneg_right sn (sq_nonneg (Q.eval x0))
    rcases ht with ht | ht
    · rw [ht, repNeg]
      change (P.eval x0 - Q.eval x0 * sin l)^2 ≤ _
      nlinarith only [he, sq_nonneg (P.eval x0 + Q.eval x0 * sin l)]
    · rw [ht, rep]
      change (P.eval x0 + Q.eval x0 * sin l)^2 ≤ _
      nlinarith only [he, sq_nonneg (P.eval x0-Q.eval x0 * sin l)]
  have whole : (f t)^2 ≤ 2 * K * (EP + EQ) := by
    nlinarith only [fpoint, pbound, qbound]
  have w2 := mul_le_mul_of_nonneg_left whole (sq_nonneg s)
  have c2 := mul_le_mul_of_nonneg_left cap (show 0 ≤ 2 * K by positivity)
  have last : (f t)^2 * s^2 ≤ K * A := by nlinarith only [w2, c2]
  calc
    (f t)^2 ≤ (K * A) / s^2 := (le_div_iff₀ (sq_pos_of_pos hs)).2 last
    _ = _ := by
      change (K * A) / s^2 = (K / s^2) * A
      ring

/-- Exact arbitrary complex coefficients in the full degree-n trig class
(cosine frequencies 0..n and sine frequencies 1..n). -/
def fixedCellComplexTrig (n : ℕ) (a b : ℕ → ℂ) (t : ℝ) : ℂ :=
  (∑ j ∈ range (n + 1), a j * Complex.ofReal (Real.cos ((j : ℝ) * t))) +
    ∑ j ∈ range n, b j * Complex.ofReal (Real.sin (((j + 1 : ℕ) : ℝ) * t))

-- Use the ordinary default heartbeat budget.
/-- Both endpoints of the same fixed complex trig arc satisfy the L² bound
with explicit O((n+1)^2) squared cost; real/imaginary parts use the same
ordinary Lebesgue measure and combine without changing the constant. -/
theorem fixedCell_complex_trig_arc_endpoints {l : ℝ} (hl : 0 < l) (hp : l < π / 2)
    (n : ℕ) (a b : ℕ → ℂ) (t : ℝ) (ht : t = -l ∨ t = l) :
    ‖fixedCellComplexTrig n a b t‖^2 ≤ fixedCellTrigArcFactor n l *
      ∫ x in (-l)..l, ‖fixedCellComplexTrig n a b x‖^2 := by
  let A := fixedCellRealTrig n (fun j => (a j).re) (fun j => (b j).re)
  let B := fixedCellRealTrig n (fun j => (a j).im) (fun j => (b j).im)
  let f := fixedCellComplexTrig n a b
  have hA (x : ℝ) : (f x).re = A x := by
    simp only [f, A, fixedCellComplexTrig, fixedCellRealTrig, Complex.add_re, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hB (x : ℝ) : (f x).im = B x := by
    simp only [f, B, fixedCellComplexTrig, fixedCellRealTrig, Complex.add_im, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have value (x : ℝ) : ‖f x‖^2 = (A x)^2 + (B x)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hA, hB]
    ring
  have hreal : (A t)^2 ≤ fixedCellTrigArcFactor n l * ∫ x in (-l)..l, (A x)^2 :=
    fixedCell_real_trig_arc_endpoints hl hp n _ _ t ht
  have himag : (B t)^2 ≤ fixedCellTrigArcFactor n l * ∫ x in (-l)..l, (B x)^2 :=
    fixedCell_real_trig_arc_endpoints hl hp n _ _ t ht
  have fc : Continuous f := by
    dsimp [f, fixedCellComplexTrig]
    apply Continuous.add
    · apply continuous_finsetSum
      intro j hj
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul
          continuous_id)))
    · apply continuous_finsetSum
      intro j hj
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul
          continuous_id)))
  have hAc : Continuous A := by
    have e : A = fun x => (f x).re := funext fun x => (hA x).symm
    rw [e]
    exact Complex.continuous_re.comp fc
  have hBc : Continuous B := by
    have e : B = fun x => (f x).im := funext fun x => (hB x).symm
    rw [e]
    exact Complex.continuous_im.comp fc
  change ‖f t‖^2 ≤ _ * ∫ x in (-l)..l, ‖f x‖^2
  simp_rw [value]
  have iA : IntervalIntegrable (fun x => (A x)^2) volume (-l) l :=
    (hAc.pow 2).intervalIntegrable (-l) l
  have iB : IntervalIntegrable (fun x => (B x)^2) volume (-l) l :=
    (hBc.pow 2).intervalIntegrable (-l) l
  rw [intervalIntegral.integral_add iA iB, mul_add]
  exact add_le_add hreal himag

end C181Broader
