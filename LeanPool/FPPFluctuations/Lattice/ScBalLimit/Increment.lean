/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-! Estimates at a minimizing two-offer endpoint pair. -/

public section

namespace FPPLattice

open CurvatureVariance Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem sc_bal_limit_taylor {g : ℝ → ℝ} {D : ℝ}
    (hd : ∀ u, HasDerivAt g (deriv g u) u)
    (hD : ∀ u v, |deriv g u - deriv g v| ≤ D * |u - v|) (hD₀ : 0 ≤ D) (x a : ℝ) :
    |g (x + a) - g x - a * deriv g x| ≤ D * a ^ 2 := by
  let f (u : ℝ) := g (x + a * u) - (a * u) * deriv g x
  have hf (u : ℝ) : HasDerivAt f (a * (deriv g (x + a * u) - deriv g x)) u := by
    have hu := (hasDerivAt_id u).const_mul a
    convert ((hd _).comp u (hu.const_add x)).sub (hu.mul_const (deriv g x)) using 1
    all_goals first | rfl | simp only [id_eq]; ring
  have hb (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      ‖a * (deriv g (x + a * u) - deriv g x)‖ ≤ D * a ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hD _ _) (abs_nonneg _)).trans ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
    calc
      _ = (D * |a| ^ 2) * u := by ring
      _ ≤ (D * |a| ^ 2) * 1 := mul_le_mul_of_nonneg_left hu.2.le (mul_nonneg hD₀ (sq_nonneg _))
      _ = _ := by rw [mul_one, sq_abs]
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u (_ : u ∈ Icc (0 : ℝ) 1) => (hf u).hasDerivWithinAt) hb 1
    (right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs, sub_zero, mul_one, f, mul_zero, add_zero, zero_mul] at h
  convert h using 1
  ring_nf

private theorem sc_bal_limit_penalty_lipschitz {g : ℝ → ℝ} {L : ℝ}
    (hd : ∀ u, HasDerivAt g (deriv g u) u) (hL : ∀ u, |deriv g u| ≤ L) :
    ∀ x y, |g x - g y| ≤ L * |x - y| := by
  intro x y
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => (Real.norm_eq_abs _).trans_le (hL u))
      (mem_univ y) (mem_univ x)

private theorem sc_bal_limit_offer_error (g : ℝ → ℝ) (L R ξ r X : ℝ)
    (hξ : 0 < ξ) (hr : |r| ≤ R)
    (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) (a : Bool) :
    |(if a then g (X + ξ) else g (X - ξ) + 2 * ξ * r) - g X| ≤ (L + 2 * R) * ξ := by
  have hR := (abs_nonneg r).trans hr
  cases a
  · have hb := hg (X - ξ) X
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hξ] at hb
    have hc : |2 * ξ * r| ≤ 2 * ξ * R := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ξ)]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    simp only [Bool.false_eq_true, ite_false]
    rw [add_sub_right_comm]
    exact (abs_add_le ..).trans (by linarith only [hb, hc])
  · have hb := hg (X + ξ) X
    rw [add_sub_cancel_left, abs_of_pos hξ] at hb
    simp only [ite_true]
    exact hb.trans (by nlinarith only [hR, hξ])

private theorem sc_bal_limit_real_le_of_add_le {v : EReal} {a b : ℝ}
    (hne : v ≠ ⊥) (hnt : v ≠ ⊤) (h : v + (a : EReal) ≤ v + (b : EReal)) : a ≤ b := by
  rw [← EReal.coe_toReal hnt hne, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact le_of_add_le_add_left h

/-- A winning pair tests the original field at any displacement of a single center. -/
theorem sc_bal_limit_two_offer_increment (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (ω : Config 1) (z : Plane) (f : Plane → ℝ)
    (hrep : ∀ u, b.penalized μ 0 N φ ω u = (f u : EReal))
    (L D R ξ r : ℝ) (hD₀ : 0 ≤ D) (hξ : 0 < ξ) (hr : |r| ≤ R)
    (hd : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hL : ∀ i u, |deriv (φ i) u| ≤ L)
    (hD : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|)
    (a : Bool) (i k : ℤ)
    (hwin : b.twoOffer μ N φ ξ r ω z a i k = b.twoMin μ N φ ξ r ω z)
    :
    let X : Fin 2 → ℝ := fun l => if l = 0 then b.startHeight μ i - z 0
      else b.endHeight μ N k - z 1
    (∀ (q : Fin 2) (s : ℝ), f (z + EuclideanSpace.single q s) - f z ≤
      -s * deriv (φ q) (X q) + D * s ^ 2 + 2 * ((L + 2 * R) * ξ)) ∧
    (if a then deriv (φ 0) (X 0) ≤ r + D * ξ else r ≤ deriv (φ 0) (X 0) + D * ξ) := by
  let X := b.startHeight μ i - z 0
  let Y := b.endHeight μ N k - z 1
  let E := (L + 2 * R) * ξ
  let g (a : Bool) := if a then φ 0 (X + ξ) else φ 0 (X - ξ) + 2 * ξ * r
  let v := b.stripKernel μ 0 N ω i k
  have hbase (i' k' : ℤ) :
      (f z : EReal) ≤ b.penaltyPair μ 0 N φ ω z i' k' :=
    (hrep z ▸ (iInf_le_of_le i' (iInf_le _ k') :
      b.penalized μ 0 N φ ω z ≤ _))
  have hshift (i' k' : ℤ) :
      |φ 0 (b.startHeight μ i' - z 0 + ξ) - φ 0 (b.startHeight μ i' - z 0)| ≤ E :=
    sc_bal_limit_offer_error (φ 0) L R ξ r _ hξ hr
      (sc_bal_limit_penalty_lipschitz (hd 0) (hL 0)) true
  have hupper : b.twoMin μ N φ ξ r ω z ≤ ((f z + E : ℝ) : EReal) := by
    have hupper' : b.twoMin μ N φ ξ r ω z + ((-E : ℝ) : EReal) ≤ (f z : EReal) := by
      rw [← hrep]
      refine le_iInf₂ fun i' k' => ?_
      apply le_trans (add_le_add_left (show b.twoMin μ N φ ξ r ω z ≤
        b.twoOffer μ N φ ξ r ω z true i' k' from iInf_le_of_le true
          (iInf_le_of_le i' (iInf_le _ k'))) _)
      simp only [ScStripFrame.twoOffer, ScStripFrame.penaltyPair, ite_true, add_assoc,
        ← EReal.coe_add]
      apply add_le_add_right
      rw [EReal.coe_le_coe_iff]
      linarith only [(abs_le.mp (hshift i' k')).2]
    have hh := add_le_add_left hupper' (E : EReal)
    simpa only [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] using hh
  have hval : b.twoOffer μ N φ ξ r ω z a i k = v + ((g a + φ 1 Y : ℝ) : EReal) := rfl
  have hvbot : v ≠ ⊥ := by
    intro he
    have hh := hbase i k
    change (f z : EReal) ≤ v + ((φ 0 X + φ 1 Y : ℝ) : EReal) at hh
    rw [he, EReal.bot_add] at hh
    exact (EReal.bot_lt_coe _).not_ge hh
  have hvtop : v ≠ ⊤ := by
    intro he
    have hh := hupper
    rw [← hwin, hval, he, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hh
    exact (EReal.coe_lt_top _).not_ge hh
  have herror := (abs_le.mp (sc_bal_limit_offer_error (φ 0) L R ξ r X hξ hr
    (sc_bal_limit_penalty_lipschitz (hd 0) (hL 0)) a)).1
  have hpair : v.toReal + φ 0 X + φ 1 Y ≤ f z + 2 * E := by
    rw [← hwin, hval, ← EReal.coe_toReal hvtop hvbot, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hupper
    linarith only [hupper, herror]
  have htest (u : Plane) :
      f u ≤ v.toReal + (φ 0 (b.startHeight μ i - u 0) + φ 1 (b.endHeight μ N k - u 1)) := by
    have hh : (f u : EReal) ≤ b.penaltyPair μ 0 N φ ω u i k :=
      hrep u ▸ (iInf_le_of_le i (iInf_le _ k) : b.penalized μ 0 N φ ω u ≤ _)
    change _ ≤ v + _ at hh
    rwa [← EReal.coe_toReal hvtop hvbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  refine ⟨?_, ?_⟩
  · intro q s
    have hstep := htest (z + EuclideanSpace.single q s)
    have hq : q = 0 ∨ q = 1 := by fin_cases q <;> decide
    have hn01 : (0 : Fin 2) ≠ 1 := by decide
    have hn10 : (1 : Fin 2) ≠ 0 := Ne.symm hn01
    rcases hq with rfl | rfl
    · have ht := (abs_le.mp (sc_bal_limit_taylor (hd 0) (hD 0) hD₀ X (-s))).2
      simp only [PiLp.add_apply, PiLp.single_apply, ite_true, hn10, ite_false, add_zero] at hstep
      rw [show b.startHeight μ i - (z 0 + s) = X + -s by dsimp [X]; ring] at hstep
      dsimp only
      simp only [ite_true]
      change f _ - f z ≤ -s * deriv (φ 0) X + D * s ^ 2 + 2 * E
      change _ ≤ v.toReal + (φ 0 (X + -s) + φ 1 Y) at hstep
      linarith only [hstep, hpair, show φ 0 (X + -s) - φ 0 X - (-s) * deriv (φ 0) X ≤ D * s ^ 2 by
        simpa only [neg_sq] using ht]
    · have ht := (abs_le.mp (sc_bal_limit_taylor (hd 1) (hD 1) hD₀ Y (-s))).2
      simp only [PiLp.add_apply, PiLp.single_apply, ite_true, hn01, ite_false, add_zero] at hstep
      simp only [hn10, ite_false]
      rw [show b.endHeight μ N k - (z 1 + s) = Y + -s by dsimp [Y]; ring] at hstep
      change f _ - f z ≤ -s * deriv (φ 1) Y + D * s ^ 2 + 2 * E
      change _ ≤ v.toReal + (φ 0 X + φ 1 (Y + -s)) at hstep
      linarith only [hstep, hpair, show φ 1 (Y + -s) - φ 1 Y - (-s) * deriv (φ 1) Y ≤ D * s ^ 2 by
        simpa only [neg_sq] using ht]
  · have hcmp (a' : Bool) : g a ≤ g a' := by
      have hh : b.twoMin μ N φ ξ r ω z ≤ b.twoOffer μ N φ ξ r ω z a' i k :=
        iInf_le_of_le a' (iInf_le_of_le i (iInf_le _ k))
      rw [← hwin, hval] at hh
      change v + ((g a + φ 1 Y : ℝ) : EReal) ≤ v + ((g a' + φ 1 Y : ℝ) : EReal) at hh
      exact le_of_add_le_add_right (sc_bal_limit_real_le_of_add_le hvbot hvtop hh)
    have hp := abs_le.mp (sc_bal_limit_taylor (hd 0) (hD 0) hD₀ X ξ)
    have hm := abs_le.mp (sc_bal_limit_taylor (hd 0) (hD 0) hD₀ X (-ξ))
    rw [neg_sq, ← sub_eq_add_neg] at hm
    cases a
    · have hh := hcmp true
      change φ 0 (X - ξ) + 2 * ξ * r ≤ φ 0 (X + ξ) at hh
      change r ≤ deriv (φ 0) X + D * ξ
      apply le_of_mul_le_mul_left _ (show 0 < 2 * ξ by positivity)
      nlinarith only [hh, hp.2, hm.1]
    · have hh := hcmp false
      change φ 0 (X + ξ) ≤ φ 0 (X - ξ) + 2 * ξ * r at hh
      change deriv (φ 0) X ≤ r + D * ξ
      apply le_of_mul_le_mul_left _ (show 0 < 2 * ξ by positivity)
      nlinarith only [hh, hp.1, hm.2]

end FPPLattice
