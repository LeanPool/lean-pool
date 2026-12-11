/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FinitePrefixPairing
public import LeanPool.FermiWindowDepletion.Fredholm.BlockConjugation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq10 Action Comparison -/

@[expose] public section
noncomputable section

namespace C181Broader

/-- The fixed-body discounted action contribution at aperture concentration `ell`. -/
def eq10ModeAction (z ell : ℝ) : ℝ :=
  -Real.log (z + (1 - z) * (1 - ell))

private theorem eq10Weight_pos {z ell : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hell : ell < 1) :
    0 < z + (1 - z) * (1 - ell) := by
  by_cases h : z = 1
  · simp [h]
  · exact add_pos_of_nonneg_of_pos hz (mul_pos (sub_pos.mpr (lt_of_le_of_ne hz' h)) (sub_pos.mpr
    hell))

private theorem eq10ModeAction_nonneg {z ell : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hell0 : 0 ≤ ell) (hell : ell < 1) : 0 ≤ eq10ModeAction z ell := by
  refine neg_nonneg.mpr (Real.log_nonpos (eq10Weight_pos hz hz' hell).le ?_)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hz') hell0]

private theorem eq10ModeAction_summable {I : Type*} {z δ : ℝ} {ell : I → ℝ}
    (hz' : z ≤ 1) (hz : 0 ≤ z) (hδ : 0 < δ)
    (h0 : ∀ i, 0 ≤ ell i) (floor : ∀ i, δ ≤ 1 - ell i) (ht : Summable ell) :
    Summable (fun i => eq10ModeAction z (ell i)) := by
  have hlog : Summable (fun i => Real.log (z + (1 - z) * (1 - ell i))) := by
    refine ((ht.mul_left (1-z)).div_const δ).of_norm_bounded (fun i => ?_)
    rw [show z + (1-z) * (1-ell i) = 1 - (1-z) * ell i by ring]
    apply C182Fredholm.singleton_log_bound hδ (mul_nonneg (sub_nonneg.mpr hz') (h0 i))
    have he := mul_nonneg hz (h0 i)
    linarith only [he, floor i]
  exact hlog.neg

private theorem eq10ModeAction_shallow {z ell C : ℝ} (hz : 0 ≤ z)
    (hell0 : 0 ≤ ell) (hC : 4 ≤ C) (shallow : 1 / C ≤ 1 - ell) :
    eq10ModeAction z ell ≤ (Real.log C / (1 - 1 / C)) * ell := by
  have hC0 : 0 < C := by linarith only [hC]
  have hSmall : 0 < 1 / C := one_div_pos.mpr hC0
  let v : ℝ := 1 - 1 / C
  have hv : 0 < v := by
    exact sub_pos.mpr ((div_lt_iff₀ hC0).mpr (by linarith only [hC]))
  let t := ell / v
  have ht0 : 0 ≤ t := div_nonneg hell0 hv.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hv).mpr (by dsimp [v]; linarith only [shallow])
  have hJensen := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
    (show (1 / C : ℝ) ∈ Set.Ioi 0 from hSmall)
  have hconv := hJensen (a := 1-t) (b := t) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add,
    Real.log_div one_ne_zero hC0.ne', zero_sub] at hconv
  have he : (1-t) * 1 + t * (1 / C) = 1-ell := by
    calc
      _ = 1 - t * v := by dsimp only [v]; ring
      _ = _ := by rw [show t * v = ell from div_mul_cancel₀ _ hv.ne']
  rw [he] at hconv
  have hmono := Real.log_le_log (hSmall.trans_le shallow)
    (show 1 - ell ≤ z + (1-z) * (1-ell) by nlinarith only [mul_nonneg hz hell0])
  unfold eq10ModeAction
  have hc : (Real.log C / v) * ell = t * Real.log C := by dsimp only [t]; ring
  change -Real.log (z + (1-z) * (1-ell)) ≤ (Real.log C / v) * ell
  rw [hc]
  linarith only [hconv, hmono]

private theorem eq10ModeAction_deep {z ell θ C : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hell : ell < 1) (hθ : θ < 1) (hC : 4 ≤ C)
    (deep : 1 - ell < 1 / C) (paired : 1 - θ ≤ C * (1 - ell)) :
    eq10ModeAction z ell ≤ eq10ModeAction z θ + (Real.log C / (1 - 1 / C)) * ell := by
  have hC0 : 0 < C := by linarith only [hC]
  have HV : 0 < 1 - 1 / C :=
    sub_pos.mpr ((div_lt_iff₀ hC0).mpr (by linarith only [hC]))
  have hm := mul_le_mul_of_nonneg_left paired (sub_nonneg.mpr hz')
  have hZ : z ≤ C * z := by nlinarith only [mul_nonneg (show 0 ≤ C-1 by linarith only [hC]) hz]
  have hw : z + (1 - z) * (1 - θ) ≤ C * (z + (1 - z) * (1 - ell)) := by
    linarith only [hm, hZ]
  have hlog := Real.log_le_log (eq10Weight_pos hz hz' hθ) hw
  rw [Real.log_mul hC0.ne' (eq10Weight_pos hz hz' hell).ne'] at hlog
  let c := Real.log C / (1 - 1 / C)
  have hc0 : 0 ≤ c := div_nonneg (Real.log_nonneg (by linarith only [hC])) HV.le
  have hc : c * (1 - 1 / C) = Real.log C := div_mul_cancel₀ _ HV.ne'
  have hcl := mul_le_mul_of_nonneg_left (show 1 - 1 / C ≤ ell by linarith only [deep]) hc0
  change -Real.log (z + (1-z) * (1-ell)) ≤ -Real.log (z + (1-z) * (1-θ)) + c * ell
  linarith only [hlog, hc, hcl]

open ContinuousLinearMap

/-- The exact source-trace action bound consumed in the printed fixed-body join.
The Gram operators are the actual aperture maps; the thin helper does not assume
ordered defects or a destination trace budget in place of the source trace. -/
theorem eq10_aperture_action_comparison
    {HS HD AS AD I J : Type*}
    [NormedAddCommGroup HS] [InnerProductSpace ℂ HS] [CompleteSpace HS]
    [NormedAddCommGroup HD] [InnerProductSpace ℂ HD] [CompleteSpace HD]
    [NormedAddCommGroup AS] [InnerProductSpace ℂ AS] [CompleteSpace AS]
    [NormedAddCommGroup AD] [InnerProductSpace ℂ AD] [CompleteSpace AD]
    (S : HS →L[ℂ] AS) (D : HD →L[ℂ] AD) (T : HS →L[ℂ] HD)
    {C B z δS δD : ℝ} (hC : 4 ≤ C) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (bs : HilbertBasis I ℂ HS) (bd : HilbertBasis J ℂ HD)
    (ls : I → ℝ) (ld : J → ℝ)
    (se : ∀ i, (S.adjoint ∘L S) (bs i) = (ls i : ℂ) • bs i)
    (de : ∀ j, (D.adjoint ∘L D) (bd j) = (ld j : ℂ) • bd j)
    (hs0 : ∀ i, 0 ≤ ls i) (hd0 : ∀ j, 0 ≤ ld j)
    (hδs : 0 < δS) (hδd : 0 < δD)
    (hsfloor : ∀ i, δS ≤ 1 - ls i) (hdfloor : ∀ j, δD ≤ 1 - ld j)
    (hts : Summable ls) (htd : Summable ld) (hbudget : ∑' i, ls i ≤ B)
    (hphys : ∀ (q : ℝ), 0 ≤ q → q ≤ 1 / 4 → ∀ v : HS,
      ‖v‖ ^ 2 - ‖S v‖ ^ 2 ≤ q * ‖v‖ ^ 2 →
      ‖v‖ ^ 2 / 4 ≤ ‖T v‖ ^ 2 ∧ ‖T v‖ ^ 2 - ‖D (T v)‖ ^ 2 ≤ (C * q) * ‖T v‖ ^ 2) :
    (∑' i, eq10ModeAction z (ls i)) ≤
      (∑' j, eq10ModeAction z (ld j)) + (Real.log C / (1 - 1 / C)) * B := by
  classical
  let costS := fun i => eq10ModeAction z (ls i)
  let costD := fun j => eq10ModeAction z (ld j)
  let c := Real.log C / (1 - 1 / C)
  have hs (i : I) : ls i < 1 := by linarith only [hδs, hsfloor i]
  have hd (j : J) : ld j < 1 := by linarith only [hδd, hdfloor j]
  have hc : 0 ≤ c := by
    apply div_nonneg (Real.log_nonneg (by linarith only [hC]))
    exact sub_nonneg.mpr ((div_le_iff₀ (show 0 < C by linarith only [hC])).mpr (by linarith only
      [hC]))
  have ns (i : I) : 0 ≤ costS i := eq10ModeAction_nonneg hz hz' (hs0 i) (hs i)
  have nd (j : J) : 0 ≤ costD j := eq10ModeAction_nonneg hz hz' (hd0 j) (hd j)
  have hsd : Summable costD := eq10ModeAction_summable hz' hz hδd hd0 hdfloor htd
  change (∑' i, costS i) ≤ (∑' j, costD j) + c * B
  apply Real.tsum_le_of_sum_le ns
  intro s
  let p := fun i => 1-ls i < 1 / C
  let e := s.filter p
  let shallow := s.filter fun i => ¬p i
  obtain ⟨f, f_inj, paired⟩ := finite_prefix_pairing S D T hC bs bd ls ld se de
    (fun i => (hs i).le) hphys e (fun i hi => (Finset.mem_filter.mp hi).2)
  have hDeep : (∑ i : e, costS i.1) ≤ (∑ i : e, costD (f i)) + c * ∑ i : e, ls i.1 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact eq10ModeAction_deep hz hz' (hs i.1) (hd (f i)) hC
      (Finset.mem_filter.mp i.2).2 (paired i)
  have hShallow : (∑ i ∈ shallow, costS i) ≤ c * ∑ i ∈ shallow, ls i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi =>
      eq10ModeAction_shallow hz (hs0 i) hC (le_of_not_gt (Finset.mem_filter.mp hi).2))
  have hOnce : (∑ i : e, costD (f i)) ≤ ∑' j, costD j := by
    let im := Finset.univ.image f
    rw [← Finset.sum_image (fun _ _ _ _ h => f_inj h)]
    exact hsd.sum_le_tsum im (fun j _ => nd j)
  rw [Finset.sum_coe_sort e costS, Finset.sum_coe_sort e ls] at hDeep
  have hx : (∑ i ∈ e, ls i) + (∑ i ∈ shallow, ls i) = ∑ i ∈ s, ls i :=
    Finset.sum_filter_add_sum_filter_not s p ls
  have hBoth := add_le_add hDeep hShallow
  rw [Finset.sum_filter_add_sum_filter_not s p costS] at hBoth
  have ht : (∑ i ∈ s, ls i) ≤ B :=
    (hts.sum_le_tsum s (fun i _ => hs0 i)).trans hbudget
  have hrest := mul_le_mul_of_nonneg_left ht hc
  have hrearrange : c * (∑ i ∈ e, ls i) + c * (∑ i ∈ shallow, ls i) =
      c * (∑ i ∈ s, ls i) := by rw [← mul_add, hx]
  linarith only [hBoth, hOnce, hrest, hrearrange]

end C181Broader
