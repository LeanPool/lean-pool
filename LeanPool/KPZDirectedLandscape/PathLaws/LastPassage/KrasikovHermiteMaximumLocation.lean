/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.LaguerreQuarticForm
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-! # Krasikov hermite maximum location -/

@[expose] public section

namespace PathLaws

/-- The algebraic reduction in Krasikov, Lemma 4, equation (4): substituting
    the Hermite differential equation, its differentiated form `hode'`, and
    the critical equation into the
    Laguerre expression for `q * f - f'` gives the displayed cubic. -/
theorem krasikov_critical_laguerre_identity (k x q f f₁ f₂ f₃ : ℝ)
    (hcritical : f₁ = x * f)
    (hode : f₂ = 2 * x * f₁ - 2 * k * f)
    (hode' : f₃ = 2 * f₁ + 2 * x * f₂ - 2 * k * f₁) :
    (q * f₁ - f₂)^2 - (q * f - f₁) * (q * f₂ - f₃) =
      (2 * q * x^3 - (2*k + 2 + q^2) * x^2 -
        2*q*(2*k-1)*x + 2*k*(2*k+q^2)) * f^2 := by
  -- Substitute the ODE, its supplied differentiated form, and the critical equation.
  rw [hode', hode, hcritical]
  ring

end PathLaws

open Polynomial
namespace PathLaws

/-- Strict first Laguerre inequality, including simple roots; Krasikov,
Lemma 4, equation (3). -/
theorem laguerre_inequality_strict_of_simple_at (p : ℝ[X]) (hp : p.Splits)
    (hp0 : p ≠ 0) (a x : ℝ) (ha : p.IsRoot a)
    (hx : p.eval x ≠ 0 ∨ p.derivative.eval x ≠ 0) :
    0 < (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x := by
  -- Remove one real linear factor and retain real-rootedness of the quotient.
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr ha
  have hrs : r.Splits := hp.of_dvd hp0 ⟨X - C a, by simpa [mul_comm] using hr⟩
  have hweak := laguerre_inequality r hrs x
  -- At a root the derivative gives strict positivity; away from roots
  -- the selected linear factor leaves a nonzero quotient.
  by_cases hpx : p.eval x = 0
  · rcases hx with h | h
    · exact (h hpx).elim
    · simpa [hpx] using (sq_pos_of_ne_zero h)
  have hrx : r.eval x ≠ 0 := by
    intro hz
    apply hpx
    rw [hr]
    simp [hz]
  have hid := laguerre_factor r a x
  rw [← hr] at hid
  rw [hid]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hweak) (sq_pos_of_ne_zero hrx)

end PathLaws

namespace PathLaws

/-- Rolle's root count gives the `q = 0` case of Krasikov's real-rootedness
step in Lemma 4. -/
theorem derivative_splits_of_splits (p : ℝ[X]) (hp : p.Splits) :
    p.derivative.Splits := by
  -- Rolle supplies all but one of the roots, counted with multiplicity.
  have hc := p.card_roots_le_derivative
  have hs := hp.natDegree_eq_card_roots
  have hd := p.derivative.card_roots'
  have hdeg := p.natDegree_derivative_le
  apply Polynomial.splits_iff_card_roots.mpr
  omega

end PathLaws

namespace PathLaws

/-- The strict Laguerre inequality in Krasikov, Lemma 4, equation (3),
shows that every real root of `q * p - p'` is simple when the real roots
of `p` are simple. -/
theorem krasikov_interlacing_root_derivative_ne_zero (p : ℝ[X]) (hp : p.Splits)
    (hp0 : p ≠ 0) (a : ℝ) (ha : p.IsRoot a)
    (hsimple : p.roots.Nodup)
    (q x : ℝ) (hx : (Polynomial.C q * p - p.derivative).eval x = 0) :
    (Polynomial.C q * p - p.derivative).derivative.eval x ≠ 0 := by
  -- A simple root of the original polynomial prevents simultaneous vanishing.
  have hsep : p.Separable := (Polynomial.nodup_roots_iff_of_splits hp0 hp).mp hsimple
  have hnonzero : p.eval x ≠ 0 ∨ p.derivative.eval x ≠ 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      (Polynomial.aeval_ne_zero_of_isCoprime hsep x)
  -- At a multiple root of the transformed polynomial, the Laguerre
  -- expression would vanish, contradicting its strict positivity.
  have hlag := laguerre_inequality_strict_of_simple_at p hp hp0 a x ha hnonzero
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hx
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C]
  intro hz
  have h₁ : p.derivative.eval x = q * p.eval x := by linarith
  have h₂ : p.derivative.derivative.eval x = q * p.derivative.eval x := by linarith
  rw [h₂, h₁] at hlag
  nlinarith

end PathLaws

namespace PathLaws

open Filter Set
open scoped Topology

private theorem krasikov_weighted_exterior_root (p : ℝ[X]) (q a : ℝ) (hq : q ≠ 0)
    (ha : p.IsRoot a) (hextreme : ∀ x, q * a < q * x → p.eval x ≠ 0) :
    ∃ x, q * a < q * x ∧ (C q * p - p.derivative).IsRoot x := by
  -- In the variable t = q * x the weighted polynomial decays at positive infinity.
  let f : ℝ → ℝ := fun t => p.eval (q⁻¹ * t) * Real.exp (-t)
  have hlim : Tendsto f atTop (𝓝 0) := by
    refine (p.comp (C q⁻¹ * X)).tendsto_div_exp_atTop.congr fun t => ?_
    rw [eval_comp, eval_C_mul, eval_X]
    simp only [f, Real.exp_neg, div_eq_mul_inv]
  have hscale (t : ℝ) : q * (q⁻¹ * t) = t := by
    rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  have hleft : f (q * a) = 0 := by
    simp only [f, ← mul_assoc, inv_mul_cancel₀ hq, one_mul, IsRoot.def.mp ha, zero_mul]
  let b := q * a + 1
  have hab : q * a < b := by dsimp [b]; linarith
  have hb : 0 < f b ^ 2 := by
    apply sq_pos_of_ne_zero
    exact mul_ne_zero (hextreme _ (by rwa [hscale])) (Real.exp_ne_zero _)
  -- Maximize the square on a finite interval with both endpoint values smaller.
  have hlim₂ : Tendsto (fun t => f t ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hlim.pow 2
  obtain ⟨c, hbc, hc⟩ := ((eventually_gt_atTop b).and (hlim₂.eventually_lt_const hb)).exists
  have hdiff (t : ℝ) :
      HasDerivAt f
        ((p.derivative.eval (q⁻¹ * t) * q⁻¹ - p.eval (q⁻¹ * t)) * Real.exp (-t)) t := by
    convert (HasDerivAt.comp t (p.hasDerivAt (q⁻¹ * t)) ((hasDerivAt_id t).const_mul q⁻¹)).mul
      ((hasDerivAt_id t).neg.exp) using 1
    · rfl
    · simp only [Function.comp_apply, Pi.neg_apply, id_eq]
      ring
  have hcont : Continuous (fun t => f t ^ 2) :=
    (continuous_iff_continuousAt.mpr fun t => (hdiff t).continuousAt).pow 2
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn_mem_subset
    (s := Ioo (q * a) c) hcont.continuousOn
    (show b ∈ Icc (q * a) c from ⟨hab.le, hbc.le⟩) (by
      intro z hz
      have hz' : z = q * a ∨ z = c := by
        have hz₁ := hz.1.1
        have hz₂ := hz.1.2
        have hz₃ := hz.2
        simp only [mem_Ioo, not_and_or, not_lt] at hz₃
        exact hz₃.imp (fun h => le_antisymm h hz₁) (fun h => le_antisymm hz₂ h)
      rcases hz' with rfl | rfl
      · simpa only [hleft, zero_pow (by decide : 2 ≠ 0)] using hb
      · exact hc)
  -- The interior maximum has nonzero height, so the weighted derivative vanishes.
  have hft : f t ≠ 0 := by
    intro hz
    have hle := hmax (show b ∈ Icc (q * a) c from ⟨hab.le, hbc.le⟩)
    change f b ^ 2 ≤ f t ^ 2 at hle
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hle
    exact hb.not_ge hle
  have hd := (hmax.isLocalMax (Icc_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero
    ((hdiff t).pow 2)
  have hd' : p.derivative.eval (q⁻¹ * t) * q⁻¹ - p.eval (q⁻¹ * t) = 0 := by
    simpa [mul_eq_zero, hft, Real.exp_ne_zero] using hd
  refine ⟨q⁻¹ * t, by rw [hscale]; exact ht.1, ?_⟩
  simp only [IsRoot.def, eval_sub, eval_mul, eval_C]
  have he := congrArg (q * ·) hd'
  rw [mul_sub, mul_zero, mul_comm (p.derivative.eval _), ← mul_assoc, mul_inv_cancel₀ hq,
    one_mul] at he
  linarith

/-- Krasikov asserts real-rootedness of the transform in Lemma 4.
Weighted Rolle gives roots in the gaps and one exterior root. Counting
these roots against the degree supplies the omitted proof. -/
theorem krasikov_interlacing_splits (p : ℝ[X]) (hp : p.Splits) (hsimple : p.roots.Nodup)
    (q : ℝ) : (C q * p - p.derivative).Splits := by
  classical
  -- For q = 0 use the Rolle count for the derivative. Constants split directly.
  by_cases hq : q = 0
  · simpa [hq] using (derivative_splits_of_splits p hp).neg
  by_cases hn : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hn, derivative_C, sub_zero, ← C_mul]
    exact Splits.C _
  let r := C q * p - p.derivative
  have hdeg : r.natDegree = p.natDegree := by
    have hmul : (C q * p).natDegree = p.natDegree := natDegree_C_mul hq
    rw [show r = C q * p - p.derivative from rfl,
      natDegree_sub_eq_left_of_natDegree_lt (by rw [hmul]; exact natDegree_derivative_lt hn),
      hmul]
  have hr : r ≠ 0 := by
    intro hz
    exact hn (by simpa only [hz, natDegree_zero] using hdeg.symm)
  have hp0 : p ≠ 0 := fun hz => hn (by rw [hz, natDegree_zero])
  let s := p.roots.toFinset
  have hs : s.card = p.natDegree :=
    (Multiset.toFinset_card_of_nodup hsimple).trans hp.natDegree_eq_card_roots.symm
  have hsne : s.Nonempty := Finset.card_pos.mp (by rw [hs]; exact Nat.pos_of_ne_zero hn)
  have hmem (x : ℝ) : x ∈ s ↔ p.IsRoot x := by
    rw [Multiset.mem_toFinset, mem_roots hp0]
  -- The extreme root in the direction of decay supplies a root outside all gaps.
  have hext : ∃ z, r.IsRoot z ∧ (∀ x ∈ s, x < z) ∨
      r.IsRoot z ∧ (∀ x ∈ s, z < x) := by
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · let a := s.min' hsne
      have ha := hmem a |>.mp (Finset.min'_mem s hsne)
      obtain ⟨z, hz, hzr⟩ := krasikov_weighted_exterior_root p q a hq ha (by
        intro x hx hx0
        have hx' := Finset.min'_le s x ((hmem x).mpr hx0)
        exact hx.not_ge (mul_le_mul_of_nonpos_left hx' hneg.le))
      have hza : z < a := (mul_lt_mul_left_of_neg hneg).mp hz
      exact ⟨z, Or.inr ⟨hzr, fun x hx => hza.trans_le (Finset.min'_le s x hx)⟩⟩
    · let a := s.max' hsne
      have ha := hmem a |>.mp (Finset.max'_mem s hsne)
      obtain ⟨z, hz, hzr⟩ := krasikov_weighted_exterior_root p q a hq ha (by
        intro x hx hx0
        have hx' := Finset.le_max' s x ((hmem x).mpr hx0)
        exact hx.not_ge (mul_le_mul_of_nonneg_left hx' hpos.le))
      have haz : a < z := lt_of_mul_lt_mul_left hz hpos.le
      exact ⟨z, Or.inl ⟨hzr, fun x hx => (Finset.le_max' s x hx).trans_lt haz⟩⟩
  obtain ⟨z, hz⟩ := hext
  have hzr : z ∈ r.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hr).mpr (hz.elim And.left And.left))
  -- Rolle on the exponentially weighted polynomial places a root in each gap.
  have hcount : s.card ≤ (r.roots.toFinset.erase z).card + 1 := by
    apply Finset.card_le_of_interleaved
    intro x hx y hy hxy _
    let f : ℝ → ℝ := fun t => p.eval t * Real.exp (-q * t)
    have hd (t : ℝ) : HasDerivAt f
        ((p.derivative.eval t - q * p.eval t) * Real.exp (-q * t)) t := by
      convert (p.hasDerivAt t).mul (((hasDerivAt_id t).const_mul (-q)).exp) using 1
      · rfl
      · simp only [id_eq]
        ring
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have heq : f x = f y := by
      simp only [f, IsRoot.def.mp ((hmem x).mp hx), IsRoot.def.mp ((hmem y).mp hy), zero_mul]
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_zero hxy hc.continuousOn heq
    rw [(hd t).deriv] at ht'
    have htr : r.IsRoot t := by
      simp only [r, IsRoot.def, eval_sub, eval_mul, eval_C]
      have hh := (mul_eq_zero.mp ht').resolve_right (Real.exp_ne_zero _)
      linarith
    have htz : t ≠ z := by
      rcases hz with ⟨_, hz⟩ | ⟨_, hz⟩
      · exact (ht.2.trans (hz y hy)).ne
      · exact ((hz x hx).trans ht.1).ne'
    exact ⟨t, Finset.mem_erase.mpr
      ⟨htz, Multiset.mem_toFinset.mpr ((mem_roots hr).mpr htr)⟩, ht.1, ht.2⟩
  -- The exterior root and all gap roots exhaust the degree.
  have hcard := Finset.card_erase_add_one hzr
  have hdistinct := Multiset.toFinset_card_le r.roots
  have hupper := r.card_roots'
  change r.Splits
  apply splits_iff_card_roots.mpr
  omega

/-- The polynomial `f - f' / q` in Krasikov, Lemma 4, splits over the reals
for nonzero `q` when `f` has only simple real roots. -/
theorem krasikov_sub_inv_mul_derivative_splits (p : ℝ[X]) (hp : p.Splits)
    (hsimple : p.roots.Nodup) (q : ℝ) (hq : q ≠ 0) :
    (p - C q⁻¹ * p.derivative).Splits := by
  -- Rescale the interlacing polynomial by the reciprocal of q.
  have h := (krasikov_interlacing_splits p hp hsimple q).C_mul q⁻¹
  rwa [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hq, C_1, one_mul] at h

end PathLaws
