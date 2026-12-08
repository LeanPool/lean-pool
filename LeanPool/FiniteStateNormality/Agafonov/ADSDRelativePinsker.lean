/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockDivergence
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The finite-alphabet relative Pinsker inequality

The sharp KL-to-total-variation inequality in natural and binary logarithms,
including the singular-support boundary, from Huang--Lutz--Mayordomo--Stull,
*Asymptotic Divergences and Strong Dichotomy*, Section II.
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators ENNReal
open Set Finset
noncomputable section

open Classical in
/-- The Kullback--Leibler generator `x log x + 1 - x`, kept local to avoid the measure-theoretic
imports of the library version. -/
private def pinskerKlFun (x : ℝ) : ℝ := x * Real.log x + 1 - x

open Classical in
private theorem pinskerKlFun_apply (x : ℝ) : pinskerKlFun x = x * Real.log x + 1 - x := rfl

open Classical in
private theorem convexOn_pinskerKlFun : ConvexOn ℝ (Set.Ici 0) pinskerKlFun :=
  ((Real.strictConvexOn_mul_log.add_convexOn (convexOn_const _ (convex_Ici _))).sub_concaveOn
    (concaveOn_id (convex_Ici _))).convexOn

open Classical in
private theorem mass_klFun {x y : ℝ} (hy : 0 < y) :
    y * pinskerKlFun (x / y) =
      x * Real.log (x / y) + y - x := by
  rw [pinskerKlFun_apply]
  field_simp [ne_of_gt hy]

open Classical in
private theorem mass_klFun_zero (x y : ℝ) (hy : 0 ≤ y)
    (hxy : y = 0 → x = 0) :
    y * pinskerKlFun (x / y) =
      x * Real.log (x / y) + y - x := by
  rcases hy.eq_or_lt with rfl | hy'
  · simp [hxy rfl]
  · exact mass_klFun hy'

open Classical in
/-- On the positive denominator interval, a binary KL potential is
monotone toward its minimum. -/
private theorem binary_log_potential {p q : ℝ}
    (hq : 0 < q) (hpq : q ≤ p) (hp1 : p ≤ 1) :
    let f : ℝ → ℝ :=
      fun x => p * Real.log x + (1 - p) * Real.log (1 - x) +
        2 * (p - x) ^ 2
    f q ≤ f p := by
  classical
  let f : ℝ → ℝ :=
    fun x => p * Real.log x + (1 - p) * Real.log (1 - x) +
      2 * (p - x) ^ 2
  have hcont : ContinuousOn f (Icc q p) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hq hx.1
    have hlogx : ContinuousAt Real.log x := Real.continuousAt_log hxpos.ne'
    by_cases hpone : p = 1
    · have hfx : f = fun y : ℝ => Real.log y + 2 * (1 - y) ^ 2 := by
        funext y
        simp [f, hpone]
      rw [hfx]
      exact (hlogx.add
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow
          2))).continuousWithinAt
    · have hplt : p < 1 := lt_of_le_of_ne hp1 hpone
      have hxlt : x < 1 := lt_of_le_of_lt hx.2 hplt
      have hlogone : ContinuousAt (fun y : ℝ => Real.log (1 - y)) x :=
        (Real.continuousAt_log (sub_pos.mpr hxlt).ne').comp
          (continuousAt_const.sub continuousAt_id)
      exact (((continuousAt_const.mul hlogx).add
        (continuousAt_const.mul hlogone)).add
          (continuousAt_const.mul
            ((continuousAt_const.sub continuousAt_id).pow 2))).continuousWithinAt
  have hderiv (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
      HasDerivAt f
        (p / x - (1 - p) / (1 - x) - 4 * (p - x)) x := by
    have hone : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      (hasDerivAt_id' x).const_sub 1
    have hlogone :
        HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
      have h := hone.log (ne_of_gt (sub_pos.mpr hx1))
      rwa [neg_div, one_div] at h
    have hpminus : HasDerivAt (fun y : ℝ => p - y) (-1) x :=
      (hasDerivAt_id' x).const_sub p
    have hsquare :
        HasDerivAt (fun y : ℝ => 2 * (p - y) ^ 2) (-4 * (p - x)) x := by
      have hraw : HasDerivAt (fun y : ℝ => 2 * (p - y) ^ 2)
          (2 * (((2 : ℕ) : ℝ) * (p - x) ^ (2 - 1) * (-1))) x :=
        (hpminus.pow 2).const_mul 2
      convert hraw using 1
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      push_cast
      ring
    have hraw :
        HasDerivAt f
          (p * x⁻¹ + (1 - p) * (-(1 - x)⁻¹) + (-4 * (p - x))) x :=
      (((Real.hasDerivAt_log (ne_of_gt hx)).const_mul p).add
        (hlogone.const_mul (1 - p))).add hsquare
    have hslope :
        p * x⁻¹ + (1 - p) * (-(1 - x)⁻¹) + (-4 * (p - x)) =
          p / x - (1 - p) / (1 - x) - 4 * (p - x) := by
      simp only [div_eq_mul_inv]
      ring
    rw [hslope] at hraw
    exact hraw
  have hmono : MonotoneOn f (Icc q p) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q p) hcont
    · intro x hx
      have hxx : x ∈ Ioo q p := by simpa only [interior_Icc] using hx
      have hx0 : 0 < x := lt_trans hq hxx.1
      have hx1 : x < 1 := lt_of_lt_of_le hxx.2 hp1
      exact (hderiv x hx0 hx1).hasDerivWithinAt
    · intro x hx
      have hxx : x ∈ Ioo q p := by simpa only [interior_Icc] using hx
      have hx0 : 0 < x := lt_trans hq hxx.1
      have hx1 : x < 1 := lt_of_lt_of_le hxx.2 hp1
      have hd : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
      have hfour : 4 * (x * (1 - x)) ≤ 1 := by
        nlinarith [sq_nonneg (2 * x - 1)]
      have hinv : 4 ≤ 1 / (x * (1 - x)) :=
        (le_div_iff₀ hd).2 hfour
      have he :
          p / x - (1 - p) / (1 - x) - 4 * (p - x) =
          (p - x) * (1 / (x * (1 - x)) - 4) := by
        field_simp [ne_of_gt hx0, ne_of_gt (sub_pos.mpr hx1)]
        ring
      rw [he]
      exact mul_nonneg (sub_nonneg.mpr hxx.2.le) (sub_nonneg.mpr hinv)
  exact hmono ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq

open Classical in
private theorem mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) = x * (Real.log x - Real.log y) := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  · rw [Real.log_div (ne_of_gt hx') (ne_of_gt hy)]

open Classical in
/-- The Bernoulli divergence dominates twice the squared mass difference.
The zero and unit endpoint cases are included. -/
private theorem binary_klFun_pinsker {p q : ℝ}
    (hq0 : 0 ≤ q) (hpq : q ≤ p) (hp1 : p ≤ 1)
    (hzero : q = 0 → p = 0) :
    2 * (p - q) ^ 2 ≤
      q * pinskerKlFun (p / q) +
        (1 - q) * pinskerKlFun ((1 - p) / (1 - q)) := by
  classical
  by_cases hq : q = 0
  · have hp : p = 0 := hzero hq
    simp [hp, hq, pinskerKlFun]
  by_cases hqone : q = 1
  · have hp : p = 1 := le_antisymm hp1 (hqone ▸ hpq)
    simp [hp, hqone, pinskerKlFun]
  have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
  have hqlt : q < 1 := lt_of_le_of_ne (le_trans hpq hp1) hqone
  have hppos : 0 < p := lt_of_lt_of_le hqpos hpq
  have hlim := binary_log_potential hqpos hpq hp1
  dsimp at hlim
  have hfirst := mass_klFun (x := p) (y := q) hqpos
  have hsecond := mass_klFun (x := 1 - p) (y := 1 - q) (sub_pos.mpr hqlt)
  have hlogfirst := mul_log_div hppos.le hqpos
  have hlogsecond := mul_log_div (sub_nonneg.mpr hp1) (sub_pos.mpr hqlt)
  rw [hfirst, hsecond, hlogfirst, hlogsecond]
  nlinarith [hlim]


open Classical in
/-- Finite Jensen log-sum inequality on a possibly singular subset.
The condition rules out numerator mass where the denominator is zero. -/
private theorem klFun_group {b : ℕ} (p q : LetterDistribution b)
    (hs : ∀ a, q.prob a = 0 → p.prob a = 0)
    (s : Finset (Fin b)) :
    (∑ a ∈ s, q.prob a) *
        pinskerKlFun
          ((∑ a ∈ s, p.prob a) / (∑ a ∈ s, q.prob a)) ≤
      ∑ a ∈ s, q.prob a * pinskerKlFun (p.prob a / q.prob a) := by
  classical
  let Q : ℝ := ∑ a ∈ s, q.prob a
  let P : ℝ := ∑ a ∈ s, p.prob a
  have hQnonneg : 0 ≤ Q := Finset.sum_nonneg (fun a _ => q.nonneg a)
  by_cases hQzero : Q = 0
  · have hqeach : ∀ a ∈ s, q.prob a = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => q.nonneg a)).mp
      exact hQzero
    have hrhs : (∑ a ∈ s, q.prob a *
        pinskerKlFun (p.prob a / q.prob a)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hqeach a ha, zero_mul]
    change Q * pinskerKlFun (P / Q) ≤ _
    rw [hQzero, zero_mul, hrhs]
  · have hQpos : 0 < Q := lt_of_le_of_ne hQnonneg (Ne.symm hQzero)
    have hweights : (∑ a ∈ s, q.prob a / Q) = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      change Q * Q⁻¹ = 1
      exact mul_inv_cancel₀ (ne_of_gt hQpos)
    have hcenter (a : Fin b) :
        (q.prob a / Q) * (p.prob a / q.prob a) = p.prob a / Q := by
      by_cases ha : q.prob a = 0
      · simp [ha, hs a ha]
      · field_simp [ha, ne_of_gt hQpos]
    have hsumcenter :
        (∑ a ∈ s, (q.prob a / Q) * (p.prob a / q.prob a)) = P / Q := by
      calc
        _ = ∑ a ∈ s, p.prob a / Q := by
          apply Finset.sum_congr rfl
          intro a _
          exact hcenter a
        _ = P / Q := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
          rfl
    have hj := convexOn_pinskerKlFun.map_sum_le
      (t := s) (w := fun a => q.prob a / Q)
      (p := fun a => p.prob a / q.prob a)
      (fun a _ => div_nonneg (q.nonneg a) hQpos.le)
      hweights
      (fun a _ => Set.mem_Ici.mpr (div_nonneg (p.nonneg a) (q.nonneg a)))
    simp only [smul_eq_mul] at hj
    rw [hsumcenter] at hj
    have hscale := mul_le_mul_of_nonneg_left hj hQpos.le
    have hres :
        Q * (∑ a ∈ s,
          (q.prob a / Q) * pinskerKlFun (p.prob a / q.prob a)) =
          ∑ a ∈ s, q.prob a * pinskerKlFun (p.prob a / q.prob a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      field_simp [ne_of_gt hQpos]
    change Q * pinskerKlFun (P / Q) ≤ _
    calc
      _ ≤ Q * (∑ a ∈ s, (q.prob a / Q) *
          pinskerKlFun (p.prob a / q.prob a)) := hscale
      _ = _ := hres

open Classical in
private theorem split_fin_sum {b : ℕ} (P : Fin b → Prop) (f : Fin b → ℝ) :
    (∑ a : Fin b, f a) =
      (∑ a ∈ Finset.univ.filter P, f a) +
        (∑ a ∈ Finset.univ.filter (fun a => ¬ P a), f a) := by
  classical
  exact (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin b)) P f).symm

open Classical in
/-- A moving finite denominator has a support restriction in the finite-KL
branch, with no need to assume full support. -/
private theorem finite_kl_support {b : ℕ} (p q : LetterDistribution b)
    (hfin : p.klBits q ≠ ⊤) :
    ∀ a, q.prob a = 0 → p.prob a = 0 := by
  intro a hq
  rcases (p.nonneg a).eq_or_lt with hp | hp
  · exact hp.symm
  · exact False.elim (hfin (p.klBits_of_zero q a hp hq))

open Classical in
/-- The finite KL sum is bounded below by binary KL on the subset where
the numerator exceeds the denominator. -/
private theorem kl_sum_ge_binary {b : ℕ} (p q : LetterDistribution b)
    (hs : ∀ a, q.prob a = 0 → p.prob a = 0) :
    (∑ a : Fin b, |p.prob a - q.prob a|) ^ 2 ≤
      2 * (∑ a : Fin b,
        p.prob a * Real.log (p.prob a / q.prob a)) := by
  classical
  let pred : Fin b → Prop := fun a => q.prob a ≤ p.prob a
  let A : Finset (Fin b) := Finset.univ.filter pred
  let B : Finset (Fin b) := Finset.univ.filter (fun a => ¬ pred a)
  let P : ℝ := ∑ a ∈ A, p.prob a
  let Q : ℝ := ∑ a ∈ A, q.prob a
  have hsplitP : P + (∑ a ∈ B, p.prob a) = 1 := by
    have h := (split_fin_sum pred p.prob).symm
    simpa only [p.sum_eq_one, P, A, B, pred] using h
  have hsplitQ : Q + (∑ a ∈ B, q.prob a) = 1 := by
    have h := (split_fin_sum pred q.prob).symm
    simpa only [q.sum_eq_one, Q, A, B, pred] using h
  have hPQ : Q ≤ P := by
    dsimp [P, Q]
    apply Finset.sum_le_sum
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  have hQnonneg : 0 ≤ Q := Finset.sum_nonneg (fun a _ => q.nonneg a)
  have hPone : P ≤ 1 := by
    have hh : 0 ≤ ∑ a ∈ B, p.prob a :=
      Finset.sum_nonneg (fun a _ => p.nonneg a)
    linarith [hsplitP]
  have hQzero : Q = 0 → P = 0 := by
    intro h
    have hq_each : ∀ a ∈ A, q.prob a = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => q.nonneg a)).mp
      exact h
    have hp_zero : (∑ a ∈ A, p.prob a) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      exact hs a (hq_each a ha)
    exact hp_zero
  have hLpos :
      (∑ a ∈ A, |p.prob a - q.prob a|) = P - Q := by
    calc
      _ = ∑ a ∈ A, (p.prob a - q.prob a) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp ha).2)
      _ = P - Q := by rw [Finset.sum_sub_distrib]
  have hLneg :
      (∑ a ∈ B, |p.prob a - q.prob a|) = P - Q := by
    calc
      _ = ∑ a ∈ B, (q.prob a - p.prob a) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hh : p.prob a ≤ q.prob a :=
          le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ha).2)
        rw [abs_of_nonpos (sub_nonpos.mpr hh)]
        ring
      _ = (∑ a ∈ B, q.prob a) - (∑ a ∈ B, p.prob a) := by
        rw [Finset.sum_sub_distrib]
      _ = P - Q := by linarith [hsplitP, hsplitQ]
  have hL : (∑ a : Fin b, |p.prob a - q.prob a|) = 2 * (P - Q) := by
    have hsplitAbs :
        (∑ a : Fin b, |p.prob a - q.prob a|) =
          (∑ a ∈ A, |p.prob a - q.prob a|) +
            (∑ a ∈ B, |p.prob a - q.prob a|) := by
      simpa only [A, B, pred] using
        split_fin_sum pred (fun a => |p.prob a - q.prob a|)
    rw [hsplitAbs, hLpos, hLneg]
    ring
  have hGpos := klFun_group p q hs A
  have hGneg := klFun_group p q hs B
  have hPB : (∑ a ∈ B, p.prob a) = 1 - P := by linarith [hsplitP]
  have hQB : (∑ a ∈ B, q.prob a) = 1 - Q := by linarith [hsplitQ]
  have hG :
      Q * pinskerKlFun (P / Q) +
          (1 - Q) * pinskerKlFun ((1 - P) / (1 - Q)) ≤
        ∑ a : Fin b, q.prob a *
          pinskerKlFun (p.prob a / q.prob a) := by
    calc
      _ ≤ (∑ a ∈ A, q.prob a * pinskerKlFun
              (p.prob a / q.prob a)) +
           (∑ a ∈ B, q.prob a * pinskerKlFun
              (p.prob a / q.prob a)) := by
        apply add_le_add
        · exact hGpos
        · simpa only [hPB, hQB] using hGneg
      _ = _ := (split_fin_sum pred
        (fun a => q.prob a * pinskerKlFun
          (p.prob a / q.prob a))).symm
  have hK :
      (∑ a : Fin b, q.prob a *
        pinskerKlFun (p.prob a / q.prob a)) =
        ∑ a : Fin b, p.prob a * Real.log (p.prob a / q.prob a) := by
    calc
      _ = ∑ a : Fin b, (p.prob a * Real.log (p.prob a / q.prob a) +
          q.prob a - p.prob a) := by
        apply Finset.sum_congr rfl
        intro a _
        exact mass_klFun_zero (p.prob a) (q.prob a) (q.nonneg a) (hs a)
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          p.sum_eq_one, q.sum_eq_one]
        ring
  have hbinary := binary_klFun_pinsker hQnonneg hPQ hPone hQzero
  have hbound :
      2 * (P - Q) ^ 2 ≤
        ∑ a : Fin b, p.prob a * Real.log (p.prob a / q.prob a) := by
    calc
      _ ≤ Q * pinskerKlFun (P / Q) +
          (1 - Q) * pinskerKlFun ((1 - P) / (1 - Q)) := hbinary
      _ ≤ ∑ a : Fin b, q.prob a *
          pinskerKlFun (p.prob a / q.prob a) := hG
      _ = _ := hK
  rw [hL]
  nlinarith [hbound]

open Classical in
/-- Sharp finite-KL Pinsker inequality in bits, with no full-support
assumption; Huang--Lutz--Mayordomo--Stull, Section II.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (7). -/
theorem ADSD_KL_pinsker_finite {b : ℕ}
    (p q : LetterDistribution b) (hfin : p.klBits q ≠ ⊤) :
    (∑ a : Fin b, |p.prob a - q.prob a|) ^ 2 ≤
      2 * Real.log 2 * (p.klBits q).toReal := by
  have hs := finite_kl_support p q hfin
  have hsum := kl_sum_ge_binary p q hs
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ 2 * (∑ a : Fin b,
      p.prob a * Real.log (p.prob a / q.prob a)) := hsum
    _ = 2 * Real.log 2 * (p.klBits q).toReal := by
      rw [p.klBits_finite_value q hfin]
      field_simp [ne_of_gt hlog]

open Classical in
/-- The sharp Pinsker bound for extended finite-alphabet KL in bits,
including singular denominator coordinates; Huang--Lutz--Mayordomo--Stull,
Section II.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (7). -/
theorem ADSD_KL_pinsker_extended {b : ℕ}
    (p q : LetterDistribution b) :
    ENNReal.ofReal
        ((∑ a : Fin b, |p.prob a - q.prob a|) ^ 2) ≤
      ENNReal.ofReal (2 * Real.log 2) * p.klBits q := by
  have hlog : 0 < 2 * Real.log 2 :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  by_cases hfin : p.klBits q = ⊤
  · have hc : ENNReal.ofReal (2 * Real.log 2) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hlog
    rw [hfin, ENNReal.mul_top hc]
    exact le_top
  · have hre := ADSD_KL_pinsker_finite p q hfin
    rw [← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul hlog.le]
    exact ENNReal.ofReal_le_ofReal hre

open Classical in
/-- Relative Pinsker for two empirical aligned block laws, even when one law
has a zero coordinate; Huang--Lutz--Mayordomo--Stull, Section II.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (7) (part). -/
theorem ADSD_empiricalBlock_pinsker {b : ℕ}
    (S T : ℕ → Fin b) (k n : ℕ) :
    ENNReal.ofReal
      ((∑ i : Fin (Fintype.card (Fin k → Fin b)),
        |(empiricalBlockLaw S k n).prob i -
         (empiricalBlockLaw T k n).prob i|) ^ 2) ≤
      ENNReal.ofReal (2 * Real.log 2) *
        (empiricalBlockLaw S k n).klBits (empiricalBlockLaw T k n) :=
  ADSD_KL_pinsker_extended (empiricalBlockLaw S k n)
    (empiricalBlockLaw T k n)

end
end Agafonov
