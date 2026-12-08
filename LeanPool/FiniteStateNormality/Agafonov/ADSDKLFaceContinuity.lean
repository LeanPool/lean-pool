/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteKLSupport
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# KL continuity on faces of a finite probability simplex

The source's Section II considers continuity of base-two KL divergence
when the reference law has zero coordinates. The correct finite-alphabet
statements distinguish a fixed denominator, reversed KL, and a moving
denominator whose numerator eventually belongs to the limiting support face.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- A log-ratio term can be split into two terms when the denominator
is nonzero, including at a zero numerator. -/
private theorem ADSD_log_ratio_split (x y : ℝ) (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.log_div hx hy]
    ring

/-- The log-ratio summand is continuous when both inputs tend to the
same strictly positive coordinate. The numerator may vanish at early
indices. -/
private theorem ADSD_log_ratio_tendsto {x y : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto x atTop (𝓝 c))
    (hy : Tendsto y atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun n => x n * Real.log (x n / y n)) atTop (𝓝 0) := by
  have hself : Tendsto (fun n => x n * Real.log (x n))
      atTop (𝓝 (c * Real.log c)) :=
    (Real.continuous_mul_log.tendsto c).comp hx
  have hcross : Tendsto (fun n => x n * Real.log (y n))
      atTop (𝓝 (c * Real.log c)) :=
    hx.mul (hy.log (ne_of_gt hc))
  have hdiff : Tendsto
      (fun n => x n * Real.log (x n) - x n * Real.log (y n))
      atTop (𝓝 0) := by
    simpa only [sub_self] using hself.sub hcross
  have hne : ∀ᶠ n in atTop, y n ≠ 0 :=
    hy.eventually (eventually_ne_nhds (ne_of_gt hc))
  have heq :
      (fun n => x n * Real.log (x n / y n)) =ᶠ[atTop]
        (fun n => x n * Real.log (x n) - x n * Real.log (y n)) := by
    filter_upwards [hne] with n hn
    exact ADSD_log_ratio_split (x n) (y n) hn
  exact hdiff.congr' heq.symm

/-- At every coordinate in the support of the limit, a moving
denominator is eventually positive. -/
private theorem ADSD_denominator_eventually_positive {b : ℕ}
    (q : LetterDistribution b) (r : ℕ → LetterDistribution b)
    (hr : ∀ a, Tendsto (fun n => (r n).prob a) atTop (𝓝 (q.prob a))) :
    ∀ᶠ n in atTop, ∀ a : Fin b,
      0 < q.prob a → 0 < (r n).prob a := by
  apply (Filter.eventually_all).2
  intro a
  by_cases hq : 0 < q.prob a
  · exact ((hr a).eventually (eventually_gt_nhds hq)).mono
      (fun _ hn _ => hn)
  · exact Filter.Eventually.of_forall (fun _ h => (hq h).elim)

/-- A nonsingular KL divergence agrees with its finite real
logarithmic sum, even when numerator coordinates vanish. -/
private theorem ADSD_klBits_eventually_formula {b : ℕ}
    (p r : ℕ → LetterDistribution b)
    (hsupport : ∀ᶠ n in atTop, ∀ a : Fin b,
      0 < (p n).prob a → 0 < (r n).prob a) :
    (fun n => (p n).klBits (r n)) =ᶠ[atTop]
      (fun n => ENNReal.ofReal
        ((∑ a : Fin b,
          ((p n).prob a * Real.log ((p n).prob a / (r n).prob a))) /
            Real.log 2)) := by
  filter_upwards [hsupport] with n hn
  rw [LetterDistribution.klBits, ite_eq_right]
  rintro ⟨a, ha, hz⟩
  exact (ne_of_gt (hn a ha)) hz

/-- Each logarithmic summand converges to zero when the numerator
eventually vanishes off the limiting support face. -/
private theorem ADSD_face_term_tendsto {b : ℕ}
    (q : LetterDistribution b) (p r : ℕ → LetterDistribution b)
    (hp : ∀ a, Tendsto (fun n => (p n).prob a) atTop (𝓝 (q.prob a)))
    (hr : ∀ a, Tendsto (fun n => (r n).prob a) atTop (𝓝 (q.prob a)))
    (hface : ∀ᶠ n in atTop,
      ∀ a, q.prob a = 0 → (p n).prob a = 0)
    (a : Fin b) :
    Tendsto (fun n =>
      (p n).prob a * Real.log ((p n).prob a / (r n).prob a))
      atTop (𝓝 0) := by
  by_cases hq : q.prob a = 0
  · have hz : ∀ᶠ n in atTop, (p n).prob a = 0 :=
      hface.mono (fun _ hn => hn a hq)
    have heq :
        (fun n => (p n).prob a *
          Real.log ((p n).prob a / (r n).prob a)) =ᶠ[atTop]
            (fun _ : ℕ => (0 : ℝ)) := by
      filter_upwards [hz] with n hn
      simp [hn]
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' heq.symm
  · have hc : 0 < q.prob a :=
      lt_of_le_of_ne (q.nonneg a) (Ne.symm hq)
    exact ADSD_log_ratio_tendsto (hp a) (hr a) hc

/-- Moving-face continuity of the extended base-two KL divergence.
This is the support-sensitive continuity statement needed in
Huang–Lutz–Mayordomo–Stull, Section II. -/
private theorem ADSD_KL_moving_core {b : ℕ}
    (q : LetterDistribution b) (p r : ℕ → LetterDistribution b)
    (hp : ∀ a, Tendsto (fun n => (p n).prob a) atTop (𝓝 (q.prob a)))
    (hr : ∀ a, Tendsto (fun n => (r n).prob a) atTop (𝓝 (q.prob a)))
    (hface : ∀ᶠ n in atTop,
      ∀ a, q.prob a = 0 → (p n).prob a = 0) :
    Tendsto (fun n => (p n).klBits (r n)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hden := ADSD_denominator_eventually_positive q r hr
  have hsupport : ∀ᶠ n in atTop, ∀ a : Fin b,
      0 < (p n).prob a → 0 < (r n).prob a := by
    filter_upwards [hface, hden] with n hf hd
    intro a ha
    by_cases hq : q.prob a = 0
    · exact False.elim ((ne_of_gt ha) (hf a hq))
    · exact hd a (lt_of_le_of_ne (q.nonneg a) (Ne.symm hq))
  have hsum : Tendsto
      (fun n => ∑ a : Fin b,
        ((p n).prob a * Real.log ((p n).prob a / (r n).prob a)))
      atTop (𝓝 (0 : ℝ)) := by
    have ht := tendsto_finsetSum (Finset.univ : Finset (Fin b))
      (fun a _ => ADSD_face_term_tendsto q p r hp hr hface a)
    simpa only [Finset.sum_const_zero] using ht
  have hreal : Tendsto
      (fun n => (∑ a : Fin b,
        ((p n).prob a * Real.log ((p n).prob a / (r n).prob a))) /
          Real.log 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_div] using hsum.div_const (Real.log 2)
  have hcast : Tendsto
      (fun n => ENNReal.ofReal
        ((∑ a : Fin b,
          ((p n).prob a * Real.log ((p n).prob a / (r n).prob a))) /
            Real.log 2))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  exact hcast.congr' (ADSD_klBits_eventually_formula p r hsupport).symm

/-- Fixed-denominator KL converges to zero exactly when the moving
numerator eventually lies in the reference support face, provided
its coordinates tend to those of the reference. Section II. -/
theorem ADSD_KL_to_fixed_zero_iff_eventually_face {b : ℕ}
    (q : LetterDistribution b)
    (p : ℕ → LetterDistribution b)
    (hp : ∀ a, Filter.Tendsto
      (fun n => (p n).prob a) Filter.atTop (nhds (q.prob a))) :
    Filter.Tendsto (fun n => (p n).klBits q)
      Filter.atTop (nhds 0) ↔
      ∀ᶠ n in Filter.atTop,
        ∀ a, q.prob a = 0 → (p n).prob a = 0 := by
  constructor
  · intro h
    have hzero : (0 : ℝ≥0∞) ≠ ∞ := by simp
    have hfinite : ∀ᶠ n in atTop, (p n).klBits q ≠ ∞ :=
      h.eventually (eventually_ne_nhds hzero)
    filter_upwards [hfinite] with n hn a hqa
    by_contra hpa
    have hpos : 0 < (p n).prob a :=
      lt_of_le_of_ne ((p n).nonneg a) (Ne.symm hpa)
    exact hn ((p n).klBits_of_zero q a hpos hqa)
  · intro hface
    exact ADSD_KL_moving_core q p (fun _ : ℕ => q)
      hp (fun _ => tendsto_const_nhds) hface

/-- Reverse KL is continuous at a boundary reference: the fixed
numerator vanishes on every zero coordinate. Section II. -/
theorem ADSD_KL_reverse_tendsto_zero {b : ℕ}
    (q : LetterDistribution b)
    (p : ℕ → LetterDistribution b)
    (hp : ∀ a, Filter.Tendsto
      (fun n => (p n).prob a) Filter.atTop (nhds (q.prob a))) :
    Filter.Tendsto (fun n => q.klBits (p n))
      Filter.atTop (nhds 0) := by
  have hface : ∀ᶠ n : ℕ in atTop,
      ∀ a, q.prob a = 0 → q.prob a = 0 :=
    Filter.Eventually.of_forall (fun _ _ h => h)
  exact ADSD_KL_moving_core q (fun _ : ℕ => q) p
    (fun _ => tendsto_const_nhds) hp hface

/-- A moving numerator eventually confined to the limiting support
face has vanishing KL against any denominator converging to the same
law. This is the moving-reference repair of the continuity step in
Huang–Lutz–Mayordomo–Stull, Section II. -/
theorem ADSD_KL_moving_tendsto_zero_of_face {b : ℕ}
    (q : LetterDistribution b)
    (p r : ℕ → LetterDistribution b)
    (hp : ∀ a, Filter.Tendsto
      (fun n => (p n).prob a) Filter.atTop (nhds (q.prob a)))
    (hr : ∀ a, Filter.Tendsto
      (fun n => (r n).prob a) Filter.atTop (nhds (q.prob a)))
    (hface : ∀ᶠ n in Filter.atTop,
      ∀ a, q.prob a = 0 → (p n).prob a = 0) :
    Filter.Tendsto (fun n => (p n).klBits (r n))
      Filter.atTop (nhds (0 : ℝ≥0∞)) :=
  ADSD_KL_moving_core q p r hp hr hface

end

end Agafonov
