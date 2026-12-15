/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.IntegralCurveAppend
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Finite integral-curve chains avoiding a section
Source: manuscript §2.4, lines 269–280. This is the pointwise finite-chain part of
the first-return construction; it uses closed ODE witnesses and explicit avoidance.
-/

@[expose] public section

open Set
namespace Hilbert16

/-- A positive finite chain avoiding a set on every open leg and intermediate seam
has a glued trajectory avoiding that set until its final time.
Source: §2.4, first-return gluing. Induct on the number of pieces, using
`integralCurve_append`. The seam is an explicit excluded endpoint; times before
and after it reduce to the two open-leg avoidance assertions. The sum of strictly
positive flight times is positive. No regularity of the chosen paths in other
parameters, global flow, or smoothness assumption on the vector field is needed.
-/
theorem integralCurve_finiteChain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (X : E → E) (obstacle : Set E) (n : ℕ) (hn : 0 < n)
    (z : ℕ → E) (duration : ℕ → ℝ) (path : ℕ → ℝ → E)
    (hpos : ∀ i < n, 0 < duration i)
    (hode : ∀ i < n, IsIntegralCurveOn (path i) (fun _ ↦ X) (Icc 0 (duration i)))
    (hstart : ∀ i < n, path i 0 = z i)
    (hend : ∀ i < n, path i (duration i) = z (i + 1))
    (havoid : ∀ i < n, ∀ t ∈ Ioo 0 (duration i), path i t ∉ obstacle)
    (hseam : ∀ i, 0 < i → i < n → z i ∉ obstacle) :
    0 < ∑ i ∈ Finset.range n, duration i ∧
      ∃ q : ℝ → E,
        IsIntegralCurveOn q (fun _ ↦ X) (Icc 0 (∑ i ∈ Finset.range n, duration i)) ∧
        q 0 = z 0 ∧ q (∑ i ∈ Finset.range n, duration i) = z n ∧
        ∀ t ∈ Ioo 0 (∑ i ∈ Finset.range n, duration i), q t ∉ obstacle := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      simpa only [Finset.sum_range_one, Nat.zero_add] using And.intro (hpos 0 (by omega))
        (Exists.intro (path 0) ⟨hode 0 (by omega), hstart 0 (by omega),
          hend 0 (by omega), havoid 0 (by omega)⟩)
    · have hn' : 0 < n := Nat.pos_of_ne_zero hn0
      obtain ⟨ha, f, hf, hfstart, hfend, hfavoid⟩ := ih hn'
        (fun i hi ↦ hpos i (by omega)) (fun i hi ↦ hode i (by omega))
        (fun i hi ↦ hstart i (by omega)) (fun i hi ↦ hend i (by omega))
        (fun i hi ↦ havoid i (by omega)) (fun i hi hj ↦ hseam i hi (by omega))
      let a := ∑ i ∈ Finset.range n, duration i
      have hb := hpos n (by omega)
      obtain ⟨q, hq, hql, hqr⟩ := integralCurve_append X a (duration n) ha.le hb.le
        f (path n) hf (hode n (by omega)) (hfend.trans (hstart n (by omega)).symm)
      rw [Finset.sum_range_succ]
      refine ⟨add_pos ha hb, q, hq, (hql 0 ⟨le_rfl, ha.le⟩).trans hfstart,
        (hqr (duration n) ⟨hb.le, le_rfl⟩).trans (hend n (by omega)), ?_⟩
      intro t ht
      rcases lt_trichotomy t a with h | h | h
      · rw [hql t ⟨ht.1.le, h.le⟩]
        exact hfavoid t ⟨ht.1, h⟩
      · subst t
        rw [hql a ⟨ha.le, le_rfl⟩, hfend]
        exact hseam n hn' (by omega)
      · have ht' : t - a ∈ Ioo 0 (duration n) :=
          ⟨by linarith, by linarith [ht.2]⟩
        have heq := hqr (t - a) ⟨ht'.1.le, ht'.2.le⟩
        rw [add_sub_cancel] at heq
        rw [heq]
        exact havoid n (by omega) (t - a) ht'

end Hilbert16
