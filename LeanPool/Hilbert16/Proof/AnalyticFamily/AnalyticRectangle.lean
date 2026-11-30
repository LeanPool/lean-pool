/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily.JointAnalyticity
public import LeanPool.Hilbert16.Proof.PositiveWord.OpenNeighborhood
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Topology.Compactness.Compact

/-!
# A common analytic legal rectangle for a word family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1 lines 53–78 and
§3.2 lines 311–319. Node: `C03_AnalyticLegalRectangle`.
-/

@[expose] public section

namespace Hilbert16.PositiveWordFamily

open Set

/-- A word family analytic and legal at parameter zero remains so on a common open rectangle.

Source: §1.1 lines 53–78 and §3.2 lines 311–319 of the source TeX.
Node: `C03_AnalyticLegalRectangle`.

Proof: for each of the finitely many prefixes consider the set where its joint evaluator
is analytic and positive. This set is open, since analyticity is open and implies local
continuity. Their intersection contains `{0} × K`: coefficient analyticity and legality
give joint analyticity of every prefix there. The compact tube lemma gives an open product
neighborhood. Choose a symmetric parameter interval with radius strictly below the supplied
positive bound, and intersect the spatial neighborhood with `(0,∞)`. Prefix positivity gives
legality at every parameter. The full prefix gives joint analyticity. The existing positive
word neighborhood theorem gives positive values and derivatives at each legal input.
This proof includes an empty compact set, a singleton and the empty word.
-/
theorem analytic_legal_rectangle (W : PositiveWordFamily) (K : Set ℝ)
    (hK : IsCompact K) (ha : AnalyticOn W {0}) (hl : (word W 0).LegalOn K)
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ U : Set ℝ,
      IsOpen U ∧ K ⊆ U ∧ U ⊆ Ioi 0 ∧
      AnalyticOnNhd ℝ (fun z : ℝ × ℝ ↦ (word W z.1).eval z.2) (Ioo (-r) r ×ˢ U) ∧
      ∀ t : ℝ, |t| < r → (word W t).LegalOn U ∧
        ∀ x ∈ U, 0 < (word W t).eval x ∧ 0 < deriv (word W t).eval x := by
  classical
  let P : ℕ → ℝ × ℝ → ℝ := fun j z ↦ (word (W.take j) z.1).eval z.2
  let S : Set (ℝ × ℝ) := {z | ∀ j : Fin (W.length + 1),
    AnalyticAt ℝ (P j) z ∧ 0 < P j z}
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change ∀ᶠ y in nhds z, ∀ j : Fin (W.length + 1),
      AnalyticAt ℝ (P j) y ∧ 0 < P j y
    rw [Filter.eventually_all]
    intro j
    exact (hz j).1.eventually_analyticAt.and
      (continuousAt_const.eventually_lt (hz j).1.continuousAt (hz j).2)
  have hprefix (j : ℕ) (t x : ℝ) :
      P j (t, x) = (word W t).prefixEval j x := by
    simp [P, word, PositiveWord.prefixEval, List.map_take]
  have hslice : ({0} : Set ℝ) ×ˢ K ⊆ S := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have ht0 : t = 0 := ht
    subst t
    intro j
    have htake : (word (W.take j.val) 0).LegalOn {x} := by
      intro y hy k hk
      have hyx : y = x := hy
      subst y
      have hkW : k ≤ W.length := by
        simpa only [word, List.length_map, List.length_take] using
          (le_trans hk (by simp [word]))
      have hh := hl x hx (min k j.val) (by
        simpa [word] using le_trans (min_le_left k j.val) hkW)
      simpa [word, PositiveWord.prefixEval, List.map_take, List.take_take] using hh
    refine ⟨analyticAt_eval (W.take j.val) 0 x
      (fun s hs ↦ ha s (List.mem_of_mem_take hs)) htake, ?_⟩
    rw [hprefix]
    exact hl x hx j.val (by simpa [word] using Nat.le_of_lt_succ j.isLt)
  obtain ⟨V, U, hV, hU, hzero, hKU, hVU⟩ :=
    generalized_tube_lemma isCompact_singleton hK hopen hslice
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 (hzero (by simp))
  let r := min (R / 2) ε
  have hr : 0 < r := lt_min (half_pos hR) hε
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hpoint (t x : ℝ) (ht : |t| < r) (hx : x ∈ U ∩ Ioi 0) : (t, x) ∈ S := by
    apply hVU
    exact ⟨hεV (by simpa [Metric.mem_ball, Real.dist_eq] using
      (ht.trans_le (min_le_right (R / 2) ε))), hx.1⟩
  have hlegal (t : ℝ) (ht : |t| < r) : (word W t).LegalOn (U ∩ Ioi 0) := by
    intro x hx k hk
    have hkW : k < W.length + 1 := by simpa [word] using Nat.lt_succ_of_le hk
    simpa only [hprefix] using (hpoint t x ht hx ⟨k, hkW⟩).2
  refine ⟨r, hr, hrR, U ∩ Ioi 0, hU.inter isOpen_Ioi, ?_,
    fun _ hx ↦ hx.2, ?_, ?_⟩
  · intro x hx
    exact ⟨hKU hx, by simpa [PositiveWord.prefixEval, PositiveWord.eval] using
      (hl x hx 0 (Nat.zero_le _))⟩
  · intro z hz
    simpa [P] using
      (hpoint z.1 z.2 (abs_lt.mpr hz.1) hz.2 ⟨W.length, Nat.lt_succ_self _⟩).1
  · intro t ht
    refine ⟨hlegal t ht, ?_⟩
    obtain ⟨O, _, hUO, _, _, _, hpos⟩ :=
      PositiveWord.exists_open_legal_neighborhood (word W t) (U ∩ Ioi 0) (hlegal t ht)
    intro x hx
    exact hpos x (hUO hx)

end Hilbert16.PositiveWordFamily
