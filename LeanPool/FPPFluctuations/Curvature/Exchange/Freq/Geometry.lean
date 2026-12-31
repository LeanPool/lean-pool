/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Order.Interval.Finset.Nat

/-! Layer bands and the effective arrangements of one shell. -/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The half-open layer band in the first sample, and its translate in the second. -/
def cxFreqBand (L d : ℕ) (o ō : Site) (I : ℤ × ℤ) : Set (Bool × RCoord) :=
  pairRegion {c : RCoord | (o.1 : ℤ) + I.1 ≤ layerOf L c.2 ∧
    layerOf L c.2 < (o.1 : ℤ) + I.2} (siteShift L d o ō)

private theorem cxFreq_edgeColumn_shift (a : Vertex 1) (e : Edge 1) :
    edgeColumn (edgeShift a e) = edgeColumn e + a.1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change min (x.1 + a.1) (y.1 + a.1) = min x.1 y.1 + a.1
    omega

private theorem cxFreq_midpoint_shift (a : Vertex 1) (e : Edge 1) :
    (edgeMidpoint (edgeShift a e)).1 = (edgeMidpoint e).1 + (a.1 : ℝ) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change ((↑(x.1 + a.1 + (y.1 + a.1) : ℤ) : ℝ) / 2) = (↑(x.1 + y.1 : ℤ) : ℝ) / 2 + a.1
    push_cast
    ring

private theorem cxFreq_midpoint_bounds {L : ℕ} (hL : 1 ≤ L) (i : ℤ)
    (e : Edge 1) (he : InLayer L i e) :
    (i : ℝ) * L ≤ (edgeMidpoint e).1 ∧ (edgeMidpoint e).1 ≤ (i + 1 : ℝ) * L := by
  have hs := (inLayer_iff_mem_stripEdgeSet hL i e).mp he
  obtain ⟨e, hEdge⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    have hu := hs.1 u (Sym2.mem_mk_left _ _)
    have hv := hs.1 v (Sym2.mem_mk_right _ _)
    change _ ≤ (↑(u.1 + v.1 : ℤ) : ℝ) / 2 ∧ (↑(u.1 + v.1 : ℤ) : ℝ) / 2 ≤ _
    have hl := add_le_add hu.1 hv.1
    have hh := add_le_add hu.2 hv.2
    have hl' : (((i * L : ℤ) + i * L : ℤ) : ℝ) ≤ ((u.1 + v.1 : ℤ) : ℝ) := by exact_mod_cast hl
    have hh' : ((u.1 + v.1 : ℤ) : ℝ) ≤ ((((i + 1) * L : ℤ) + (i + 1) * L : ℤ) : ℝ) := by
      exact_mod_cast hh
    push_cast at hl' hh' ⊢
    exact ⟨by linarith only [hl'], by linarith only [hh']⟩

/-- A shell has dyadic length. The two central shells have length one and every other shell
starts at least one shell length from the cut. -/
theorem cxFreq_shell_exponent {K : ℕ} {I : ℤ × ℤ} (hI : I ∈ shellIntervals K) :
    ∃ a : ℕ, I.2 - I.1 = (2 : ℤ) ^ a ∧
      (a = 0 ∨ (2 : ℤ) ^ a ≤ I.1 ∨ I.2 ≤ -(2 : ℤ) ^ a) := by
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩
  · exact ⟨0, by norm_num, Or.inl rfl⟩
  · exact ⟨0, by norm_num, Or.inl rfl⟩
  · exact ⟨a, by simp only [pow_succ]; omega, Or.inr (Or.inl le_rfl)⟩
  · exact ⟨a, by simp only [pow_succ]; omega, Or.inr (Or.inr le_rfl)⟩

private theorem cxFreq_layer_shift {L d : ℕ} (hL : 0 < L) (o ō : Site) (c : RCoord) :
    layerOf L (coordShift (siteShift L d o ō) c).2 = layerOf L c.2 + ((ō.1 : ℤ) - o.1) := by
  change layerOf L (edgeShift (siteShift L d o ō) c.2) = _
  rw [layerOf, cxFreq_edgeColumn_shift]
  change (edgeColumn c.2 + ((ō.1 : ℤ) - o.1) * L) / (L : ℤ) = _
  rw [Int.add_mul_ediv_right _ _ (by exact_mod_cast hL.ne')]
  rfl

/-- Membership of a sample coordinate in the paired layer band. -/
theorem cxFreq_mem_band {L d : ℕ} (hL : 0 < L) (o ō : Site) (I : ℤ × ℤ)
    (e : Bool) (c : RCoord) :
    (e, c) ∈ cxFreqBand L d o ō I ↔
      (pairSite o ō e).1 + I.1 ≤ layerOf L c.2 ∧
        layerOf L c.2 < (pairSite o ō e).1 + I.2 := by
  cases e with
  | false => simp [cxFreqBand, pairRegion, pairSite]
  | true =>
    obtain ⟨b, rfl⟩ := (coordShift (siteShift L d o ō)).surjective c
    simp only [cxFreqBand, pairRegion, pairSite, mem_ofPred_eq, ite_true,
      Bool.true_eq_false, false_and, false_or, Equiv.symm_apply_apply, true_and,
      cxFreq_layer_shift hL o ō]
    omega

/-- Permuting aligned coordinates leaves the paired layer band invariant. -/
theorem cxFreq_regionSwapFun_mem {L d : ℕ} {o ō : Site} {I : ℤ × ℤ} (S : Set RCoord)
    {c : Bool × RCoord} (hc : c ∈ cxFreqBand L d o ō I) :
    regionSwapFun S (siteShift L d o ō) c ∈ cxFreqBand L d o ō I := by
  unfold regionSwapFun
  split
  · rename_i hf
    rcases hc with ⟨_, hR⟩ | ⟨ht, _⟩
    · exact Or.inr ⟨rfl, by simpa only [Equiv.symm_apply_apply] using hR⟩
    · exact (Bool.false_ne_true (hf.1.symm.trans ht)).elim
  · split
    · rename_i ht
      rcases hc with ⟨hf, _⟩ | ⟨_, hR⟩
      · exact (Bool.false_ne_true (hf.symm.trans ht.1)).elim
      · exact Or.inl ⟨rfl, hR⟩
    · exact hc

private theorem cxFreq_shell_far {L : ℕ} (hL : 1 ≤ L) (s : Site)
    {I : ℤ × ℤ} {a : ℕ} {i : ℤ} {f : Edge 1}
    (hfar : (2 : ℤ) ^ a ≤ I.1 ∨ I.2 ≤ -(2 : ℤ) ^ a)
    (hi : (s.1 : ℤ) + I.1 ≤ i) (hj : i < (s.1 : ℤ) + I.2) (hf : InLayer L i f) :
    (2 : ℝ) ^ a * L ≤ |(edgeMidpoint f).1 - (s.1 : ℝ) * L| := by
  have hmid := cxFreq_midpoint_bounds hL i f hf
  have hL₀ : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  rcases hfar with h | h
  · have hh : (s.1 : ℝ) + (2 : ℝ) ^ a ≤ (i : ℝ) := by
      exact_mod_cast (show (s.1 : ℤ) + 2 ^ a ≤ i by omega)
    have hm := mul_le_mul_of_nonneg_right hh hL₀
    exact (by nlinarith only [hm, hmid.1] : (2 : ℝ) ^ a * L ≤
      (edgeMidpoint f).1 - (s.1 : ℝ) * L).trans (le_abs_self _)
  · have hh : (i : ℝ) + 1 ≤ (s.1 : ℝ) - (2 : ℝ) ^ a := by
      exact_mod_cast (show i + 1 ≤ (s.1 : ℤ) - 2 ^ a by omega)
    have hm := mul_le_mul_of_nonneg_right hh hL₀
    exact (by nlinarith only [hm, hmid.2] : (2 : ℝ) ^ a * L ≤
      -((edgeMidpoint f).1 - (s.1 : ℝ) * L)).trans (neg_le_abs _)

private theorem cxFreq_swap_distance (μ : PtNorm 1) (t D : ℝ) (k l : ℕ)
    (o ō : Site) (e : Bool) (c : RCoord)
    (hc : (e, c) ∈ pairRegion (swapRegion μ t k D o l)
      (siteShift (k ^ 19) (respShift μ k t) o ō)) :
    |(edgeMidpoint c.2).1 - ((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ)| ≤ l := by
  cases e with
  | false =>
    rcases hc with ⟨_, h⟩ | ⟨he, _⟩
    · simpa only [pairSite, Bool.false_eq_true, ite_false, siteVertex, cutSite, vtx,
        Int.cast_mul, Int.cast_natCast, one_mul] using h.1
    · contradiction
  | true =>
    obtain ⟨b, rfl⟩ := (coordShift (siteShift (k ^ 19) (respShift μ k t) o ō)).surjective c
    rcases hc with ⟨he, _⟩ | ⟨_, h⟩
    · contradiction
    rw [Equiv.symm_apply_apply] at h
    have h₁ := h.1
    simp only [siteVertex, cutSite, vtx,
      Int.cast_mul, Int.cast_natCast, one_mul] at h₁
    change |(edgeMidpoint (edgeShift (siteShift _ _ o ō) b.2)).1 -
      (ō.1 : ℝ) * (k ^ 19 : ℕ)| ≤ _
    rw [cxFreq_midpoint_shift]
    change |(edgeMidpoint b.2).1 +
      (↑(((ō.1 : ℤ) - o.1) * (k ^ 19 : ℕ) : ℤ) : ℝ) - (ō.1 : ℝ) * (k ^ 19 : ℕ)| ≤ _
    push_cast
    rw [Nat.cast_pow] at h₁
    convert h₁ using 2
    ring

/-- Swaps below the shell length do not reach any edge used by a noncentral shell. -/
theorem cxFreq_notMem_swap_of_lt (μ : PtNorm 1) (t D : ℝ) (k : ℕ) (hk : 0 < k)
    (o ō : Site) {I : ℤ × ℤ} {a l : ℕ} {e : Bool} {i : ℤ} {f : Edge 1}
    (hfar : (2 : ℤ) ^ a ≤ I.1 ∨ I.2 ≤ -(2 : ℤ) ^ a)
    (hi : (pairSite o ō e).1 + I.1 ≤ i) (hj : i < (pairSite o ō e).1 + I.2)
    (hf : InLayer (k ^ 19) i f) (hl : l < 2 ^ a * k ^ 19) :
    (e, (WeightKind.primary, f)) ∉ pairRegion (swapRegion μ t k D o l)
      (siteShift (k ^ 19) (respShift μ k t) o ō) := by
  intro hc
  have h₁ := cxFreq_shell_far (one_le_pow₀ (by omega : 1 ≤ k)) (pairSite o ō e) hfar hi hj hf
  have h₂ := cxFreq_swap_distance μ t D k l o ō e (WeightKind.primary, f) hc
  exact (not_le_of_gt (by exact_mod_cast hl :
    (l : ℝ) < (2 : ℝ) ^ a * (k ^ 19 : ℕ))) (h₁.trans h₂)

end FPPCurvature
