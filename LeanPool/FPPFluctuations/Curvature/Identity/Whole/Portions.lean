/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.CutBounds
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Enclosing
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Local
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Local estimates for all visits, including the boundary visits of a layer. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An enclosing canonical portion controls the displacement and the absolute reduced cost
between any two of its indices. -/
theorem whole_enclosed_of_cut_upper
    {μ : PtNorm 1} {t h c u ε T z S B E : ℝ} {ω : Config 1}
    {L : ℕ} {a b x y : ℤ} (hL : 2 ≤ L) (hab : a < b)
    (hc : 0 < c) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (htest : IntervalTests μ t h L a b c u ε T z ω)
    (π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y))
    (hπ : IsLayeredWalk L a b π)
    (hslack : ∀ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b w)),
      IsLayeredWalk L a b p → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p + S)
    {i j : ℤ} (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b)
    (herr : ∀ p ∈ π.support, ∀ q ∈ π.support,
      testError μ t h T z ((b - a) * L) ((j - i) * L) p q ≤ E * scaleR μ ((j - i) * L) t)
    (hcut : cutReduced μ t L ω i j (walkCutHeight L i π) (walkCutHeight L j π) + (S : EReal) ≤
      ((B * scaleR μ ((j - i) * L) t : ℝ) : EReal)) :
    ∀ m n : ℕ, m ≤ n → n ≤ π.length →
      (a = i ∨ i * (L : ℤ) < (π.getVert m).1) →
      (a = i ∨ i * (L : ℤ) < (π.getVert n).1) →
      (j = b ∨ (π.getVert m).1 < j * (L : ℤ)) →
      (j = b ∨ (π.getVert n).1 < j * (L : ℤ)) →
      |lineOffset t 0 (π.getVert n - π.getVert m)| ≤ ((B + 3 * E) / c) * scaleW μ ((j - i) * L) t ∧
      |segmentReduced μ t ω π m n| ≤ (B + 2 * E) * scaleR μ ((j - i) * L) t := by
  obtain ⟨p, q, r, hπeq, hp, hq, hr⟩ := compact_two_cut_split (by omega : 1 ≤ L) hai hij.le hjb π hπ
  have hfull := compact_cutReduced_eq_real hL hab μ t ω x y
  have hpart := compact_cutReduced_eq_real hL hij μ t ω (walkCutHeight L i π) (walkCutHeight L j π)
  rw [hpart, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcut
  have hqcost := (compact_cut_portion_upper hai hij.le hjb p q r hp hr hfull hpart
    (by simpa only [← hπeq] using whole_le_cutReduced_add hslack hfull)).trans hcut
  have hs : q.support ⊆ π.support := by
    rw [congrArg Walk.support hπeq]
    exact fun _ hv =>
      Walk.support_subset_support_append_left _ _ (Walk.support_subset_support_append_right _ _ hv)
  have he := whole_enclosed_estimates (by omega : 1 ≤ L) hai hij hjb hc hB hE htest q hq
    (fun p hp q hq => herr p (hs hp) q (hs hq)) hqcost
  intro m n hmn hn hmleft hnleft hmright hnright
  rw [hπeq] at hn hmleft hnleft hmright hnright ⊢
  obtain ⟨hmL, hmR⟩ := whole_index_in_middle (by omega : 1 ≤ L) p q r hp hr m
    (hmn.trans hn) hmleft hmright
  obtain ⟨hnL, hnR⟩ := whole_index_in_middle (by omega : 1 ≤ L) p q r hp hr n hn hnleft hnright
  rw [whole_getVert_middle p q r hmL hmR, whole_getVert_middle p q r hnL hnR,
    whole_segmentReduced_middle μ t ω p q r hmL hmn hnR]
  exact he _ _ (Nat.sub_le_sub_right hmn _)

/-- The width and cost scales increase by at most a factor three under two layers of padding. -/
theorem whole_pad_scale (μ : PtNorm 1) (t : ℝ) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 3 * s) :
    scaleW μ r t ≤ 3 * scaleW μ s t ∧ scaleR μ r t ≤ 3 * scaleR μ s t := by
  have hd : r / s ≤ 3 := (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hr)
  have hQ := (FPPLattice.Provider.scaleR_spec μ hs t).1
  constructor
  · have hh := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ (hs.trans_le hsr) t).1.le
      (scaleR_le_sqrt_mul μ hs hsr t) 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hs.trans_le hsr).le hs.le)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  · exact (scaleR_le_sqrt_mul μ hs hsr t).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hd).trans
        (Real.sqrt_le_iff.mpr (by norm_num))) hQ.le)

/-- Use one layer of padding on either available side of two cuts. The estimates
then apply to every pair of ordered visits between those faces. -/
theorem whole_between_faces
    {μ : PtNorm 1} {t h c u ε T z S B E s₀ : ℝ} {ω : Config 1}
    {L : ℕ} {a b x y : ℤ} (hL : 2 ≤ L) (hab : a < b)
    (hc : 0 < c) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (htest : IntervalTests μ t h L a b c u ε T z ω)
    (π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y))
    (hπ : IsLayeredWalk L a b π)
    (hslack : ∀ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b w)),
      IsLayeredWalk L a b p → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p + S)
    (herr : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ (b - a) * L → ∀ p ∈ π.support, ∀ q ∈ π.support,
      testError μ t h T z ((b - a) * L) l p q ≤ E * scaleR μ l t)
    (hcut : ∀ i j : ℤ, a ≤ i → i < j → j ≤ b → s₀ ≤ (j - i) * L →
      cutReduced μ t L ω i j (walkCutHeight L i π) (walkCutHeight L j π) + (S : EReal) ≤
        ((B * scaleR μ ((j - i) * L) t : ℝ) : EReal))
    {i j : ℤ} (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b) (hs : s₀ ≤ (j - i) * L)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ π.length)
    (hm₁ : i * (L : ℤ) ≤ (π.getVert m).1) (hm₂ : (π.getVert m).1 ≤ j * (L : ℤ))
    (hn₁ : i * (L : ℤ) ≤ (π.getVert n).1) (hn₂ : (π.getVert n).1 ≤ j * (L : ℤ)) :
    |lineOffset t 0 (π.getVert n - π.getVert m)| ≤ (3 * ((B + 3 * E) / c)) * scaleW μ ((j - i) * L)
    t ∧
    |segmentReduced μ t ω π m n| ≤ (3 * (B + 2 * E)) * scaleR μ ((j - i) * L) t := by
  let i' := max a (i - 1)
  let j' := min b (j + 1)
  let l := ((j : ℝ) - i) * L
  let l' := ((j' : ℝ) - i') * L
  have ha : a ≤ i' := le_max_left ..
  have hb : j' ≤ b := min_le_left ..
  have hi : i' ≤ i := max_le hai (by omega)
  have hj : j ≤ j' := le_min hjb (by omega)
  have hi' : i - 1 ≤ i' := le_max_right ..
  have hj' : j' ≤ j + 1 := min_le_right ..
  have hL₀ : (0 : ℝ) < L := by positivity
  have hLZ : 0 < (L : ℤ) := by omega
  have hl : (L : ℝ) ≤ l := by
    apply le_mul_of_one_le_left hL₀.le
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + i ≤ j by omega))
  have hll : l ≤ l' := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show j - i ≤ j' - i' by omega)) hL₀.le
  have hlr : l' ≤ ((b : ℝ) - a) * L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j' - i' ≤ b - a by omega)) hL₀.le
  have htri : l' ≤ 3 * l := by
    dsimp only [l, l']
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show j' - i' ≤ 3 * (j - i) by omega)) hL₀.le
  have hleft (k : ℕ) (hk : i * (L : ℤ) ≤ (π.getVert k).1) :
      a = i' ∨ i' * (L : ℤ) < (π.getVert k).1 := by
    by_cases h : a = i'
    · exact Or.inl h
    · have hlt : i' < i := by
        dsimp only [i'] at h ⊢
        by_contra! hle
        have h'' : i ≤ a := by omega
        exact h (max_eq_left (show i - 1 ≤ a by omega)).symm
      exact Or.inr ((mul_lt_mul_of_pos_right hlt hLZ).trans_le hk)
  have hright (k : ℕ) (hk : (π.getVert k).1 ≤ j * (L : ℤ)) :
      j' = b ∨ (π.getVert k).1 < j' * (L : ℤ) := by
    by_cases h : j' = b
    · exact Or.inl h
    · have hlt : j < j' := by
        dsimp only [j'] at h ⊢
        by_contra! hle
        have h'' : b ≤ j := by omega
        exact h (min_eq_left (by omega))
      exact Or.inr (hk.trans_lt (mul_lt_mul_of_pos_right hlt hLZ))
  have hc' := hcut i' j' ha (by omega) hb (hs.trans hll)
  have hb' := whole_enclosed_of_cut_upper hL hab hc hB hE htest π hπ hslack ha
    (by omega : i' < j') hb (herr l' (hl.trans hll) hlr) hc' m n hmn hn
    (hleft m hm₁) (hleft n hn₁) (hright m hm₂) (hright n hn₂)
  obtain ⟨hW, hQ⟩ := whole_pad_scale μ t (hL₀.trans_le hl) hll htri
  constructor
  · exact hb'.1.trans ((mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq (by ring))
  · exact hb'.2.trans ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans_eq (by ring))

end FPPCurvature
