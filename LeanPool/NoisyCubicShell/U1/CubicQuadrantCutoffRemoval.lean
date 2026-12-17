/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPunctureSubstitution
public import LeanPool.NoisyCubicShell.U1.CubicPunctureDecoder
public import LeanPool.NoisyCubicShell.U1.CubicCutoffTail

/-! # Cubic Quadrant Cutoff Removal -/

@[expose] public section

namespace U1.N5

open Finset U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- On every native finite window containing both cutoffs, discarding the
diagonal labels above L costs at most C/L^(k+1), uniformly in both digits. -/
theorem quadrantFiniteCutoffs_polynomial (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ L M n a b : ℕ,
          0 < L →
            L ≤ M →
              M ≤ n + 1 →
                |punctureDecision (quadrantSites n) u hu hs δ (truncatedDiagonalLabel M a)
                        (truncatedDiagonalLabel M b) -
                      punctureDecision (quadrantSites n) u hu hs δ
                        (truncatedDiagonalLabel L a) (truncatedDiagonalLabel L b)| ≤
                  C / (L : ℝ) ^ (k + 1) :=
  by
  obtain ⟨D, hD, hdec⟩ := punctureDiagonalDecoder_polynomial u hu hs δ hδ₀ hδ₁ (k + 2)
  refine ⟨4 * D, by positivity, ?_⟩
  intro L M n a b hL hLM hMn
  have hex (l : ℕ) (hl : l ∈ Ico L M) :=
    hdec n l (hL.trans_le (mem_Ico.mp hl).1) (by have hlt := (mem_Ico.mp hl).2; omega)
  let decode (l : ℕ) : (↥(quadrantSites n) → Bit) → Bit :=
    if h : l ∈ Ico L M then Classical.choose (hex l h) else fun _ => 0
  have herr (l : ℕ) (hl : l ∈ Ico L M) :
    bitRisk (punctureMass (quadrantSites n) u hu hs δ) (fun z => decode l (punctureData z))
        (fun z => cubicHaarExtend _ z.2.1 (siteM (diagonalSite l))) ≤
      D / (1 + (l : ℝ)) ^ (k + 2) :=
    by simpa only [decode, dite_eq_left hl] using Classical.choose_spec (hex l hl)
  refine
    (punctureDecision_cutoffs_of_estimators u hu hs δ hδ₀.le hδ₁ hLM a b decode _ herr).trans
      ?_
  have hfactor :
    (∑ l ∈ Ico L M, D / (1 + (l : ℝ)) ^ (k + 2)) =
      D * (∑ l ∈ Ico L M, 1 / (1 + (l : ℝ)) ^ (k + 2)) :=
    by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by rw [mul_one_div]
  rw [hfactor]
  calc
    _ ≤ 4 * (D * (1 / (L : ℝ) ^ (k + 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (cutoff_inversePower_tail hL hLM k) hD.le) (by positivity)
    _ = _ := by rw [mul_one_div, mul_div_assoc]

/-- The same uniform power bound passes from aligned finite windows to the
actual monotone fixed-cutoff suprema without a hidden infinite experiment. -/
theorem quadrantCutoffLimit_polynomial (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ L M a b : ℕ,
          0 < L →
            L ≤ M →
              |quadrantCutoffLimit M a b u hu hs δ - quadrantCutoffLimit L a b u hu hs δ| ≤
                C / (L : ℝ) ^ (k + 1) :=
  by
  obtain ⟨C, hC, hfin⟩ := quadrantFiniteCutoffs_polynomial u hu hs δ hδ₀ hδ₁ k
  refine ⟨C, hC, ?_⟩
  intro L M a b hL hLM
  let f := quadrantCutoffDecision L a b u hu hs δ
  let g := quadrantCutoffDecision M a b u hu hs δ
  let r := C / (L : ℝ) ^ (k + 1)
  have hfb : BddAbove (Set.range f) :=
    ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (quadrantCutoffDecision_mem_Icc L a b u hu hs δ hδ₀.le hδ₁ n).2⟩
  have hgb : BddAbove (Set.range g) :=
    ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (quadrantCutoffDecision_mem_Icc M a b u hu hs δ hδ₀.le hδ₁ n).2⟩
  have hpair (n : ℕ) : |g n - f (M - L + n)| ≤ r :=
    by
    have heq : L + (M - L + n) = M + n := by omega
    unfold f g quadrantCutoffDecision
    rw [heq]
    exact hfin L M (M + n) a b hL hLM (by omega)
  change |(⨆ n, g n) - (⨆ n, f n)| ≤ r
  apply abs_sub_le_iff.mpr
  simp only [sub_le_iff_le_add]
  constructor
  · apply ciSup_le
    intro n
    have h := sub_le_iff_le_add.mp (abs_sub_le_iff.mp (hpair n)).1
    exact h.trans (add_le_add_right (le_ciSup hfb (M - L + n)) _)
  · apply ciSup_le
    intro n
    have hm : f n ≤ f (M - L + n) :=
      quadrantCutoffDecision_monotone L a b u hu hs δ hδ₀.le (Nat.le_add_left n (M - L))
    have h := sub_le_iff_le_add.mp (abs_sub_le_iff.mp (hpair n)).2
    exact hm.trans (h.trans (add_le_add_right (le_ciSup hgb n) _))

end
end U1.N5
