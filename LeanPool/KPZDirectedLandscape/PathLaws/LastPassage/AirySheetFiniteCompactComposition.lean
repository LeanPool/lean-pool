/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDisjointRowLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetAdjacentSeamSet
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCompactComposition

/-! # Airy sheet finite compact composition -/

@[expose] public section

namespace PathLaws.DL

/-- The literal two child fields obtained by applying `disjoint_row_pair_affine_fields`
to the parent rows (DOV Proposition 9.2, Equation (50)). -/
noncomputable def finiteCompactLeftField {a b : ℕ}
    (f : RowProfiles (a + (b + 1))) : C(ℝ × ℝ, ℝ) :=
  let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
  let hθ : 0 < θ := by positivity
  let L := fun i => brownianAffinePath 0 θ hθ
    (prefixRows (a := a) (b := b + 1) f i)
  scaleField θ (preliminaryAirySheet L)

/-- The literal two child fields obtained by applying `disjoint_row_pair_affine_fields`
to the parent rows (DOV Proposition 9.2, Equation (50)). -/
noncomputable def finiteCompactRightField {a b : ℕ}
    (f : RowProfiles (a + (b + 1))) : C(ℝ × ℝ, ℝ) :=
  let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
  let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
  let hρ : 0 < ρ := by positivity
  let R := fun i => brownianAffinePath θ ρ hρ
    (adjacentRowSuffix (a := a) (b := b) f i)
  scaleField ρ (preliminaryAirySheet R)

/-- At every admissible rounded seam, the actual disjoint child readout is at most
its parent, with equality precisely at the physical maximizing cuts. DOV Equation (50) uses the finite passage identity in `L:metric`. Lean
identifies the rounded clocks via `disjoint_row_pair_affine_fields` and
`preliminaryAirySheet_apply`. The common positive scale and seam-independent
centering preserve the comparison and the maximizing cuts. -/
theorem finiteCompact_child_sum_le_parent_iff {a b : ℕ}
    (f : RowProfiles (a + (b + 1))) (x w z : ℝ)
    (hleft : 2 * x * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3))
    (hright : (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      1 + 2 * z * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3)) :
    finiteCompactLeftField f (x, w) + finiteCompactRightField f (w, z) ≤
      preliminaryAirySheet f (x, z) ∧
    (finiteCompactLeftField f (x, w) + finiteCompactRightField f (w, z) =
      preliminaryAirySheet f (x, z) ↔
      (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ∈
        adjacentMaximizingSeams a b f
          ⟨(airySheetPhysicalStart ⟨a + (b + 1) + 1, by omega⟩ x,
            rescaledMelonTime ⟨a + (b + 1) + 1, by omega⟩ z), by
              unfold airySheetPhysicalStart rescaledMelonTime
              have hc : (((a + (b + 1) + 1 : ℕ) : ℝ)) = (a + b + 2 : ℝ) := by push_cast; ring
              simpa only [PNat.mk_coe, hc, neg_div] using hleft.trans hright⟩) := by
  -- Identify the parent row count and its physical endpoint clocks.
  let N : ℝ := a + b + 2
  let n : ℕ+ := ⟨a + (b + 1) + 1, by omega⟩
  have hc : (n : ℝ) = N := by dsimp [n, N]; push_cast; ring
  have hl : airySheetPhysicalStart n x = 2 * x * N ^ (-(1 : ℝ) / 3) := by
    simp only [airySheetPhysicalStart, hc, neg_div]
  have hr : rescaledMelonTime n z = 1 + 2 * z * N ^ (-(1 : ℝ) / 3) := by
    simp only [rescaledMelonTime, hc, neg_div]
  have hp : airySheetPhysicalStart n x ≤ rescaledMelonTime n z := by
    rw [hl, hr]; exact hleft.trans hright
  let xy : TimeInterval := ⟨(airySheetPhysicalStart n x, rescaledMelonTime n z), hp⟩
  let cut : Set.Icc xy.val.1 xy.val.2 := ⟨(a + 1 : ℝ) / N + 2 * w * N ^ (-(1 : ℝ) / 3),
    by change airySheetPhysicalStart n x ≤ _; rw [hl]; exact hleft,
    by change _ ≤ rescaledMelonTime n z; rw [hr]; exact hright⟩
  -- Apply the adjacent-row bound at the physical cut.
  have hupper := adjacent_row_cut_le a b f xy cut
  have hread := disjoint_row_pair_affine_fields f x w z hleft hright
  have hparent := preliminaryAirySheet_apply f x z hp
  have hscale : 0 < N ^ ((1 : ℝ) / 6) := by dsimp [N]; positivity
  -- Identify the two affine child intervals by their endpoint values.
  have hfields : finiteCompactLeftField f (x, w) + finiteCompactRightField f (w, z) =
      N ^ ((1 : ℝ) / 6) *
        (lastPassage (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam cut) +
         lastPassage (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam cut) -
         2 * Real.sqrt N - 2 * (z - x) * N ^ ((1 : ℝ) / 6)) := by
    have hli : xy.leftOfSeam cut =
        (⟨(2 * x * N ^ (-(1 : ℝ) / 3), (a + 1 : ℝ) / N + 2 * w * N ^ (-(1 : ℝ) / 3)),
          hleft⟩ : TimeInterval) := by
      apply Subtype.ext
      simp only [TimeInterval.leftOfSeam, xy, cut, hl]
    have hri : xy.rightOfSeam cut =
        (⟨((a + 1 : ℝ) / N + 2 * w * N ^ (-(1 : ℝ) / 3), 1 + 2 * z * N ^ (-(1 : ℝ) / 3)),
          hright⟩ : TimeInterval) := by
      apply Subtype.ext
      simp only [TimeInterval.rightOfSeam, xy, cut, hr]
    rw [hli, hri]
    exact hread.symm
  have hparentEq : preliminaryAirySheet f (x, z) = N ^ ((1 : ℝ) / 6) *
      (lastPassage f xy - 2 * Real.sqrt N - 2 * (z - x) * N ^ ((1 : ℝ) / 6)) := by
    change preliminaryAirySheet f (x, z) = rescaledMelonScale n *
      (lastPassage f xy - 2 * Real.sqrt (n : ℝ) - 2 * (z - x) * rescaledMelonScale n) at hparent
    simpa only [rescaledMelonScale, hc] using hparent
  -- The common positive scale transfers the inequality and equality.
  constructor
  · rw [hfields, hparentEq]
    exact mul_le_mul_of_nonneg_left (by linarith only [hupper]) hscale.le
  · constructor
    · intro heq
      rw [hfields, hparentEq] at heq
      have hs := (mul_left_cancel₀ (ne_of_gt hscale)) heq
      have hm : lastPassage (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam cut) +
          lastPassage (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam cut) =
          lastPassage f xy := by linarith only [hs]
      change cut.val ∈ adjacentMaximizingSeams a b f xy
      exact ⟨cut, rfl, hm⟩
    · intro hm
      change cut.val ∈ adjacentMaximizingSeams a b f xy at hm
      -- A physical cut value determines its interval subtype.
      obtain ⟨c, hcw, hmax⟩ := hm
      have hcc : c = cut := Subtype.ext hcw
      subst c
      rw [hfields, hparentEq, hmax]

/-- If every seam in a compact rounded window is admissible and one seam there
maximizes the physical adjacent-row passage, the actual parent preliminary field
is exactly the compact composition of the two disjoint child fields (DOV
Proposition 9.2, Equation (50)). -/
theorem finiteCompact_parent_eq_composition {a b : ℕ}
    (f : RowProfiles (a + (b + 1))) (x z R : ℝ) (hR : 0 ≤ R)
    (hadm : ∀ w ∈ Set.Icc (-R) R,
      2 * x * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ∧
      (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
        1 + 2 * z * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3))
    (hmax : ∃ w ∈ Set.Icc (-R) R,
      (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ∈
        adjacentMaximizingSeams a b f
          ⟨(airySheetPhysicalStart ⟨a + (b + 1) + 1, by omega⟩ x,
            rescaledMelonTime ⟨a + (b + 1) + 1, by omega⟩ z), by
              have hzero : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
              have hc : (((a + (b + 1) + 1 : ℕ) : ℝ)) = (a + b + 2 : ℝ) := by push_cast; ring
              unfold airySheetPhysicalStart rescaledMelonTime
              simpa only [PNat.mk_coe, hc, neg_div] using
                (hadm 0 hzero).1.trans (hadm 0 hzero).2
            ⟩) :
    preliminaryAirySheet f (x, z) =
      airySheetCompactComposition R hR (finiteCompactLeftField f)
        (finiteCompactRightField f) (x, z) := by
  -- Compare all admissible seams with the parent and retain a maximizing seam.
  obtain ⟨w, hw, hmem⟩ := hmax
  obtain ⟨hleft, hright⟩ := hadm w hw
  have hcut := finiteCompact_child_sum_le_parent_iff f x w z hleft hright
  have hle (v : ℝ) (hv : v ∈ Set.Icc (-R) R) :
      finiteCompactLeftField f (x, v) + finiteCompactRightField f (v, z) ≤
        preliminaryAirySheet f (x, z) :=
    (finiteCompact_child_sum_le_parent_iff f x v z (hadm v hv).1 (hadm v hv).2).1
  -- The attained compact maximum gives both comparisons.
  obtain ⟨v, hv, heq, hbest⟩ := airySheetCompactComposition_attains R hR
    (finiteCompactLeftField f) (finiteCompactRightField f) (x, z)
  have hmaxval : preliminaryAirySheet f (x, z) ≤
      airySheetCompactComposition R hR (finiteCompactLeftField f)
        (finiteCompactRightField f) (x, z) := by
    rw [heq]
    exact ((hcut.2.mpr hmem).symm.le).trans (hbest w hw)
  have hsup : airySheetCompactComposition R hR (finiteCompactLeftField f)
      (finiteCompactRightField f) (x, z) ≤ preliminaryAirySheet f (x, z) := by
    rw [heq]
    exact hle v hv
  exact le_antisymm hmaxval hsup


end PathLaws.DL

end
