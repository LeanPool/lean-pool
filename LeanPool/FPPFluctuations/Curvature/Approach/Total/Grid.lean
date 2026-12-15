/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! The grid used to shift an encounter to an approach box (o:move, pl:4053–4059). -/

public section

open scoped NNReal ENNReal
namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The cut of the shifted box, in units of layers. -/
@[expose] noncomputable def encounterGridCut (ρ : ℕ) (i : ℤ) : ℤ :=
  (⌈(i : ℝ) / ρ⌉ + 2) * ρ

/-- The shifted box uses the nearest multiple of the coarse transverse spacing. -/
@[expose] noncomputable def encounterGridPoint (t : ℝ) (L ρ D : ℕ) (i h : ℤ) : ℤ × ℤ :=
  let c := encounterGridCut ρ i
  (c, round (((h : ℝ) + t * (((c - i) * L : ℤ) : ℝ)) / D) * D)

theorem encounterGridCut_bounds {ρ : ℕ} (hρ : 0 < ρ) (i : ℤ) :
    i + 2 * (ρ : ℤ) ≤ encounterGridCut ρ i ∧ encounterGridCut ρ i < i + 3 * (ρ : ℤ) := by
  have hp : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hl := (div_le_iff₀ hp).mp (Int.le_ceil ((i : ℝ) / ρ))
  have hr := (lt_div_iff₀ hp).mp
    (show (⌈(i : ℝ) / ρ⌉ : ℝ) - 1 < (i : ℝ) / ρ by
      linarith only [Int.ceil_lt_add_one ((i : ℝ) / ρ)])
  unfold encounterGridCut
  constructor
  · exact_mod_cast (show (i : ℝ) + 2 * ρ ≤ ((⌈(i : ℝ) / ρ⌉ : ℤ) + 2 : ℝ) * ρ by
      linarith only [hl])
  · exact_mod_cast (show ((⌈(i : ℝ) / ρ⌉ : ℤ) + 2 : ℝ) * ρ < (i : ℝ) + 3 * ρ by
      linarith only [hr])

theorem encounterGridPoint_rounding (t : ℝ) (L ρ : ℕ) {D : ℕ} (hD : 0 < D) (i h : ℤ) :
    |lineOffset t 0 (cutSite L (encounterGridPoint t L ρ D i h).1
      (encounterGridPoint t L ρ D i h).2 - cutSite L i h)| ≤ (D : ℝ) / 2 := by
  have hD₀ : (0 : ℝ) < D := by exact_mod_cast hD
  let c := encounterGridCut ρ i
  let X := (h : ℝ) + t * (((c - i) * L : ℤ) : ℝ)
  have he := mul_le_mul_of_nonneg_right (abs_sub_round (X / D)) hD₀.le
  have hm : |(X / D - round (X / D)) * D| = |X / D - round (X / D)| * D := by
    rw [abs_mul, abs_of_nonneg hD₀.le]
  rw [← hm, sub_mul, div_mul_cancel₀ _ hD₀.ne'] at he
  simp only [encounterGridPoint, lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_zero, c, X] at he ⊢
  rw [← abs_neg] at he
  convert he using 1 <;> ring_nf

/-- Consecutive dyadic shifts use disjoint intervals of layers. -/
theorem encounterGridCut_add_le_of_double_le {ρ σ : ℕ} (hρ : 0 < ρ) (hdouble : 2 * ρ ≤ σ)
    (i : ℤ) : encounterGridCut ρ i + ρ ≤ encounterGridCut σ i := by
  have hσ : 0 < σ := by omega
  have h₁ := (encounterGridCut_bounds hρ i).2
  have h₂ := (encounterGridCut_bounds hσ i).1
  omega

theorem encounterGridBox_disjoint_of_double_le (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    {ρ σ : ℕ} (hρ : 0 < ρ) (hdouble : 2 * ρ ≤ σ) (i y y' : ℤ) :
    Disjoint (approachBoxEdges μ t L ρ (encounterGridCut ρ i) y)
      (approachBoxEdges μ t L σ (encounterGridCut σ i) y') := by
  rw [Set.disjoint_left]
  intro e he he'
  have hl := (show _ ∧ _ ∧ _ ∧ _ from he).2.2.1
  have hr := (show _ ∧ _ ∧ _ ∧ _ from he').2.1
  exact (not_lt_of_ge ((encounterGridCut_add_le_of_double_le hρ hdouble i).trans hr)) hl

/-- At fixed radius a packing rectangle meets at most five points of the shifted grid.
The constant only uses that the coarse transverse spacing is at least half the width. -/
theorem encounterGrid_packing (t : ℝ) {L ρ D : ℕ} (hL : 0 < L) (hρ : 0 < ρ) (hD : 0 < D)
    {W : ℝ} (hW : W ≤ 2 * D) (Z : Finset (ℤ × ℤ))
    (hgrid : ∀ z ∈ Z, (ρ : ℤ) ∣ z.1 ∧ (D : ℤ) ∣ z.2)
    (a c : ℝ) :
    (Z.filter fun z => a ≤ ((z.1 * L : ℤ) : ℝ) ∧ ((z.1 * L : ℤ) : ℝ) < a + ρ * L ∧
      c ≤ lineOffset t 0 (cutSite L z.1 z.2) ∧
      lineOffset t 0 (cutSite L z.1 z.2) < c + W).card ≤ 5 := by
  classical
  let R := Z.filter fun z => a ≤ ((z.1 * L : ℤ) : ℝ) ∧ ((z.1 * L : ℤ) : ℝ) < a + ρ * L ∧
      c ≤ lineOffset t 0 (cutSite L z.1 z.2) ∧
      lineOffset t 0 (cutSite L z.1 z.2) < c + W
  change R.card ≤ 5
  by_cases h : R.Nonempty
  · obtain ⟨z₀, hz₀⟩ := h
    have H (z : ℤ × ℤ) (hz : z ∈ R) :
        z.1 = z₀.1 ∧ |z.2 - z₀.2| ≤ 2 * (D : ℤ) := by
      have ⟨hzZ, ht₀, ht₁, hv₀, hv₁⟩ := Finset.mem_filter.mp hz
      have ⟨hz₀Z, ht₀', ht₁', hv₀', hv₁'⟩ := Finset.mem_filter.mp hz₀
      obtain ⟨u, hu⟩ := (hgrid z hzZ).1
      obtain ⟨u', hu'⟩ := (hgrid z₀ hz₀Z).1
      have hR : 0 < (ρ : ℝ) * L := mul_pos (by exact_mod_cast hρ) (by exact_mod_cast hL)
      have hh : |(u : ℝ) - u'| < 1 := by
        have h₁ : ((u : ℝ) - u') * ((ρ : ℝ) * L) < 1 * ((ρ : ℝ) * L) := by
          push_cast [hu, hu'] at ht₀ ht₁ ht₀' ht₁'
          linarith only [ht₁, ht₀']
        have h₂ : (-1 : ℝ) * ((ρ : ℝ) * L) < ((u : ℝ) - u') * ((ρ : ℝ) * L) := by
          push_cast [hu, hu'] at ht₀ ht₁ ht₀' ht₁'
          linarith only [ht₁', ht₀]
        exact abs_lt.mpr ⟨lt_of_mul_lt_mul_right h₂ hR.le, lt_of_mul_lt_mul_right h₁ hR.le⟩
      have hh' : |u - u'| < (1 : ℤ) := by exact_mod_cast hh
      have hcol : z.1 = z₀.1 := by
        have hh'' := abs_lt.mp hh'
        rw [hu, hu', show u = u' by omega]
      refine ⟨hcol, ?_⟩
      have hv : |(z.2 : ℝ) - z₀.2| ≤ 2 * D := by
        simp only [lineOffset, cutSite, vtx, sub_zero, hcol] at hv₀ hv₁ hv₀' hv₁'
        exact abs_le.mpr ⟨by linarith only [hv₀, hv₁', hW], by linarith only [hv₀', hv₁, hW]⟩
      exact_mod_cast hv
    let T := Finset.Icc (-2 : ℤ) 2
    have hT : T.card = 5 := by decide
    rw [← hT]
    have hdvd (z) (hz : z ∈ R) : (D : ℤ) ∣ z.2 - z₀.2 :=
      dvd_sub (hgrid _ (Finset.mem_filter.mp hz).1).2 (hgrid _ (Finset.mem_filter.mp hz₀).1).2
    have hDp : (0 : ℤ) < D := by omega
    let f := fun z : ℤ × ℤ => (z.2 - z₀.2) / (D : ℤ)
    have hmul (z) (hz : z ∈ R) : f z * (D : ℤ) = z.2 - z₀.2 :=
      Int.ediv_mul_cancel (hdvd z hz)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro z hz
      change z ∈ R at hz
      change f z ∈ T
      rw [Finset.mem_Icc]
      have h₂ := abs_le.mp (H z hz).2
      constructor
      · exact le_of_mul_le_mul_right (by rw [hmul z hz]; linarith only [h₂.1]) hDp
      · exact le_of_mul_le_mul_right (by rw [hmul z hz]; exact h₂.2) hDp
    · intro z hz z' hz' he
      change z ∈ R at hz
      change z' ∈ R at hz'
      refine Prod.ext ((H z hz).1.trans (H z' hz').1.symm) ?_
      have he' := congrArg (· * (D : ℤ)) he
      rw [hmul z hz, hmul z' hz'] at he'
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

end FPPCurvature
