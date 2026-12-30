/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Covering a bounded real window

Finite bins supply the covering estimate used in the metric
Krätschmer–Urusov argument for `thm:KC`.
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace PathLaws

/-- The bounded real window has the covering bound needed for `thm:KC`
(Krätschmer–Urusov, `rem:16122019a1`). -/
theorem real_window_coveringNumber_le (I : Set ℝ) (hI : IsClosed I)
    (R : ℝ) (hR : 0 < R) :
    TotallyBounded (univ : Set {u : I // abs (u : ℝ) ≤ R}) ∧
    ∀ η : ℝ≥0, 0 < η →
      (η : ℝ) ≤ Metric.diam (univ : Set {u : I // abs (u : ℝ) ≤ R}) →
      (Metric.coveringNumber η (univ : Set {u : I // abs (u : ℝ) ≤ R}) : ℝ≥0∞) ≤
        ENNReal.ofReal (4 * R * (η : ℝ) ^ (-1 : ℝ)) := by
  classical
  let W := {u : I // abs (u : ℝ) ≤ R}
  let f : W → ℝ := fun u => u.val.val
  have hf : Isometry f := by
    intro u v
    rfl
  have himage : f '' univ = I ∩ Icc (-R) R := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.val.property, abs_le.mp u.property⟩
    · rintro ⟨hx, hb⟩
      exact ⟨⟨⟨x, hx⟩, abs_le.mpr hb⟩, rfl⟩
  -- Closed bounded windows are compact, hence totally bounded.
  have hcompact : IsCompact (f '' univ) := by
    rw [himage]
    exact isCompact_Icc.inter_left hI
  refine ⟨?_, ?_⟩
  · exact (totallyBounded_image_iff hf.isUniformInducing).mp hcompact.totallyBounded
  intro η hη hdiam
  have he : 0 < (η : ℝ) := hη
  -- The diameter is at most the length of the containing interval.
  have hd : Metric.diam (univ : Set W) ≤ 2 * R := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro u _ v _
    change abs (f u - f v) ≤ 2 * R
    have hu := abs_le.mp u.property
    have hv := abs_le.mp v.property
    exact abs_le.mpr ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have heR : (η : ℝ) ≤ 2 * R := hdiam.trans hd
  by_cases hW : Nonempty W
  · let := hW
    -- Index bins by the floor of the displacement from the left endpoint.
    let N : ℕ := ⌊2 * R / (η : ℝ)⌋₊
    let bin : W → Fin (N + 1) := fun u =>
      ⟨⌊(f u + R) / (η : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by
        apply (div_le_div_iff_of_pos_right he).mpr
        have hu := (abs_le.mp u.property).2
        dsimp [f]
        linarith))⟩
    have hbin (u : W) : 0 ≤ (f u + R) / (η : ℝ) := by
      apply div_nonneg _ he.le
      have hu := (abs_le.mp u.property).1
      dsimp [f]
      linarith
    have hrep (i : Fin (N + 1)) : ∃ v : W, (∃ u, bin u = i) → bin v = i := by
      by_cases hi : ∃ u, bin u = i
      · obtain ⟨v, hv⟩ := hi
        exact ⟨v, fun _ => hv⟩
      · exact ⟨Classical.arbitrary W, fun h => (hi h).elim⟩
    choose rep hrep using hrep
    let C : Finset W := Finset.univ.image rep
    -- Choose one point in each occupied bin; equal bins give distance at most η.
    have hcover : Metric.IsCover η (univ : Set W) (C : Set W) := by
      intro u _
      refine ⟨rep (bin u), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨bin u, Finset.mem_univ _, rfl⟩
      have hb := congrArg Fin.val (hrep (bin u) ⟨u, rfl⟩)
      have hu₁ := Nat.floor_le (hbin u)
      have hu₂ := Nat.lt_floor_add_one ((f u + R) / (η : ℝ))
      have hv₁ := Nat.floor_le (hbin (rep (bin u)))
      have hv₂ := Nat.lt_floor_add_one ((f (rep (bin u)) + R) / (η : ℝ))
      change ⌊(f (rep (bin u)) + R) / (η : ℝ)⌋₊ =
        ⌊(f u + R) / (η : ℝ)⌋₊ at hb
      rw [hb] at hv₁ hv₂
      have hdist : dist u (rep (bin u)) ≤ (η : ℝ) := by
        change abs (f u - f (rep (bin u))) ≤ (η : ℝ)
        apply abs_le.mpr
        have hu₁' := (le_div_iff₀ he).mp hu₁
        have hu₂' := (div_lt_iff₀ he).mp hu₂
        have hv₁' := (le_div_iff₀ he).mp hv₁
        have hv₂' := (div_lt_iff₀ he).mp hv₂
        constructor <;> nlinarith only [hu₁', hu₂', hv₁', hv₂']
      change edist u (rep (bin u)) ≤ (η : ℝ≥0∞)
      simpa only [ENNReal.ofReal_coe_nnreal] using (edist_le_ofReal he.le).mpr hdist
    have hcard : C.card ≤ N + 1 := by
      exact (Finset.card_image_le).trans (by simp)
    have hcount : Metric.coveringNumber η (univ : Set W) ≤ (N + 1 : ℕ) := by
      have hc := hcover.coveringNumber_le_encard (subset_univ _)
      rw [Set.encard_coe_eq_coe_finsetCard] at hc
      exact hc.trans (by exact_mod_cast hcard)
    -- The last bin costs one extra point, absorbed using η ≤ 2R.
    have hsize : ((N + 1 : ℕ) : ℝ) ≤ 4 * R * (η : ℝ) ^ (-1 : ℝ) := by
      have hn : (N : ℝ) ≤ 2 * R / (η : ℝ) := Nat.floor_le (by positivity)
      rw [Real.rpow_neg_one]
      have ht : 1 ≤ 2 * R / (η : ℝ) := (le_div_iff₀ he).mpr (by simpa using heR)
      push_cast
      calc
        (N : ℝ) + 1 ≤ 2 * R / (η : ℝ) + 1 := by linarith only [hn]
        _ ≤ 4 * R * (η : ℝ)⁻¹ := by rw [div_eq_mul_inv] at ht ⊢; linarith
    calc
      (Metric.coveringNumber η (univ : Set W) : ℝ≥0∞) ≤ ((N + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hcount
      _ = ENNReal.ofReal ((N + 1 : ℕ) : ℝ) := (ENNReal.ofReal_natCast (N + 1)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsize
  · have hu : (univ : Set W) = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr (fun u _ => hW ⟨u⟩)
    simp [hu]

end PathLaws
