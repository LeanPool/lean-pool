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

/-! # Covering subsets of a four-dimensional box -/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace PathLaws

/-- A subset of a four-dimensional box has the covering bound in the premise of
`kc_metric_countable_bound`, with exponent four. -/
theorem four_dimensional_box_coveringNumber_le (K : Set (Fin 4 → ℝ))
    (b : ℝ) (hb : 0 < b) (hK : ∀ x ∈ K, ∀ i, |x i| ≤ b) :
    TotallyBounded (univ : Set K) ∧
    ∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (univ : Set K) →
      (Metric.coveringNumber η (univ : Set K) : ℝ≥0∞) ≤
        ENNReal.ofReal ((4 * b) ^ 4 * (η : ℝ) ^ (-(4 : ℝ))) := by
  classical
  -- The containing product of compact intervals is totally bounded.
  have hbox : IsCompact (Set.pi univ (fun _ : Fin 4 => Icc (-b) b)) := by
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have ht : TotallyBounded K := hbox.totallyBounded.subset (by
    intro x hx
    simp only [mem_pi, mem_univ, true_implies, mem_Icc]
    exact fun i => abs_le.mp (hK x hx i))
  refine ⟨?_, ?_⟩
  · apply (totallyBounded_image_iff (isometry_subtypeVal : Isometry (Subtype.val : K → (Fin 4
    → ℝ))).isUniformInducing).mp
    simpa using ht
  intro η hη hdiam
  have he : 0 < (η : ℝ) := hη
  -- The diameter of the subtype is at most the side length of the box.
  have hd : Metric.diam (univ : Set K) ≤ 2 * b := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro u _ v _
    change dist (u : Fin 4 → ℝ) (v : Fin 4 → ℝ) ≤ 2 * b
    apply (dist_pi_le_iff (by positivity)).2
    intro i
    rw [Real.dist_eq]
    have hu := abs_le.mp (hK u u.property i)
    have hv := abs_le.mp (hK v v.property i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have heb : (η : ℝ) ≤ 2 * b := hdiam.trans hd
  by_cases hne : Nonempty K
  · let := hne
    -- Label each coordinate by the floor of its displacement from the left edge.
    let N : ℕ := ⌊2 * b / (η : ℝ)⌋₊
    let bin : K → Fin 4 → Fin (N + 1) := fun u i =>
      ⟨⌊(u.val i + b) / (η : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by
        apply (div_le_div_iff_of_pos_right he).mpr
        have hu := (abs_le.mp (hK u u.property i)).2
        linarith))⟩
    have hbin (u : K) (i : Fin 4) : 0 ≤ (u.val i + b) / (η : ℝ) := by
      apply div_nonneg _ he.le
      have hu := (abs_le.mp (hK u u.property i)).1
      linarith
    have hrep (j : Fin 4 → Fin (N + 1)) : ∃ v : K, (∃ u, bin u = j) → bin v = j := by
      by_cases hj : ∃ u, bin u = j
      · obtain ⟨v, hv⟩ := hj
        exact ⟨v, fun _ => hv⟩
      · exact ⟨Classical.arbitrary K, fun h => (hj h).elim⟩
    choose rep hrep using hrep
    let C : Finset K := Finset.univ.image rep
    -- Equal labels bound every coordinate difference by η.
    have hcover : Metric.IsCover η (univ : Set K) (C : Set K) := by
      intro u _
      refine ⟨rep (bin u), Finset.mem_image.mpr ⟨bin u, Finset.mem_univ _, rfl⟩, ?_⟩
      have hdist : dist u (rep (bin u)) ≤ (η : ℝ) := by
        change dist (u : Fin 4 → ℝ) ((rep (bin u) : K) : Fin 4 → ℝ) ≤ (η : ℝ)
        apply (dist_pi_le_iff he.le).2
        intro i
        rw [Real.dist_eq]
        have hi := congrFun (hrep (bin u) ⟨u, rfl⟩) i
        have hi' := congrArg Fin.val hi
        change ⌊((rep (bin u)).val i + b) / (η : ℝ)⌋₊ =
          ⌊(u.val i + b) / (η : ℝ)⌋₊ at hi'
        have hu₁ := Nat.floor_le (hbin u i)
        have hu₂ := Nat.lt_floor_add_one ((u.val i + b) / (η : ℝ))
        have hv₁ := Nat.floor_le (hbin (rep (bin u)) i)
        have hv₂ := Nat.lt_floor_add_one (((rep (bin u)).val i + b) / (η : ℝ))
        rw [hi'] at hv₁ hv₂
        have hu₁' := (le_div_iff₀ he).mp hu₁
        have hu₂' := (div_lt_iff₀ he).mp hu₂
        have hv₁' := (le_div_iff₀ he).mp hv₁
        have hv₂' := (div_lt_iff₀ he).mp hv₂
        exact abs_le.mpr ⟨by nlinarith only [hu₁', hu₂', hv₁', hv₂'],
          by nlinarith only [hu₁', hu₂', hv₁', hv₂']⟩
      change edist u (rep (bin u)) ≤ (η : ℝ≥0∞)
      simpa only [ENNReal.ofReal_coe_nnreal] using (edist_le_ofReal he.le).mpr hdist
    have hcard : C.card ≤ (N + 1) ^ 4 := by
      exact Finset.card_image_le.trans (by simp)
    have hcount : Metric.coveringNumber η (univ : Set K) ≤ ((N + 1) ^ 4 : ℕ) := by
      have hc := hcover.coveringNumber_le_encard (subset_univ _)
      rw [Set.encard_coe_eq_coe_finsetCard] at hc
      exact hc.trans (by exact_mod_cast hcard)
    -- Absorb the extra bin in each coordinate using η ≤ 2b.
    have hsize : ((N + 1 : ℕ) : ℝ) ≤ 4 * b / (η : ℝ) := by
      have hn : (N : ℝ) ≤ 2 * b / (η : ℝ) := Nat.floor_le (by positivity)
      have ht' : 1 ≤ 2 * b / (η : ℝ) := (le_div_iff₀ he).mpr (by simpa using heb)
      push_cast
      rw [div_eq_mul_inv] at hn ht' ⊢
      linarith
    have hpow : (((N + 1) ^ 4 : ℕ) : ℝ) ≤ (4 * b) ^ 4 * (η : ℝ) ^ (-(4 : ℝ)) := by
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ)) hsize 4
      push_cast at hp
      rw [Real.rpow_neg he.le, Real.rpow_ofNat]
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, div_pow, div_eq_mul_inv, mul_pow,
        inv_pow] using hp
    calc
      (Metric.coveringNumber η (univ : Set K) : ℝ≥0∞) ≤ (((N + 1) ^ 4 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hcount
      _ = ENNReal.ofReal (((N + 1) ^ 4 : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hpow
  · have hu : (univ : Set K) = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun u _ => hne ⟨u⟩)
    simp [hu]

end PathLaws
