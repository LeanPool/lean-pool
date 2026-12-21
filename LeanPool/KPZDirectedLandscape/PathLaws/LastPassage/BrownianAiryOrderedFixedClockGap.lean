/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedGap
import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryUpperRankTail

/-! # Brownian airy ordered fixed clock gap -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology
namespace PathLaws.DL

-- Transfer the compact event through the coordinatewise rescaling map.
private theorem compact_transfer (n : ℕ+) (y R δ : ℝ) (r : ℕ) :
    (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))).real
      {f | ∃ i j : Fin n, i.val < r ∧ j.val < r ∧ i ≠ j ∧
        f i y ∈ Set.Icc (-R) R ∧ f j y ∈ Set.Icc (-R) R ∧
        |f i y - f j y| ≤ δ} =
    (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
      {w | ∃ i j : Fin n, i.val < r ∧ j.val < r ∧ i ≠ j ∧
        (w i (Real.toNNReal (rescaledMelonTime n y)) -
          (2 * Real.sqrt (n : ℝ) + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) ∈ Set.Icc (-R) R ∧
        (w j (Real.toNNReal (rescaledMelonTime n y)) -
          (2 * Real.sqrt (n : ℝ) + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) ∈ Set.Icc (-R) R ∧
        |(w i (Real.toNNReal (rescaledMelonTime n y)) -
          (2 * Real.sqrt (n : ℝ) + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) -
         (w j (Real.toNNReal (rescaledMelonTime n y)) -
          (2 * Real.sqrt (n : ℝ) + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))| ≤ δ} := by
  classical
  let F := fun w : Fin n → NonnegativePath => fun i => rescaledBrownianMelonRow n (w i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (continuous_rescaledBrownianMelonRow n).measurable.comp (measurable_pi_apply i)
  have hS : MeasurableSet {f : Fin n → C(ℝ, ℝ) | ∃ i j : Fin n,
      i.val < r ∧ j.val < r ∧ i ≠ j ∧ f i y ∈ Set.Icc (-R) R ∧
      f j y ∈ Set.Icc (-R) R ∧ |f i y - f j y| ≤ δ} := by
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion; intro i
    apply MeasurableSet.iUnion; intro j
    have he (i : Fin n) : Measurable (fun f : Fin n → C(ℝ, ℝ) => f i y)
      := (ContinuousMap.measurable_eval y).comp (measurable_pi_apply i)
    have hp (p : Prop) : MeasurableSet { _f : Fin n → C(ℝ, ℝ) | p } := by
      by_cases hp : p <;> simp [hp]
    exact MeasurableSet.inter (hp _) <|
      MeasurableSet.inter (hp _) <|
      MeasurableSet.inter (hp _) <|
      MeasurableSet.inter (measurableSet_Icc.preimage (he i)) <|
      MeasurableSet.inter (measurableSet_Icc.preimage (he j)) <|
      measurableSet_le ((he i).sub (he j)).abs measurable_const
  change ((brownianMelonLaw n : Measure (Fin n → NonnegativePath)).map F).real _ = _
  rw [measureReal_def, Measure.map_apply hF hS, measureReal_def]
  apply congrArg ENNReal.toReal
  apply congrArg (brownianMelonLaw n : Measure (Fin n → NonnegativePath))
  ext w
  have hrow (i : Fin n) : rescaledBrownianMelonRow n (w i) y =
      (w i (Real.toNNReal (rescaledMelonTime n y)) -
        (2 * Real.sqrt (n : ℝ) + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))) /
        Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) := by
    change (n : ℝ) ^ (1 / 6 : ℝ) * (w i _ - _ - _) = _
    dsimp only [rescaledMelonScale]
    rw [← brownian_edge_reciprocal_sqrt_scale n n.pos]
    ring
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, hrow]

/-- Direct finite-size derivation supporting H3 of Corwin–Hammond Proposition 3.12,
using `rescaledBrownianMelonLaw_rank_upper_tail`,
`rescaledBrownianMelonLaw_rank_lower_tail`, and
`brownianMelonLaw_eventually_compact_coordinate_gap` in DOV `T:airy-line`
scaling. The published argument instead uses limiting simplicity and weak
convergence. -/
theorem rescaledBrownianMelonLaw_eventually_top_rows_gap (y : ℝ) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
      0 < rescaledMelonTime n y ∧ r ≤ m + 1 ∧
      (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))).real
        {f | ∃ i j : Fin n, i.val < r ∧ j.val < r ∧ i ≠ j ∧
          |f i y - f j y| ≤ δ} < ε := by
  classical
  -- Divide the error budget among both tails of each selected rank.
  let η := ε / (4 * (r + 1 : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  have hU (k : ℕ) := rescaledBrownianMelonLaw_rank_upper_tail y k η hη
  have hL (k : ℕ) := rescaledBrownianMelonLaw_rank_lower_tail y k η hη
  choose U hU using hU
  choose L hL0 hL using hL
  -- Include zero so the largest cutoff exists also for an empty rank set.
  let S : Finset ℝ := insert 0 ((Finset.range r).image (fun k => max (U k : ℝ) (L k)))
  have hS : S.Nonempty := by simp [S]
  let R := S.max' hS
  have hR : 0 ≤ R := by apply Finset.le_max'; simp [S]
  have hRU (k : ℕ) (hk : k < r) : (U k : ℝ) ≤ R := by
    apply (le_max_left (U k : ℝ) (L k)).trans
    apply Finset.le_max'
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨k, hk, rfl⟩
  have hRL (k : ℕ) (hk : k < r) : L k ≤ R := by
    apply (le_max_right (U k : ℝ) (L k)).trans
    apply Finset.le_max'
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨k, hk, rfl⟩
  -- Apply the raw compact-height estimate at the common cutoff.
  obtain ⟨δ, hδ, _, hcompact⟩ :=
    brownianMelonLaw_eventually_compact_coordinate_gap y R (ε / 4) hR (by positivity)
  have hguard := brownian_edge_finite_clocks_and_ranks (fun _ : Fin 1 => y) (fun _ => r)
  -- All finitely many rank tail estimates hold simultaneously eventually.
  have hUs : ∀ᶠ m : ℕ in atTop, ∀ k : Fin r,
      let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
      0 < rescaledMelonTime n y ∧ ∃ hr : k.val < m + 1,
        (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))).real
          {f | (U k.val : ℝ) < f ⟨k.val, hr⟩ y} < η :=
    eventually_all.mpr (fun k => hU k.val)
  have hLs : ∀ᶠ m : ℕ in atTop, ∀ k : Fin r,
      let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
      0 < rescaledMelonTime n y ∧ ∃ hr : k.val < m + 1,
        (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))).real
          {f | f ⟨k.val, hr⟩ y ≤ -L k.val} < η :=
    eventually_all.mpr (fun k => hL k.val)
  have hshift : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_succ m) tendsto_id
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hguard, hUs, hLs, hshift.eventually hcompact] with m hg hu hl hc
  let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
  have ht : 0 < rescaledMelonTime n y := (hg 0).1
  have hr : r ≤ m + 1 := (hg 0).2.le
  refine ⟨ht, hr, ?_⟩
  let ν : Measure (Fin n → C(ℝ, ℝ)) := rescaledBrownianMelonLaw n
  let idx (k : Fin r) : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt hr⟩
  let upper (k : Fin r) : Set (Fin n → C(ℝ, ℝ)) := {f | R < f (idx k) y}
  let lower (k : Fin r) : Set (Fin n → C(ℝ, ℝ)) := {f | f (idx k) y < -R}
  let compact : Set (Fin n → C(ℝ, ℝ)) := {f | ∃ i j : Fin n,
    i.val < r ∧ j.val < r ∧ i ≠ j ∧ f i y ∈ Set.Icc (-R) R ∧
    f j y ∈ Set.Icc (-R) R ∧ |f i y - f j y| ≤ δ}
  have hup (k : Fin r) : ν.real (upper k) < η := by
    obtain ⟨_, hk, hbound⟩ := hu k
    refine lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top _ _)) hbound
    intro f hf
    exact lt_of_le_of_lt (hRU k k.isLt) hf
  have hlo (k : Fin r) : ν.real (lower k) < η := by
    obtain ⟨_, hk, hbound⟩ := hl k
    refine lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top _ _)) hbound
    intro f hf
    exact le_of_lt (lt_of_lt_of_le hf (neg_le_neg (hRL k k.isLt)))
  -- Transfer the compact event to the rescaled law.
  have hcom : ν.real compact < ε / 4 := by
    rw [compact_transfer]
    exact hc r
  -- A close pair is compact unless at least one row fails localization.
  have hcover : {f : Fin n → C(ℝ, ℝ) | ∃ i j : Fin n,
      i.val < r ∧ j.val < r ∧ i ≠ j ∧ |f i y - f j y| ≤ δ} ⊆
      compact ∪ ((⋃ k : Fin r, upper k) ∪ (⋃ k : Fin r, lower k)) := by
    intro f hf
    obtain ⟨i, j, hi, hj, hij, hgap⟩ := hf
    by_cases hiu : R < f i y
    · right; left; exact Set.mem_iUnion.mpr ⟨⟨i.val, hi⟩, hiu⟩
    by_cases hil : f i y < -R
    · right; right; exact Set.mem_iUnion.mpr ⟨⟨i.val, hi⟩, hil⟩
    by_cases hju : R < f j y
    · right; left; exact Set.mem_iUnion.mpr ⟨⟨j.val, hj⟩, hju⟩
    by_cases hjl : f j y < -R
    · right; right; exact Set.mem_iUnion.mpr ⟨⟨j.val, hj⟩, hjl⟩
    · left; exact ⟨i, j, hi, hj, hij, ⟨le_of_not_gt hil, le_of_not_gt hiu⟩,
        ⟨le_of_not_gt hjl, le_of_not_gt hju⟩, hgap⟩
  -- Sum both finite families of localization failures.
  have hu' : ν.real (⋃ k : Fin r, upper k) ≤ (r : ℝ) * η := by
    calc
      _ ≤ ∑ k : Fin r, ν.real (upper k) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : Fin r, η := Finset.sum_le_sum (fun k _ => (hup k).le)
      _ = _ := by simp
  have hl' : ν.real (⋃ k : Fin r, lower k) ≤ (r : ℝ) * η := by
    calc
      _ ≤ ∑ k : Fin r, ν.real (lower k) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : Fin r, η := Finset.sum_le_sum (fun k _ => (hlo k).le)
      _ = _ := by simp
  have hηbound : (r : ℝ) * η ≤ ε / 4 := by
    dsimp [η]
    have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hd : 0 < 4 * ((r : ℝ) + 1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hd]
    nlinarith
  have hmeasure := (measureReal_mono hcover (measure_ne_top ν _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  linarith
end PathLaws.DL
