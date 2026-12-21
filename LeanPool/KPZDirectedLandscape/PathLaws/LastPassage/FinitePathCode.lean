/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathCrossings
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! The finite path and jump-tuple correspondence of DOV, §2.1, E:jump. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace PathLaws.DL

private noncomputable def reachedCount {k : ℕ} (t : Fin k → ℝ) (s : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => t j ≤ s).card

private theorem reachedCount_mono {k : ℕ} (t : Fin k → ℝ) :
    Monotone (reachedCount t) := by
  classical
  intro a b hab
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans hab

private theorem reachedCount_cadlag {k : ℕ} {xy : TimeInterval}
    (ℓ : ℤ) (t : Fin k → ℝ) :
    IsCadlag (fun s : Icc xy.val.1 xy.val.2 => ℓ - (reachedCount t s.val : ℤ)) := by
  classical
  constructor
  · intro a
    -- Finitely many coordinates give one common right neighborhood of constancy.
    have he : ∀ᶠ s in 𝓝[>] a, ∀ j : Fin k, t j ≤ s.val ↔ t j ≤ a.val := by
      apply eventually_all.mpr
      intro j
      by_cases hj : t j ≤ a.val
      · filter_upwards [self_mem_nhdsWithin (s := Ioi a) (a := a)] with s hs
        exact iff_of_true (hj.trans (le_of_lt hs)) hj
      · have hnb : ∀ᶠ s in 𝓝 a, s.val < t j :=
          (continuous_subtype_val.tendsto a).eventually (eventually_lt_nhds (lt_of_not_ge hj))
        filter_upwards [hnb.filter_mono nhdsWithin_le_nhds] with s hs
        exact iff_of_false (not_le_of_gt hs) hj
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with s hs
    dsimp [reachedCount]
    rw [Finset.filter_congr (fun j _ => hs j)]
  · intro a
    -- On the left, precisely the coordinates strictly below the time have been reached.
    let n := (Finset.univ.filter fun j => t j < a.val).card
    refine ⟨ℓ - (n : ℤ), ?_⟩
    have he : ∀ᶠ s in 𝓝[<] a, ∀ j : Fin k, t j ≤ s.val ↔ t j < a.val := by
      apply eventually_all.mpr
      intro j
      by_cases hj : t j < a.val
      · have hnb : ∀ᶠ s in 𝓝 a, t j < s.val :=
          (continuous_subtype_val.tendsto a).eventually (eventually_gt_nhds hj)
        filter_upwards [hnb.filter_mono nhdsWithin_le_nhds] with s hs
        exact iff_of_true hs.le hj
      · filter_upwards [self_mem_nhdsWithin (s := Iio a) (a := a)] with s hs
        exact iff_of_false (not_le_of_gt (lt_of_lt_of_le hs (le_of_not_gt hj))) hj
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with s hs
    dsimp [reachedCount, n]
    rw [Finset.filter_congr (fun j _ => hs j)]

/-- DOV, E:jump: subtracting the number of reached coordinates constructs the path. -/
theorem jump_tuple_has_path {k : ℕ} (ℓ : ℤ) {xy : TimeInterval}
    (t : jumpSimplex k xy) : ∃ π : Path k ℓ xy, HasJumpTimes π t := by
  classical
  let f : Icc xy.val.1 xy.val.2 → ℤ := fun s => ℓ - (reachedCount t.val s.val : ℤ)
  -- The counting function is nondecreasing, so the levels are nonincreasing.
  have hanti : Antitone f := by
    intro a b hab
    have hc := reachedCount_mono t.val hab
    dsimp [f]
    omega
  have hcad : IsCadlag f := reachedCount_cadlag ℓ t.val
  -- Initial jumps are allowed; all coordinates have been reached at the terminal time.
  have hx : f ⟨xy.val.1, le_rfl, xy.property⟩ ≤ ℓ := by
    dsimp [f]
    omega
  have hy : f ⟨xy.val.2, xy.property, le_rfl⟩ = ℓ - (k : ℤ) := by
    have he : (Finset.univ.filter fun j => t.val j ≤ xy.val.2) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun j _ => t.property.1.2 j)
    dsimp [f, reachedCount]
    rw [he, Finset.card_univ, Fintype.card_fin]
  let π : Path k ℓ xy := ⟨f, hanti, hcad, hx, hy⟩
  refine ⟨π, fun j s => ⟨?_, ?_⟩⟩
  · intro hs
    -- Before coordinate j, the reached indices lie strictly below j.
    have hsub : (Finset.univ.filter fun i => t.val i ≤ s.val) ⊆ Finset.Iio j := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      apply Finset.mem_Iio.mpr
      by_contra h
      have hji := t.property.2 (le_of_not_gt h)
      exact (not_le_of_gt hs) (hji.trans hi')
    have hc : reachedCount t.val s.val ≤ j.val := by
      exact (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j)
    change ℓ - (j.val : ℤ) ≤ ℓ - (reachedCount t.val s.val : ℤ)
    omega
  · intro hs
    -- At and after coordinate j, every index through j has been reached.
    have hsub : Finset.Iic j ⊆ (Finset.univ.filter fun i => t.val i ≤ s.val) := by
      intro i hi
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ i, (t.property.2 (Finset.mem_Iic.mp hi)).trans hs⟩
    have hc : j.val + 1 ≤ reachedCount t.val s.val := by
      rw [← Fin.card_Iic j]
      exact Finset.card_le_card hsub
    change ℓ - ((j.val + 1 : ℕ) : ℤ) ≥ ℓ - (reachedCount t.val s.val : ℤ)
    omega

/-- DOV, E:jump: every path value lies between its prescribed endpoint levels. -/
theorem path_value_bounds {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) (s : Icc xy.val.1 xy.val.2) :
    ℓ - (k : ℤ) ≤ π.val s ∧ π.val s ≤ ℓ := by
  constructor
  · calc
      ℓ - (k : ℤ) = π.val ⟨xy.val.2, xy.property, le_rfl⟩ := π.property.2.2.2.symm
      _ ≤ π.val s := π.property.1 s.property.2
  · exact (π.property.1 s.property.1).trans π.property.2.2.1

/-- DOV, E:jump: all the level cuts determine the integer-valued path uniquely. -/
theorem path_unique_of_jump_times {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    {t : jumpSimplex k xy} {π ρ : Path k ℓ xy}
    (hπ : HasJumpTimes π t) (hρ : HasJumpTimes ρ t) : π = ρ := by
  apply Subtype.ext
  funext s
  -- A strict difference would put the two values on opposite sides of a row cut.
  have hnot (p q : Path k ℓ xy) (hp : HasJumpTimes p t)
      (hq : HasJumpTimes q t) : ¬ p.val s < q.val s := by
    intro hpq
    have hb := path_value_bounds p s
    have hc := path_value_bounds q s
    let n := (ℓ - q.val s).toNat
    have hn : (n : ℤ) = ℓ - q.val s := Int.toNat_of_nonneg (by omega)
    have hnk : n < k := by omega
    let j : Fin k := ⟨n, hnk⟩
    by_cases ht : t.val j ≤ s.val
    · have hpost := (hq j s).2 ht
      dsimp [rowLevel, j] at hpost
      omega
    · have hbefore := (hp j s).1 (lt_of_not_ge ht)
      dsimp [rowLevel, j] at hbefore
      omega
  exact le_antisymm (le_of_not_gt (hnot ρ π hρ hπ)) (le_of_not_gt (hnot π ρ hπ hρ))

end PathLaws.DL

end
