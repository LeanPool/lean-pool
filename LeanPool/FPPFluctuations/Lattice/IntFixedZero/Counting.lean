/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntSparseCount
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Counting label lists and selecting disjoint pairs with bounded displacements and costs. -/

public section

open Set
open scoped BigOperators

namespace FPPLattice

/-- Two consecutive layers of the same disjoint pair, in chronological order. -/
@[expose] def intFixedPairIndex {m : ℕ} (j : Fin m) (b : Fin 2) : Fin (m * 2) :=
  finProdFinEquiv (j, b)

theorem int_fixed_pairIndex_adjacent {m : ℕ} (j : Fin m) :
    (intFixedPairIndex j 0).succ = (intFixedPairIndex j 1).castSucc := by
  apply Fin.ext
  change 0 + 2 * j.val + 1 = 1 + 2 * j.val
  omega

private theorem sum_pairIndex {m : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin (m * 2) → R) :
    (∑ j : Fin m, (f (intFixedPairIndex j 0) + f (intFixedPairIndex j 1))) = ∑ i, f i := by
  calc
    _ = ∑ j : Fin m, ∑ b : Fin 2, f (intFixedPairIndex j b) := by
      simp only [Fin.sum_univ_two]
    _ = ∑ p : Fin m × Fin 2, f (finProdFinEquiv p) := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = _ := finProdFinEquiv.sum_comp f

/-- The noninitial labels of a closed-cell chain, together with the initial zero and budget. -/
@[expose] def intFixedLabelLists (k M : ℕ) : Set (Fin (k + 1) → ℤ) :=
  {a | a 0 = 0 ∧ intVariation a ≤ M * k}

theorem int_fixed_labelLists_encard_le {k M : ℕ} (hk : 0 < k) (hM : 1 ≤ M) :
    (intFixedLabelLists k M).encard ≤ ((2 ^ ((M + 2) * k) : ℕ) : ℕ∞) := by
  let code (a : intFixedLabelLists k M) : intVisitLists k k (M * k) :=
    ⟨(id, fun i => a.val i.succ),
      strictMono_id, a.val, a.property.1, fun _ => rfl, a.property.2⟩
  have hinj : Function.Injective code := by
    intro a b hab
    apply Subtype.ext
    funext j
    refine Fin.cases (a.property.1.trans b.property.1.symm) (fun i => ?_) j
    exact congrArg (fun p : intVisitLists k k (M * k) => p.val.2 i) hab
  rw [← ENat.card_coe_set_eq]
  refine (ENat.card_le_card_of_injective hinj).trans ?_
  rw [ENat.card_coe_set_eq]
  refine (int_visitLists_encard_le k k (M * k) hk ?_).trans ?_
  · simpa only [one_mul] using Nat.mul_le_mul_right k hM
  · rw [ENat.natCast_le_natCast, Nat.choose_self, one_mul,
      show (M + 2) * k = k + (M * k + k) by ring, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

/-- The absolute displacement of the label over one step. -/
@[expose] def intFixedJump {k : ℕ} (a : Fin (k + 1) → ℤ) (i : Fin k) : ℕ :=
  (a i.succ - a i.castSucc).natAbs

/-- A pair has both of its label displacements in the bounded range. -/
@[expose] def intFixedPairBounded {m : ℕ} (a : Fin (m * 2 + 1) → ℤ) (B : ℕ) (j : Fin m) : Prop :=
  intFixedJump a (intFixedPairIndex j 0) ≤ B ∧ intFixedJump a (intFixedPairIndex j 1) ≤ B

private theorem card_mul_le_sum_of_le {ι : Type*} [Fintype ι] (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {c : ℝ} (hc : ∀ i ∈ s, c ≤ w i) :
    (s.card : ℝ) * c ≤ ∑ i, w i := by
  calc
    _ = ∑ _i ∈ s, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, w i := Finset.sum_le_sum hc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hw i)

private theorem bounded_pairs_card {m B : ℕ} (a : Fin (m * 2 + 1) → ℤ) {D : ℝ}
    (hB : 0 < (B : ℝ)) (hBD : 6 * D ≤ B)
    (hvar : (intVariation a : ℝ) ≤ D * (m * 2 : ℕ)) (s : Finset (Fin m))
    (hs : ∀ j, j ∈ s ↔ intFixedPairBounded a B j) : m * 2 ≤ 3 * s.card := by
  classical
  let bad := Finset.univ.filter fun j => ¬ intFixedPairBounded a B j
  let w (j : Fin m) : ℝ := intFixedJump a (intFixedPairIndex j 0) +
    (intFixedJump a (intFixedPairIndex j 1) : ℝ)
  have hw (j : Fin m) : 0 ≤ w j := by dsimp [w]; positivity
  have hbad : (bad.card : ℝ) * B ≤ D * (m * 2 : ℕ) := by
    refine (card_mul_le_sum_of_le bad w hw (fun j hj => ?_)).trans ?_
    · have hnot := (Finset.mem_filter.mp hj).2
      rcases not_and_or.mp hnot with h | h
      · exact (Nat.cast_le.mpr (le_of_not_ge h)).trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · exact (Nat.cast_le.mpr (le_of_not_ge h)).trans
          (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · dsimp [w]
      rw [sum_pairIndex (fun i => (intFixedJump a i : ℝ))]
      simpa only [intVariation, Nat.cast_sum, intFixedJump] using hvar
  have hmul : 6 * (bad.card : ℝ) * B ≤ (m * 2 : ℕ) * B := by
    calc
      _ = 6 * ((bad.card : ℝ) * B) := by ring
      _ ≤ 6 * (D * (m * 2 : ℕ)) := mul_le_mul_of_nonneg_left hbad (by norm_num)
      _ = (m * 2 : ℕ) * (6 * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBD (Nat.cast_nonneg _)
  have hbadNat : 6 * bad.card ≤ m * 2 := by
    exact_mod_cast (le_of_mul_le_mul_right hmul hB)
  have heq : s = Finset.univ.filter (intFixedPairBounded a B) := by
    ext j
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcards : s.card + bad.card = m := by
    rw [heq]
    exact (Finset.card_filter_add_card_filter_not _).trans (by simp only [Finset.card_univ,
      Fintype.card_fin])
  omega

/-- At least a quarter of the steps can be represented by disjoint qualifying pairs,
where the two members of each pair obey both cutoffs. The cost budget here is the
large-length bound obtained from the square-root cost budget. -/
theorem int_fixed_exists_good_pairs {n B : ℕ} (a : Fin ((2 * n) * 2 + 1) → ℤ)
    (z : Fin ((2 * n) * 2) → ℝ) {D δ : ℝ}
    (hB : 0 < (B : ℝ)) (hBD : 6 * D ≤ B) (hδ : 0 < δ)
    (hvar : (intVariation a : ℝ) ≤ D * ((2 * n) * 2 : ℕ))
    (hz : ∀ i, 0 ≤ z i) (hsum : ∑ i, z i ≤ δ * n / 3) :
    ∃ s : Finset (Fin (2 * n)), n ≤ s.card ∧
      ∀ j ∈ s, intFixedPairBounded a B j ∧
        z (intFixedPairIndex j 0) ≤ δ ∧ z (intFixedPairIndex j 1) ≤ δ := by
  classical
  let bounded := Finset.univ.filter (intFixedPairBounded a B)
  let cheap (j : Fin (2 * n)) := z (intFixedPairIndex j 0) ≤ δ ∧ z (intFixedPairIndex j 1) ≤ δ
  let bad := bounded.filter fun j => ¬ cheap j
  let good := bounded.filter cheap
  have hbounded : (2 * n) * 2 ≤ 3 * bounded.card :=
    bounded_pairs_card a hB hBD hvar bounded (fun j => by
      simp only [bounded, Finset.mem_filter, Finset.mem_univ, true_and])
  let w (j : Fin (2 * n)) := z (intFixedPairIndex j 0) + z (intFixedPairIndex j 1)
  have hcost : (bad.card : ℝ) * δ ≤ δ * n / 3 := by
    refine (card_mul_le_sum_of_le bad w (fun _ => add_nonneg (hz _) (hz _))
      (fun j hj => ?_)).trans ?_
    · have hnot := (Finset.mem_filter.mp hj).2
      rcases not_and_or.mp hnot with h | h
      · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (hz _))
      · exact (le_of_not_ge h).trans (le_add_of_nonneg_left (hz _))
    · dsimp [w]
      rwa [sum_pairIndex]
  have hmul : (3 * (bad.card : ℝ)) * δ ≤ (n : ℝ) * δ := by linarith only [hcost]
  have hbad : 3 * bad.card ≤ n := by exact_mod_cast (le_of_mul_le_mul_right hmul hδ)
  have hcards : good.card + bad.card = bounded.card := Finset.card_filter_add_card_filter_not _
  refine ⟨good, by omega, fun j hj => ?_⟩
  obtain ⟨hb, hc⟩ := Finset.mem_filter.mp hj
  exact ⟨(Finset.mem_filter.mp hb).2, hc⟩

end FPPLattice
