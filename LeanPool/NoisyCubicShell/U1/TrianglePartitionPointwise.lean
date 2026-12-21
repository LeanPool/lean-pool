/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TriangleParityGrid
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Triangle Partition Pointwise -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Weight of the native triangle encoded by a finite bottom row. -/
def codeWeight {M : ℕ} (u : Child M) : ℕ :=
  triangleWeight M (decodeTriangleRow (finitelySupported u))

/-- Weight of the native triangle whose bottom coefficients are in interleaved form. -/
def parentCodeWeight {M : ℕ} (P : Parent M) : ℕ :=
  triangleWeight (2 * M + 3) (decodeTriangleRow (parentBottom P))

theorem codeWeight_le_parent {M : ℕ} (P : Parent M) :
    ∑ c : Fin 4, codeWeight (childRead P c) ≤ parentCodeWeight P :=
  parity_children_weight_le P

theorem parentCodeWeight_lower {M : ℕ} (P : Parent M) (hP : P ≠ 0) :
    2 * M + 4 ≤ 16 * parentCodeWeight P :=
  by
  have hb : ∃ i < 2 * M + 4, parentBottom P i ≠ 0 :=
    by
    by_contra g
    push Not at g
    apply hP
    apply Prod.ext <;> funext k
    · have h := g (2 * k.val) (by have := k.isLt; omega)
      rwa [parentBottom_even, finitelySupported_in] at h
    · have h := g (2 * k.val + 1) (by have := k.isLt; omega)
      rwa [parentBottom_odd, finitelySupported_in] at h
  obtain ⟨i, hi, hv⟩ := hb
  exact
    triangle_linear_weight (2 * M + 3) _ ((rowWeight_pos_iff _ _).2 ⟨i, hi, hv⟩)
      (fun _ _ _ => rfl)

/-- Nonzero-word weight in the partition sum at inverse-temperature τ. -/
def partitionAtom {M : ℕ} (τ : ℝ) (u : Child M) : ℝ :=
  if u = 0 then 0 else Real.exp (-τ * (codeWeight u : ℝ))

/-- The vertex partition sum on the exact open triangle. -/
def trianglePartition (M : ℕ) (τ : ℝ) : ℝ :=
  ∑ u : Child M, partitionAtom τ u

/-- Partition atom for the interleaved parent code. -/
def parentAtom {M : ℕ} (τ : ℝ) (P : Parent M) : ℝ :=
  if P = 0 then 0 else Real.exp (-τ * (parentCodeWeight P : ℝ))

/-- The tested disjoint pairing when all four children are nonzero. -/
def complementaryPairs : Finset (Fin 4 × Fin 4) :=
  {(0, 1), (2, 3)}

/-- All ordered pairs of different child indices. -/
def orderedPairs : Finset (Fin 4 × Fin 4) :=
  univ.filter fun ij => ij.1 ≠ ij.2

/-- The six unordered pairs, represented with the smaller child index first. -/
def increasingPairs : Finset (Fin 4 × Fin 4) :=
  univ.filter fun ij => ij.1 < ij.2

/-- Contribution of a pair of nonzero children at twice the weight. -/
def weightNN {M : ℕ} (τ : ℝ) (q : Child M × Child M) : ℝ :=
  partitionAtom (2 * τ) q.1 * partitionAtom (2 * τ) q.2

/-- Contribution from one zero child and a nonzero child at triple weight. -/
def weightZN {M : ℕ} (τ : ℝ) (q : Child M × Child M) : ℝ :=
  if q.1 = 0 then partitionAtom (3 * τ) q.2 else 0

/-- Contribution from two zero children, using the native linear parent weight floor. -/
def weightZZ {M : ℕ} (τ : ℝ) (q : Child M × Child M) : ℝ :=
  if q.1 = 0 ∧ q.2 = 0 then Real.exp (-τ * ((2 * M + 4 : ℕ) : ℝ) / 16) else 0

theorem partitionAtom_nonneg {M : ℕ} (τ : ℝ) (q : Child M) : 0 ≤ partitionAtom τ q :=
  by
  unfold partitionAtom
  split <;> positivity

theorem weightNN_nonneg {M : ℕ} (τ : ℝ) (q : Child M × Child M) : 0 ≤ weightNN τ q :=
  mul_nonneg (partitionAtom_nonneg _ _) (partitionAtom_nonneg _ _)

theorem weightZN_nonneg {M : ℕ} (τ : ℝ) (q : Child M × Child M) : 0 ≤ weightZN τ q :=
  by
  unfold weightZN
  split
  · exact partitionAtom_nonneg _ _
  · rfl

theorem weightZZ_nonneg {M : ℕ} (τ : ℝ) (q : Child M × Child M) : 0 ≤ weightZZ τ q :=
  by
  unfold weightZZ
  split <;> positivity

/-- Pair of exact coefficient readbacks on the selected child indices. -/
def childPair {M : ℕ} (P : Parent M) (ij : Fin 4 × Fin 4) : Child M × Child M :=
  (childRead P ij.1, childRead P ij.2)

theorem sum_child_weights_four {M : ℕ} (P : Parent M) :
    ∑ c : Fin 4, codeWeight (childRead P c) =
      codeWeight (childRead P 0) + codeWeight (childRead P 1) +
        (codeWeight (childRead P 2) + codeWeight (childRead P 3)) :=
  by
  rw [Fin.sum_univ_four]
  omega

/-- Pointwise three-case partition bound. Choosing the better pair or smallest word
avoids any appeal to Hölder while still staying within the printed constants. -/
theorem parentAtom_majorized {M : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (P : Parent M) :
    parentAtom τ P ≤
      (∑ ij ∈ complementaryPairs, weightNN τ (childPair P ij)) +
          (∑ ij ∈ orderedPairs, weightZN τ (childPair P ij)) +
        (∑ ij ∈ increasingPairs, weightZZ τ (childPair P ij)) :=
  by
  classical
  let A := ∑ ij ∈ complementaryPairs, weightNN τ (childPair P ij)
  let B := ∑ ij ∈ orderedPairs, weightZN τ (childPair P ij)
  let C := ∑ ij ∈ increasingPairs, weightZZ τ (childPair P ij)
  have hAn : 0 ≤ A := sum_nonneg fun _ _ => weightNN_nonneg _ _
  have hBn : 0 ≤ B := sum_nonneg fun _ _ => weightZN_nonneg _ _
  have hCn : 0 ≤ C := sum_nonneg fun _ _ => weightZZ_nonneg _ _
  change parentAtom τ P ≤ A + B + C
  by_cases hP : P = 0
  · rw [parentAtom, ite_eq_left hP]; linarith
  let w := fun c : Fin 4 => codeWeight (childRead P c)
  let W := parentCodeWeight P
  have hWo : ∑ c : Fin 4, w c ≤ W := codeWeight_le_parent P
  have hWlo : ((2 * M + 4 : ℕ) : ℝ) ≤ 16 * (W : ℝ) := by
    exact_mod_cast parentCodeWeight_lower P hP
  rw [parentAtom, ite_eq_right hP]
  change Real.exp (-τ * (W : ℝ)) ≤ A + B + C
  by_cases htwo : ∃ i j : Fin 4, i < j ∧ childRead P i = 0 ∧ childRead P j = 0
  · obtain ⟨i, j, hij, hi, hj⟩ := htwo
    have hc : weightZZ τ (childPair P (i, j)) ≤ C :=
      single_le_sum (fun k _ => weightZZ_nonneg τ (childPair P k))
        (by simp [increasingPairs, hij])
    have hh : Real.exp (-τ * (W : ℝ)) ≤ weightZZ τ (childPair P (i, j)) :=
      by
      simp only [weightZZ, childPair, hi, hj, and_self, ite_true]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hWlo hτ]
    linarith
  by_cases hone : ∃ i : Fin 4, childRead P i = 0
  · obtain ⟨i, hi⟩ := hone
    have hNZ (j : Fin 4) (hj : j ≠ i) : childRead P j ≠ 0 :=
      by
      intro hz
      rcases lt_or_gt_of_ne hj with h | h
      · exact htwo ⟨j, i, h, hz, hi⟩
      · exact htwo ⟨i, j, h, hi, hz⟩
    let inds := (univ : Finset (Fin 4)).erase i
    have hc : inds.card = 3 := by simp [inds]
    have hne : (↑inds : Set (Fin 4)).Nonempty := by
      exact (show inds.Nonempty by rw [← card_pos, hc]; decide)
    obtain ⟨j, hj, hmin⟩ := Set.exists_min_image (↑inds) w inds.finite_toSet hne
    have hj' : j ≠ i := (mem_erase.mp hj).1
    have hmw : 3 * w j ≤ W :=
      by
      have h1 : ∑ _c ∈ inds, w j ≤ ∑ c ∈ inds, w c := sum_le_sum fun c hc => hmin c hc
      have h2 : ∑ c ∈ inds, w c ≤ ∑ c : Fin 4, w c :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
      exact (by simpa [hc, nsmul_eq_mul] using h1.trans (h2.trans hWo))
    have hb : weightZN τ (childPair P (i, j)) ≤ B :=
      single_le_sum (fun k _ => weightZN_nonneg τ (childPair P k))
        (by simp [orderedPairs, hj'.symm])
    have hh : Real.exp (-τ * (W : ℝ)) ≤ weightZN τ (childPair P (i, j)) :=
      by
      simp only [weightZN, childPair, hi, ite_true, partitionAtom, hNZ j hj', ite_false]
      apply Real.exp_le_exp.mpr
      have he : 3 * (w j : ℝ) ≤ W := by exact_mod_cast hmw
      change -τ * (W : ℝ) ≤ -(3 * τ) * (w j : ℝ)
      nlinarith [mul_le_mul_of_nonneg_left he hτ]
    linarith
  · have hn (i : Fin 4) : childRead P i ≠ 0 := fun e => hone ⟨i, e⟩
    have hw : w 0 + w 1 + (w 2 + w 3) ≤ W :=
      by
      have hs : (∑ c : Fin 4, w c) = w 0 + w 1 + (w 2 + w 3) := sum_child_weights_four P
      rwa [← hs]
    have test (i j : Fin 4) (hij : (i, j) ∈ complementaryPairs) (h : 2 * (w i + w j) ≤ W) :
      Real.exp (-τ * (W : ℝ)) ≤ A :=
      by
      have ha : weightNN τ (childPair P (i, j)) ≤ A :=
        single_le_sum (fun k _ => weightNN_nonneg τ (childPair P k)) hij
      apply le_trans _ ha
      simp only [weightNN, childPair, partitionAtom, hn, ite_false, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have he : 2 * ((w i : ℝ) + (w j : ℝ)) ≤ W := by exact_mod_cast h
      change -τ * (W : ℝ) ≤ -(2 * τ) * (w i : ℝ) + -(2 * τ) * (w j : ℝ)
      nlinarith [mul_le_mul_of_nonneg_left he hτ]
    have he : Real.exp (-τ * (W : ℝ)) ≤ A :=
      by
      by_cases h01 : 2 * (w 0 + w 1) ≤ W
      · exact test 0 1 (by simp [complementaryPairs]) h01
      · exact test 2 3 (by simp [complementaryPairs]) (by omega)
    linarith

end
end U1.OpenFace
