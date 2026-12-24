/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpGraph
public import Mathlib.FieldTheory.ChevalleyWarning

/-!
# A polynomial lower bound for elementary abelian groups

A product of affine factors can exclude one residue per factor.
A polynomial of total degree below k(p − 1) cannot be nonzero at zero
while vanishing everywhere else on the k - dimensional vector space.
-/

@[expose] public section

noncomputable section
namespace Twist.Sharp
variable {p k : ℕ} [Fact p.Prime]

/-- Pairing with a vector over the prime field. -/
def dot (x : Cube p k) : Cube p k →+ ZMod p where
  toFun a := ∑ i, x i * a i
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

theorem dot_axis (x : Cube p k) (i : Fin k) : dot x (axis i 1) = x i := by
  change ∑ j, x j * axis i (1 : ZMod p) j = _
  rw [Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by rw [axis_ne hj, mul_zero]
  · simp

theorem dot_nonzero {x : Cube p k} (hx : x ≠ 0) : dot x ≠ 0 := by
  intro h
  apply hx
  funext i
  exact (dot_axis x i).symm.trans (DFunLike.congr_fun h _)

open MvPolynomial in
/-- A simultaneous avoidance lemma for a linear family with an arbitrary
list of forbidden nonzero residues. -/
theorem avoids_residues (s : Finset (Cube p k)) (B : Finset ℕ)
    (hb : ∀ b ∈ B, (b : ZMod p) ≠ 0) (h : s.card * B.card < (p - 1) * k) :
    ∃ x : Cube p k, x ≠ 0 ∧ ∀ a ∈ s, ∀ b ∈ B, dot x a ≠ b := by
  classical
  let L (a : Cube p k) (b : ℕ) : MvPolynomial (Fin k) (ZMod p) :=
    (∑ i, X i * C (a i)) + C (-(b : ZMod p))
  have hd (a : Cube p k) (b : ℕ) : (L a b).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by simp)
    · rw [totalDegree_C]; exact Nat.zero_le _
  have he (x a : Cube p k) (b : ℕ) :
      eval x (L a b) = dot x a - b := by
    simp [L, dot, sub_eq_add_neg]
  let f := ∏ a ∈ s, ∏ b ∈ B, L a b
  have hf : f.totalDegree ≤ s.card * B.card := by
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _a ∈ s, ∑ _b ∈ B, 1 := by
        apply Finset.sum_le_sum
        exact fun a _ => (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun b _ => hd a b)
      _ = _ := by simp
  have hs := sum_eval_eq_zero f (by rw [ZMod.card, Fintype.card_fin]; exact hf.trans_lt h)
  have h0 : eval (0 : Cube p k) f ≠ 0 := by
    simp only [f, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    apply Finset.prod_ne_zero_iff.mpr
    intro b hB
    rw [he]
    simpa [dot] using hb b hB
  by_contra! hbad
  apply h0
  rw [Finset.sum_eq_single (0 : Cube p k)] at hs
  · exact hs
  · intro x _ hx
    obtain ⟨a, ha, b, hb', heq⟩ := hbad x hx
    simp only [f, map_prod]
    apply Finset.prod_eq_zero ha
    apply Finset.prod_eq_zero hb'
    rw [he, heq, sub_self]
  · simp

end Twist.Sharp
