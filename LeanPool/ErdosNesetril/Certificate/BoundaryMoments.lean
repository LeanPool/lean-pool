/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.DeletionMoments
public import Mathlib.Algebra.BigOperators.Pi

/-! Weighted moments with additional boundary positions. Positions in a
product of boundary factors are labelled independently, so their images
may coincide. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The active-size index for four marked endpoints and the selected boundary vertices. -/
def momentSize (k : Fin 3) : Fin 6 :=
  ⟨k.val + 2, by have := k.isLt; omega⟩

theorem momentSize_eq (k : Fin 3) : (momentSize k).val + 2 = 4 + k.val := by
  change k.val + 2 + 2 = 4 + k.val
  omega

/-- The positions of the marked endpoints and extra boundary vertices. -/
abbrev MomentPositions (k : Fin 3) := Fin ((momentSize k).val + 2)

/-- Embed one of the four marked endpoints into the moment positions. -/
def basePosition (k : Fin 3) (i : Fin 4) : MomentPositions k :=
  (i.castAdd k.val).cast (momentSize_eq k).symm

/-- Embed an extra boundary vertex after the four marked endpoints. -/
def boundaryPosition (k : Fin 3) (j : Fin k.val) : MomentPositions k :=
  (j.natAdd 4).cast (momentSize_eq k).symm

/-- Read a mask adjacency between two marked endpoints. -/
def baseAdj (k : Fin 3) (m : ActiveMask (momentSize k)) (i j : Fin 4) : Bool :=
  maskAdj m (basePosition k i) (basePosition k j)

/-- Lift the two endpoints of a mark into a larger moment pattern. -/
def baseMark (k : Fin 3) (p : Fin 4 × Fin 4) : MomentPositions k × MomentPositions k :=
  (basePosition k p.1, basePosition k p.2)

/-- Attach the given leaf counts to the marked endpoints and zero to boundary vertices. -/
def extendLeaves (k : Fin 3) (leaves : Fin 4 → Nat) : MomentPositions k → Nat :=
  fun j => Fin.append leaves (fun _ : Fin k.val => 0) (j.cast (momentSize_eq k))

/-- The moment masks require the two marked edges, no endpoint conflict,
and the specified neighbour condition at each extra boundary position. -/
def survivingMasks (k : Fin 3) (parents : Fin k.val → Fin 4) : Finset (ActiveMask (momentSize k)) :=
  Finset.univ.filter fun m =>
    baseAdj k m 0 1 = true ∧ baseAdj k m 2 3 = true ∧ ¬hasCross (baseAdj k m) ∧
      ∀ j, maskAdj m (basePosition k (parents j)) (boundaryPosition k j) = true ∧
        (maskAdj m (basePosition k 0) (boundaryPosition k j) = true ∨
          maskAdj m (basePosition k 1) (boundaryPosition k j) = true)

/-- Each boundary position has a neighbour in each marked endpoint
pair, so the surviving-edge objective terms are connected. -/
theorem survivingMasks_connected (k : Fin 3) (p : Fin k.val → Fin 4)
    (hk : 1 ≤ k.val) (hp : ∀ j, p j = 2 ∨ p j = 3)
    (m : ActiveMask (momentSize k)) (hm : m ∈ survivingMasks k p) :
    Stability.ConnectedAdj (maskAdj m) := by
  obtain ⟨h01, h23, _, hb⟩ := (Finset.mem_filter.mp hm).2
  intro S hS hProper
  by_contra hsep
  push Not at hsep
  have eq (i j : MomentPositions k) (h : maskAdj m i j = true) : i ∈ S ↔ j ∈ S :=
    mem_cut_iff m S hsep i j h
  have hleft := eq (basePosition k 0) (basePosition k 1) h01
  have hright := eq (basePosition k 2) (basePosition k 3) h23
  have hL (j : Fin k.val) : basePosition k 0 ∈ S ↔ boundaryPosition k j ∈ S := by
    rcases (hb j).2 with h | h
    · exact eq _ _ h
    · exact hleft.trans (eq _ _ h)
  let j₀ : Fin k.val := ⟨0, hk⟩
  have hR : basePosition k 2 ∈ S ↔ boundaryPosition k j₀ ∈ S := by
    have h := eq _ _ (hb j₀).1
    rcases hp j₀ with hp₂ | hp₃
    · rwa [hp₂] at h
    · rw [hp₃] at h
      exact hright.trans h
  have h02 := (hL j₀).trans hR.symm
  have hbase (i : Fin 4) : basePosition k 0 ∈ S ↔ basePosition k i ∈ S := by
    fin_cases i
    · exact Iff.rfl
    · exact hleft
    · exact h02
    · exact h02.trans hright
  have hall (i : MomentPositions k) : basePosition k 0 ∈ S ↔ i ∈ S := by
    obtain ⟨v, rfl⟩ := (finCongr (momentSize_eq k).symm).surjective i
    induction v using Fin.addCases with
    | left j => exact hbase j
    | right j => exact hL j
  obtain ⟨v, hv⟩ := hS
  exact hProper (Finset.eq_univ_of_forall (fun i => (hall i).mp ((hall v).mpr hv)))

variable {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (w : Edge H → ℝ) (D : ℕ)

/-- Sum the surviving-pattern densities for a prescribed list of boundary factors. -/
noncomputable def survivingMoment (k : Fin 3) (parents : Fin k.val → Fin 4)
    (leaves : Fin 4 → Nat) : ℝ :=
  ∑ m ∈ survivingMasks k parents,
    density H w D (maskAdj m) (baseMark k (0, 1)) (baseMark k (2, 3)) (extendLeaves k leaves)

/-- The normalized boundary count of an endpoint, as in Lemma 3.4(iv). -/
noncomputable def boundaryFactor (π : Fin 4 → V) (q : Fin 4) : ℝ :=
  ((Finset.univ.filter (boundary H π q)).card : ℝ) / D

private theorem sum_momentSplit {M : Type*} [AddCommMonoid M]
    (k : Fin 3) (g : (MomentPositions k → V) → M) :
    (∑ π : MomentPositions k → V, g π) =
      ∑ π : Fin 4 → V, ∑ η : Fin k.val → V, g (fun i => Fin.append π η (i.cast (momentSize_eq
        k))) := by
  let eqv := Equiv.arrowCongr (finCongr (momentSize_eq k).symm) (Equiv.refl V)
  let g' (θ : Fin (4 + k.val) → V) := g (eqv θ)
  rw [← Fintype.sum_equiv eqv g' g (fun _ => rfl), sum_append g']
  rfl

private theorem weight_momentSplit (k : Fin 3) (leaves : Fin 4 → Nat)
    (π : Fin 4 → V) (η : Fin k.val → V) :
    mapWeight H w D (baseMark k (0, 1)) (baseMark k (2, 3)) (extendLeaves k leaves)
      (fun i => Fin.append π η (i.cast (momentSize_eq k))) =
      mapWeight H w D (0, 1) (2, 3) leaves π := by
  unfold mapWeight markWeight
  have hbase (i : Fin 4) : Fin.append π η ((basePosition k i).cast (momentSize_eq k)) = π i := by
    simp [basePosition]
  simp only [baseMark, hbase]
  congr 1
  let g (i : Fin (4 + k.val)) :=
    deficit H D (Fin.append π η i) ^ Fin.append leaves (fun _ : Fin k.val => 0) i
  change (∏ i : MomentPositions k, g (i.cast (momentSize_eq k))) =
    ∏ i : Fin 4, deficit H D (π i) ^ leaves i
  have hp : (∏ i : MomentPositions k, g (i.cast (momentSize_eq k))) =
      ∏ i : Fin (4 + k.val), g i :=
    (finCongr (momentSize_eq k)).prod_comp g
  rw [hp, Fin.prod_univ_add]
  simp [g]

omit [Fintype V] in
private theorem surviving_signature (k : Fin 3) (p : Fin k.val → Fin 4)
    (π : Fin 4 → V) (η : Fin k.val → V) :
    mapMask H (n := momentSize k) (fun i => Fin.append π η (i.cast (momentSize_eq k))) ∈
        survivingMasks k p ↔
      (H.Adj (π 0) (π 1) ∧ H.Adj (π 2) (π 3) ∧ ¬pairDeleted H π) ∧
        ∀ j, boundary H π (p j) (η j) := by
  let assignment (i : MomentPositions k) := Fin.append π η (i.cast (momentSize_eq k))
  have hbase (i : Fin 4) : assignment (basePosition k i) = π i := by simp [assignment, basePosition]
  have hnew (j : Fin k.val) : assignment (boundaryPosition k j) = η j := by
    simp [assignment, boundaryPosition]
  change mapMask H assignment ∈ survivingMasks k p ↔ _
  rw [survivingMasks, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, baseAdj, maskAdj_mapMask H assignment, decide_eq_true_eq,
    hbase, hnew, hasCross, pairDeleted, boundary, and_assoc]

private theorem boundary_indicator_count (π : Fin 4 → V) (q : Fin 4) :
    (∑ x : V, if boundary H π q x then (1 : ℝ) else 0) =
      ((Finset.univ.filter (boundary H π q)).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

private theorem boundary_tuple_count (k : Fin 3) (p : Fin k.val → Fin 4) (π : Fin 4 → V) :
    (∑ η : Fin k.val → V, if (∀ j, boundary H π (p j) (η j)) then (1 : ℝ) else 0) =
      ∏ j : Fin k.val, ((Finset.univ.filter (boundary H π (p j))).card : ℝ) := by
  classical
  simp only [← boundary_indicator_count H π]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hh : ∀ j, boundary H π (p j) (η j)
  · simp [hh]
  · simp only [ite_eq_right hh]
    push Not at hh
    obtain ⟨j, hj⟩ := hh
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The surviving part of the normalized loss objective. The factors of D
from the new active positions cancel the normalizations of the boundary counts. -/
theorem survivingMoment_eq (k : Fin 3) (p : Fin k.val → Fin 4) (leaves : Fin 4 → Nat) :
    survivingMoment H w D k p leaves =
      (∑ π : Fin 4 → V,
        if H.Adj (π 0) (π 1) ∧ H.Adj (π 2) (π 3) ∧ ¬pairDeleted H π then
          mapWeight H w D (0, 1) (2, 3) leaves π * ∏ j : Fin k.val, boundaryFactor H D π (p j)
        else 0) / (2 * (D : ℝ) ^ 2 * W₂ H w) := by
  classical
  unfold survivingMoment
  simp only [density, Fintype.card_fin, ← Finset.sum_div]
  unfold numerator
  rw [sum_by_mask H (survivingMasks k p)
    (fun _ π => mapWeight H w D (baseMark k (0, 1)) (baseMark k (2, 3)) (extendLeaves k leaves) π)]
  rw [sum_momentSplit k]
  simp_rw [surviving_signature H k p, weight_momentSplit H w D k leaves]
  have hpow : (momentSize k).val + 2 - 2 = 2 + k.val := by
    simp [momentSize, Nat.add_comm]
  rw [hpow, pow_add]
  have hd : 2 * ((D : ℝ) ^ 2 * (D : ℝ) ^ k.val) * W₂ H w =
      (D : ℝ) ^ k.val * (2 * (D : ℝ) ^ 2 * W₂ H w) := by ring
  rw [hd, div_mul_eq_div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hf : H.Adj (π 0) (π 1) ∧ H.Adj (π 2) (π 3) ∧ ¬pairDeleted H π
  · simp only [hf, true_and, not_false_eq_true, ite_true]
    have hmul (η : Fin k.val → V) :
        (if ∀ j, boundary H π (p j) (η j) then mapWeight H w D (0, 1) (2, 3) leaves π else 0) =
          mapWeight H w D (0, 1) (2, 3) leaves π *
            (if ∀ j, boundary H π (p j) (η j) then (1 : ℝ) else 0) := by
      split_ifs <;> simp
    simp_rw [hmul]
    rw [← Finset.mul_sum, boundary_tuple_count H k p π]
    unfold boundaryFactor
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc]
  · simp [hf]

end EN.Certificate
