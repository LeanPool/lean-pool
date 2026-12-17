/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TicketLowHighProbability

/-! # Face Ticket Native Low -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- One of the two varying axes of a face ticket. -/
def tangentA : CubicPrime → CubicPrime
  | .x => .y
  | .y => .x
  | .z => .x

/-- The other varying axis of a face ticket. -/
def tangentB : CubicPrime → CubicPrime
  | .x => .z
  | .y => .z
  | .z => .y

/-- Coordinate of a lattice site on the designated axis. -/
def axisCoordinate (axis : CubicPrime) (p : Site) : ℤ :=
  match axis with
  | .x => p.1
  | .y => p.2.1
  | .z => p.2.2

/-- One face's ticket label, with normal coordinate fixed, and each tangential
coordinate enumerated independently from the upper endpoint. -/
def faceTicketSite (axis : CubicPrime) (normal origin : ℤ) (i j : ℕ) : Site :=
  match axis with
  | .x => (normal, origin - i, origin - j)
  | .y => (origin - i, normal, origin - j)
  | .z => (origin - i, origin - j, normal)

theorem faceTicketSite_tangentA (axis : CubicPrime) (normal origin : ℤ) (i j : ℕ) :
    axisCoordinate (tangentA axis) (faceTicketSite axis normal origin i j) = origin - i := by
  cases axis <;> rfl

theorem faceTicketSite_tangentB (axis : CubicPrime) (normal origin : ℤ) (i j : ℕ) :
    axisCoordinate (tangentB axis) (faceTicketSite axis normal origin i j) = origin - j := by
  cases axis <;> rfl

theorem axisCoordinate_siteResidue (axis : CubicPrime) (n : ℕ) (p : Site) :
    axisCoordinate axis (siteResidue n p) = axisCoordinate axis p % resolution n := by
  cases axis <;> rfl

theorem shell_label_axial_valuation (axis : CubicPrime) (p : Site) :
    valLog (shellValuation axis) (siteM p) = -axisCoordinate axis p :=
  shell_label_log_valuation axis p

/-- Signed residue representatives, materialized from the finite set of valuations
actually attained by nonzero vectors in a subspace. -/
def attainedIntValuationResidues (axis : CubicPrime) (n : ℕ)
    (W : Submodule (frobeniusSubfield (K := RF) n) RF) : Finset ℤ :=
  (realizedValuationResidues (shellValuation axis) n W).map
    ⟨(fun k : ℕ => (k : ℤ)), Int.ofNat_injective⟩

theorem attainedIntValuationResidues_range (axis : CubicPrime) (n : ℕ)
    (W : Submodule (frobeniusSubfield (K := RF) n) RF) (a : ℤ)
    (ha : a ∈ attainedIntValuationResidues axis n W) : 0 ≤ a ∧ a < resolution n := by
  classical
  obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
  have hb' := mem_range.mp (mem_filter.mp hb).1
  change (0 : ℤ) ≤ (b : ℤ) ∧ (b : ℤ) < ((2 : ℕ) ^ n : ℤ)
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast hb'⟩

theorem attainedIntValuationResidues_dim (axis : CubicPrime) (n : ℕ)
    (W : Submodule (frobeniusSubfield (K := RF) n) RF)
    [Module.Finite (frobeniusSubfield (K := RF) n) W] :
    (attainedIntValuationResidues axis n W).card ≤
      Module.finrank (frobeniusSubfield (K := RF) n) W :=
  by
  rw [attainedIntValuationResidues, card_map]
  exact realizedValuationResidues_card_le _ n W

theorem mem_attainedIntValuationResidues (axis : CubicPrime) (n : ℕ)
    (W : Submodule (frobeniusSubfield (K := RF) n) RF) (x : RF) (hx : x ≠ 0) (hW : x ∈ W) :
    valLog (shellValuation axis) x % resolution n ∈ attainedIntValuationResidues axis n W :=
  by
  classical
  let j := valLog (shellValuation axis) x % resolution n
  have hn : 0 < resolution n := by unfold resolution; positivity
  have hj : 0 ≤ j := Int.emod_nonneg _ hn.ne'
  have hb : j < resolution n := Int.emod_lt_of_pos _ hn
  have hc : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  refine mem_map.mpr ⟨j.toNat, ?_, hc⟩
  refine mem_filter.mpr ⟨mem_range.mpr ?_, ⟨⟨x, hW⟩, hx, hc.symm⟩⟩
  rw [← hc] at hb
  unfold resolution at hb
  exact_mod_cast hb

theorem negative_residue_flip (a d : ℤ) : (-(a % d)) % d = (-a) % d :=
  (Int.neg_modEq_neg.mpr (Int.mod_modEq a d)).eq

/-- Exact low-residue counting event for one face: the realized direction belongs to
the span revealed by the earlier tickets. -/
def faceLowCandidates (axis : CubicPrime) (normal origin : ℤ) (L n : ℕ)
    (W : Submodule (frobeniusSubfield (K := RF) n) RF) : Finset (ℕ × ℕ) := by
  classical
    exact
    (range L ×ˢ range L).filter
      (fun ij => siteM (siteResidue n (faceTicketSite axis normal origin ij.1 ij.2)) ∈ W)

/-- Native low-lift bound on each face, with the actual two tangent valuations and
the exact dimension of the prescribed past span. -/
theorem faceLowCandidates_probability (axis : CubicPrime) (normal origin : ℤ) (L n : ℕ)
    (hL : 2 ^ n ≤ L) (W : Submodule (frobeniusSubfield (K := RF) n) RF)
    [Module.Finite (frobeniusSubfield (K := RF) n) W] :
    ((faceLowCandidates axis normal origin L n W).card : ℝ) / (L : ℝ) ^ 2 ≤
      (2 * (Module.finrank (frobeniusSubfield (K := RF) n) W : ℝ) / ((2 : ℕ) ^ n : ℝ)) ^ 2 :=
  by
  classical
  let A := attainedIntValuationResidues (tangentA axis) n W
  let B := attainedIntValuationResidues (tangentB axis) n W
  let d := (2 : ℕ) ^ n
  have hd : 0 < d := by unfold d; positivity
  have hSub :
    faceLowCandidates axis normal origin L n W ⊆
      allowedResidueIndices (-origin) L d A ×ˢ allowedResidueIndices (-origin) L d B :=
    by
    intro ij hij
    obtain ⟨hq, hW⟩ := mem_filter.mp hij
    obtain ⟨hi, hj⟩ := mem_product.mp hq
    refine mem_product.mpr ⟨mem_filter.mpr ⟨hi, ?_⟩, mem_filter.mpr ⟨hj, ?_⟩⟩
    · have h := mem_attainedIntValuationResidues (tangentA axis) n W _ (siteM_nonzero _) hW
      rw [shell_label_axial_valuation, axisCoordinate_siteResidue, faceTicketSite_tangentA,
        negative_residue_flip] at h
      rw [show -(origin - (ij.1 : ℤ)) = -origin + (ij.1 : ℤ) by ring] at h
      exact h
    · have h := mem_attainedIntValuationResidues (tangentB axis) n W _ (siteM_nonzero _) hW
      rw [shell_label_axial_valuation, axisCoordinate_siteResidue, faceTicketSite_tangentB,
        negative_residue_flip] at h
      rw [show -(origin - (ij.2 : ℤ)) = -origin + (ij.2 : ℤ) by ring] at h
      exact h
  have hCard :
    ((faceLowCandidates axis normal origin L n W).card : ℝ) ≤
      ((allowedResidueIndices (-origin) L d A ×ˢ allowedResidueIndices (-origin) L d B).card :
        ℝ) :=
    by exact_mod_cast card_le_card hSub
  have he :=
    (div_le_div_of_nonneg_right hCard (sq_nonneg _)).trans
      (low_pair_ticket_probability_bound (-origin) (-origin) L d _ A B hd hL
        (attainedIntValuationResidues_range _ _ _) (attainedIntValuationResidues_range _ _ _)
        (attainedIntValuationResidues_dim _ _ _) (attainedIntValuationResidues_dim _ _ _))
  simpa only [d, Nat.cast_pow, Nat.cast_ofNat] using he

end
end U1.Chi
