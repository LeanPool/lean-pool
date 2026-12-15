/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleRoadPairAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTrackingAux

/-! Encoding blocks of road walks. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Improvement.BlockEncodingConstruction

instance : Countable Completion := by
  apply @Function.Injective.countable _ (Option (ℤ × Fin 4)) _ (fun c => match c with
    | .primary => none
    | .offer m p => some (m, p))
  intro a b h
  cases a <;> cases b <;> simp_all

instance : Countable BlockLabel := inferInstanceAs (Countable (Completion × Option (Bool × ℤ)))

theorem label_zero (b : ℤ) (l : BlockLabel) : blockLabelShift (0 * b) 0 l = l := by
  rcases l with ⟨c, r⟩
  cases c <;> cases r with
  | none => simp [blockLabelShift]
  | some r => rcases r with ⟨v, i⟩; cases v <;> simp [blockLabelShift]

theorem label_add (b a c : ℤ) (l : BlockLabel) :
    blockLabelShift ((a + c) * b) (a + c) l =
      blockLabelShift (a * b) a (blockLabelShift (c * b) c l) := by
  rcases l with ⟨d, r⟩
  cases d <;> cases r with
  | none => simp [blockLabelShift, add_assoc, add_comm c a]
  | some r =>
    rcases r with ⟨v, i⟩
    cases v <;> simp [blockLabelShift, add_mul, add_comm, add_left_comm]

/-- The permutation of labels under a translation by `a` blocks of length `b`. -/
noncomputable def labelPerm (b a : ℤ) : Equiv.Perm BlockLabel where
  toFun := blockLabelShift (a * b) a
  invFun := blockLabelShift ((-a) * b) (-a)
  left_inv l := by rw [← label_add, neg_add_cancel]; exact label_zero b l
  right_inv l := by rw [← label_add, add_neg_cancel]; exact label_zero b l

/-- A spatial integer phase produces a cocycle without imposing any integrality on arbitrary
translations.
-/
noncomputable def replicaShift (U : PrivateField) (b : ℤ) (phase : Plane → ℤ)
    (z : ℤ × ℤ) : Equiv.Perm (BlockLabel × U.Index) where
  toFun q := (labelPerm b (phase (U.location (U.shift z q.2)) - phase (U.location q.2)) q.1,
    U.shift z q.2)
  invFun q := (labelPerm b (phase (U.location ((U.shift z).symm q.2)) - phase (U.location q.2)) q.1,
    (U.shift z).symm q.2)
  left_inv := by
    rintro ⟨l, i⟩
    simp only [Equiv.symm_apply_apply]
    apply Prod.ext
    · change blockLabelShift _ _ (blockLabelShift _ _ l) = l
      rw [← label_add]
      have hcancel (a c : ℤ) : a - c + (c - a) = 0 := by omega
      rw [hcancel]
      exact label_zero b l
    · rfl
  right_inv := by
    rintro ⟨l, i⟩
    simp only [Equiv.apply_symm_apply]
    apply Prod.ext
    · change blockLabelShift _ _ (blockLabelShift _ _ l) = l
      rw [← label_add]
      have hcancel (a c : ℤ) : a - c + (c - a) = 0 := by omega
      rw [hcancel]
      exact label_zero b l
    · rfl

/-- Replicate a private field at each block label with the same marginal laws. -/
noncomputable def replica (U : PrivateField) (b : ℤ) (phase : Plane → ℤ) : PrivateField where
  Index := BlockLabel × U.Index
  Sample := U.Sample
  countable_index := by let := U.countable_index; infer_instance
  sampleMeasurable := U.sampleMeasurable
  law q := U.law q.2
  probability q := U.probability q.2
  location q := U.location q.2
  shift := replicaShift U b phase
  shift_zero := by
    apply Equiv.ext
    intro q
    apply Prod.ext
    · change blockLabelShift _ _ q.1 = q.1
      simp only [U.shift_zero, Equiv.refl_apply, sub_self]
      exact label_zero b q.1
    · exact congrArg (fun e : Equiv.Perm U.Index => e q.2) U.shift_zero
  shift_add := by
    intro z w q
    apply Prod.ext
    · change blockLabelShift _ _ q.1 = blockLabelShift _ _ (blockLabelShift _ _ q.1)
      change blockLabelShift
        ((phase (U.location (U.shift (z + w) q.2)) - phase (U.location q.2)) * b)
        (phase (U.location (U.shift (z + w) q.2)) - phase (U.location q.2)) q.1 =
        blockLabelShift
          ((phase (U.location (U.shift z (U.shift w q.2))) - phase (U.location (U.shift w q.2))) *
            b)
          (phase (U.location (U.shift z (U.shift w q.2))) - phase (U.location (U.shift w q.2)))
          (blockLabelShift ((phase (U.location (U.shift w q.2)) - phase (U.location q.2)) * b)
            (phase (U.location (U.shift w q.2)) - phase (U.location q.2)) q.1)
      rw [← label_add, U.shift_add]
      congr 2 <;> omega
    · exact U.shift_add z w q.2
  location_shift z q := U.location_shift z q.2
  law_shift z q := U.law_shift z q.2

theorem midpoint_shift (z : ℤ × ℤ) (e : Edge) :
    edgeMidpoint (Bridge.edgeShift z e) = edgeMidpoint e + toPlane z := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    change midpoint ℝ (toPlane (a + z)) (toPlane (b + z)) =
      midpoint ℝ (toPlane a) (toPlane b) + toPlane z
    rw [toPlane_add_lattice, toPlane_add_lattice]
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module

/-- The private field with one edge-weight sample of law `F` at each edge. -/
noncomputable def weights (F : Measure ℝ≥0) [IsProbabilityMeasure F] : PrivateField where
  Index := Edge
  Sample := ℝ≥0
  countable_index := inferInstance
  sampleMeasurable := inferInstance
  law _ := F
  probability _ := inferInstance
  location := edgeMidpoint
  shift := Bridge.edgeShift
  shift_zero := Bridge.edgeShift_zero
  shift_add z w i := by rw [Bridge.edgeShift_add]; rfl
  location_shift := midpoint_shift
  law_shift _ _ := rfl

end AhlbergHoffman.Strict.Improvement.BlockEncodingConstruction
