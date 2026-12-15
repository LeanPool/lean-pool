/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Basic

/-! # Eq14 Native Cartesian Layer Cake -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal

namespace C181Broader

/-- Number of members of a finite mode family whose normalized depth
strictly exceeds t, using the same strict cutoff as Eq. (13). -/
@[expose] def eq14NativeStrictLevelCount {I : Type*} [Fintype I] (a : I → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => t < a i).card

/-- The smallest depth of the actual ordered tuple (n+1 factors). -/
@[expose] def eq14NativeTupleMin {I : Type*} (a : I → ℝ) (n : ℕ) (p : Fin (n + 1) → I) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => a (p j))

theorem eq14_native_tuple_min_gt_iff {I : Type*} (a : I → ℝ) (n : ℕ)
    (p : Fin (n + 1) → I) (t : ℝ) :
    t < eq14NativeTupleMin a n p ↔ ∀ j : Fin (n + 1), t < a (p j) := by
  unfold eq14NativeTupleMin
  simp only [Finset.lt_inf'_iff, Finset.mem_univ, true_implies]

/-- Finite layer cake with the original Lebesgue length and the exact
strict survival count. The interval is Ioc(0,C), as in a real interval
integral; the endpoint of each strict layer has zero length. -/
theorem eq14_native_finite_layer_cake {I : Type*} [Fintype I]
    (a : I → ℝ) (C : ℝ) (ha0 : ∀ i, 0 ≤ a i) (haC : ∀ i, a i ≤ C) :
    (∑ i, a i) = ∫ t in Ioc (0 : ℝ) C, (eq14NativeStrictLevelCount a t : ℝ) := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) C)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact
    ENNReal.ofReal_ne_top)
  let w (i : I) := (Iio (a i)).indicator (fun _ : ℝ => (1 : ℝ))
  have hInt (i : I) : Integrable (w i) μ := (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hLen (i : I) : ∫ t, w i t ∂μ = a i := by
    have hSet : Iio (a i) ∩ Ioc (0 : ℝ) C = Ioo (0 : ℝ) (a i) := by
      ext t
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans (haC i)⟩⟩
    change (∫ t, (Iio (a i)).indicator (fun _ : ℝ => (1 : ℝ)) t
      ∂(volume.restrict (Ioc (0 : ℝ) C))) = a i
    rw [integral_indicator_const 1 measurableSet_Iio, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_Iio, hSet, Real.volume_real_Ioo_of_le (ha0 i),
        sub_zero]
  have hCount (t : ℝ) : (∑ i, w i t) = (eq14NativeStrictLevelCount a t : ℝ) := by
    simp only [w, Set.indicator_apply, Set.mem_Iio, eq14NativeStrictLevelCount, Finset.sum_boole]
  calc
    _ = ∑ i, ∫ t, w i t ∂μ := Finset.sum_congr rfl (fun i _ => (hLen i).symm)
    _ = ∫ t, ∑ i, w i t ∂μ := (integral_finsetSum Finset.univ (fun i _ => hInt i)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hCount)

/-- A strict survival level for the tuple minimum counts exactly all
ordered tuples in the one-body survival set; repetitions are retained. -/
theorem eq14_native_tuple_level_count {I : Type*} [Fintype I]
    (a : I → ℝ) (n : ℕ) (t : ℝ) :
    eq14NativeStrictLevelCount (eq14NativeTupleMin a n) t =
      (eq14NativeStrictLevelCount a t)^(n + 1) := by
  classical
  let e :
      {p : Fin (n + 1) → I // t < eq14NativeTupleMin a n p} ≃
        (Fin (n + 1) → {i : I // t < a i}) :=
    (Equiv.subtypeEquivRight (fun p => eq14_native_tuple_min_gt_iff a n p t)).trans
      (Equiv.subtypePiEquivPi (β := fun _ : Fin (n + 1) => I) (p := fun _ i => t < a i))
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype] at he
  exact he

/-- Layer cake for the real tuple depths, before dividing by any R power.
The tuple index is the full Fin(n+1) function type on the same finite high family. -/
theorem eq14_native_tuple_layer_cake {I : Type*} [Fintype I]
    (a : I → ℝ) (n : ℕ) (C : ℝ) (ha0 : ∀ i, 0 ≤ a i) (haC : ∀ i, a i ≤ C) :
    (∑ p : Fin (n + 1) → I, eq14NativeTupleMin a n p) =
      ∫ t in Ioc (0 : ℝ) C, (eq14NativeStrictLevelCount a t : ℝ)^(n + 1) := by
  have h0 (p : Fin (n + 1) → I) : 0 ≤ eq14NativeTupleMin a n p :=
    Finset.le_inf' _ _ (fun j _ => ha0 (p j))
  have hC (p : Fin (n + 1) → I) : eq14NativeTupleMin a n p ≤ C :=
    (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n + 1)))).trans (haC (p 0))
  calc
    _ = ∫ t in Ioc (0 : ℝ) C, (eq14NativeStrictLevelCount (eq14NativeTupleMin a n) t : ℝ) :=
      eq14_native_finite_layer_cake (eq14NativeTupleMin a n) C h0 hC
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => by
        change (eq14NativeStrictLevelCount (eq14NativeTupleMin a n) t : ℝ) =
          (eq14NativeStrictLevelCount a t : ℝ)^(n + 1)
        rw [eq14_native_tuple_level_count a n t, Nat.cast_pow])

end C181Broader
