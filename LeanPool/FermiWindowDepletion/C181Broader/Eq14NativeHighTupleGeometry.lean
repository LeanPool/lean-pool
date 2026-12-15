/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianLayerCake
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14CartesianTupleDefect

/-! # Eq14 Native High Tuple Geometry -/

public section
noncomputable section
open Set
open scoped BigOperators

namespace C181Broader

/-- An ordered tuple in the actual finite half-threshold set, included
in the full native occupation index without changing or identifying values. -/
@[expose] def eq14NativeHighTupleEmbedding {I : Type*} (H : Finset I) (n : ℕ) :
    (Fin (n + 1) → ↥H) ↪ (Fin (n + 1) → I) :=
  ⟨fun p j => (p j).val, fun _ _ h => funext fun j => Subtype.ext (congrFun h j)⟩

/-- The finite all-high tuples in the full Fourier occupation index. -/
@[expose] def eq14NativeHighTupleFinset {I : Type*} (H : Finset I) (n : ℕ) :
    Finset (Fin (n + 1) → I) :=
  Finset.univ.map (eq14NativeHighTupleEmbedding H n)

theorem eq14_mem_native_high_tuples {I : Type*} (H : Finset I) (n : ℕ)
    (p : Fin (n + 1) → I) :
    p ∈ eq14NativeHighTupleFinset H n ↔ ∀ j, p j ∈ H := by
  unfold eq14NativeHighTupleFinset
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q, -, rfl⟩ j
    exact (q j).property
  · intro hp
    exact ⟨fun j => ⟨p j, hp j⟩, Finset.mem_univ _, rfl⟩

theorem eq14_card_native_high_tuples {I : Type*} (H : Finset I) (n : ℕ) :
    (eq14NativeHighTupleFinset H n).card = H.card^(n + 1) := by
  unfold eq14NativeHighTupleFinset
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- The actual hard tuple log charge differs from R times its minimum
normalized constituent depth by a number between zero and log(n+1).
The sign is retained (the tuple cost is no greater than this depth cost). -/
theorem eq14_native_tuple_charge_near_min {I : Type*} (ell : I → ℝ)
    (n : ℕ) (R : ℝ) (hR : 0 < R) (h0 : ∀ i, 0 ≤ ell i) (h1 : ∀ i, ell i < 1)
    (p : Fin (n + 1) → I) :
    let a (i : I) := -Real.log (1 - ell i) / R
    let q := -Real.log (1 - ∏ j : Fin (n + 1), ell (p j))
    0 ≤ R * eq14NativeTupleMin a n p - q ∧
      R * eq14NativeTupleMin a n p - q ≤ Real.log (n + 1) := by
  intro a q
  obtain ⟨k, hMax, -, -, hLower, hUpper⟩ :=
    eq14_native_cartesian_tuple_defect (Nat.succ_pos n) (fun j => ell (p j))
      (fun j => h0 (p j)) (fun j => h1 (p j))
  have ht (j : Fin (n + 1)) : a (p k) ≤ a (p j) := by
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (sub_pos.mpr (h1 (p j))) (hMax j))) hR.le
  have hm : eq14NativeTupleMin a n p = a (p k) := by
    unfold eq14NativeTupleMin
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ k)) (Finset.le_inf' _ _ (fun j _ => ht j))
  have he : R * a (p k) = -Real.log (1-ell (p k)) :=
    mul_div_cancel₀ _ hR.ne'
  rw [hm, he]
  have hN : (↑(n.succ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
  rw [hN] at hUpper
  exact ⟨hLower, hUpper⟩

end C181Broader
