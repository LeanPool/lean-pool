/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.CanonicalKey
public import LeanPool.ErdosNesetril.Certificate.PatternEncoding

/-! A finite table implementing exactly the pentagon condition following
Lemma 3.2, using the same bit encoding as the canonical representatives. -/

@[expose] public section

namespace EN.Certificate

/-- The graph adjacency condition on the five colour classes of the pentagon. -/
def pentagonAdjacency (u v : Fin 5) : Bool :=
  decide (u + 1 = v ∨ v + 1 = u)

private theorem pentagonAdjacency_comm (u v : Fin 5) :
    pentagonAdjacency u v = pentagonAdjacency v u := by
  simp [pentagonAdjacency, or_comm]

private theorem pentagonAdjacency_diag (u : Fin 5) : pentagonAdjacency u u = false := by
  revert u
  decide

/-- The masks produced by all maps of a active positions to the pentagon. -/
def pentagonMaskTable (a : ℕ) : Finset (Fin (2 ^ (a.choose 2))) :=
  Finset.univ.image (fun φ : Fin a → Fin 5 =>
    Stability.encodeMask fun i j => pentagonAdjacency (φ i) (φ j))

/-- The finite table recognizes precisely the patterns in P5. -/
theorem mem_P5_iff_mask (K : Pattern) :
    K ∈ P5 ↔ (∀ i, K.data.leaves i = 0) ∧ K.data.mask ∈ pentagonMaskTable _ := by
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  unfold pentagonMaskTable
  rw [Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨φ, hφ⟩
    let T : LabelledPattern (K.val.1.val + 2) :=
      { K.data with mask := Stability.encodeMask fun i j => pentagonAdjacency (φ i) (φ j) }
    refine ⟨φ, mask_eq_of_adj_eq (S := T) (T := K.data) ?_⟩
    funext i j
    calc
      T.adjacent i j = pentagonAdjacency (φ i) (φ j) :=
        Stability.encodeMask_correct _ (fun x y => pentagonAdjacency_comm (φ x) (φ y))
          (fun x => pentagonAdjacency_diag (φ x)) i j
      _ = K.data.adjacent i j :=
        Bool.eq_iff_iff.mpr (by simpa [pentagonAdjacency] using (hφ i j).symm)
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun i j => ?_⟩
    have h : K.data.adjacent i j = pentagonAdjacency (φ i) (φ j) := by
      unfold LabelledPattern.adjacent
      rw [← hφ]
      exact Stability.encodeMask_correct _ (fun x y => pentagonAdjacency_comm (φ x) (φ y))
        (fun x => pentagonAdjacency_diag (φ x)) i j
    simp [h, pentagonAdjacency]

/-- Enumerate assignments of the active vertices to the five pentagon classes. -/
def cycleAssignments : (a : ℕ) → List (Fin a → Fin 5)
  | 0 => [Fin.elim0]
  | a + 1 => (List.finRange 5).flatMap fun c => (cycleAssignments a).map (Fin.cons c)

private theorem mem_cycleAssignments {a : ℕ} (φ : Fin a → Fin 5) :
    φ ∈ cycleAssignments a := by
  induction a with
  | zero =>
    simp only [cycleAssignments, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ a ih =>
    apply List.mem_flatMap.mpr
    refine ⟨φ 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail φ, ih _, ?_⟩⟩
    exact Fin.cons_self_tail φ

/-- Enumerate the adjacency masks of all maps into the five-cycle using
lists. This representation can be computed by the kernel. -/
def replayPentagonMasks (a : ℕ) : List ℕ :=
  (cycleAssignments a).map fun φ => (Stability.encodeMask fun i j => pentagonAdjacency (φ i) (φ
    j)).val

theorem mem_replayPentagonMasks {a : ℕ} (m : Fin (2 ^ a.choose 2)) :
    m.val ∈ replayPentagonMasks a ↔ m ∈ pentagonMaskTable a := by
  unfold replayPentagonMasks pentagonMaskTable
  simp only [List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨φ, _, hφ⟩
    exact ⟨φ, Fin.ext hφ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, mem_cycleAssignments φ, congrArg Fin.val hφ⟩

/-- Pentagon membership at the serialized key. -/
def replayPentagon (p : PatternKey) : Bool :=
  p.leaves.all (· == 0) && (replayPentagonMasks p.activeSize).contains p.mask

theorem replayPentagon_iff (K : Pattern) : replayPentagon (serialize K) = true ↔ K ∈ P5 := by
  rw [mem_P5_iff_mask]
  simp only [replayPentagon, Bool.and_eq_true_iff, List.contains_iff_mem, serialize,
    mem_replayPentagonMasks]
  apply and_congr_left
  intro _
  rw [← Array.all_toList, Array.toList_ofFn, List.all_eq_true]
  constructor
  · intro h i
    have hm : (K.data.leaves i).val ∈ List.ofFn (fun j => (K.data.leaves j).val) :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    exact Fin.ext (eq_of_beq (h _ hm))
  · intro h x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [h i]
    rfl

theorem pentagonAdjacency_rotate (i j k : Fin 5) :
    pentagonAdjacency (i + k) (j + k) = pentagonAdjacency i j := by
  revert i j k
  decide

/-- Rotation allows the first active position to be assigned colour zero. -/
def rotatedPentagonMasks (a : ℕ) : List ℕ :=
  (cycleAssignments a).map fun φ =>
    let ψ : Fin (a + 1) → Fin 5 := Fin.cons 0 φ
    (Stability.encodeMask fun i j => pentagonAdjacency (ψ i) (ψ j)).val

theorem mem_rotatedPentagonMasks {a : ℕ} (m : ℕ) :
    m ∈ rotatedPentagonMasks a ↔ m ∈ replayPentagonMasks (a + 1) := by
  constructor
  · intro h
    obtain ⟨φ, _, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨Fin.cons 0 φ, mem_cycleAssignments _, rfl⟩
  · intro h
    obtain ⟨φ, _, rfl⟩ := List.mem_map.mp h
    let ψ : Fin (a + 1) → Fin 5 := fun i => φ i + (5 - φ 0)
    have hzero : ψ 0 = 0 := by
      change φ 0 + (5 - φ 0) = 0
      have hr : ∀ x : Fin 5, x + (5 - x) = 0 := by decide
      exact hr _
    have hcons : Fin.cons 0 (Fin.tail ψ) = ψ := by
      rw [← hzero, Fin.cons_self_tail]
    unfold rotatedPentagonMasks
    apply List.mem_map.mpr
    refine ⟨Fin.tail ψ, mem_cycleAssignments _, ?_⟩
    dsimp only
    have he : (fun i j => pentagonAdjacency (ψ i) (ψ j)) =
        (fun i j => pentagonAdjacency (φ i) (φ j)) := by
      funext i j
      exact pentagonAdjacency_rotate _ _ _
    rw [hcons, he]

/-- Test a serialized pattern using assignments with the first colour fixed. -/
def rotatedPentagon (p : PatternKey) : Bool :=
  p.leaves.all (· == 0) && (rotatedPentagonMasks (p.activeSize - 1)).contains p.mask

theorem rotatedPentagon_iff (K : Pattern) : rotatedPentagon (serialize K) = true ↔ K ∈ P5 := by
  have hsize : 1 ≤ (serialize K).activeSize := by
    change 1 ≤ K.val.1.val + 2
    omega
  rw [← replayPentagon_iff]
  simp only [rotatedPentagon, replayPentagon, Bool.and_eq_true_iff, List.contains_iff_mem,
    mem_rotatedPentagonMasks, Nat.sub_add_cancel hsize]

/-- Use direct bit encoding for the rotated assignments at one graph size. -/
def fastPentagonMasks (n : Fin 6) : List ℕ :=
  (cycleAssignments (n.val + 1)).map fun φ =>
    let ψ : Fin (n.val + 2) → Fin 5 := Fin.cons 0 φ
    (encodeMaskFast n fun i j => pentagonAdjacency (ψ i) (ψ j)).val

theorem fastPentagonMasks_eq (n : Fin 6) :
    fastPentagonMasks n = rotatedPentagonMasks (n.val + 1) := by
  simp only [fastPentagonMasks, rotatedPentagonMasks, encodeMaskFast_eq]

/-- Use the graph size recorded by the enclosing catalogue slice. -/
def fastPentagonAt (n : Fin 6) (p : PatternKey) : Bool :=
  p.leaves.toList.all (· == 0) && (fastPentagonMasks n).contains p.mask

theorem fastPentagonAt_iff (K : Pattern) :
    fastPentagonAt K.val.1 (serialize K) = true ↔ K ∈ P5 := by
  rw [← rotatedPentagon_iff]
  simp only [fastPentagonAt, fastPentagonMasks_eq, rotatedPentagon, Array.all_toList, serialize]
  rfl

end EN.Certificate
